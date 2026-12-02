import Proposal.FptGysinClass
import Proposal.FptGysinBindAlg
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Kaehler.Basic

/-!
# FptGysinBindChart: Chart Differentials, Global `Ω_{T_K}`, and 6-Open Artinian Bridge on `U₁ ×_K T_K`

Algebraic-geometric chart computations on `U₁ ×_K T_K` depending only on `FptGysinClass` and
`FptGysinBindAlg` (zero dependency on `FptCechOmegaLift`, `FptResidueLaw`, or purity modules):

1. **Part 1 (`ChartDerivatives`):**
   - `kaehler_D_R1`: `KaehlerDifferential.D K R1 a = derR1 a • D tParamR1` (from `omega1R1Equiv`).
   - `derR1Poly`: coefficientwise `d/dt` derivation on `MvPolynomial (Fin 4) R1`, with
     `derR1Poly_h_R1 : derR1Poly h_R1 = polyCurveH (fun j => derR1 (zVarsR1 j))` and
     `derR1Poly_psiPoly_zVarsR1 : derR1Poly (psiPoly zVarsR1) = 0`.
   - `tRect`, `z5Rect`, `v5Rect`, `GRect`, `ftRect`, `fzRect` on each affine rectangle `rectOpen k`,
     satisfying all 5 hypotheses of `FptGysinBindAlg` (`D_fRect`, `euler_fzRect`, `euler_GRect`,
     `sum_GRect_D_z5Rect`, `fRect_dt_rel`, `fRect_ds_rel`).
2. **Part 2 (`SmoothPartitionAndOmegaTK`):**
   - Smooth Jacobian partition of unity `∑ j : Fin 4, cRect k j * GRect k j.castSucc = 1` on
     `rectOpen k` (directly from `FptNormContactMap.genericH_deg65_homog_mem`).
   - Exact vanishing `vol4EVal_rect_eq_zero` and `vol4RVal_rect_eq_zero` on `rectOpen k`,
     yielding `totDiff_phiFormVal_rect_eq_zero` and `oneForm_mul_phiFormVal_rect_eq_zero`.
   - Regular chart 3-form `omegaTK3Rect k := ∑ j : Fin 4, cRect k j • phiFormVal (v5Rect k) (D ∘ z5Rect k) j.castSucc`
     satisfying `GRect k r • omegaTK3Rect k = phiFormVal ... r` for all `r : Fin 5` (including `r = 4`!),
     chart-change invariance `omegaTK3Rect_trans` (`weight 0`!), and universal closedness
     `totDiff_dt_mul_smul_omegaTK3_of_span` (`d(dt ∧ f • Ω_{T_K}) = 0`) on every basic open `W ≤ rectOpen k`!
3. **Part 3 (`SixOpenBridgeAndArtinianCover`):**
   - `q5Rect k := dehom k (3 * Q1_R1^2)`, `wuRect k := uRect k - 2 * dehom k Q1_R1`,
     `RRect k := uRect k * dehom k (X 0 ^ 3 * X 2)`.
   - 24-open 6-generator cover `cov24` (`Fin 6 × Fin 4`) and 16-open Artinian cover `covArt16`
     (`Fin 4 × Fin 4` indexed by `(0, 1, 5, 4)`), with `cov20` and `covArt16` both subcovers of `cov24`.
   - Closed total 7-cocycle `bridge6Cocycle` on `cov24`, exact coboundary relation
     `bridge6Cocycle_restrict_cov20` (`= lambda3Cocycle + d 6 mu2Cochain`), and exact Artinian
     evaluation `bridge6Cocycle_restrict_covArt16`!
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

/-! ## Part 1: Chart Differentials and Euler/Hypersurface Relations on `rectOpen k` -/

section ChartDerivatives

/-- On `R₁ = Γ(U₁)`, every Kähler differential satisfies `D a = (derR1 a) • D tParamR1`. -/
lemma kaehler_D_R1 (a : R1) :
    KaehlerDifferential.D K R1 a = derR1 a • KaehlerDifferential.D K R1 tParamR1 := by
  have h := omega1R1Equiv.symm_apply_apply (KaehlerDifferential.D K R1 a)
  change omega1R1Equiv.symm (derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 a)) =
    KaehlerDifferential.D K R1 a at h
  rw [Derivation.liftKaehlerDifferential_comp_D] at h
  exact h.symm

/-- Ambient weighted homogeneous degrees `(1, 1, 1, 1, 2)` of `(x₀, x₁, x₂, x₃, u)`. -/
def wt5 : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

private def derR1PolyRaw (P : MvPolynomial (Fin 4) R1) : MvPolynomial (Fin 4) R1 :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (derR1 (P.coeff m))

private lemma derR1PolyRaw_coeff (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ) :
    (derR1PolyRaw P).coeff m = derR1 (P.coeff m) := by
  dsimp only [derR1PolyRaw]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

/-- Coefficientwise `K`-linear derivation `d/dt` on `MvPolynomial (Fin 4) R₁`. -/
def derR1Poly : MvPolynomial (Fin 4) R1 →ₗ[K] MvPolynomial (Fin 4) R1 where
  toFun := derR1PolyRaw
  map_add' P Q := by
    apply MvPolynomial.ext; intro n
    have hadd : ∀ X Y : MvPolynomial (Fin 4) R1, (X + Y).coeff n = X.coeff n + Y.coeff n :=
      fun X Y => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add X Y) n
    rw [derR1PolyRaw_coeff, hadd, map_add, ← derR1PolyRaw_coeff, ← derR1PolyRaw_coeff, hadd]
  map_smul' c P := by
    apply MvPolynomial.ext; intro n
    simp only [RingHom.id_apply]
    rw [derR1PolyRaw_coeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, derR1PolyRaw_coeff]
    exact derR1.toLinearMap.map_smul c (P.coeff n)

lemma derR1Poly_coeff (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ) :
    (derR1Poly P).coeff m = derR1 (P.coeff m) :=
  derR1PolyRaw_coeff P m

lemma derR1Poly_monomial (m : Fin 4 →₀ ℕ) (c : R1) :
    derR1Poly (MvPolynomial.monomial m c) = MvPolynomial.monomial m (derR1 c) := by
  apply MvPolynomial.ext
  intro n
  rw [derR1Poly_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero derR1

lemma derR1Poly_C (c : R1) :
    derR1Poly (MvPolynomial.C c) = MvPolynomial.C (derR1 c) :=
  derR1Poly_monomial 0 c

lemma derR1Poly_X (j : Fin 4) :
    derR1Poly (MvPolynomial.X j) = 0 := by
  rw [MvPolynomial.X, derR1Poly_monomial, Derivation.map_one_eq_zero, map_zero]

lemma derR1Poly_mul (P Q : MvPolynomial (Fin 4) R1) :
    derR1Poly (P * Q) = P * derR1Poly Q + Q * derR1Poly P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial n b =>
      rw [MvPolynomial.monomial_mul_monomial, derR1Poly_monomial, derR1Poly_monomial,
        derR1Poly_monomial, Derivation.leibniz, map_add, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, smul_eq_mul, smul_eq_mul, add_comm n m]
    | add Q₁ Q₂ h1 h2 =>
      rw [mul_add, map_add, map_add, mul_add, add_mul, h1, h2]; abel
  | add P₁ P₂ h1 h2 =>
    rw [add_mul, map_add, map_add, add_mul, mul_add, h1, h2]; abel

lemma derR1Poly_pow (P : MvPolynomial (Fin 4) R1) : ∀ n : ℕ,
    derR1Poly (P ^ n) = (n : MvPolynomial (Fin 4) R1) * P ^ (n - 1) * derR1Poly P
  | 0 => by
    rw [pow_zero, ← MvPolynomial.C_1, derR1Poly_C, Derivation.map_one_eq_zero, map_zero,
      Nat.cast_zero, zero_mul, zero_mul]
  | n + 1 => by
    rw [pow_succ, derR1Poly_mul, derR1Poly_pow P n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ P m]; ring

lemma derR1Poly_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    (derR1Poly P).IsHomogeneous d := by
  intro m hm
  rw [derR1Poly_coeff] at hm
  have hPne : P.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero])
  exact hP hPne

lemma derR1Poly_map_K (P : MvPolynomial (Fin 4) K) :
    derR1Poly (MvPolynomial.map (algebraMap K R1) P) = 0 := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.map_monomial, derR1Poly_monomial, Derivation.map_algebraMap, map_zero]

lemma derR1Poly_h_R1 :
    derR1Poly h_R1 = polyCurveH (fun j => derR1 (zVarsR1 j)) := by
  simp only [h_R1, polyCurveH, polyA, polyB, map_add, map_sum, derR1Poly_monomial]

lemma derR1Poly_psiPoly_zVarsR1 :
    derR1Poly (psiPoly zVarsR1) = 0 := by
  rw [psiPoly_zVarsR1_eq_genericH, derR1Poly_map_K]

/-- The pulled-back curve coordinate `t` on `rectOpen k`. -/
def tRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  fromR1 k tParamR1

/-- The 5 ambient weighted coordinates `(x₀/x_k, x₁/x_k, x₂/x_k, x₃/x_k, u/x_k²)` on `rectOpen k`. -/
def z5Rect (k : Fin 4) : Fin 5 → Sec sU1xTK (rectOpen k) :=
  ![coordRect k 0, coordRect k 1, coordRect k 2, coordRect k 3, uRect k]

/-- Euler weight-scaled coordinates `v_s = wt5 s * z_s` on `rectOpen k`. -/
def v5Rect (k : Fin 4) (s : Fin 5) : Sec sU1xTK (rectOpen k) :=
  (wt5 s : Sec sU1xTK (rectOpen k)) * z5Rect k s

lemma z5Rect_castSucc (k j : Fin 4) : z5Rect k j.castSucc = coordRect k j := by
  fin_cases j <;> rfl

lemma z5Rect_last (k : Fin 4) : z5Rect k 4 = uRect k := rfl

lemma z5Rect_self (k : Fin 4) : z5Rect k k.castSucc = 1 := by
  rw [z5Rect_castSucc, coordRect, tkCoordAlg_self, map_one]

/-- Exact total Kähler differential of `dehom k P` on `rectOpen k`. -/
theorem D_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
      dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j P) •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [dehom_C, derR1Poly_C, dehom_C]
    have hsum : ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j (MvPolynomial.C a)) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [hsum, add_zero]
    have hmap : KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (fromR1 k a) =
        kaehlerMap (fromR1 k) (KaehlerDifferential.D K R1 a) :=
      (kaehlerMap_D (fromR1 k) a).symm
    rw [hmap, kaehler_D_R1, kaehlerMap_smul, kaehlerMap_D]; rfl
  | add P Q hP hQ =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [hP, hQ]; abel
  | mul_X P i hP =>
    rw [map_mul, Derivation.leibniz, dehom_X, derR1Poly_mul, derR1Poly_X, mul_zero, zero_add,
      map_mul, dehom_X, hP]
    have hpd : ∀ j : Fin 4,
        dehom k (MvPolynomial.pderiv j (P * MvPolynomial.X i)) =
          dehom k (MvPolynomial.pderiv j P) * coordRect k i +
            if j = i then dehom k P else 0 := fun j => by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, dehom_X]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, map_one, mul_one]; ring
      · have hji : j ≠ i := fun h => hij h.symm
        simp only [hij, hji, ↓reduceIte, map_zero, mul_zero]; ring
    simp only [hpd, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, smul_add, Finset.smul_sum, smul_smul]
    rw [mul_comm (coordRect k i) (dehom k (derR1Poly P))]
    have hcomm : ∑ j : Fin 4, (coordRect k i * dehom k (MvPolynomial.pderiv j P)) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) =
      ∑ j : Fin 4, (dehom k (MvPolynomial.pderiv j P) * coordRect k i) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) :=
      Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    rw [hcomm]; abel

/-- Euler identity for homogeneous polynomials dehomogenized on `rectOpen k`. -/
theorem euler_dehom (k : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) R1) (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) = (d : Sec sU1xTK (rectOpen k)) * dehom k P := by
  have hpol : ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j P =
      (d : MvPolynomial (Fin 4) R1) * P := by
    rw [P.as_sum, Finset.mul_sum]
    simp_rw [map_sum]
    have hcomm : ∑ j : Fin 4, MvPolynomial.X j * ∑ m ∈ P.support, MvPolynomial.pderiv j (MvPolynomial.monomial m (P.coeff m)) =
        ∑ m ∈ P.support, ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial m (P.coeff m)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j : Fin 4, m j = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      rw [← hw]
      exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi)).symm
    have hterm : ∀ j : Fin 4,
        MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial m (P.coeff m)) =
          (m j : MvPolynomial (Fin 4) R1) * MvPolynomial.monomial m (P.coeff m) := fun j => by
      rw [MvPolynomial.pderiv_monomial]
      by_cases hj : m j = 0
      · simp [hj]
      · have hadd : Finsupp.single j 1 + (m - Finsupp.single j 1) = m := by
          ext i
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_natCast]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, hdeg]
  have hmap := congrArg (dehom k) hpol
  simp only [map_sum, map_mul, dehom_X, map_natCast] at hmap
  exact hmap

/-- The 5 ambient Jacobian partials `G = (∂₀ H, ∂₁ H, ∂₂ H, ∂₃ H, 3 u²)` on `rectOpen k`. -/
def GRect (k : Fin 4) : Fin 5 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 0 FptSymbols.genericH))
  | ⟨1, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 1 FptSymbols.genericH))
  | ⟨2, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 2 FptSymbols.genericH))
  | ⟨3, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 3 FptSymbols.genericH))
  | ⟨4, _⟩ => 3 * (uRect k) ^ 2

lemma GRect_castSucc (k j : Fin 4) :
    GRect k j.castSucc =
      dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH)) := by
  fin_cases j <;> rfl

lemma GRect_last (k : Fin 4) : GRect k 4 = 3 * (uRect k) ^ 2 := rfl

lemma uRect_cube_add_H (k : Fin 4) :
    (uRect k) ^ 3 + dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) = 0 := by
  rw [← psiPoly_zVarsR1_eq_genericH]
  exact uRect_cube_add_psiPoly k

/-- Euler vanishing of `G` on the hypersurface `u³ + H = 0`: `∑ v_s G_s = 0`. -/
theorem euler_GRect (k : Fin 4) :
    ∑ s : Fin 5, v5Rect k s * GRect k s = 0 := by
  rw [Fin.sum_univ_five]
  have hH6 : (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH).IsHomogeneous 6 :=
    genericH_isHomogeneous.map (algebraMap K R1)
  have heul := euler_dehom k _ hH6
  rw [Fin.sum_univ_four] at heul
  have hpd : ∀ j : Fin 4,
      MvPolynomial.pderiv j (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) =
        MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH) :=
    fun _ => MvPolynomial.pderiv_map
  simp only [hpd] at heul
  have hsum4 : v5Rect k 0 * GRect k 0 + v5Rect k 1 * GRect k 1 +
      v5Rect k 2 * GRect k 2 + v5Rect k 3 * GRect k 3 =
      6 * dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) := by
    simpa only [v5Rect, z5Rect, GRect, wt5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.cast_one, one_mul, Nat.cast_ofNat] using heul
  have hterm4 : v5Rect k 4 * GRect k 4 = 6 * (uRect k) ^ 3 := by
    simp only [v5Rect, z5Rect, GRect, wt5, Matrix.cons_val, Nat.cast_ofNat]
    ring
  rw [hsum4, hterm4]
  have h0 := uRect_cube_add_H k
  linear_combination 6 * h0

/-- Hypersurface differential relation on `rectOpen k`: `∑ G_s • D(z_s) = 0`. -/
theorem sum_GRect_D_z5Rect (k : Fin 4) :
    ∑ s : Fin 5, GRect k s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) = 0 := by
  have h0 := congrArg (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k))) (uRect_cube_add_H k)
  rw [map_zero, map_add, Derivation.leibniz_pow, D_dehom, derR1Poly_map_K, map_zero, zero_smul,
    zero_add] at h0
  have hpd : ∀ j : Fin 4,
      MvPolynomial.pderiv j (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) =
        MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH) :=
    fun _ => MvPolynomial.pderiv_map
  rw [Fin.sum_univ_five]
  rw [Fin.sum_univ_four] at h0
  simp only [hpd] at h0
  have hterm4 : GRect k 4 • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k 4) =
      (3 : ℕ) • (uRect k) ^ 2 • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (uRect k) := by
    rw [GRect_last, z5Rect_last, mul_smul, ← Nat.cast_smul_eq_nsmul (Sec sU1xTK (rectOpen k)) 3]; rfl
  rw [hterm4]
  simpa only [GRect, z5Rect, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.add_sub_cancel] using by
    rw [add_comm] at h0; exact h0

/-- Explicit `t`-derivatives `ftRect k : Fin 6 → Sec sU1xTK (rectOpen k)` of `fRect k`. -/
def ftRect (k : Fin 4) : Fin 6 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩ => dehom k (derR1Poly Q2_R1)
  | ⟨1, _⟩ => dehom k (derR1Poly h_R1)
  | ⟨2, _⟩ => dehom k (derR1Poly Q1_R1)
  | ⟨3, _⟩ => (2 * dehom k Q1_R1 - uRect k) * dehom k (derR1Poly Q1_R1)
  | ⟨4, _⟩ => dehom k (derR1Poly g2_R1)
  | ⟨5, _⟩ => dehom k (derR1Poly (A_R1 - B_R1))

/-- Explicit `z`-derivatives `fzRect k : Fin 6 → Fin 5 → Sec sU1xTK (rectOpen k)` of `fRect k`. -/
def fzRect (k : Fin 4) : Fin 6 → Fin 5 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j Q2_R1)) s
  | ⟨1, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j h_R1)) s
  | ⟨2, _⟩, s => Fin.lastCases 1 (fun j => dehom k (MvPolynomial.pderiv j Q1_R1)) s
  | ⟨3, _⟩, s =>
    Fin.lastCases (2 * uRect k - dehom k Q1_R1)
      (fun j => (2 * dehom k Q1_R1 - uRect k) * dehom k (MvPolynomial.pderiv j Q1_R1)) s
  | ⟨4, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j g2_R1)) s
  | ⟨5, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j (A_R1 - B_R1))) s

/-- `ftRect k 1` equals the dehomogenization of `polyCurveH (derR1 ∘ zVarsR1)`! -/
lemma ftRect_one_eq (k : Fin 4) :
    ftRect k 1 = dehom k (polyCurveH (fun j => derR1 (zVarsR1 j))) := by
  change dehom k (derR1Poly h_R1) = _
  rw [derR1Poly_h_R1]

/-- Exact total differential of each `fRect k m` on `rectOpen k`. -/
theorem D_fRect (k : Fin 4) (m : Fin 6) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (fRect k m) =
      ftRect k m • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ s : Fin 5, fzRect k m s •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) := by
  have hpoly : ∀ P : MvPolynomial (Fin 4) R1,
      KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
        dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
          ∑ s : Fin 5,
            (Fin.lastCases (motive := fun _ => Sec sU1xTK (rectOpen k)) 0
              (fun j => dehom k (MvPolynomial.pderiv j P)) s) •
            KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) := fun P => by
    rw [Fin.sum_univ_castSucc, D_dehom]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc, zero_smul, add_zero]
  fin_cases m
  · exact hpoly Q2_R1
  · exact hpoly h_R1
  · dsimp only [fRect, ftRect, fzRect]
    have hlast4 : Fin.last 4 = (4 : Fin 5) := rfl
    rw [map_add, Fin.sum_univ_castSucc, D_dehom]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc, one_smul]
    rw [hlast4, z5Rect_last]
    abel
  · dsimp only [fRect, ftRect, fzRect]
    have hlast4 : Fin.last 4 = (4 : Fin 5) := rfl
    rw [map_add, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow, Derivation.leibniz,
      Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    rw [hlast4, z5Rect_last]
    rw [← Nat.cast_smul_eq_nsmul (Sec sU1xTK (rectOpen k)) 2,
      ← Nat.cast_smul_eq_nsmul (Sec sU1xTK (rectOpen k)) 2, smul_smul, smul_smul]
    simp only [Nat.cast_ofNat]
    rw [D_dehom k Q1_R1]
    simp only [smul_add, Finset.smul_sum, smul_smul, sub_smul, sub_mul, Finset.sum_sub_distrib]
    abel
  · exact hpoly g2_R1
  · exact hpoly (A_R1 - B_R1)

/-- Exact Euler homogeneity of `fzRect k m` on `rectOpen k`: `∑ v_s * fz m s = gysinWt m * f m`. -/
theorem euler_fzRect (k : Fin 4) (m : Fin 6) :
    ∑ s : Fin 5, v5Rect k s * fzRect k m s = (gysinWt m : Sec sU1xTK (rectOpen k)) * fRect k m := by
  have hpoly : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
      ∑ s : Fin 5, v5Rect k s *
        Fin.lastCases (motive := fun _ => Sec sU1xTK (rectOpen k)) 0
          (fun j => dehom k (MvPolynomial.pderiv j P)) s =
        (d : Sec sU1xTK (rectOpen k)) * dehom k P := fun {d} P hP => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
    have heq : ∑ j : Fin 4, v5Rect k j.castSucc * dehom k (MvPolynomial.pderiv j P) =
        ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) :=
      Finset.sum_congr rfl fun j _ => by
        rw [v5Rect, z5Rect_castSucc, show wt5 j.castSucc = 1 by fin_cases j <;> decide,
          Nat.cast_one, one_mul]
    rw [heq]
    exact euler_dehom k P hP
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  have hlast4 : Fin.last 4 = (4 : Fin 5) := rfl
  fin_cases m
  · have hw : gysinWt ⟨0, by decide⟩ = 2 := rfl
    rw [hw]; exact hpoly Q2_R1 hQ2
  · have hw : gysinWt ⟨1, by decide⟩ = 3 := rfl
    rw [hw]; exact hpoly h_R1 hh
  · have hw : gysinWt ⟨2, by decide⟩ = 2 := rfl
    rw [hw, Fin.sum_univ_castSucc]
    simp only [fzRect, fRect, Fin.lastCases_castSucc, Fin.lastCases_last, Nat.cast_ofNat, mul_one]
    have h4 : ∑ j : Fin 4, v5Rect k j.castSucc * dehom k (MvPolynomial.pderiv j Q1_R1) =
        2 * dehom k Q1_R1 := by
      have := hpoly Q1_R1 hQ1
      rw [Fin.sum_univ_castSucc] at this
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero, Nat.cast_ofNat] using this
    rw [h4, hlast4, v5Rect, z5Rect_last, show wt5 (4 : Fin 5) = 2 by decide, Nat.cast_ofNat]; ring
  · have hw : gysinWt ⟨3, by decide⟩ = 4 := rfl
    rw [hw, Fin.sum_univ_castSucc]
    simp only [fzRect, fRect, Fin.lastCases_castSucc, Fin.lastCases_last, Nat.cast_ofNat]
    have h4 : ∑ j : Fin 4, v5Rect k j.castSucc *
        ((2 * dehom k Q1_R1 - uRect k) * dehom k (MvPolynomial.pderiv j Q1_R1)) =
        (2 * dehom k Q1_R1 - uRect k) * (2 * dehom k Q1_R1) := by
      have hQ1e := hpoly Q1_R1 hQ1
      rw [Fin.sum_univ_castSucc] at hQ1e
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero, Nat.cast_ofNat] at hQ1e
      rw [← hQ1e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, hlast4, v5Rect, z5Rect_last, show wt5 (4 : Fin 5) = 2 by decide, Nat.cast_ofNat]; ring
  · have hw : gysinWt ⟨4, by decide⟩ = 4 := rfl
    rw [hw]; exact hpoly g2_R1 hg2
  · have hw : gysinWt ⟨5, by decide⟩ = 3 := rfl
    rw [hw]; exact hpoly (A_R1 - B_R1) hAB

/-- Exact `t`-derivative of `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0` on `rectOpen k`. -/
theorem fRect_dt_rel (k : Fin 4) :
    ftRect k 2 * fRect k 3 + fRect k 2 * ftRect k 3 +
    ftRect k 0 * fRect k 4 + fRect k 0 * ftRect k 4 +
    ftRect k 1 * fRect k 5 + fRect k 1 * ftRect k 5 = 0 := by
  have hpol : psiPoly zVarsR1 = Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1) := by
    dsimp only [psiPoly, Q1_R1, Q2_R1, g2_R1, h_R1, A_R1, B_R1, polyCurveH]; ring
  have hd : derR1Poly (Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1)) = 0 := by
    rw [← hpol, derR1Poly_psiPoly_zVarsR1]
  rw [map_add, map_add, derR1Poly_pow, derR1Poly_mul, derR1Poly_mul] at hd
  have hmap := congrArg (dehom k) hd
  simp only [map_zero, map_add, map_mul, map_pow, map_ofNat, Nat.cast_ofNat,
    show (3 : ℕ) - 1 = 2 by rfl] at hmap
  change dehom k (derR1Poly Q1_R1) * ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2) +
      (uRect k + dehom k Q1_R1) * ((2 * dehom k Q1_R1 - uRect k) * dehom k (derR1Poly Q1_R1)) +
      dehom k (derR1Poly Q2_R1) * dehom k g2_R1 + dehom k Q2_R1 * dehom k (derR1Poly g2_R1) +
      dehom k (derR1Poly h_R1) * dehom k (A_R1 - B_R1) +
      dehom k h_R1 * dehom k (derR1Poly (A_R1 - B_R1)) = 0
  linear_combination hmap

/-- Exact `z_s`-derivative of `f₂ f₃ + f₀ f₄ + f₁ f₅ = u³ + H` on `rectOpen k`: equals `G_s`! -/
theorem fRect_ds_rel (k : Fin 4) (s : Fin 5) :
    fzRect k 2 s * fRect k 3 + fRect k 2 * fzRect k 3 s +
    fzRect k 0 s * fRect k 4 + fRect k 0 * fzRect k 4 s +
    fzRect k 1 s * fRect k 5 + fRect k 1 * fzRect k 5 s = GRect k s := by
  refine Fin.lastCases ?_ (fun j => ?_) s
  · change _ = 3 * (uRect k) ^ 2
    simp only [fzRect, fRect, Fin.lastCases_last]; ring
  · have hpol : MvPolynomial.map (algebraMap K R1) FptSymbols.genericH =
        Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1) := by
      rw [← psiPoly_zVarsR1_eq_genericH]
      dsimp only [psiPoly, Q1_R1, Q2_R1, g2_R1, h_R1, A_R1, B_R1, polyCurveH]; ring
    have hd := congrArg (fun P => dehom k (MvPolynomial.pderiv j P)) hpol
    rw [MvPolynomial.pderiv_map] at hd
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_mul, map_pow,
      show (3 : ℕ) - 1 = 2 by rfl, nsmul_eq_mul, smul_eq_mul, map_ofNat,
      Nat.cast_ofNat] at hd
    simp only [fzRect, fRect, GRect_castSucc, Fin.lastCases_castSucc]
    linear_combination -hd

end ChartDerivatives

/-! ## Part 2: Smooth Partition of Unity, Top-Degree Vanishing, and Global `Ω_{T_K}` -/

section SmoothPartitionAndOmegaTK

/-- Homogeneous degree-60 Jacobian partition polynomials `q_j` with `X_k^65 = ∑ q_j ∂_j H`. -/
def cPoly (k : Fin 4) : Fin 4 → MvPolynomial (Fin 4) K :=
  Classical.choose (genericH_deg65_homog_mem (Finsupp.single k 65) (by fin_cases k <;> simp))

lemma cPoly_isHomogeneous (k j : Fin 4) : (cPoly k j).IsHomogeneous 60 :=
  (Classical.choose_spec (genericH_deg65_homog_mem (Finsupp.single k 65)
    (by fin_cases k <;> simp))).1 j

lemma cPoly_sum_eq (k : Fin 4) :
    (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ 65 =
      ∑ j : Fin 4, cPoly k j * MvPolynomial.pderiv j FptSymbols.genericH := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact (Classical.choose_spec (genericH_deg65_homog_mem (Finsupp.single k 65)
    (by fin_cases k <;> simp))).2

/-- Smooth Jacobian partition of unity `cRect k j` on `rectOpen k`. -/
def cRect (k j : Fin 4) : Sec sU1xTK (rectOpen k) :=
  dehom k (MvPolynomial.map (algebraMap K R1) (cPoly k j))

theorem sum_cRect_mul_GRect (k : Fin 4) :
    ∑ j : Fin 4, cRect k j * GRect k j.castSucc = 1 := by
  have h1 := congrArg (fun P => dehom k (MvPolynomial.map (algebraMap K R1) P)) (cPoly_sum_eq k)
  simp only [map_pow, MvPolynomial.map_X, dehom_X_self, one_pow, map_sum, map_mul] at h1
  exact h1.symm

/-- **Pure Algebraic 4-Form Vanishing I (`vol4_E = 0` on `rectOpen k`):** -/
theorem vol4EVal_rect_eq_zero (k : Fin 4) :
    vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0 := by
  have hmul : ∀ r : Fin 5, GRect k r •
      vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0 := by
    intro r
    have h1 := oneForm_mul_phiFormVal (K := K) (v5Rect k) (GRect k)
      (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r
    have hzero : (∑ s : Fin 5, GRect k s •
        ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) (KaehlerDifferential.D K _ (z5Rect k s))) = 0 := by
      have : ∑ s : Fin 5, GRect k s •
          ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) (KaehlerDifferential.D K _ (z5Rect k s)) =
          ExteriorAlgebra.ι _ (∑ s : Fin 5, GRect k s • KaehlerDifferential.D K _ (z5Rect k s)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
      rw [this, sum_GRect_D_z5Rect k, map_zero]
    rw [hzero, zero_mul, euler_GRect k, zero_smul, sub_zero] at h1
    exact h1.symm
  calc vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s))
      = (1 : Sec sU1xTK (rectOpen k)) •
          vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) := (one_smul _ _).symm
    _ = (∑ j : Fin 4, cRect k j * GRect k j.castSucc) •
          vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) := by
        rw [sum_cRect_mul_GRect k]
    _ = ∑ j : Fin 4, cRect k j • (GRect k j.castSucc •
          vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s))) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hmul j.castSucc, smul_zero]

/-- **Pure Algebraic 4-Form Vanishing II (`vol4_r = 0` for ALL `r : Fin 5` on `rectOpen k`):**
Because `T_K` is a smooth 3-fold (`z_k = 1`, `∑ G_s dz_s = 0`, `∑ v_s G_s = 0`, `∑ c_j G_j = 1`),
every 4-form in `dz₀, ..., dz₄` vanishes identically on `rectOpen k`! -/
theorem vol4RVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 := by
  let A := Sec sU1xTK (rectOpen k)
  let ω : Fin 5 → KaehlerDifferential K A := fun s => KaehlerDifferential.D K A (z5Rect k s)
  have hωk : ω k.castSucc = 0 := by
    change KaehlerDifferential.D K A (z5Rect k k.castSucc) = 0
    rw [z5Rect_self k, Derivation.map_one_eq_zero]
  have hι_sq : ∀ x : KaehlerDifferential K A, ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A x = 0 :=
    ExteriorAlgebra.ι_sq_zero
  have hι_comm : ∀ x y : KaehlerDifferential K A,
      ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) := by
    intro x y
    have h0 := hι_sq (x + y)
    rw [map_add, add_mul, mul_add, mul_add, hι_sq x, hι_sq y, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  by_cases hrk : r = k.castSucc
  · subst hrk
    -- First show `G m • vol4RVal ω k.castSucc = 0` for every `m ≠ k.castSucc`:
    have hG_ne : ∀ m : Fin 5, m ≠ k.castSucc → GRect k m • vol4RVal (K := K) ω k.castSucc = 0 := by
      intro m hmk
      have hGsum : GRect k m • ExteriorAlgebra.ι A (ω m) =
          -(∑ s ∈ Finset.univ.erase m, GRect k s • ExteriorAlgebra.ι A (ω s)) := by
        have h0 : ∑ s : Fin 5, GRect k s • ExteriorAlgebra.ι A (ω s) = 0 := by
          have : ∑ s : Fin 5, GRect k s • ExteriorAlgebra.ι A (ω s) =
              ExteriorAlgebra.ι A (∑ s : Fin 5, GRect k s • ω s) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
          rw [this, sum_GRect_D_z5Rect k, map_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at h0
        exact eq_neg_of_add_eq_zero_left h0
      -- Every ordered 4-tuple `(a < b < c < d)` with `eps5 ![k.castSucc, a, b, c, d] ≠ 0` contains `m`!
      rw [vol4RVal, sumQuadsVal, Finset.smul_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun d _ => ?_
      split_ifs with hord
      · by_cases hmem : m = a ∨ m = b ∨ m = c ∨ m = d
        · have hkill : ∀ (x y z : Fin 5),
              (∀ s ∈ Finset.univ.erase m, s = k.castSucc ∨ s = x ∨ s = y ∨ s = z) →
              GRect k m • (ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω x) *
                ExteriorAlgebra.ι A (ω y) * ExteriorAlgebra.ι A (ω z)) = 0 := by
            intro x y z hcov
            rw [← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, hGsum]
            simp only [neg_mul, Finset.sum_mul, neg_eq_zero]
            refine Finset.sum_eq_zero fun s hs => ?_
            rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
            rcases hcov s hs with rfl | rfl | rfl | rfl
            · rw [hωk, map_zero, zero_mul, zero_mul, zero_mul, smul_zero]
            · rw [hι_sq (ω s), zero_mul, zero_mul, smul_zero]
            · have hswap : ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω x) *
                  ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω z) = 0 := by
                calc ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω x) *
                      ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω z)
                    = -(ExteriorAlgebra.ι A (ω x) * ExteriorAlgebra.ι A (ω s) *
                      ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω z)) := by
                        rw [hι_comm (ω s) (ω x)]; simp [neg_mul]
                  _ = -(ExteriorAlgebra.ι A (ω x) *
                      (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω s)) *
                      ExteriorAlgebra.ι A (ω z)) := by simp [mul_assoc]
                  _ = 0 := by rw [hι_sq, mul_zero, zero_mul, neg_zero]
              rw [hswap, smul_zero]
            · have hswap : ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω x) *
                  ExteriorAlgebra.ι A (ω y) * ExteriorAlgebra.ι A (ω s) = 0 := by
                calc ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω x) *
                      ExteriorAlgebra.ι A (ω y) * ExteriorAlgebra.ι A (ω s)
                    = -(ExteriorAlgebra.ι A (ω x) * ExteriorAlgebra.ι A (ω s) *
                      ExteriorAlgebra.ι A (ω y) * ExteriorAlgebra.ι A (ω s)) := by
                        rw [hι_comm (ω s) (ω x)]; simp [neg_mul]
                  _ = ExteriorAlgebra.ι A (ω x) * ExteriorAlgebra.ι A (ω y) *
                      (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω s)) := by
                        rw [mul_assoc (ExteriorAlgebra.ι A (ω x)), hι_comm (ω s) (ω y)]
                        simp [mul_neg, neg_mul, mul_assoc]
                  _ = 0 := by rw [hι_sq, mul_zero]
              rw [hswap, smul_zero]
          by_cases heps : eps5 ![k.castSucc, a, b, c, d] = 0
          · rw [heps, Int.cast_zero, zero_smul, smul_zero]
          · have hnodup : k.castSucc ≠ a ∧ k.castSucc ≠ b ∧ k.castSucc ≠ c ∧ k.castSucc ≠ d ∧
                a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
              refine ⟨fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) h),
                fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) h),
                fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) h),
                fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) h),
                ne_of_lt hord.1, ne_of_lt (lt_trans hord.1 hord.2.1),
                ne_of_lt (lt_trans (lt_trans hord.1 hord.2.1) hord.2.2),
                ne_of_lt hord.2.1, ne_of_lt (lt_trans hord.2.1 hord.2.2),
                ne_of_lt hord.2.2⟩
            have hall : ∀ s : Fin 5, s = k.castSucc ∨ s = a ∨ s = b ∨ s = c ∨ s = d := by
              intro s
              by_contra hnot
              push Not at hnot
              have hcard : ({k.castSucc, a, b, c, d, s} : Finset (Fin 5)).card = 6 := by
                rw [Finset.card_insert_of_notMem (by simp [hnodup.1, hnodup.2.1, hnodup.2.2.1, hnodup.2.2.2.1, Ne.symm hnot.1]),
                  Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.1, hnodup.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.1, Ne.symm hnot.2.1]),
                  Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.2.2.1, Ne.symm hnot.2.2.1]),
                  Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.2.2, Ne.symm hnot.2.2.2.1]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2.2.2.2]),
                  Finset.card_singleton]
              have hle := Finset.card_le_univ ({k.castSucc, a, b, c, d, s} : Finset (Fin 5))
              rw [hcard, Fintype.card_fin] at hle; omega
            rw [smul_comm]
            suffices h0 : GRect k m • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
                ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω d)) = 0 by
              rw [h0, smul_zero]
            rcases hmem with rfl | rfl | rfl | rfl
            · exact hkill b c d fun s hs => by
                have hsm : s ≠ m := Finset.ne_of_mem_erase hs
                rcases hall s with rfl | rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd rfl hsm
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
            · have hsw : ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω m) *
                  ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω d) =
                  -(ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω a) *
                    ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω d)) := by
                rw [hι_comm (ω a) (ω m)]; simp [neg_mul]
              rw [hsw, smul_neg, hkill a c d fun s hs => by
                have hsm : s ≠ m := Finset.ne_of_mem_erase hs
                rcases hall s with rfl | rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact absurd rfl hsm
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl)), neg_zero]
            · have hsw : ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
                  ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω d) =
                  ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω a) *
                    ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω d) := by
                calc ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
                      ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω d)
                    = -(ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω m) *
                      ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω d)) := by
                        rw [mul_assoc (ExteriorAlgebra.ι A (ω a)), hι_comm (ω b) (ω m)]
                        simp [mul_neg, neg_mul, mul_assoc]
                  _ = ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω a) *
                      ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω d) := by
                        rw [hι_comm (ω a) (ω m)]; simp [neg_mul]
              rw [hsw, hkill a b d fun s hs => by
                have hsm : s ≠ m := Finset.ne_of_mem_erase hs
                rcases hall s with rfl | rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact absurd rfl hsm
                · exact Or.inr (Or.inr (Or.inr rfl))]
            · have hsw : ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
                  ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω m) =
                  -(ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω a) *
                    ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω c)) := by
                calc ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
                      ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω m)
                    = -(ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
                      ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω c)) := by
                        rw [mul_assoc _ (ExteriorAlgebra.ι A (ω c)), hι_comm (ω c) (ω m)]
                        simp [mul_neg, mul_assoc]
                  _ = ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω m) *
                      ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω c) := by
                        rw [mul_assoc (ExteriorAlgebra.ι A (ω a)), hι_comm (ω b) (ω m)]
                        simp [mul_neg, neg_mul, mul_assoc]
                  _ = -(ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω a) *
                      ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω c)) := by
                        rw [hι_comm (ω a) (ω m)]; simp [neg_mul]
              rw [hsw, smul_neg, hkill a b c fun s hs => by
                have hsm : s ≠ m := Finset.ne_of_mem_erase hs
                rcases hall s with rfl | rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact absurd rfl hsm, neg_zero]
        · have heps : eps5 ![k.castSucc, a, b, c, d] = 0 := by
            by_contra hne
            have hnodup : k.castSucc ≠ a ∧ k.castSucc ≠ b ∧ k.castSucc ≠ c ∧ k.castSucc ≠ d ∧
                a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
              ⟨fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) h),
               fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) h),
               fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) h),
               fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) h),
               ne_of_lt hord.1, ne_of_lt (lt_trans hord.1 hord.2.1),
               ne_of_lt (lt_trans (lt_trans hord.1 hord.2.1) hord.2.2),
               ne_of_lt hord.2.1, ne_of_lt (lt_trans hord.2.1 hord.2.2),
               ne_of_lt hord.2.2⟩
            push Not at hmem
            have hcard : ({k.castSucc, a, b, c, d, m} : Finset (Fin 5)).card = 6 := by
              rw [Finset.card_insert_of_notMem (by simp [hnodup.1, hnodup.2.1, hnodup.2.2.1, hnodup.2.2.2.1, Ne.symm hmk]),
                Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.1, hnodup.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.1, Ne.symm hmem.1]),
                Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.2.2.1, Ne.symm hmem.2.1]),
                Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.2.2, Ne.symm hmem.2.2.1]),
                Finset.card_insert_of_notMem (by simp [Ne.symm hmem.2.2.2]),
                Finset.card_singleton]
            have hle := Finset.card_le_univ ({k.castSucc, a, b, c, d, m} : Finset (Fin 5))
            rw [hcard, Fintype.card_fin] at hle; omega
          rw [heps, Int.cast_zero, zero_smul, smul_zero]
      · rw [smul_zero]
    -- Now also `G k.castSucc • vol4RVal ω k.castSucc = 0` via Euler `G k = -∑_{m ≠ k} v_m G_m`:
    have hGk : GRect k k.castSucc • vol4RVal (K := K) ω k.castSucc = 0 := by
      have heul := euler_GRect k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc)] at heul
      have hvk : v5Rect k k.castSucc = 1 := by
        rw [v5Rect, z5Rect_self k, show wt5 k.castSucc = 1 by fin_cases k <;> decide,
          Nat.cast_one, one_mul]
      rw [hvk, one_mul] at heul
      have hGkeq : GRect k k.castSucc = -(∑ m ∈ Finset.univ.erase k.castSucc, v5Rect k m * GRect k m) :=
        eq_neg_of_add_eq_zero_left heul
      rw [hGkeq, neg_smul, Finset.sum_smul, neg_eq_zero]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [mul_smul, hG_ne m (Finset.ne_of_mem_erase hm), smul_zero]
    have hGall : ∀ m : Fin 5, GRect k m • vol4RVal (K := K) ω k.castSucc = 0 := fun m =>
      if h : m = k.castSucc then h ▸ hGk else hG_ne m h
    calc vol4RVal (K := K) ω k.castSucc
        = (1 : A) • vol4RVal (K := K) ω k.castSucc := (one_smul _ _).symm
      _ = (∑ j : Fin 4, cRect k j * GRect k j.castSucc) • vol4RVal (K := K) ω k.castSucc := by
          rw [sum_cRect_mul_GRect k]
      _ = ∑ j : Fin 4, cRect k j • (GRect k j.castSucc • vol4RVal (K := K) ω k.castSucc) := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hGall j.castSucc, smul_zero]
  · -- When `r ≠ k.castSucc`, every nonzero 4-tuple contains `k.castSucc`, where `ω k.castSucc = 0`!
    rw [vol4RVal, sumQuadsVal]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hord
    · by_cases hmem : k.castSucc = a ∨ k.castSucc = b ∨ k.castSucc = c ∨ k.castSucc = d
      · have hωk' : KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k k.castSucc) = 0 := hωk
        rcases hmem with h | h | h | h <;> rw [← h, hωk', map_zero] <;> simp
      · have heps : eps5 ![r, a, b, c, d] = 0 := by
          by_contra hne
          have hnodup : r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d ∧
              a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
            ⟨fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) h),
             fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) h),
             fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) h),
             fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) h),
             ne_of_lt hord.1, ne_of_lt (lt_trans hord.1 hord.2.1),
             ne_of_lt (lt_trans (lt_trans hord.1 hord.2.1) hord.2.2),
             ne_of_lt hord.2.1, ne_of_lt (lt_trans hord.2.1 hord.2.2),
             ne_of_lt hord.2.2⟩
          push Not at hmem
          have hcard : ({r, a, b, c, d, k.castSucc} : Finset (Fin 5)).card = 6 := by
            rw [Finset.card_insert_of_notMem (by simp [hnodup.1, hnodup.2.1, hnodup.2.2.1, hnodup.2.2.2.1, hrk]),
              Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.1, hnodup.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.1, Ne.symm hmem.1]),
              Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.2.2.1, Ne.symm hmem.2.1]),
              Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.2.2, Ne.symm hmem.2.2.1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hmem.2.2.2]),
              Finset.card_singleton]
          have hle := Finset.card_le_univ ({r, a, b, c, d, k.castSucc} : Finset (Fin 5))
          rw [hcard, Fintype.card_fin] at hle; omega
        rw [heps, Int.cast_zero, zero_smul]
    · rfl

/-- On `rectOpen k`, EVERY `Φ_r` is closed: `d(Φ_r) = 0`! -/
theorem totDiff_phiFormVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k))
      (phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r) = 0 := by
  have h := totDiff_phiFormVal (K := K) wt5 (z5Rect k) r
  change deRhamTotalDiff K (Sec sU1xTK (rectOpen k))
    (phiFormVal (K := K) (fun m => (wt5 m : _) * z5Rect k m)
      (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r) = 0
  rw [h, vol4RVal_rect_eq_zero k r, smul_zero]

/-- On `rectOpen k`, ANY `z`-1-form wedged with ANY `Φ_r` vanishes identically! -/
theorem oneForm_mul_phiFormVal_rect_eq_zero (k : Fin 4) (u : Fin 5 → Sec sU1xTK (rectOpen k)) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (z5Rect k s))) *
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 := by
  rw [oneForm_mul_phiFormVal, vol4EVal_rect_eq_zero k, vol4RVal_rect_eq_zero k r,
    smul_zero, smul_zero, sub_zero]

/-- Every `phiFormVal v ω r` lies in `⋀^3 Ω^1_{A/K}`. -/
lemma phiFormVal_mem_exteriorPower {A : Type*} [CommRing A] [Algebra K A]
    (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    phiFormVal (K := K) v ω r ∈ ⋀[A]^3 (KaehlerDifferential K A) := by
  dsimp only [phiFormVal, sumTriplesVal]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.sum_mem _ fun s _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ?_
    have hp : ExteriorAlgebra.ι A (ω p) ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
    have hq : ExteriorAlgebra.ι A (ω q) ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
    have hs : ExteriorAlgebra.ι A (ω s) ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
    have hpq : ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) ∈
        ⋀[A]^2 (KaehlerDifferential K A) :=
      SetLike.GradedMul.mul_mem hp hq
    exact SetLike.GradedMul.mul_mem hpq hs
  · exact Submodule.zero_mem _

/-- **The Global Regular Volume 3-Form `Ω_{T_K}` on `rectOpen k`:**
defined directly via the smooth partition of unity `∑ c_j Φ_j` (NO Jacobian localization needed!). -/
def omegaTK3Rect (k : Fin 4) : deRhamModule K (Sec sU1xTK (rectOpen k)) 3 :=
  ∑ j : Fin 4, cRect k j •
    ⟨phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc,
     phiFormVal_mem_exteriorPower _ _ _⟩

lemma omegaTK3Rect_val (k : Fin 4) :
    (omegaTK3Rect k).1 =
      ∑ j : Fin 4, cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc := by
  simp [omegaTK3Rect]

/-- Fundamental characterization: `G_r • Ω_{T_K} = Φ_r` for ALL `r : Fin 5` (including `r = 4`, `3 u²`)! -/
theorem GRect_smul_omegaTK3Rect (k : Fin 4) (r : Fin 5) :
    GRect k r • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r := by
  rw [omegaTK3Rect_val, Finset.smul_sum]
  have hterm : ∀ j : Fin 4,
      GRect k r • (cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc) =
      (cRect k j * GRect k j.castSucc) •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r := by
    intro j
    rw [smul_smul, mul_comm (GRect k r) (cRect k j), mul_smul,
      G_smul_phiFormVal_eq (euler_GRect k) (sum_GRect_D_z5Rect k) r j.castSucc, ← mul_smul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_smul, sum_cRect_mul_GRect k, one_smul]

/-- Specialization at `r = 4`: `(3 u²) • Ω_{T_K} = Φ_4` on ALL of `rectOpen k` (ZERO `u⁻¹`!). -/
theorem three_u_sq_smul_omegaTK3Rect (k : Fin 4) :
    (3 * (uRect k) ^ 2) • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) 4 :=
  GRect_smul_omegaTK3Rect k 4

/-- `Ω_{T_K}` is closed on `rectOpen k`: `d(Ω_{T_K}) = 0`! -/
theorem totDiff_omegaTK3Rect_eq_zero (k : Fin 4) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k)) (omegaTK3Rect k).1 = 0 := by
  rw [omegaTK3Rect_val, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [deRhamTotalDiff_smul, totDiff_phiFormVal_rect_eq_zero k j.castSucc, smul_zero, add_zero]
  have hDc : KaehlerDifferential.D K _ (cRect k j) =
      ∑ i : Fin 4, dehom k (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap K R1) (cPoly k j))) •
        KaehlerDifferential.D K _ (coordRect k i) := by
    rw [cRect, D_dehom, derR1Poly_map_K, map_zero, zero_smul, zero_add]
  rw [dA, hDc, map_sum]
  let u : Fin 5 → Sec sU1xTK (rectOpen k) :=
    Fin.lastCases (motive := fun _ => Sec sU1xTK (rectOpen k)) 0 fun i =>
      dehom k (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap K R1) (cPoly k j)))
  have hu : ∑ i : Fin 4, ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k))
      (dehom k (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap K R1) (cPoly k j))) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k i)) =
      ∑ s : Fin 5, u s • ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k))
        (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s)) := by
    symm
    rw [Fin.sum_univ_castSucc]
    simp only [u, Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc, zero_smul, add_zero,
      map_smul]
  rw [hu]
  exact oneForm_mul_phiFormVal_rect_eq_zero k u j.castSucc

lemma deRhamAlgMap_smul.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap]

/-- Functorial pushforward of `phiFormVal` along any `K`-algebra hom `φ`. -/
lemma deRhamAlgMap_phiFormVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (phiFormVal (K := K) v ω r) =
      phiFormVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) r := by
  dsimp only [phiFormVal, sumTriplesVal]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [deRhamAlgMap_smul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 1
    simp only [map_sum, map_mul, map_intCast, Function.comp_apply]
  · exact map_zero _

/-- Functorial pushforward of `vol4EVal` along any `K`-algebra hom `φ`. -/
lemma deRhamAlgMap_vol4EVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamAlgMap φ (vol4EVal (K := K) v ω) =
      vol4EVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) := by
  dsimp only [vol4EVal, sumQuadsVal]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · rw [deRhamAlgMap_smul, map_mul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι,
      deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 1
    simp only [map_sum, map_mul, map_intCast, Function.comp_apply]
  · exact map_zero _

/-- Functorial pushforward of `vol4RVal` along any `K`-algebra hom `φ`. -/
lemma deRhamAlgMap_vol4RVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (vol4RVal (K := K) ω r) =
      vol4RVal (K := K) (fun s => kaehlerMap φ (ω s)) r := by
  dsimp only [vol4RVal, sumQuadsVal]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · rw [deRhamAlgMap_smul, map_mul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι,
      deRhamAlgMap_ι, deRhamAlgMap_ι, map_intCast]
  · exact map_zero _

/-- On any `W ≤ rectOpen k`, any `f` whose `D f` lies in `span {D t, D z5}` satisfies
`d(dt ∧ f • Ω_{T_K}) = 0`! -/
theorem totDiff_dt_mul_smul_omegaTK3_of_span (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (f : Sec sU1xTK W)
    (hDf : ∃ (ft : Sec sU1xTK W) (fz : Fin 5 → Sec sU1xTK W),
      KaehlerDifferential.D K (Sec sU1xTK W) f =
        ft • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
          ∑ s : Fin 5, fz s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s))) :
    deRhamTotalDiff K (Sec sU1xTK W)
      (ExteriorAlgebra.ι (Sec sU1xTK W)
          (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
        (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0 := by
  let res := secRes sU1xTK hW
  let dt := ExteriorAlgebra.ι (Sec sU1xTK W) (KaehlerDifferential.D K (Sec sU1xTK W) (res (tRect k)))
  have hdt_sq : dt * dt = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [deRhamTotalDiff_ι_mul, deRhamTotalDiff_ι_D, zero_mul, zero_sub, neg_eq_zero,
    deRhamTotalDiff_smul]
  have hdOm : deRhamTotalDiff K (Sec sU1xTK W) (deRhamMap res 3 (omegaTK3Rect k)).1 = 0 := by
    change deRhamTotalDiff K _ (deRhamAlgMap res (omegaTK3Rect k).1) = 0
    rw [← deRhamAlgMap_totalDiff, totDiff_omegaTK3Rect_eq_zero k, map_zero]
  rw [hdOm, smul_zero, add_zero]
  obtain ⟨ft, fz, hDf⟩ := hDf
  rw [dA, hDf, map_add, map_smul, map_sum, add_mul, mul_add]
  have hterm_t : dt * ((ft • dt) * (deRhamMap res 3 (omegaTK3Rect k)).1) = 0 := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_assoc, hdt_sq, zero_mul, smul_zero]
  rw [hterm_t, zero_add]
  -- Now show `(∑ fz s • dz_s) * Ω_{T_K} = 0` via pushforward of `vol4EVal_rect_eq_zero` and `vol4RVal_rect_eq_zero`!
  have hDz : (fun s => kaehlerMap res (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s))) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)) :=
    funext fun s => kaehlerMap_D res (z5Rect k s)
  have hvolE : vol4EVal (K := K) (res ∘ v5Rect k)
      (fun s => KaehlerDifferential.D K _ (res (z5Rect k s))) = 0 := by
    rw [← hDz, ← deRhamAlgMap_vol4EVal res, vol4EVal_rect_eq_zero k, map_zero]
  have hvolR : ∀ r : Fin 5, vol4RVal (K := K)
      (fun s => KaehlerDifferential.D K _ (res (z5Rect k s))) r = 0 := fun r => by
    rw [← hDz, ← deRhamAlgMap_vol4RVal res, vol4RVal_rect_eq_zero k r, map_zero]
  have hOm_eq : (deRhamMap res 3 (omegaTK3Rect k)).1 =
      ∑ j : Fin 4, res (cRect k j) •
        phiFormVal (K := K) (res ∘ v5Rect k)
          (fun s => KaehlerDifferential.D K _ (res (z5Rect k s))) j.castSucc := by
    change deRhamAlgMap res (omegaTK3Rect k).1 = _
    rw [omegaTK3Rect_val, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deRhamAlgMap_smul, deRhamAlgMap_phiFormVal, hDz]
  have hprod0 : (∑ s : Fin 5, ExteriorAlgebra.ι (Sec sU1xTK W)
        (fz s • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)))) *
      (deRhamMap res 3 (omegaTK3Rect k)).1 = 0 := by
    rw [hOm_eq, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.mul_smul_comm]
    have hsum_eq : (∑ s : Fin 5, ExteriorAlgebra.ι (Sec sU1xTK W)
        (fz s • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)))) =
      ∑ s : Fin 5, fz s • ExteriorAlgebra.ι (Sec sU1xTK W)
        (KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s))) :=
      Finset.sum_congr rfl fun s _ => map_smul _ _ _
    have h1 := oneForm_mul_phiFormVal (K := K) (A := Sec sU1xTK W)
      (v := res ∘ v5Rect k)
      (ω := fun s => KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s))) fz j.castSucc
    rw [hsum_eq, h1, hvolE, hvolR j.castSucc, smul_zero, smul_zero, sub_zero, smul_zero]
  rw [hprod0, mul_zero]

/-- Every element of `TKChartRing k` lies in the `K`-subalgebra generated by `tkCoordAlg k` and `tkUAlg k`. -/
lemma tkChartRing_mem_adjoin (k : Fin 4) (b : TKChartRing k) :
    b ∈ Algebra.adjoin K (insert (tkUAlg k) (Set.range (tkCoordAlg k))) := by
  let S := Algebra.adjoin K (insert (tkUAlg k) (Set.range (tkCoordAlg k)))
  have hu : tkUAlg k ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hx : ∀ j : Fin 4, tkCoordAlg k j ∈ S := fun j =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hpoly : ∀ (d : ℕ) (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d),
      HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
        (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) ∈ S := by
    intro d P hP
    have hval : MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
          (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) := by
      apply HomogeneousLocalization.val_injective
      change (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P).val =
        Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)))
      rw [P.as_sum, map_sum, MvPolynomial.eval₂_sum]
      have hterm : ∀ m ∈ P.support,
          (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
              (MvPolynomial.monomial m (P.coeff m))).val =
            Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
                Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
        intro m hm
        have hdeg : ∑ i : Fin 4, m i = d := by
          have hw := hP (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          rw [← hw]
          exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi)).symm
        rw [MvPolynomial.eval₂_monomial, HomogeneousLocalization.val_mul]
        have hc : (algebraMap K (TKChartRing k) (P.coeff m)).val =
            Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (P.coeff m))) 1 := rfl
        have hprod : (m.prod fun i e => tkCoordAlg k i ^ e).val =
            Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (m.prod fun i e => (MvPolynomial.X i) ^ e))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
                Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
          rw [Finsupp.prod, Finsupp.prod, map_prod]
          have hstep : ∀ s : Finset (Fin 4),
              (∏ i ∈ s, tkCoordAlg k i ^ m i).val =
                Localization.mk
                  (CyclicGradRing.ofBase (H := FptSymbols.genericH) (∏ i ∈ s, (MvPolynomial.X i) ^ m i))
                  (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ (∑ i ∈ s, m i),
                    Submonoid.pow_mem _ (Submonoid.mem_powers _) (∑ i ∈ s, m i)⟩ :
                    Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert i s hi ih =>
              rw [Finset.prod_insert hi, HomogeneousLocalization.val_mul, ih,
                Finset.prod_insert hi, Finset.sum_insert hi, map_mul]
              have hpow : (tkCoordAlg k i ^ m i).val =
                  Localization.mk
                    (CyclicGradRing.ofBase (H := FptSymbols.genericH) ((MvPolynomial.X i) ^ m i))
                    (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ m i,
                      Submonoid.pow_mem _ (Submonoid.mem_powers _) (m i)⟩ :
                      Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
                rw [HomogeneousLocalization.val_pow, tkCoordAlg, HomogeneousLocalization.Away.mk,
                  HomogeneousLocalization.val_mk, Localization.mk_pow, map_pow]
                congr 1; apply Subtype.ext; simp [pow_one]
              rw [hpow, Localization.mk_mul]
              congr 1; apply Subtype.ext; exact (pow_add _ _ _).symm
          have hsup := hstep m.support
          have hsum_eq : ∑ i ∈ m.support, m i = d := by
            rw [← hdeg]
            exact Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
              Finsupp.notMem_support_iff.mp hi)
          rw [hsum_eq] at hsup
          simpa only [map_prod] using hsup
        rw [hc, hprod, Localization.mk_mul, one_mul, ← map_mul, MvPolynomial.monomial_eq]
      have hsum_val : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → TKChartRing k),
          (∑ m ∈ s, g m).val = ∑ m ∈ s, (g m).val := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [HomogeneousLocalization.val_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
      rw [hsum_val]
      calc ∑ m ∈ P.support, (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
              (MvPolynomial.monomial m (P.coeff m))).val
          = ∑ m ∈ P.support, Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
                Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
            Finset.sum_congr rfl hterm
        _ = _ := by
            clear hterm hP
            induction P.support using Finset.induction_on with
            | empty => simp [Localization.mk_zero]
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
    rw [← hval]
    clear hval hP
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂_C]; exact S.algebraMap_mem c
    | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact S.add_mem hp hq
    | mul_X p j ih => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact S.mul_mem ih (hx j)
  -- Express `b = mk x / x_k^d`, split `x = ofBase x.p0 + u * ofBase x.p1 + u^2 * ofBase x.p2`!
  obtain ⟨y, rfl⟩ := HomogeneousLocalization.mk_surjective b
  rcases y with ⟨deg, ⟨num, hnum⟩, ⟨den, hden⟩, hmem_den⟩
  rcases hmem_den with ⟨n, hn⟩
  dsimp only at hn
  have hdeg_eq : deg = n := by
    have h1 : den.p0.IsHomogeneous deg := hden.1
    have hp0 : den.p0 = (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n := by
      have hval := congrArg CyclicGradRing.p0 hn.symm
      rw [← map_pow] at hval
      exact hval
    rw [hp0] at h1
    have hcoeff : ((MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n).coeff (Finsupp.single k n) ≠ 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      exact one_ne_zero
    have hw := h1 hcoeff
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), Pi.one_apply, smul_eq_mul, mul_one] at hw
    exact hw.symm
  subst deg
  rcases hnum with ⟨hc0, hc1, hc2⟩
  let mk0 : TKChartRing k :=
    HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) n
      (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p0)
      (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hc0)
  let mk1 : TKChartRing k :=
    if h2 : 2 ≤ n then
      tkUAlg k * HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (n - 2)
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p1)
        (by
          have hp1 : num.p1.IsHomogeneous (n - 2) := by simpa [h2] using hc1
          simpa [ofBaseGraded] using ofBaseGraded.map_mem hp1)
    else 0
  let mk2 : TKChartRing k :=
    if h4 : 4 ≤ n then
      tkUAlg k ^ 2 * HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (n - 4)
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p2)
        (by
          have hp2 : num.p2.IsHomogeneous (n - 4) := by simpa [h4] using hc2
          simpa [ofBaseGraded] using ofBaseGraded.map_mem hp2)
    else 0
  have hmem0 : mk0 ∈ S := hpoly n num.p0 hc0
  have hmem1 : mk1 ∈ S := by
    dsimp only [mk1]; split_ifs with h2
    · have hp1 : num.p1.IsHomogeneous (n - 2) := by simpa [h2] using hc1
      exact S.mul_mem hu (hpoly (n - 2) num.p1 hp1)
    · exact S.zero_mem
  have hmem2 : mk2 ∈ S := by
    dsimp only [mk2]; split_ifs with h4
    · have hp2 : num.p2.IsHomogeneous (n - 4) := by simpa [h4] using hc2
      exact S.mul_mem (S.pow_mem hu 2) (hpoly (n - 4) num.p2 hp2)
    · exact S.zero_mem
  let Pxk : Submonoid (CyclicGradRing K FptSymbols.genericH) :=
    Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
  let denPow : Pxk := ⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ n, ⟨n, rfl⟩⟩
  have heq : HomogeneousLocalization.mk
      (⟨n, ⟨num, ⟨hc0, hc1, hc2⟩⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩ :
        HomogeneousLocalization.NumDenSameDeg TKGrad Pxk) =
      mk0 + mk1 + mk2 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk]
    have hnum_eq : num =
        CyclicGradRing.ofBase num.p0 +
        uTK * CyclicGradRing.ofBase num.p1 +
        uTK ^ 2 * CyclicGradRing.ofBase num.p2 := by
      apply CyclicGradRing.ext <;> simp [uTK, CyclicGradRing.ofBase, CyclicGradRing.uGen, sq]
    have hv0 : mk0.val = Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p0) denPow :=
      HomogeneousLocalization.val_mk _
    have hv1 : mk1.val = Localization.mk (uTK * CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p1) denPow := by
      dsimp only [mk1]; split_ifs with h2
      · rw [HomogeneousLocalization.val_mul, tkUAlg, HomogeneousLocalization.Away.mk,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
          HomogeneousLocalization.val_mk, Localization.mk_mul]
        congr 1; apply Subtype.ext
        change _ ^ 2 * _ ^ (n - 2) = _ ^ n
        rw [← pow_add, Nat.add_sub_of_le h2]
      · have hp10 : num.p1 = 0 := by simpa [h2] using hc1
        rw [hp10, map_zero, mul_zero, Localization.mk_zero, HomogeneousLocalization.val_zero]
    have hv2 : mk2.val = Localization.mk (uTK ^ 2 * CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p2) denPow := by
      dsimp only [mk2]; split_ifs with h4
      · rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, tkUAlg,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
          HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
          Localization.mk_pow, Localization.mk_mul]
        congr 1; apply Subtype.ext
        change (_ ^ 2) ^ 2 * _ ^ (n - 4) = _ ^ n
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le h4]
      · have hp20 : num.p2 = 0 := by simpa [h4] using hc2
        rw [hp20, map_zero, mul_zero, Localization.mk_zero, HomogeneousLocalization.val_zero]
    rw [hv0, hv1, hv2, Localization.add_mk_self, Localization.add_mk_self, ← hnum_eq]
    congr 1; apply Subtype.ext; exact hn.symm
  rw [heq]
  exact S.add_mem (S.add_mem hmem0 hmem1) hmem2

/-- Every element of `Sec sU1xTK (rectOpen k)` has `D a` in `span {D tRect k, D (z5Rect k s)}`. -/
theorem kaehler_span_rectOpen (k : Fin 4) (a : Sec sU1xTK (rectOpen k)) :
    ∃ (at_ : Sec sU1xTK (rectOpen k)) (az : Fin 5 → Sec sU1xTK (rectOpen k)),
      KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) a =
        at_ • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
          ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) := by
  let A := Sec sU1xTK (rectOpen k)
  let M : Submodule A (KaehlerDifferential K A) :=
    Submodule.span A (insert (KaehlerDifferential.D K A (tRect k))
      (Set.range fun s : Fin 5 => KaehlerDifferential.D K A (z5Rect k s)))
  suffices hmem : KaehlerDifferential.D K A a ∈ M by
    rw [Submodule.mem_span_insert] at hmem
    obtain ⟨at_, y, hy, hyeq⟩ := hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨c, hc⟩ := hy
    refine ⟨at_, c, ?_⟩
    have hsum : (c.sum fun i a => a • KaehlerDifferential.D K A (z5Rect k i)) =
        ∑ s : Fin 5, c s • KaehlerDifferential.D K A (z5Rect k s) :=
      Finsupp.sum_fintype c _ (fun _ => zero_smul _ _)
    rw [hyeq, ← hc, hsum]
  -- Show `{x : A | D x ∈ M}` is a `K`-subalgebra containing `fromR1 k` and `fromTK k`!
  let subA : Subalgebra K A :=
    { carrier := {x : A | KaehlerDifferential.D K A x ∈ M}
      mul_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x * y) ∈ M
        rw [Derivation.leibniz]
        exact M.add_mem (M.smul_mem x hy) (M.smul_mem y hx)
      one_mem' := by change KaehlerDifferential.D K A 1 ∈ M; rw [Derivation.map_one_eq_zero]; exact M.zero_mem
      add_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change KaehlerDifferential.D K A 0 ∈ M; rw [map_zero]; exact M.zero_mem
      algebraMap_mem' := fun c => by
        change KaehlerDifferential.D K A (algebraMap K A c) ∈ M
        rw [Derivation.map_algebraMap]; exact M.zero_mem }
  have hR1 : ∀ r : R1, fromR1 k r ∈ subA := fun r => by
    change KaehlerDifferential.D K A (fromR1 k r) ∈ M
    rw [← kaehlerMap_D, kaehler_D_R1, kaehlerMap_smul, kaehlerMap_D]
    exact M.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  have hTK : ∀ b : TKChartRing k, fromTK k b ∈ subA := by
    intro b
    have hb := tkChartRing_mem_adjoin k b
    refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact subA.algebraMap_mem c)
      (fun x y _ _ hx hy => by rw [map_add]; exact subA.add_mem hx hy)
      (fun x y _ _ hx hy => by rw [map_mul]; exact subA.mul_mem hx hy) hb
    rintro x (rfl | ⟨j, rfl⟩)
    · change KaehlerDifferential.D K A (uRect k) ∈ M
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨4, rfl⟩)
    · change KaehlerDifferential.D K A (coordRect k j) ∈ M
      exact Submodule.subset_span
        (Set.mem_insert_of_mem _ ⟨j.castSucc, congrArg (KaehlerDifferential.D K A) (z5Rect_castSucc k j)⟩)
  -- By `prodDataU1xTK.rect_bij`, `Sec (curveU1.ι ≫ sC) ⊤ ⊗[K] Sec sTK (tkOpen4 k) ↠ Sec sU1xTK (rectOpen k)`!
  have hbij := prodDataU1xTK.rect_bij (curveU1Cover1.isAffine 0) (isAffineOpen_tkOpen4 k)
  obtain ⟨t, ht⟩ := hbij.2 a
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    have htmul : Algebra.TensorProduct.lift
        (secPullback prodDataU1xTK.h₁ (prodRect_le_fst _ _ ⊤ (tkOpen4 k)))
        (secPullback prodDataU1xTK.h₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)))
        (fun _ _ => Commute.all _ _) (u ⊗ₜ[K] v) =
        fromR1 k (r1SecEquiv.symm u) * fromTK k ((tkChartSecEquiv k).symm v) := by
      rw [Algebra.TensorProduct.lift_tmul]
      change secPullback prodDataU1xTK.h₁ (prodRect_le_fst _ _ ⊤ (tkOpen4 k)) u *
          secPullback prodDataU1xTK.h₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) v =
        secPullback prodDataU1xTK.h₁ (prodRect_le_fst _ _ ⊤ (tkOpen4 k)) (r1SecEquiv (r1SecEquiv.symm u)) *
          secPullback prodDataU1xTK.h₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) (tkChartSecEquiv k ((tkChartSecEquiv k).symm v))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; rfl
    rw [htmul]
    exact subA.mul_mem (hR1 _) (hTK _)
  | add t₁ t₂ h1 h2 =>
    rw [map_add]; exact subA.add_mem h1 h2

/-- On ANY basic affine open `W ≤ rectOpen k` (`IsLocalization.Away g`), every `a : Sec sU1xTK W`
has `D a` in `span {D (res tRect), D (res (z5Rect s))}`! -/
theorem kaehler_span_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK W))
    (a : Sec sU1xTK W) :
    ∃ (at_ : Sec sU1xTK W) (az : Fin 5 → Sec sU1xTK W),
      KaehlerDifferential.D K (Sec sU1xTK W) a =
        at_ • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
          ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s)) := by
  let res := secRes sU1xTK hW
  let _ : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := res.toRingHom.toAlgebra
  have _ : IsLocalization.Away g (Sec sU1xTK W) := hloc
  obtain ⟨⟨num, ⟨_, ⟨n, rfl⟩⟩⟩, hgn⟩ := IsLocalization.surj (Submonoid.powers g) a
  have hgn' : a * res (g ^ n) = res num := hgn
  have hug : IsUnit (res g) := IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK W) g
  have hugn : IsUnit (res (g ^ n)) := by rw [map_pow]; exact hug.pow n
  have hDrel := congrArg (KaehlerDifferential.D K (Sec sU1xTK W)) hgn'
  rw [Derivation.leibniz] at hDrel
  have hDres : ∀ x : Sec sU1xTK (rectOpen k),
      ∃ (xt : Sec sU1xTK W) (xz : Fin 5 → Sec sU1xTK W),
        KaehlerDifferential.D K (Sec sU1xTK W) (res x) =
          xt • KaehlerDifferential.D K (Sec sU1xTK W) (res (tRect k)) +
            ∑ s : Fin 5, xz s • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)) := by
    intro x
    obtain ⟨xt, xz, hx⟩ := kaehler_span_rectOpen k x
    refine ⟨res xt, fun s => res (xz s), ?_⟩
    rw [← kaehlerMap_D res x, hx, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by rw [kaehlerMap_smul, kaehlerMap_D]
  obtain ⟨nt, nz, hDnum⟩ := hDres num
  obtain ⟨gt, gz, hDgn⟩ := hDres (g ^ n)
  have hDa_mul : res (g ^ n) • KaehlerDifferential.D K (Sec sU1xTK W) a =
      (nt - a * gt) • KaehlerDifferential.D K (Sec sU1xTK W) (res (tRect k)) +
        ∑ s : Fin 5, (nz s - a * gz s) • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)) := by
    have h1 := eq_sub_of_add_eq' hDrel
    rw [hDnum, hDgn, smul_add, Finset.smul_sum] at h1
    simp only [smul_smul, sub_smul, Finset.sum_sub_distrib] at h1 ⊢
    rw [h1]; abel
  have hinv := congrArg (fun ω => hugn.unit⁻¹.1 • ω) hDa_mul
  rw [smul_smul, isUnit_inv_mul hugn, one_smul, smul_add, Finset.smul_sum, smul_smul] at hinv
  refine ⟨hugn.unit⁻¹.1 * (nt - a * gt), fun s => hugn.unit⁻¹.1 * (nz s - a * gz s), ?_⟩
  rw [hinv]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [smul_smul]

/-- **Universal Closedness on Basic Opens (`d(dt ∧ f • Ω_{T_K}) = 0`):**
holds for ANY `f : Sec sU1xTK W` on ANY open `W` that is a localization of `rectOpen k` away from some `g`! -/
theorem totDiff_dt_mul_smul_omegaTK3_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK W))
    (f : Sec sU1xTK W) :
    deRhamTotalDiff K (Sec sU1xTK W)
      (ExteriorAlgebra.ι (Sec sU1xTK W)
          (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
        (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0 :=
  totDiff_dt_mul_smul_omegaTK3_of_span k hW f (kaehler_span_of_isLocalization k hW g hloc f)

/-- **Pure Algebraic Scaling of `phiFormVal` (`wt5 = (1,1,1,1,2)`):**
Under `z' s = L^{wt5 s} * z s`, `phiFormVal` scales by `L^{6 - wt5 r}` (all `dL` terms cancel!). -/
theorem phiFormVal_scale {A : Type*} [CommRing A] [Algebra K A] (L : A) (z : Fin 5 → A) (r : Fin 5) :
    phiFormVal (K := K)
      (fun m => (wt5 m : A) * (L ^ wt5 m * z m))
      (fun s => KaehlerDifferential.D K A (L ^ wt5 s * z s)) r =
    L ^ (6 - wt5 r) •
      phiFormVal (K := K)
        (fun m => (wt5 m : A) * z m)
        (fun s => KaehlerDifferential.D K A (z s)) r := by
  let dL : DeRhamAlg K A := ExteriorAlgebra.ι A (KaehlerDifferential.D K A L)
  have hdL_sq : dL * dL = 0 := ExteriorAlgebra.ι_sq_zero _
  have hdL_comm : ∀ x : KaehlerDifferential K A,
      dL * ExteriorAlgebra.ι A x = -(ExteriorAlgebra.ι A x * dL) := by
    intro x
    have h0 := ExteriorAlgebra.ι_sq_zero (R := A) (KaehlerDifferential.D K A L + x)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hdz : ∀ s : Fin 5,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 s * z s)) =
        L ^ wt5 s • ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)) +
          (L ^ (wt5 s - 1) * ((wt5 s : A) * z s)) • dL := by
    intro s
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A (wt5 s),
      smul_smul, map_add, map_smul, map_smul, map_smul, smul_smul]
    congr 1; congr 1; ring
  have hexpand : ∀ p q s : Fin 5,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 p * z p)) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 q * z q)) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 s * z s)) =
        L ^ (wt5 p + wt5 q + wt5 s) •
          (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
        (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
          (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
        (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
          (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
        (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
          (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))) := by
    intro p q s
    have hwp : 1 ≤ wt5 p := by fin_cases p <;> decide
    have hwq : 1 ≤ wt5 q := by fin_cases q <;> decide
    have hws : 1 ≤ wt5 s := by fin_cases s <;> decide
    rw [hdz p, hdz q, hdz s]
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
    -- Kill all `dL * ... * dL` terms:
    have hk1 : dL * dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)) = 0 := by
      rw [hdL_sq, zero_mul]
    have hk2 : dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) * dL = 0 := by
      rw [hdL_comm, neg_mul, mul_assoc, hdL_sq, mul_zero, neg_zero]
    have hk3 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) * dL * dL = 0 := by
      rw [mul_assoc, hdL_sq, mul_zero]
    have hk4 : dL * dL * dL = 0 := by rw [hdL_sq, zero_mul]
    rw [hk1, hk2, hk3, hk4, smul_zero, smul_zero, smul_zero, smul_zero,
      add_zero, add_zero, add_zero]
    -- Move `dL` to the front in the remaining two `dL^1` terms:
    have hdL_comm' : ∀ x : KaehlerDifferential K A,
        ExteriorAlgebra.ι A x * dL = -(dL * ExteriorAlgebra.ι A x) := fun x => by
      rw [hdL_comm, neg_neg]
    have hm1 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) * dL *
        ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)) =
        -(dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) := by
      rw [hdL_comm']; simp [neg_mul]
    have hm2 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) * dL =
        dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) := by
      calc ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) * dL
          = -(ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) * dL *
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))) := by
              rw [mul_assoc, hdL_comm']; simp [mul_neg, mul_assoc]
        _ = dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) := by
              rw [hdL_comm']; simp [neg_mul]
    rw [hm1, hm2, smul_neg]
    have he0 : L ^ wt5 s * (L ^ wt5 q * L ^ wt5 p) = L ^ (wt5 p + wt5 q + wt5 s) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have he1 : L ^ wt5 s * (L ^ wt5 q * (L ^ (wt5 p - 1) * ((wt5 p : A) * z p))) =
        L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p) := by
      have : wt5 s + wt5 q + (wt5 p - 1) = wt5 p + wt5 q + wt5 s - 1 := by omega
      rw [← this, pow_add, pow_add]; ring
    have he2 : L ^ wt5 s * (L ^ (wt5 q - 1) * ((wt5 q : A) * z q) * L ^ wt5 p) =
        L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q) := by
      have : wt5 s + (wt5 q - 1) + wt5 p = wt5 p + wt5 q + wt5 s - 1 := by omega
      rw [← this, pow_add, pow_add]; ring
    have he3 : L ^ (wt5 s - 1) * ((wt5 s : A) * z s) * (L ^ wt5 q * L ^ wt5 p) =
        L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s) := by
      have : (wt5 s - 1) + wt5 q + wt5 p = wt5 p + wt5 q + wt5 s - 1 := by omega
      rw [← this, pow_add, pow_add]; ring
    rw [he0, he1, he2, he3]; abel
  -- Notice the total weight of any 4 distinct indices `{m, p, q, s} = Fin 5 \ {r}` is `6 - wt5 r`!
  have hwt_sum : ∀ m p q s : Fin 5, eps5 ![m, r, p, q, s] ≠ 0 →
      wt5 m + wt5 p + wt5 q + wt5 s = 6 - wt5 r := by
    intro m p q s hne
    have h6 : ∑ i : Fin 5, wt5 i = 6 := by decide
    have hbij : Function.Bijective ![m, r, p, q, s] := by
      by_contra hnb
      exact hne (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
    let e := Equiv.ofBijective ![m, r, p, q, s] hbij
    have hsum : ∑ i : Fin 5, wt5 (e i) = ∑ i : Fin 5, wt5 i := Equiv.sum_comp e wt5
    rw [Fin.sum_univ_five, h6] at hsum
    change wt5 m + wt5 r + wt5 p + wt5 q + wt5 s = 6 at hsum
    omega
  -- Now expand `phiFormVal` and show the `dL` sum cancels pairwise via `eps5` antisymmetry!
  unfold phiFormVal sumTriplesVal
  simp only [hexpand, smul_add, smul_sub, Finset.smul_sum]
  -- Split into the main `dL^0` sum and the `dL^1` error sum:
  have hsplit : ∀ (f g : Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A),
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, if p < q ∧ q < s then f p q s + g p q s else 0) =
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, if p < q ∧ q < s then f p q s else 0) +
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, if p < q ∧ q < s then g p q s else 0) := by
    intro f g
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  -- Pull the `dL^0` term and the `dL^1` term apart:
  have hmain : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        ((∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) *
          L ^ (wt5 p + wt5 q + wt5 s)) •
          (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
      else 0) =
      L ^ (6 - wt5 r) •
        ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
          if p < q ∧ q < s then
            (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
          else 0 := by
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [smul_smul]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, r, p, q, s] = 0
      · simp [hne]
      · have hwt := hwt_sum m p q s hne
        rw [← hwt, pow_add, pow_add, pow_add]; ring
    · rw [smul_zero]
  have herr : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
          ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
      else 0) = 0 := by
    -- Express the error as `∑_{a < b} C(a, b) • (dL * dz_a * dz_b)` and show every `C(a, b) = 0`!
    -- Even cleaner: every term has `m, p, q, s` a permutation of `Fin 5 \ {r}` with `p < q < s`,
    -- and swapping `m` with `p`, `q`, or `s` negates `eps5 ![m, r, p, q, s]` while keeping
    -- `L^{6 - wt5 r - 1} * v_m * v_x` identical!
    let v : Fin 5 → A := fun i => (wt5 i : A) * z i
    let term : Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A := fun a b c =>
      (L ^ (6 - wt5 r - 1) * (v a * v b)) •
        (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z c)))
    -- Directly evaluate each ordered triple `(p < q < s)` into a sum over `(u < w)` of `dL * dz_u * dz_w`:
    have hcoeff : ∀ p q s : Fin 5, p < q ∧ q < s →
        (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
          ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))) =
        ∑ m : Fin 5,
          ((L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
          (L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
          (L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))) := by
      intro p q s _
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, r, p, q, s] = 0
      · simp [hne]
      · have hwt := hwt_sum m p q s hne
        have hwp : 1 ≤ wt5 p := by fin_cases p <;> decide
        have hexp : wt5 m + (wt5 p + wt5 q + wt5 s - 1) = 6 - wt5 r - 1 := by omega
        have hL : L ^ wt5 m * L ^ (wt5 p + wt5 q + wt5 s - 1) = L ^ (6 - wt5 r - 1) := by
          rw [← pow_add, hexp]
        rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
        have h1 : (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A) *
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) =
            L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A) := by
          dsimp only [v]; rw [← hL]; ring
        have h2 : (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A) *
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) =
            L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A) := by
          dsimp only [v]; rw [← hL]; ring
        have h3 : (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A) *
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) =
            L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A) := by
          dsimp only [v]; rw [← hL]; ring
        rw [h1, h2, h3]
    have hrew : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
            ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
        else 0) =
        ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
          if p < q ∧ q < s then
            ∑ m : Fin 5,
              ((L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
              (L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              (L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
          else 0 :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun s _ => by split_ifs with h <;> [exact hcoeff p q s h; rfl]
    rw [hrew]
    -- Expand the finite sum over `Fin 5` cleanly: for each of the 5 values of `r`, there are only
    -- 4 ordered triples `(p < q < s)` disjoint from `r` and only 1 nonzero `m` per triple,
    -- giving 6 pairs `(u < w)` whose two terms cancel immediately!
    have hkill_r : ∀ (a b c d : Fin 5), a < b → b < c → c < d →
        eps5 ![a, r, b, c, d] ≠ 0 →
        (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
          if p < q ∧ q < s then
            ∑ m : Fin 5,
              ((L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
              (L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              (L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
          else 0) = 0 := by
      intro a b c d hab hbc hcd hne
      let C := L ^ (6 - wt5 r - 1)
      let W : Fin 5 → Fin 5 → DeRhamAlg K A := fun x y =>
        dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z x)) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z y))
      let G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A := fun m p q s =>
        (C * v m * v p * (eps5 ![m, r, p, q, s] : A)) • W q s -
        (C * v m * v q * (eps5 ![m, r, p, q, s] : A)) • W p s +
        (C * v m * v s * (eps5 ![m, r, p, q, s] : A)) • W p q
      let T : Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A := fun p q s =>
        if p < q ∧ q < s then ∑ m : Fin 5, G m p q s else 0
      change (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, T p q s) = 0
      have hG0 : ∀ m p q s : Fin 5, eps5 ![m, r, p, q, s] = 0 → G m p q s = 0 := fun m p q s h0 => by
        simp [G, h0]
      have hnodup : a ≠ r ∧ b ≠ r ∧ c ≠ r ∧ d ≠ r :=
        ⟨fun h => hne (eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) h),
         fun h => hne (eps5_eq_zero_of_eq (a := 2) (b := 1) (by decide) h),
         fun h => hne (eps5_eq_zero_of_eq (a := 3) (b := 1) (by decide) h),
         fun h => hne (eps5_eq_zero_of_eq (a := 4) (b := 1) (by decide) h)⟩
      have hall : ∀ x : Fin 5, x = r ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
        intro x
        have hbij : Function.Bijective ![a, r, b, c, d] := by
          by_contra hnb
          exact hne (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
        obtain ⟨i, hi⟩ := hbij.2 x
        fin_cases i
        · exact Or.inr (Or.inl hi.symm)
        · exact Or.inl hi.symm
        · exact Or.inr (Or.inr (Or.inl hi.symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hi.symm)))
      have he1 : eps5 ![b, r, a, c, d] = -eps5 ![a, r, b, c, d] := by
        have : ![b, r, a, c, d] = ![a, r, b, c, d] ∘ Equiv.swap 0 2 := by funext i; fin_cases i <;> rfl
        rw [this, eps5_swap _ (by decide)]
      have he2 : eps5 ![c, r, a, b, d] = eps5 ![a, r, b, c, d] := by
        have : ![c, r, a, b, d] = (![a, r, b, c, d] ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3 := by
          funext i; fin_cases i <;> rfl
        rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
      have he3 : eps5 ![d, r, a, b, c] = -eps5 ![a, r, b, c, d] := by
        have : ![d, r, a, b, c] =
            ((![a, r, b, c, d] ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3) ∘ Equiv.swap 0 4 := by
          funext i; fin_cases i <;> rfl
        rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
      have hT_zero : ∀ p q s : Fin 5,
          (p, q, s) ∉ ({(b, c, d), (a, c, d), (a, b, d), (a, b, c)} : Finset (Fin 5 × Fin 5 × Fin 5)) →
          T p q s = 0 := by
        intro p q s hnot
        dsimp only [T]
        split_ifs with hord
        · refine Finset.sum_eq_zero fun m _ => hG0 m p q s ?_
          by_cases hpr : p = r
          · exact eps5_eq_zero_of_eq (a := 1) (b := 2) (by decide) hpr.symm
          · by_cases hqr : q = r
            · exact eps5_eq_zero_of_eq (a := 1) (b := 3) (by decide) hqr.symm
            · by_cases hsr : s = r
              · exact eps5_eq_zero_of_eq (a := 1) (b := 4) (by decide) hsr.symm
              · exfalso
                have hp := (hall p).resolve_left hpr
                have hq := (hall q).resolve_left hqr
                have hs := (hall s).resolve_left hsr
                simp only [Fin.lt_def] at hab hbc hcd hord
                rcases hp with rfl | rfl | rfl | rfl <;>
                rcases hq with rfl | rfl | rfl | rfl <;>
                rcases hs with rfl | rfl | rfl | rfl <;>
                first
                | omega
                | exact hnot (by simp)
        · rfl
      have hsum_eq : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, T p q s) =
          T b c d + T a c d + T a b d + T a b c := by
        have hflat : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, T p q s) =
            ∑ x : Fin 5 × Fin 5 × Fin 5, T x.1 x.2.1 x.2.2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Fintype.sum_prod_type]
        rw [hflat]
        let S4 : Finset (Fin 5 × Fin 5 × Fin 5) := {(b, c, d), (a, c, d), (a, b, d), (a, b, c)}
        rw [← Finset.sum_subset (Finset.subset_univ S4) (fun x _ hx => hT_zero x.1 x.2.1 x.2.2 hx)]
        have h1 : (b, c, d) ∉ ({(a, c, d), (a, b, d), (a, b, c)} : Finset _) := by
          simp [ne_of_gt hab]
        have h2 : (a, c, d) ∉ ({(a, b, d), (a, b, c)} : Finset _) := by
          simp [ne_of_gt hbc]
        have h3 : (a, b, d) ∉ ({(a, b, c)} : Finset _) := by
          simp [ne_of_gt hcd]
        dsimp only [S4]
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
        abel
      have hTa : T b c d = G a b c d := by
        dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨hbc, hcd⟩).elim)]
        refine Finset.sum_eq_single a (fun m _ hma => hG0 m b c d ?_) (fun h => (h (Finset.mem_univ a)).elim)
        rcases hall m with rfl | rfl | rfl | rfl | rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
        · exact (hma rfl).elim
        · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
      have hTb : T a c d = G b a c d := by
        dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨lt_trans hab hbc, hcd⟩).elim)]
        refine Finset.sum_eq_single b (fun m _ hmb => hG0 m a c d ?_) (fun h => (h (Finset.mem_univ b)).elim)
        rcases hall m with rfl | rfl | rfl | rfl | rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
        · exact (hmb rfl).elim
        · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
      have hTc : T a b d = G c a b d := by
        dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨hab, lt_trans hbc hcd⟩).elim)]
        refine Finset.sum_eq_single c (fun m _ hmc => hG0 m a b d ?_) (fun h => (h (Finset.mem_univ c)).elim)
        rcases hall m with rfl | rfl | rfl | rfl | rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
        · exact (hmc rfl).elim
        · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
      have hTd : T a b c = G d a b c := by
        dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨hab, hbc⟩).elim)]
        refine Finset.sum_eq_single d (fun m _ hmd => hG0 m a b c ?_) (fun h => (h (Finset.mem_univ d)).elim)
        rcases hall m with rfl | rfl | rfl | rfl | rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
        · exact (hmd rfl).elim
      rw [hsum_eq, hTa, hTb, hTc, hTd]
      dsimp only [G]
      rw [he1, he2, he3]
      simp only [Int.cast_neg, mul_neg, neg_smul, sub_neg_eq_add]
      have hcomm : ∀ x y : Fin 5,
          C * v y * v x * (eps5 ![a, r, b, c, d] : A) = C * v x * v y * (eps5 ![a, r, b, c, d] : A) :=
        fun x y => by ring
      rw [hcomm a b, hcomm a c, hcomm a d, hcomm b c, hcomm b d, hcomm c d]
      abel
    fin_cases r
    · exact hkill_r 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
    · exact hkill_r 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
    · exact hkill_r 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
    · exact hkill_r 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
    · exact hkill_r 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hcomb : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
          (L ^ (wt5 p + wt5 q + wt5 s) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
            ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))))
      else 0) =
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          ((∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) *
            L ^ (wt5 p + wt5 q + wt5 s)) •
            (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
        else 0) +
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
            ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
        else 0) := by
    rw [← hsplit]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [smul_add, smul_smul]
    · rfl
  have hRHS : L ^ (6 - wt5 r) •
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
            (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
        else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        L ^ (6 - wt5 r) •
          if p < q ∧ q < s then
            (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
          else 0 := by
    simp only [Finset.smul_sum]
  rw [← hRHS, ← hmain]
  calc _ = ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
            (L ^ (wt5 p + wt5 q + wt5 s) •
                (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
                  (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                   ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
                (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
                  (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                   ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
                (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
                  (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                   ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))))
        else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun s _ => ?_
          split_ifs
          · simp only [smul_add, smul_sub]
            abel
          · rfl
    _ = _ + _ := hcomb
    _ = _ := by rw [herr, add_zero]

/-- Complete transition package on any open `W ≤ rectOpen k ⊓ rectOpen ℓ`, including `Ω_{T_K}` invariance! -/
structure RectTransData (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) where
  L : (Sec sU1xTK W)ˣ
  coord_eq : ∀ j : Fin 4, secRes sU1xTK hℓ (coordRect ℓ j) = L.1 * secRes sU1xTK hk (coordRect k j)
  u_eq : secRes sU1xTK hℓ (uRect ℓ) = L.1 ^ 2 * secRes sU1xTK hk (uRect k)
  dehom_eq : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
    secRes sU1xTK hℓ (dehom ℓ P) = L.1 ^ d * secRes sU1xTK hk (dehom k P)
  t_eq : secRes sU1xTK hℓ (tRect ℓ) = secRes sU1xTK hk (tRect k)
  z5_eq : ∀ s : Fin 5, secRes sU1xTK hℓ (z5Rect ℓ s) = L.1 ^ wt5 s * secRes sU1xTK hk (z5Rect k s)
  f_eq : ∀ m : Fin 6, secRes sU1xTK hℓ (fRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (fRect k m)
  ft_eq : ∀ m : Fin 6, secRes sU1xTK hℓ (ftRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (ftRect k m)
  G_eq : ∀ s : Fin 5, secRes sU1xTK hℓ (GRect ℓ s) = L.1 ^ (6 - wt5 s) * secRes sU1xTK hk (GRect k s)
  omegaTK_eq : deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ) =
    deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)

/-- Construction of `RectTransData k ℓ hk hℓ` on ANY overlap `W ≤ rectOpen k ⊓ rectOpen ℓ`! -/
def mkRectTransData (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) : RectTransData k ℓ hk hℓ := by
  have hov := tkChart_overlap k ℓ
  have hW_tk : W ≤ prodDataU1xTK.π₂ ⁻¹ᵁ (tkOpen4 k ⊓ tkOpen4 ℓ) := by
    rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage k, ← rectOpen_eq_preimage ℓ]
    exact le_inf hk hℓ
  let pb := secPullback prodDataU1xTK.h₂ hW_tk
  let L0 : Sec sU1xTK W := pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ (tkCoordAlg ℓ k)))
  let Linv0 : Sec sU1xTK W := pb (secRes sTK inf_le_left (tkChartSecEquiv k (tkCoordAlg k ℓ)))
  have hmul1 : L0 * Linv0 = 1 := by
    dsimp only [L0, Linv0]; rw [← map_mul, hov.1, map_one]
  let L : (Sec sU1xTK W)ˣ := ⟨L0, Linv0, hmul1, mul_comm L0 Linv0 ▸ hmul1⟩
  have hpb_k : ∀ a : TKChartRing k,
      secRes sU1xTK hk (fromTK k a) = pb (secRes sTK inf_le_left (tkChartSecEquiv k a)) := fun a => by
    have h1 : prodDataU1xTK.π₂.appLE (tkOpen4 k) (rectOpen k) (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) ≫
        U1_x_TK.presheaf.map (homOfLE hk).op =
        prodDataU1xTK.π₂.appLE (tkOpen4 k) W (hk.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 k))) :=
      Scheme.Hom.appLE_map prodDataU1xTK.π₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) (homOfLE hk).op
    have h2 : T_K.presheaf.map (homOfLE (inf_le_left : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 k)).op ≫
        prodDataU1xTK.π₂.appLE (tkOpen4 k ⊓ tkOpen4 ℓ) W hW_tk =
        prodDataU1xTK.π₂.appLE (tkOpen4 k) W (hk.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 k))) :=
      Scheme.Hom.map_appLE prodDataU1xTK.π₂ hW_tk (homOfLE inf_le_left).op
    exact congrArg (fun f : T_K.presheaf.obj (Opposite.op (tkOpen4 k)) ⟶ U1_x_TK.presheaf.obj (Opposite.op W) =>
      f.hom (tkChartSecEquiv k a)) (h1.trans h2.symm)
  have hpb_ℓ : ∀ b : TKChartRing ℓ,
      secRes sU1xTK hℓ (fromTK ℓ b) = pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ b)) := fun b => by
    have h1 : prodDataU1xTK.π₂.appLE (tkOpen4 ℓ) (rectOpen ℓ) (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ)) ≫
        U1_x_TK.presheaf.map (homOfLE hℓ).op =
        prodDataU1xTK.π₂.appLE (tkOpen4 ℓ) W (hℓ.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ))) :=
      Scheme.Hom.appLE_map prodDataU1xTK.π₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ)) (homOfLE hℓ).op
    have h2 : T_K.presheaf.map (homOfLE (inf_le_right : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 ℓ)).op ≫
        prodDataU1xTK.π₂.appLE (tkOpen4 k ⊓ tkOpen4 ℓ) W hW_tk =
        prodDataU1xTK.π₂.appLE (tkOpen4 ℓ) W (hℓ.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ))) :=
      Scheme.Hom.map_appLE prodDataU1xTK.π₂ hW_tk (homOfLE inf_le_right).op
    exact congrArg (fun f : T_K.presheaf.obj (Opposite.op (tkOpen4 ℓ)) ⟶ U1_x_TK.presheaf.obj (Opposite.op W) =>
      f.hom (tkChartSecEquiv ℓ b)) (h1.trans h2.symm)
  have hcoord : ∀ j : Fin 4,
      secRes sU1xTK hℓ (coordRect ℓ j) = L.1 * secRes sU1xTK hk (coordRect k j) := fun j => by
    dsimp only [coordRect]; rw [hpb_ℓ, hpb_k, hov.2.1 j, map_mul]
  have hu : secRes sU1xTK hℓ (uRect ℓ) = L.1 ^ 2 * secRes sU1xTK hk (uRect k) := by
    dsimp only [uRect]; rw [hpb_ℓ, hpb_k, hov.2.2, map_mul, map_pow]
  have hdehom : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
      secRes sU1xTK hℓ (dehom ℓ P) = L.1 ^ d * secRes sU1xTK hk (dehom k P) := by
    intro d P hP
    rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j ∈ m.support, m j = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
    rw [dehom, dehom, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
      map_mul, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [fromR1_eq_on_overlap k ℓ hk hℓ (P.coeff m)]
    have hprod : secRes sU1xTK hℓ (m.prod fun j e => coordRect ℓ j ^ e) =
        L.1 ^ d * secRes sU1xTK hk (m.prod fun j e => coordRect k j ^ e) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
      have hterm : ∀ j ∈ m.support,
          secRes sU1xTK hℓ (coordRect ℓ j ^ m j) =
            L.1 ^ m j * secRes sU1xTK hk (coordRect k j ^ m j) := fun j _ => by
        rw [map_pow, map_pow, hcoord j, mul_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]; ring
  have ht : secRes sU1xTK hℓ (tRect ℓ) = secRes sU1xTK hk (tRect k) :=
    (fromR1_eq_on_overlap k ℓ hk hℓ tParamR1).symm
  have hz5 : ∀ s : Fin 5,
      secRes sU1xTK hℓ (z5Rect ℓ s) = L.1 ^ wt5 s * secRes sU1xTK hk (z5Rect k s) := fun s => by
    fin_cases s
    · simpa [z5Rect, wt5] using hcoord 0
    · simpa [z5Rect, wt5] using hcoord 1
    · simpa [z5Rect, wt5] using hcoord 2
    · simpa [z5Rect, wt5] using hcoord 3
    · simpa [z5Rect, wt5] using hu
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  have hf : ∀ m : Fin 6,
      secRes sU1xTK hℓ (fRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (fRect k m) := fun m => by
    fin_cases m
    · exact hdehom Q2_R1 hQ2
    · exact hdehom h_R1 hh
    · change secRes sU1xTK hℓ (uRect ℓ + dehom ℓ Q1_R1) =
        L.1 ^ 2 * secRes sU1xTK hk (uRect k + dehom k Q1_R1)
      rw [map_add, map_add, hu, hdehom Q1_R1 hQ1]; ring
    · change secRes sU1xTK hℓ ((uRect ℓ) ^ 2 - uRect ℓ * dehom ℓ Q1_R1 + (dehom ℓ Q1_R1) ^ 2) =
        L.1 ^ 4 * secRes sU1xTK hk ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2)
      simp only [map_add, map_sub, map_mul, map_pow, hu, hdehom Q1_R1 hQ1]; ring
    · exact hdehom g2_R1 hg2
    · exact hdehom (A_R1 - B_R1) hAB
  have hft : ∀ m : Fin 6,
      secRes sU1xTK hℓ (ftRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (ftRect k m) := fun m => by
    fin_cases m
    · exact hdehom _ (derR1Poly_isHomogeneous hQ2)
    · exact hdehom _ (derR1Poly_isHomogeneous hh)
    · exact hdehom _ (derR1Poly_isHomogeneous hQ1)
    · change secRes sU1xTK hℓ ((2 * dehom ℓ Q1_R1 - uRect ℓ) * dehom ℓ (derR1Poly Q1_R1)) =
        L.1 ^ 4 * secRes sU1xTK hk ((2 * dehom k Q1_R1 - uRect k) * dehom k (derR1Poly Q1_R1))
      simp only [map_mul, map_sub, map_ofNat, hu, hdehom Q1_R1 hQ1,
        hdehom _ (derR1Poly_isHomogeneous hQ1)]; ring
    · exact hdehom _ (derR1Poly_isHomogeneous hg2)
    · exact hdehom _ (derR1Poly_isHomogeneous hAB)
  have hG : ∀ s : Fin 5,
      secRes sU1xTK hℓ (GRect ℓ s) = L.1 ^ (6 - wt5 s) * secRes sU1xTK hk (GRect k s) := by
    intro s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change secRes sU1xTK hℓ (3 * (uRect ℓ) ^ 2) =
        L.1 ^ 4 * secRes sU1xTK hk (3 * (uRect k) ^ 2)
      simp only [map_mul, map_pow, map_ofNat, hu]; ring
    · rw [GRect_castSucc, GRect_castSucc]
      have hpd_K : (MvPolynomial.pderiv j FptSymbols.genericH).IsHomogeneous 5 := by
        intro m hm
        rw [MvPolynomial.coeff_pderiv] at hm
        have hne : FptSymbols.genericH.coeff (m + Finsupp.single j 1) ≠ 0 :=
          fun h0 => hm (by rw [h0, zero_mul])
        have hw := genericH_isHomogeneous hne
        rw [map_add] at hw
        have h1 : Finsupp.weight (1 : Fin 4 → ℕ) (Finsupp.single j 1) = 1 := by
          simp [Finsupp.weight_apply]
        rw [h1] at hw
        omega
      have hpd : (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH)).IsHomogeneous 5 :=
        hpd_K.map (algebraMap K R1)
      have hw : 6 - wt5 j.castSucc = 5 := by fin_cases j <;> decide
      rw [hw]
      exact hdehom _ hpd
  have hOm : deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ) =
      deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k) := by
    apply Subtype.ext
    -- Show `G_ℓ j • (res_ℓ Ω_ℓ) = G_ℓ j • (res_k Ω_k)` for all `j : Fin 4`, then sum against `c_ℓ j`!
    have hmul : ∀ j : Fin 4,
        secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1 =
        secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1 := by
      intro j
      change secRes sU1xTK hℓ (GRect ℓ j.castSucc) • deRhamAlgMap (secRes sU1xTK hℓ) (omegaTK3Rect ℓ).1 =
        secRes sU1xTK hℓ (GRect ℓ j.castSucc) • deRhamAlgMap (secRes sU1xTK hk) (omegaTK3Rect k).1
      rw [← deRhamAlgMap_smul, GRect_smul_omegaTK3Rect ℓ j.castSucc, deRhamAlgMap_phiFormVal]
      have hLHS : phiFormVal (K := K) (secRes sU1xTK hℓ ∘ v5Rect ℓ)
          (fun s => kaehlerMap (secRes sU1xTK hℓ) (KaehlerDifferential.D K _ (z5Rect ℓ s))) j.castSucc =
          phiFormVal (K := K)
            (fun m => (wt5 m : _) * (L.1 ^ wt5 m * secRes sU1xTK hk (z5Rect k m)))
            (fun s => KaehlerDifferential.D K _ (L.1 ^ wt5 s * secRes sU1xTK hk (z5Rect k s))) j.castSucc := by
        congr 1
        · funext m; simp only [Function.comp_apply, v5Rect, map_mul, map_natCast, hz5 m]
        · funext s; rw [kaehlerMap_D, hz5 s]
      rw [hLHS, phiFormVal_scale L.1 (fun s => secRes sU1xTK hk (z5Rect k s)) j.castSucc,
        hG j.castSucc, mul_smul, ← deRhamAlgMap_smul, GRect_smul_omegaTK3Rect k j.castSucc,
        deRhamAlgMap_phiFormVal]
      congr 2
      · funext m; simp only [Function.comp_apply, v5Rect, map_mul, map_natCast]
      · funext s; exact (kaehlerMap_D (secRes sU1xTK hk) (z5Rect k s)).symm
    have hsum1 : ∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) * secRes sU1xTK hℓ (GRect ℓ j.castSucc) = 1 := by
      simp only [← map_mul, ← map_sum, sum_cRect_mul_GRect ℓ, map_one]
    calc (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1
        = (1 : Sec sU1xTK W) • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1 := (one_smul _ _).symm
      _ = (∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) * secRes sU1xTK hℓ (GRect ℓ j.castSucc)) •
            (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1 := by rw [hsum1]
      _ = ∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) •
            (secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1) := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
      _ = ∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) •
            (secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1) :=
          Finset.sum_congr rfl fun j _ => by rw [hmul j]
      _ = (∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) * secRes sU1xTK hℓ (GRect ℓ j.castSucc)) •
            (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1 := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm
      _ = (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1 := by rw [hsum1, one_smul]
  exact ⟨L, hcoord, hu, hdehom, ht, hz5, hf, hft, hG, hOm⟩

end SmoothPartitionAndOmegaTK

/-! ## Part 3: Six-Open Cover `cov24`, Artinian Cover `covArt16`, and Closed Bridge Cocycle -/

section SixOpenBridgeAndArtinianCover

/-- The 6th generator `q₅ = 3 Q₁²` on `rectOpen k`. -/
def q5Rect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  3 * (dehom k Q1_R1) ^ 2

/-- The bridging factor `w_u = u - 2 Q₁` on `rectOpen k`. -/
def wuRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  uRect k - 2 * dehom k Q1_R1

/-- Exact identity `q₅ = f₃ - f₂ * w_u` (`3 Q₁² = (u² - u Q₁ + Q₁²) - (u + Q₁)(u - 2 Q₁)`)! -/
lemma q5Rect_eq (k : Fin 4) :
    q5Rect k = fRect k 3 - fRect k 2 * wuRect k := by
  dsimp only [q5Rect, wuRect, fRect]; ring

/-- Pullback of `R_hom = u * P4_test` (`P4_test = x₀³ x₂`, weight 6) to `rectOpen k`. -/
def RRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  uRect k * dehom k (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2)

lemma RRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (RRect ℓ) = T.L.1 ^ 6 * secRes sU1xTK hk (RRect k) := by
  have hP4 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R1) ^ 3 * MvPolynomial.X 2).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_X R1 0).pow 3).mul (MvPolynomial.isHomogeneous_X R1 2)
  dsimp only [RRect]
  rw [map_mul (secRes sU1xTK hℓ), map_mul (secRes sU1xTK hk), T.u_eq, T.dehom_eq _ hP4]; ring

lemma q5Rect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (q5Rect ℓ) = T.L.1 ^ 4 * secRes sU1xTK hk (q5Rect k) := by
  dsimp only [q5Rect]
  simp only [map_mul, map_pow, map_ofNat, T.dehom_eq Q1_R1 (polyQ1_isHomogeneous zVarsR1)]; ring

lemma wuRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (wuRect ℓ) = T.L.1 ^ 2 * secRes sU1xTK hk (wuRect k) := by
  dsimp only [wuRect]
  simp only [map_sub, map_mul, map_ofNat, T.u_eq, T.dehom_eq Q1_R1 (polyQ1_isHomogeneous zVarsR1)]; ring

/-- Fixed index equivalences `Fin 6 × Fin 4 ≃ Fin 24` and `Fin 4 × Fin 4 ≃ Fin 16`. -/
abbrev e24 : Fin 6 × Fin 4 ≃ Fin 24 := finProdFinEquiv
abbrev e16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv

/-- The 24 basic affine opens `open24 (r, k) = basicOpen (cov6Gen (fRect k) (q5Rect k) r) ⊆ rectOpen k`. -/
def open24 (rk : Fin 6 × Fin 4) : U1_x_TK.Opens :=
  U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen rk.2) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1))

lemma open24_le_rectOpen (rk : Fin 6 × Fin 4) : open24 rk ≤ rectOpen rk.2 :=
  U1_x_TK.basicOpen_le _

lemma isAffineOpen_open24 (rk : Fin 6 × Fin 4) : IsAffineOpen (open24 rk) :=
  (isAffineOpen_rectOpen rk.2).basicOpen _

lemma open24_castSucc_eq_open20 (r : Fin 5) (k : Fin 4) :
    open24 (r.castSucc, k) = open20 (r, k) := by
  have hgen : cov6Gen (fRect k) (q5Rect k) r.castSucc = fRect k r.castSucc := by
    fin_cases r <;> rfl
  simp only [open24, open20, hgen]

lemma isUnit_cov6Gen_on_open24 (rk : Fin 6 × Fin 4) :
    IsUnit (secRes sU1xTK (open24_le_rectOpen rk) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1)) := by
  let hloc := (isAffineOpen_rectOpen rk.2).isLocalization_basicOpen
    (secToΓ sU1xTK (rectOpen rk.2) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1))
  let _ : Algebra (Sec sU1xTK (rectOpen rk.2)) (Sec sU1xTK (open24 rk)) :=
    (secRes sU1xTK (open24_le_rectOpen rk)).toRingHom.toAlgebra
  have _ : IsLocalization.Away (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1) (Sec sU1xTK (open24 rk)) := hloc
  exact IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK (open24 rk)) _

/-- Helper: any finite intersection `opensInter U α` where `α 0` is a basic open of `rectOpen k`
and each `U (α i)` is a basic open of `rectOpen (k_i)` is a basic open of `rectOpen k`! -/
lemma isLocalization_away_basicOpen_inter {X : Scheme.{0}} {sX : X ⟶ SpecK} {R : X.Opens}
    (hR : IsAffineOpen R) {n : ℕ} (W : Fin (n + 1) → X.Opens)
    (hW : ∀ i : Fin (n + 1), ∃ g : Sec sX R, W i ⊓ R = X.basicOpen (secToΓ sX R g))
    (hW0 : W 0 ≤ R) :
    ∃ g : Sec sX R,
      letI : Algebra (Sec sX R) (Sec sX (⨅ i : Fin (n + 1), W i)) :=
        (secRes sX (iInf_le W 0 |>.trans hW0)).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sX (⨅ i : Fin (n + 1), W i)) := by
  choose g hg using hW
  refine ⟨∏ i : Fin (n + 1), g i, ?_⟩
  have heq : (⨅ i : Fin (n + 1), W i) =
      X.basicOpen (secToΓ sX R (∏ i : Fin (n + 1), g i)) := by
    have hinf : (⨅ i : Fin (n + 1), W i) = ⨅ i : Fin (n + 1), (W i ⊓ R) := by
      refine le_antisymm (le_iInf fun i => le_inf (iInf_le W i) ((iInf_le W 0).trans hW0))
        (le_iInf fun i => (iInf_le _ i).trans inf_le_left)
    rw [hinf]
    simp_rw [hg]
    have hprod : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
        (⨅ i ∈ s, X.basicOpen (secToΓ sX R (g i))) =
          X.basicOpen (secToΓ sX R (∏ i ∈ s, g i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | @insert a s ha ih =>
        intro _
        rw [Finset.iInf_insert, Finset.prod_insert ha]
        by_cases hne : s.Nonempty
        · rw [ih hne]
          exact (Scheme.basicOpen_mul X (secToΓ sX R (g a)) (secToΓ sX R (∏ i ∈ s, g i))).symm
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp
    have h1 := hprod Finset.univ Finset.univ_nonempty
    simpa only [iInf_univ, Finset.mem_univ, iInf_pos] using h1
  have hloc := hR.isLocalization_basicOpen (secToΓ sX R (∏ i : Fin (n + 1), g i))
  have htrans : ∀ (U : X.Opens) (hU : U ≤ R) (hUeq : U = X.basicOpen (secToΓ sX R (∏ i : Fin (n + 1), g i))),
      letI : Algebra (Sec sX R) (Sec sX U) := (secRes sX hU).toRingHom.toAlgebra
      IsLocalization.Away (∏ i : Fin (n + 1), g i) (Sec sX U) := by
    intro U hU hUeq
    subst hUeq
    exact hloc
  exact htrans (⨅ i : Fin (n + 1), W i) ((iInf_le W 0).trans hW0) heq

/-- Any `open24 (r, ℓ) ⊓ rectOpen k` is a basic open of `rectOpen k` (by `coordRect k ℓ` and `cov6Gen`)! -/
lemma open24_inf_rectOpen_eq_basicOpen (r : Fin 6) (ℓ k : Fin 4) :
    ∃ g : Sec sU1xTK (rectOpen k),
      open24 (r, ℓ) ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g) := by
  let g1 : Sec sU1xTK (rectOpen k) := coordRect k ℓ
  let g2 : Sec sU1xTK (rectOpen k) := cov6Gen (fRect k) (q5Rect k) r
  refine ⟨g1 * g2, ?_⟩
  change open24 (r, ℓ) ⊓ rectOpen k =
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g1 * secToΓ sU1xTK (rectOpen k) g2)
  rw [Scheme.basicOpen_mul]
  -- First show `rectOpen ℓ ⊓ rectOpen k = basicOpen (coordRect k ℓ)`:
  have hrect : rectOpen ℓ ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g1) := by
    have h1 : tkOpen4 ℓ ⊓ tkOpen4 k =
        T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
      let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
      let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
      have hrk : ιk.opensRange = tkOpen4 k :=
        Proj.opensRange_awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
      have hle : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by
        rw [← hrk]; exact ιk.preimage_opensRange.ge
      have helem : HomogeneousLocalization.Away.isLocalizationElem
          (ofBase_X_mem_TKGrad k) (ofBase_X_mem_TKGrad ℓ) = tkCoordAlg k ℓ := by
        apply HomogeneousLocalization.val_injective
        simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
      have hpre_LHS : ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) = PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
        rw [Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
        exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
          (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
      have hpre_RHS : ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
          PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
        rw [Scheme.preimage_basicOpen]
        have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (TKChartRing k)))
          ((ιk.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
          (homOfLE hle).op
        rw [top_inf_eq] at hres_top
        rw [← hres_top]
        change (Spec (CommRingCat.of (TKChartRing k))).basicOpen
          ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) = _
        rw [basicOpen_eq_of_affine']
        have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom
            ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
            tkCoordAlg k ℓ :=
          (tkChartSecEquiv k).symm_apply_apply (tkCoordAlg k ℓ)
        rw [hinv]
      have hpre_eq : ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) =
          ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) :=
        hpre_LHS.trans hpre_RHS.symm
      apply Opens.ext; ext p; constructor
      · intro hp
        obtain ⟨q, hqp⟩ := hrk.symm ▸ hp.2
        have hq : q ∈ ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) := by
          rw [Scheme.Hom.mem_preimage, hqp]; exact hp
        rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
        exact hq
      · intro hp
        obtain ⟨q, hqp⟩ := hrk.symm ▸ T_K.basicOpen_le _ hp
        have hq : q ∈ ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
          rw [Scheme.Hom.mem_preimage, hqp]; exact hp
        rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
        exact hq
    have hpre := congrArg (prodDataU1xTK.π₂ ⁻¹ᵁ ·) h1
    rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage ℓ, ← rectOpen_eq_preimage k,
      Scheme.preimage_basicOpen] at hpre
    have hres_g1 := Scheme.basicOpen_res U1_x_TK
      ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
      (homOfLE (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).op
    have hle_bo : U1_x_TK.basicOpen
        ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ)))) ≤
        prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k) := by
      change _ ≤ rectOpen k
      rw [rectOpen_eq_preimage k]
      exact U1_x_TK.basicOpen_le _
    rw [inf_eq_right.mpr hle_bo] at hres_g1
    exact hpre.trans hres_g1.symm
  -- Now intersect with `open24 (r, ℓ)`: on `W := rectOpen ℓ ⊓ rectOpen k`, `cov6Gen ℓ r = L^w * cov6Gen k r`!
  set W := rectOpen ℓ ⊓ rectOpen k
  have hWk : W ≤ rectOpen k := inf_le_right
  have hWℓ : W ≤ rectOpen ℓ := inf_le_left
  let T := mkRectTransData k ℓ hWk hWℓ
  have hscale : ∃ w : ℕ, secRes sU1xTK hWℓ (cov6Gen (fRect ℓ) (q5Rect ℓ) r) =
      T.L.1 ^ w * secRes sU1xTK hWk (cov6Gen (fRect k) (q5Rect k) r) := by
    fin_cases r
    · exact ⟨gysinWt 0, T.f_eq 0⟩
    · exact ⟨gysinWt 1, T.f_eq 1⟩
    · exact ⟨gysinWt 2, T.f_eq 2⟩
    · exact ⟨gysinWt 3, T.f_eq 3⟩
    · exact ⟨gysinWt 4, T.f_eq 4⟩
    · exact ⟨4, q5Rect_trans T⟩
  obtain ⟨w, hw⟩ := hscale
  have hres_ℓ : open24 (r, ℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWℓ (cov6Gen (fRect ℓ) (q5Rect ℓ) r))) := by
    have h1 := Scheme.basicOpen_res U1_x_TK
      (secToΓ sU1xTK (rectOpen ℓ) (cov6Gen (fRect ℓ) (q5Rect ℓ) r)) (homOfLE hWℓ).op
    change open24 (r, ℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen ((U1_x_TK.presheaf.map (homOfLE hWℓ).op).hom
        (secToΓ sU1xTK (rectOpen ℓ) (cov6Gen (fRect ℓ) (q5Rect ℓ) r)))
    rw [h1]
    apply Opens.ext; ext x; constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨open24_le_rectOpen (r, ℓ) hx1, hx2⟩, hx1⟩
    · rintro ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩
  have hres_k : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g1) ⊓
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g2) =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWk g2)) := by
    rw [← hrect]
    exact (Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) g2) (homOfLE hWk).op).symm
  rw [hres_ℓ, hres_k, hw]
  -- Multiplying by unit `T.L.1 ^ w` does not change `basicOpen`!
  change U1_x_TK.basicOpen
      (secToΓ sU1xTK W (T.L.1 ^ w) * secToΓ sU1xTK W (secRes sU1xTK hWk g2)) = _
  rw [Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit U1_x_TK (show IsUnit (secToΓ sU1xTK W (T.L.1 ^ w)) from T.L.isUnit.pow w),
    inf_eq_right.mpr (U1_x_TK.basicOpen_le _)]

/-- The 24-open affine cover `cov24` of `U₁ ×_K T_K` (`6 × 4` opens). -/
abbrev cov24 : FinAffineCover U1_x_TK where
  m := 24
  open_ a := open24 (e24.symm a)
  isAffine a := isAffineOpen_open24 (e24.symm a)
  covers := by
    rw [eq_top_iff, ← cov20.covers]
    refine iSup_le fun a => ?_
    let rk := e20.symm a
    refine le_iSup_of_le (e24 (rk.1.castSucc, rk.2)) ?_
    change open20 rk ≤ open24 (e24.symm (e24 (rk.1.castSucc, rk.2)))
    rw [Equiv.symm_apply_apply, open24_castSucc_eq_open20]

/-- The 4 Artinian indices `![0, 1, 5, 4] : Fin 4 → Fin 6` (`Q₂, h, 3 Q₁², g₂`). -/
def artIdx : Fin 4 → Fin 6 := ![0, 1, 5, 4]

/-- On each rectangle `rectOpen k`, the 4 Artinian generators `(Q₂, h, 3 Q₁², g₂)` generate `(1)`. -/
lemma one_mem_span_artRect (k : Fin 4) :
    (1 : Sec sU1xTK (rectOpen k)) ∈
      Ideal.span (Set.range fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j)) := by
  set I := Ideal.span (Set.range fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j))
  have hgen : ∀ j : Fin 4, dehom k (MvPolynomial.map zPolyToR1 (gensArtZPoly j)) ∈ I := by
    intro j
    have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
      funext i; simp [zVars, zPolyToR1]
    fin_cases j
    · change dehom k (MvPolynomial.map zPolyToR1 (polyQ2 zVars)) ∈ I
      rw [map_polyQ2, hz]; exact Ideal.subset_span ⟨0, rfl⟩
    · change dehom k (MvPolynomial.map zPolyToR1 (polyCurveH zVars)) ∈ I
      rw [map_polyCurveH, hz]; exact Ideal.subset_span ⟨1, rfl⟩
    · have hmap3 : MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2) =
          MvPolynomial.C (3 : R1) * Q1_R1 ^ 2 := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz]; rfl
      change dehom k (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)) ∈ I
      rw [hmap3, map_mul, map_pow, dehom_C, map_ofNat]
      exact Ideal.subset_span ⟨2, rfl⟩
    · change dehom k (MvPolynomial.map zPolyToR1 (polyG2 zVars)) ∈ I
      rw [map_polyG2, hz]; exact Ideal.subset_span ⟨3, rfl⟩
  let e : FptMonomials.Exp := Finsupp.single k 37
  have he : e 0 + e 1 + e 2 + e 3 = 37 := by fin_cases k <;> simp [e]
  obtain ⟨q, _, hq⟩ := deg37_Art_of_unit zPolyToR1 isUnit_zPolyToR1_deltaArt e he
  have h1 : dehom k (MvPolynomial.monomial e (1 : R1)) = 1 := by
    rw [MvPolynomial.monomial_eq, map_mul, dehom_C, map_one, one_mul, Finsupp.prod_single_index (by simp),
      map_pow, dehom_X_self, one_pow]
  rw [← h1, hq, map_sum]
  exact Ideal.sum_mem I fun j _ => by rw [map_mul]; exact Ideal.mul_mem_left I _ (hgen j)

/-- The 16-open Artinian affine cover `covArt16` of `U₁ ×_K T_K` (`{Q₂, h, 3 Q₁², g₂} × {x_k}`). -/
abbrev covArt16 : FinAffineCover U1_x_TK where
  m := 16
  open_ a := open24 (artIdx (e16.symm a).1, (e16.symm a).2)
  isAffine a := isAffineOpen_open24 _
  covers := by
    rw [eq_top_iff, ← iSup_rectOpen_eq_top]
    refine iSup_le fun k => ?_
    rw [← iSup_basicOpen_eq_of_one_mem (isAffineOpen_rectOpen k)
      (fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j)) (one_mem_span_artRect k)]
    refine iSup_le fun j => ?_
    refine le_iSup_of_le (e16 (j, k)) ?_
    rw [Equiv.symm_apply_apply]
    exact le_refl _

/-- Helper: `cov24` intersection `opensInter cov24.open_ α` is a basic localization of `rectOpen (e24.symm (α 0)).2`. -/
lemma cov24_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 24) :
    let k0 := (e24.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov24.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov24.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectOpen (e24.symm (α 0)).2)
    (fun i => cov24.open_ (α i))
    (fun i => open24_inf_rectOpen_eq_basicOpen (e24.symm (α i)).1 (e24.symm (α i)).2 (e24.symm (α 0)).2)
    (open24_le_rectOpen (e24.symm (α 0)))

/-- Helper: unit `cov6Gen (fRect k0) (q5Rect k0) r_i` on any `W ≤ open24 (r_i, k_i) ⊓ rectOpen k0`. -/
lemma isUnit_cov6Gen_on_inter {k0 : Fin 4} {rk : Fin 6 × Fin 4} {W : U1_x_TK.Opens}
    (hk0 : W ≤ rectOpen k0) (hrk : W ≤ open24 rk) :
    IsUnit (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) rk.1)) := by
  have hWℓ : W ≤ rectOpen rk.2 := hrk.trans (open24_le_rectOpen rk)
  let T := mkRectTransData k0 rk.2 hk0 hWℓ
  have huℓ : IsUnit (secRes sU1xTK hWℓ (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1)) := by
    have h1 := AlgHom.congr_fun (secRes_comp sU1xTK hrk (open24_le_rectOpen rk))
      (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1)
    rw [← h1]
    exact (isUnit_cov6Gen_on_open24 rk).map (secRes sU1xTK hrk).toRingHom
  have hscale : ∃ w : ℕ, secRes sU1xTK hWℓ (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1) =
      T.L.1 ^ w * secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) rk.1) := by
    rcases rk with ⟨r, ℓ⟩
    fin_cases r
    · exact ⟨gysinWt 0, T.f_eq 0⟩
    · exact ⟨gysinWt 1, T.f_eq 1⟩
    · exact ⟨gysinWt 2, T.f_eq 2⟩
    · exact ⟨gysinWt 3, T.f_eq 3⟩
    · exact ⟨gysinWt 4, T.f_eq 4⟩
    · exact ⟨4, q5Rect_trans T⟩
  obtain ⟨w, hw⟩ := hscale
  rw [hw] at huℓ
  exact (IsUnit.mul_iff.mp huℓ).2

/-- Helper: build `dt ∧ (scalar • Ω_{T_K})` as a 4-form on any `W ≤ rectOpen k`. -/
def dtMulOmegaTK4 (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (c : Sec sU1xTK W) : deRhamModule K (Sec sU1xTK W) 4 :=
  ⟨ExteriorAlgebra.ι (Sec sU1xTK W)
      (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
    (c • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1), by
    have h1 : ExteriorAlgebra.ι (Sec sU1xTK W)
        (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) ∈
        ⋀[Sec sU1xTK W]^1 (KaehlerDifferential K (Sec sU1xTK W)) := by simp
    have h3 : c • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1 ∈
        ⋀[Sec sU1xTK W]^3 (KaehlerDifferential K (Sec sU1xTK W)) :=
      Submodule.smul_mem _ c (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).2
    exact SetLike.GradedMul.mul_mem h1 h3⟩

lemma dtMulOmegaTK4_res (k : Fin 4) {W V : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (hVW : V ≤ W)
    (c : Sec sU1xTK W) :
    deRhamSecRes sU1xTK hVW 4 (dtMulOmegaTK4 k hW c) =
      dtMulOmegaTK4 k (hVW.trans hW) (secRes sU1xTK hVW c) := by
  apply Subtype.ext
  change deRhamAlgMap (secRes sU1xTK hVW) _ = _
  rw [dtMulOmegaTK4, map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have ht : secRes sU1xTK hVW (secRes sU1xTK hW (tRect k)) = secRes sU1xTK (hVW.trans hW) (tRect k) :=
    AlgHom.congr_fun (secRes_comp sU1xTK hVW hW) (tRect k)
  have hOm : deRhamAlgMap (secRes sU1xTK hVW) (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1 =
      (deRhamMap (secRes sU1xTK (hVW.trans hW)) 3 (omegaTK3Rect k)).1 := by
    change (deRhamMap (secRes sU1xTK hVW) 3 (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k))).1 = _
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, secRes_comp]
  rw [ht, hOm]; rfl

lemma dtMulOmegaTK4_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 ℓ hℓ c = dtMulOmegaTK4 k hk c := by
  let T := mkRectTransData k ℓ hk hℓ
  apply Subtype.ext
  change ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hℓ (tRect ℓ))) *
      (c • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1) = _
  rw [T.t_eq, T.omegaTK_eq]; rfl

lemma dtMulOmegaTK4_zero (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) :
    dtMulOmegaTK4 k hW 0 = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((0 : Sec sU1xTK W) • _) = 0
  rw [zero_smul, mul_zero]

lemma dtMulOmegaTK4_add (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (c₁ c₂ : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (c₁ + c₂) = dtMulOmegaTK4 k hW c₁ + dtMulOmegaTK4 k hW c₂ := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((c₁ + c₂) • _) =
    ExteriorAlgebra.ι _ _ * (c₁ • _) + ExteriorAlgebra.ι _ _ * (c₂ • _)
  rw [add_smul, mul_add]

lemma dtMulOmegaTK4_zsmul (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (n : ℤ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (n • c) = n • dtMulOmegaTK4 k hW c := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((n • c) • _) = n • (ExteriorAlgebra.ι _ _ * (c • _))
  rw [smul_assoc, mul_smul_comm]

lemma dtMulOmegaTK4_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (c : ι → Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaTK4 k hW (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dtMulOmegaTK4_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dtMulOmegaTK4_add, ih]

/-- Chart-independent bridge scalar `ft₁ * bridge6(r₀,r₁,r₂,r₃) * R` on `W ≤ rectOpen k`! -/
def bridge6Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (r0 r1 r2 r3 : Fin 6) : Sec sU1xTK W :=
  let res := secRes sU1xTK hW
  res (ftRect k 1) *
    bridge6 (res ∘ fRect k) (res (q5Rect k)) (res (wuRect k)) r0 r1 r2 r3 *
    res (RRect k)

lemma bridge6Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 6) :
    bridge6Scalar ℓ hℓ r0 r1 r2 r3 = bridge6Scalar k hk r0 r1 r2 r3 := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [bridge6Scalar]
  have hf_eq : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m := by
    funext m; exact T.f_eq m
  rw [T.ft_eq 1, hf_eq, q5Rect_trans T, wuRect_trans T, RRect_trans T,
    bridge6_scale T.L (secRes sU1xTK hk ∘ fRect k)]
  have h1 : gysinWt 1 = 3 := rfl
  rw [h1]
  have hL9 : T.L.1 ^ 9 * (T.L⁻¹.1) ^ 9 = 1 := by rw [← mul_pow, T.L.mul_inv, one_pow]
  linear_combination
    (secRes sU1xTK hk (ftRect k 1) *
      bridge6 (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk (q5Rect k)) (secRes sU1xTK hk (wuRect k))
        r0 r1 r2 r3 * secRes sU1xTK hk (RRect k)) * hL9

/-- **The Master Closed Six-Open Bridge 7-Cocycle on `cov24` (`U₁ ×_K T_K`):**
supported purely in bidegree `(p = 4, q = 3)`, equal to `dt ∧ (ft₁ * bridge6 * R) • Ω_{T_K}`! -/
def bridge6Cocycle : (cechDeRhamBicomplex sU1xTK cov24).totObj 7 :=
  fun p q hpq =>
    if h : p = 4 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e24.symm (α 0)).2
      have hk0 : opensInter cov24.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _)
      exact dtMulOmegaTK4 k0 hk0
        (bridge6Scalar k0 hk0
          (e24.symm (α 0)).1 (e24.symm (α 1)).1 (e24.symm (α 2)).1 (e24.symm (α 3)).1)
    else 0

lemma bridge6Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (bridge6Cocycle p q hpq : cechObj sU1xTK cov24.open_ p q) = 0 := by
  unfold bridge6Cocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma bridge6Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov24.m) :
    bridge6Cocycle p q hpq α = 0 :=
  congrFun (bridge6Cocycle_eq_zero_of_ne hpq hne) α

private lemma cechDiff_eq_zero_of_apply_eq_zero {cov : FinAffineCover U1_x_TK} {p q : ℕ}
    (c : cechObj sU1xTK cov.open_ p q) (hc : ∀ β, c β = 0) (α : Fin (q + 2) → Fin cov.m) :
    cechDiff sU1xTK cov.open_ p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
      deRhamSecRes sU1xTK (opensInter_le_face cov.open_ α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc, map_zero, smul_zero]

private lemma deRhamSecRes_eq_zero_of_eq_zero {U V : U1_x_TK.Opens} (hVU : V ≤ U) {p : ℕ}
    {x : deRhamSec sU1xTK U p} (hx : x = 0) :
    deRhamSecRes sU1xTK hVU p x = 0 := by
  rw [hx, map_zero]

/-- **`bridge6Cocycle` is a CLOSED total Čech–de Rham 7-cocycle on `cov24`!** -/
theorem bridge6Cocycle_closed :
    (cechDeRhamComplex sU1xTK cov24).d 7 bridge6Cocycle = 0 := by
  change (cechDeRhamBicomplex sU1xTK cov24).totD 7 bridge6Cocycle = 0
  funext p q hpq
  have hpq' : p + q = 8 := hpq.down
  -- Only `(p=5, q=3)` (vertical `d_dR` of `(4,3)`) and `(p=4, q=4)` (horizontal `δ` of `(4,3)`) can be nonzero!
  by_cases h53 : p = 5 ∧ q = 3
  · rcases h53 with ⟨rfl, rfl⟩
    funext α
    have h52c : cechDiff sU1xTK cov24.open_ 5 2 (bridge6Cocycle 5 2 ⟨rfl⟩) α = 0 :=
      cechDiff_eq_zero_of_apply_eq_zero _ (bridge6Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
    change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) 4 (bridge6Cocycle 4 3 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xTK cov24.open_ 5 2 (bridge6Cocycle 5 2 ⟨rfl⟩) α = 0
    rw [h52c, smul_zero, add_zero]
    -- Vertical `d_dR` vanishes identically by `totDiff_dt_mul_smul_omegaTK3_of_isLocalization`!
    apply Subtype.ext
    change deRhamTotalDiff K _ _ = 0
    unfold bridge6Cocycle
    simp only [and_self, ↓reduceDIte]
    obtain ⟨g, hloc⟩ := cov24_opensInter_isLocalization α
    exact totDiff_dt_mul_smul_omegaTK3_of_isLocalization (e24.symm (α 0)).2 _ g hloc _
  · by_cases h44 : p = 4 ∧ q = 4
    · rcases h44 with ⟨rfl, rfl⟩
      funext α
      have h34 : bridge6Cocycle 3 4 ⟨rfl⟩ α = 0 :=
        bridge6Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
      change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) 3 (bridge6Cocycle 3 4 ⟨rfl⟩ α) +
          (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xTK cov24.open_ 4 3 (bridge6Cocycle 4 3 ⟨rfl⟩) α = 0
      rw [h34, map_zero, zero_add]
      have hsign : (-1 : ℤ) ^ (4 : ℕ) = 1 := by decide
      rw [hsign, one_zsmul]
      -- Horizontal Čech differential `δ(bridge6Cocycle)` vanishes identically by `FptGysinBindAlg.bridge6_cech`!
      let k0 := (e24.symm (α 0)).2
      let W := opensInter cov24.open_ α
      have hk0 : W ≤ rectOpen k0 := (opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _)
      let res := secRes sU1xTK hk0
      have hface : ∀ i : Fin 5,
          deRhamSecRes sU1xTK (opensInter_le_face cov24.open_ α i) 4
            (bridge6Cocycle 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) =
          dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
            (e24.symm (α (i.succAbove 0))).1 (e24.symm (α (i.succAbove 1))).1
            (e24.symm (α (i.succAbove 2))).1 (e24.symm (α (i.succAbove 3))).1) := by
        intro i
        unfold bridge6Cocycle
        simp only [and_self, ↓reduceDIte]
        rw [dtMulOmegaTK4_res]
        dsimp only [Function.comp_apply]
        let ki := (e24.symm (α (i.succAbove 0))).2
        have hki : W ≤ rectOpen ki :=
          (opensInter_le_face cov24.open_ α i).trans
            ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
        rw [dtMulOmegaTK4_chart_change k0 ki hk0 hki]
        congr 1
        -- Pull `bridge6Scalar` along `secRes` (using `bridge6_map`) and change chart `ki → k0`:
        have hres_s : secRes sU1xTK (opensInter_le_face cov24.open_ α i)
            (bridge6Scalar ki ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
              (e24.symm (α (i.succAbove 0))).1 (e24.symm (α (i.succAbove 1))).1
              (e24.symm (α (i.succAbove 2))).1 (e24.symm (α (i.succAbove 3))).1) =
            bridge6Scalar ki hki
              (e24.symm (α (i.succAbove 0))).1 (e24.symm (α (i.succAbove 1))).1
              (e24.symm (α (i.succAbove 2))).1 (e24.symm (α (i.succAbove 3))).1 := by
          dsimp only [bridge6Scalar]
          have huf : ∀ m : Fin 4, IsUnit (cov6Gen
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) ∘ fRect ki)
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) (q5Rect ki))
              (e24.symm (α (i.succAbove m))).1) := fun m => by
            have hu := isUnit_cov6Gen_on_inter
              ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
              (opensInter_le cov24.open_ (α ∘ i.succAbove) m)
            have hgen : ∀ r : Fin 6,
                cov6Gen (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) ∘ fRect ki)
                  (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) (q5Rect ki)) r =
                secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
                  (cov6Gen (fRect ki) (q5Rect ki) r) := fun r => by fin_cases r <;> rfl
            rwa [hgen]
          rw [map_mul, map_mul, bridge6_map _ _ _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
          have hcomp : ∀ x, secRes sU1xTK (opensInter_le_face cov24.open_ α i)
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) x) =
              secRes sU1xTK hki x := fun x =>
            AlgHom.congr_fun (secRes_comp sU1xTK _ _) x
          have hcf : (secRes sU1xTK (opensInter_le_face cov24.open_ α i) ∘
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) ∘ fRect ki)) =
              (secRes sU1xTK hki ∘ fRect ki) := funext fun m => hcomp (fRect ki m)
          rw [hcomp, hcomp, hcomp, hcomp, hcf]
        rw [hres_s, bridge6Scalar_chart_change k0 ki hk0 hki]
      change ∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
          deRhamSecRes sU1xTK (opensInter_le_face cov24.open_ α i) 4
            (bridge6Cocycle 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) = 0
      simp_rw [hface, ← dtMulOmegaTK4_zsmul]
      rw [← dtMulOmegaTK4_sum, ← dtMulOmegaTK4_zero k0 hk0]
      congr 1
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl,
        show (4 : Fin 5).1 = 4 by rfl, pow_zero, pow_one,
        show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
        show ((-1 : ℤ) ^ 4) = 1 by decide, one_zsmul, neg_one_zsmul]
      have hsucc : ∀ (i : Fin 5) (j : Fin 4),
          i.succAbove j = ![
            ![(1 : Fin 5), 2, 3, 4],
            ![(0 : Fin 5), 2, 3, 4],
            ![(0 : Fin 5), 1, 3, 4],
            ![(0 : Fin 5), 1, 2, 4],
            ![(0 : Fin 5), 1, 2, 3]] i j := by
        intro i j; fin_cases i <;> fin_cases j <;> rfl
      simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bridge6Scalar]
      have hrel : (res ∘ fRect k0) 2 * (res ∘ fRect k0) 3 +
          (res ∘ fRect k0) 0 * (res ∘ fRect k0) 4 +
          (res ∘ fRect k0) 1 * (res ∘ fRect k0) 5 = 0 := by
        simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_rel k0, map_zero]
      have hq5 : res (q5Rect k0) = (res ∘ fRect k0) 3 - (res ∘ fRect k0) 2 * res (wuRect k0) := by
        simp only [Function.comp_apply, ← map_mul, ← map_sub, q5Rect_eq k0]
      have hu : ∀ m : Fin 5, IsUnit (cov6Gen (res ∘ fRect k0) (res (q5Rect k0)) (e24.symm (α m)).1) := by
        intro m
        have h1 := isUnit_cov6Gen_on_inter hk0 (opensInter_le cov24.open_ α m)
        have hgen : ∀ r : Fin 6, cov6Gen (res ∘ fRect k0) (res (q5Rect k0)) r =
            res (cov6Gen (fRect k0) (q5Rect k0) r) := fun r => by fin_cases r <;> rfl
        rwa [hgen]
      have hcech := bridge6_cech hrel hq5 (hu 0) (hu 1) (hu 2) (hu 3) (hu 4)
      linear_combination (res (ftRect k0 1) * res (RRect k0)) * hcech
    · -- All other bidegrees `(p, q)` with `p + q = 8` have both `(p-1, q)` and `(p, q-1)` equal to `0`!
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff sU1xTK cov24.open_ 0 q' (bridge6Cocycle 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec sU1xTK (opensInter cov24.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xTK cov24.open_ 0 q' (bridge6Cocycle 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have h0 : bridge6Cocycle p' 0 ⟨by omega⟩ α = 0 :=
            bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ (by omega) α
          change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) p' (bridge6Cocycle p' 0 ⟨by omega⟩ α) + 0 = 0
          rw [h0, map_zero, add_zero]
        | succ q' =>
          funext α
          have h1 : ¬ (p' = 4 ∧ q' + 1 = 3) := fun h => h53 ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 4 ∧ q' = 3) := fun h => h44 ⟨h.1, by omega⟩
          have hb1 : bridge6Cocycle p' (q' + 1) ⟨by omega⟩ α = 0 :=
            bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ h1 α
          have hb2c : cechDiff sU1xTK cov24.open_ (p' + 1) q' (bridge6Cocycle (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ h2) α
          change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) p' (bridge6Cocycle p' (q' + 1) ⟨by omega⟩ α) +
            (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xTK cov24.open_ (p' + 1) q' (bridge6Cocycle (p' + 1) q' ⟨by omega⟩) α = 0
          rw [hb1, hb2c, map_zero, smul_zero, add_zero]

/-- Refinement map `ρ20 : Fin 20 → Fin 24` embedding `cov20` into `cov24` (`r ↦ r.castSucc`). -/
def ρ20 (a : Fin 20) : Fin 24 :=
  e24 ((e20.symm a).1.castSucc, (e20.symm a).2)

lemma hρ20 (a : Fin 20) : cov20.open_ a ≤ cov24.open_ (ρ20 a) := by
  dsimp only [cov20, cov24, ρ20]
  rw [Equiv.symm_apply_apply, open24_castSucc_eq_open20]

/-- Refinement map `ρArt : Fin 16 → Fin 24` embedding `covArt16` into `cov24` (`j ↦ artIdx j`). -/
def ρArt (a : Fin 16) : Fin 24 :=
  e24 (artIdx (e16.symm a).1, (e16.symm a).2)

lemma hρArt (a : Fin 16) : covArt16.open_ a ≤ cov24.open_ (ρArt a) := by
  dsimp only [covArt16, cov24, ρArt]
  rw [Equiv.symm_apply_apply]

/-- Chart-independent `lambda3` scalar `lambda3 * R` on `W ≤ rectOpen k` (weight `-6 + 6 = 0`!). -/
def lambda3Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (r0 r1 r2 r3 : Fin 5) : Sec sU1xTK W :=
  let res := secRes sU1xTK hW
  lambda3 (K := K) (res ∘ fRect k) (res ∘ ftRect k) r0 r1 r2 r3 * res (RRect k)

lemma lambda3Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 5) :
    lambda3Scalar ℓ hℓ r0 r1 r2 r3 = lambda3Scalar k hk r0 r1 r2 r3 := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [lambda3Scalar]
  have hf : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m :=
    funext T.f_eq
  have hft : (secRes sU1xTK hℓ ∘ ftRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ ftRect k) m :=
    funext T.ft_eq
  rw [hf, hft, RRect_trans T, lambda3_scale T.L]
  have hL6 : T.L.1 ^ 6 * (T.L⁻¹.1) ^ 6 = 1 := by rw [← mul_pow, T.L.mul_inv, one_pow]
  linear_combination (lambda3 (K := K) (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk ∘ ftRect k)
    r0 r1 r2 r3 * secRes sU1xTK hk (RRect k)) * hL6

/-- Chart-independent `mu2` scalar `mu2 * R` on `W ≤ rectOpen k` (weight `-6 + 6 = 0`!). -/
def mu2Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (r0 r1 r2 : Fin 5) : Sec sU1xTK W :=
  let res := secRes sU1xTK hW
  mu2 (K := K) (res ∘ fRect k) (res ∘ ftRect k) r0 r1 r2 * res (RRect k)

lemma mu2Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 : Fin 5) :
    mu2Scalar ℓ hℓ r0 r1 r2 = mu2Scalar k hk r0 r1 r2 := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [mu2Scalar]
  have hf : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m :=
    funext T.f_eq
  have hft : (secRes sU1xTK hℓ ∘ ftRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ ftRect k) m :=
    funext T.ft_eq
  rw [hf, hft, RRect_trans T, mu2_scale T.L]
  have hL6 : T.L.1 ^ 6 * (T.L⁻¹.1) ^ 6 = 1 := by rw [← mul_pow, T.L.mul_inv, one_pow]
  linear_combination (mu2 (K := K) (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk ∘ ftRect k)
    r0 r1 r2 * secRes sU1xTK hk (RRect k)) * hL6

/-- The `(4, 3)` cochain `dt ∧ (lambda3 * R) • Ω_{T_K}` on `cov20`. -/
def lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7 :=
  fun p q hpq =>
    if h : p = 4 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e20.symm (α 0)).2
      have hk0 : opensInter cov20.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _)
      exact dtMulOmegaTK4 k0 hk0
        (lambda3Scalar k0 hk0
          (e20.symm (α 0)).1 (e20.symm (α 1)).1 (e20.symm (α 2)).1 (e20.symm (α 3)).1)
    else 0

lemma lambda3Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (lambda3Cocycle p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 := by
  unfold lambda3Cocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma lambda3Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov20.m) :
    lambda3Cocycle p q hpq α = 0 :=
  congrFun (lambda3Cocycle_eq_zero_of_ne hpq hne) α

/-- The `(4, 2)` coboundary primitive `dt ∧ (mu2 * R) • Ω_{T_K}` on `cov20`. -/
def mu2Cochain : (cechDeRhamBicomplex sU1xTK cov20).totObj 6 :=
  fun p q hpq =>
    if h : p = 4 ∧ q = 2 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e20.symm (α 0)).2
      have hk0 : opensInter cov20.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _)
      exact dtMulOmegaTK4 k0 hk0
        (mu2Scalar k0 hk0 (e20.symm (α 0)).1 (e20.symm (α 1)).1 (e20.symm (α 2)).1)
    else 0

lemma mu2Cochain_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6)) (hne : ¬ (p = 4 ∧ q = 2)) :
    (mu2Cochain p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 := by
  unfold mu2Cochain
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma mu2Cochain_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 4 ∧ q = 2)) (α : Fin (q + 1) → Fin cov20.m) :
    mu2Cochain p q hpq α = 0 :=
  congrFun (mu2Cochain_eq_zero_of_ne hpq hne) α

/-- Helper: `cov20` intersection is a basic localization of `rectOpen (e20.symm (α 0)).2`. -/
lemma cov20_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 20) :
    let k0 := (e20.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov20.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov20.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectOpen (e20.symm (α 0)).2)
    (fun i => cov20.open_ (α i))
    (fun i => by
      have h := open24_inf_rectOpen_eq_basicOpen (e20.symm (α i)).1.castSucc (e20.symm (α i)).2 (e20.symm (α 0)).2
      rwa [open24_castSucc_eq_open20] at h)
    (open20_le_rectOpen (e20.symm (α 0)))

/-- **Exact Coboundary Relation on `cov20`:**
Restricting `bridge6Cocycle` along `ρ20 : cov20 → cov24` equals `lambda3Cocycle + d 6 mu2Cochain`! -/
theorem bridge6Cocycle_restrict_cov20 :
    (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (7 : ℤ) bridge6Cocycle =
      (lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7) +
        (cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain := by
  funext p q hpq
  have hpq' : p + q = 7 := hpq.down
  by_cases h43 : p = 4 ∧ q = 3
  · rcases h43 with ⟨rfl, rfl⟩
    funext α
    have h33 : mu2Cochain 3 3 ⟨rfl⟩ α = 0 := mu2Cochain_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
    have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 4 3 ⟨rfl⟩ bridge6Cocycle α
    change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle 4 3 ⟨rfl⟩ α =
      lambda3Cocycle 4 3 ⟨rfl⟩ α +
        (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) 3 (mu2Cochain 3 3 ⟨rfl⟩ α) +
          (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xTK cov20.open_ 4 2 (mu2Cochain 4 2 ⟨rfl⟩) α)
    rw [href, h33, map_zero, zero_add, show (-1 : ℤ) ^ (4 : ℕ) = 1 by decide, one_zsmul]
    let k0 := (e20.symm (α 0)).2
    let W := opensInter cov20.open_ α
    have hk0 : W ≤ rectOpen k0 := (opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _)
    let res := secRes sU1xTK hk0
    let hW_le' : W ≤ opensInter cov24.open_ (ρ20 ∘ α) :=
      le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))
    -- Rewrite LHS `refine` term to `dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0 ...)`:
    have hLHS : deRhamSecRes sU1xTK hW_le' 4
        (bridge6Cocycle 4 3 ⟨rfl⟩ (ρ20 ∘ α)) =
        dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
          (e20.symm (α 0)).1.castSucc (e20.symm (α 1)).1.castSucc
          (e20.symm (α 2)).1.castSucc (e20.symm (α 3)).1.castSucc) := by
      unfold bridge6Cocycle
      simp only [and_self, ↓reduceDIte]
      rw [dtMulOmegaTK4_res]
      have he0 : ∀ m : Fin 4, e24.symm (ρ20 (α m)) = ((e20.symm (α m)).1.castSucc, (e20.symm (α m)).2) :=
        fun m => Equiv.symm_apply_apply e24 _
      -- Simplify `bridge6Scalar` under `secRes` via `bridge6_map`:
      let W' := opensInter cov24.open_ (ρ20 ∘ α)
      let k' := (e24.symm ((ρ20 ∘ α) 0)).2
      have hk' : W' ≤ rectOpen k' := (opensInter_le cov24.open_ (ρ20 ∘ α) 0).trans (open24_le_rectOpen _)
      have hres_b : secRes sU1xTK hW_le' (bridge6Scalar k' hk'
          (e24.symm ((ρ20 ∘ α) 0)).1 (e24.symm ((ρ20 ∘ α) 1)).1
          (e24.symm ((ρ20 ∘ α) 2)).1 (e24.symm ((ρ20 ∘ α) 3)).1) =
          bridge6Scalar k' (hW_le'.trans hk')
            (e24.symm ((ρ20 ∘ α) 0)).1 (e24.symm ((ρ20 ∘ α) 1)).1
            (e24.symm ((ρ20 ∘ α) 2)).1 (e24.symm ((ρ20 ∘ α) 3)).1 := by
        dsimp only [bridge6Scalar]
        have huf : ∀ m : Fin 4, IsUnit (cov6Gen (secRes sU1xTK hk' ∘ fRect k')
            (secRes sU1xTK hk' (q5Rect k')) (e24.symm ((ρ20 ∘ α) m)).1) := fun m => by
          have hu := isUnit_cov6Gen_on_inter hk' (opensInter_le cov24.open_ (ρ20 ∘ α) m)
          have hgen : ∀ r : Fin 6, cov6Gen (secRes sU1xTK hk' ∘ fRect k') (secRes sU1xTK hk' (q5Rect k')) r =
              secRes sU1xTK hk' (cov6Gen (fRect k') (q5Rect k') r) := fun r => by fin_cases r <;> rfl
          rwa [hgen]
        rw [map_mul, map_mul, bridge6_map _ _ _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
        have hcomp : ∀ x, secRes sU1xTK hW_le' (secRes sU1xTK hk' x) = secRes sU1xTK (hW_le'.trans hk') x :=
          fun x => AlgHom.congr_fun (secRes_comp sU1xTK hW_le' hk') x
        have hcf : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ fRect k')) =
            (secRes sU1xTK (hW_le'.trans hk') ∘ fRect k') := funext fun m => hcomp (fRect k' m)
        rw [hcomp, hcomp, hcomp, hcomp, hcf]
      rw [hres_b, dtMulOmegaTK4_chart_change k0 k' hk0 (hW_le'.trans hk'),
        bridge6Scalar_chart_change k0 k' hk0 (hW_le'.trans hk')]
      simp only [Function.comp_apply, he0]
    -- Rewrite `cechDiff mu2Cochain` faces to `dtMulOmegaTK4 k0 hk0 (mu2Scalar k0 hk0 ...)`:
    have hface : ∀ i : Fin 4,
        deRhamSecRes sU1xTK (opensInter_le_face cov20.open_ α i) 4
          (mu2Cochain 4 2 ⟨rfl⟩ (α ∘ i.succAbove)) =
        dtMulOmegaTK4 k0 hk0 (mu2Scalar k0 hk0
          (e20.symm (α (i.succAbove 0))).1 (e20.symm (α (i.succAbove 1))).1
          (e20.symm (α (i.succAbove 2))).1) := by
      intro i
      unfold mu2Cochain
      simp only [and_self, ↓reduceDIte]
      rw [dtMulOmegaTK4_res]
      dsimp only [Function.comp_apply]
      let ki := (e20.symm (α (i.succAbove 0))).2
      have hki : W ≤ rectOpen ki :=
        (opensInter_le_face cov20.open_ α i).trans
          ((opensInter_le cov20.open_ (α ∘ i.succAbove) 0).trans (open20_le_rectOpen _))
      rw [dtMulOmegaTK4_chart_change k0 ki hk0 hki]
      congr 1
      let Wi := opensInter cov20.open_ (α ∘ i.succAbove)
      have hWi : Wi ≤ rectOpen ki := (opensInter_le cov20.open_ (α ∘ i.succAbove) 0).trans (open20_le_rectOpen _)
      have hres_m : secRes sU1xTK (opensInter_le_face cov20.open_ α i)
          (mu2Scalar ki hWi (e20.symm (α (i.succAbove 0))).1
            (e20.symm (α (i.succAbove 1))).1 (e20.symm (α (i.succAbove 2))).1) =
          mu2Scalar ki hki (e20.symm (α (i.succAbove 0))).1
            (e20.symm (α (i.succAbove 1))).1 (e20.symm (α (i.succAbove 2))).1 := by
        dsimp only [mu2Scalar]
        have huf : ∀ m : Fin 3, IsUnit ((secRes sU1xTK hWi ∘ fRect ki) (e20.symm (α (i.succAbove m))).1.castSucc) := fun m => by
          have hu := isUnit_cov6Gen_on_inter hWi
            (by rw [open24_castSucc_eq_open20]; exact opensInter_le cov20.open_ (α ∘ i.succAbove) m)
          have hgen : cov6Gen (fRect ki) (q5Rect ki) (e20.symm (α (i.succAbove m))).1.castSucc =
              fRect ki (e20.symm (α (i.succAbove m))).1.castSucc := by
            generalize (e20.symm (α (i.succAbove m))).1 = r; fin_cases r <;> rfl
          change IsUnit (secRes sU1xTK hWi (fRect ki (e20.symm (α (i.succAbove m))).1.castSucc))
          rw [← hgen]; exact hu
        rw [map_mul, mu2_map _ _ _ (huf 0) (huf 1) (huf 2)]
        have hcomp : ∀ x, secRes sU1xTK (opensInter_le_face cov20.open_ α i) (secRes sU1xTK hWi x) =
            secRes sU1xTK hki x := fun x => AlgHom.congr_fun (secRes_comp sU1xTK _ _) x
        have hcf : (secRes sU1xTK (opensInter_le_face cov20.open_ α i) ∘ (secRes sU1xTK hWi ∘ fRect ki)) =
            (secRes sU1xTK hki ∘ fRect ki) := funext fun m => hcomp (fRect ki m)
        have hcft : (secRes sU1xTK (opensInter_le_face cov20.open_ α i) ∘ (secRes sU1xTK hWi ∘ ftRect ki)) =
            (secRes sU1xTK hki ∘ ftRect ki) := funext fun m => hcomp (ftRect ki m)
        rw [hcomp, hcf, hcft]
      rw [hres_m, mu2Scalar_chart_change k0 ki hk0 hki]
    refine hLHS.trans ?_
    unfold lambda3Cocycle
    simp only [and_self, ↓reduceDIte]
    change dtMulOmegaTK4 k0 hk0 _ = dtMulOmegaTK4 k0 hk0 _ +
      ∑ i : Fin 4, (-1 : ℤ) ^ i.1 • deRhamSecRes sU1xTK (opensInter_le_face cov20.open_ α i) 4
        (mu2Cochain 4 2 ⟨rfl⟩ (α ∘ i.succAbove))
    simp_rw [hface, ← dtMulOmegaTK4_zsmul]
    rw [← dtMulOmegaTK4_sum, ← dtMulOmegaTK4_add]
    congr 1
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
      pow_zero, pow_one, show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      one_zsmul, neg_one_zsmul]
    have hsucc : ∀ (i : Fin 4) (j : Fin 3),
        i.succAbove j = ![
          ![(1 : Fin 4), 2, 3],
          ![(0 : Fin 4), 2, 3],
          ![(0 : Fin 4), 1, 3],
          ![(0 : Fin 4), 1, 2]] i j := by
      intro i j; fin_cases i <;> fin_cases j <;> rfl
    simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      bridge6Scalar, lambda3Scalar, mu2Scalar]
    have hu : ∀ m : Fin 4, IsUnit ((res ∘ fRect k0) (e20.symm (α m)).1.castSucc) := fun m => by
      have h1 := isUnit_cov6Gen_on_inter hk0
        (by rw [open24_castSucc_eq_open20]; exact opensInter_le cov20.open_ α m)
      have hgen : cov6Gen (fRect k0) (q5Rect k0) (e20.symm (α m)).1.castSucc =
          fRect k0 (e20.symm (α m)).1.castSucc := by
        generalize (e20.symm (α m)).1 = r; fin_cases r <;> rfl
      change IsUnit (secRes sU1xTK hk0 (fRect k0 (e20.symm (α m)).1.castSucc))
      rw [← hgen]; exact h1
    have hlam := lambda3_add_cech_mu2 (K := K) (res ∘ fRect k0) (res ∘ ftRect k0)
      (res (q5Rect k0)) (res (wuRect k0)) (hu 0) (hu 1) (hu 2) (hu 3)
    dsimp only [res, Function.comp_apply] at hlam
    linear_combination -(secRes sU1xTK hk0 (RRect k0)) * hlam
  · by_cases h52 : p = 5 ∧ q = 2
    · rcases h52 with ⟨rfl, rfl⟩
      funext α
      have hb : bridge6Cocycle 5 2 ⟨rfl⟩ (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) _
      have hl : lambda3Cocycle 5 2 ⟨rfl⟩ α = 0 := lambda3Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
      have hmc : cechDiff sU1xTK cov20.open_ 5 1 (mu2Cochain 5 1 ⟨rfl⟩) α = 0 :=
        cechDiff_eq_zero_of_apply_eq_zero _ (mu2Cochain_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
      have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 5 2 ⟨rfl⟩ bridge6Cocycle α
      have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
          le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) 5
          (bridge6Cocycle 5 2 ⟨rfl⟩ (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
      change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle 5 2 ⟨rfl⟩ α =
        lambda3Cocycle 5 2 ⟨rfl⟩ α +
          (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) 4 (mu2Cochain 4 2 ⟨rfl⟩ α) +
            (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xTK cov20.open_ 5 1 (mu2Cochain 5 1 ⟨rfl⟩) α)
      refine (href.trans hzero).trans ?_
      rw [hl, hmc, smul_zero, zero_add, add_zero]
      symm
      apply Subtype.ext
      change deRhamTotalDiff K _ _ = 0
      unfold mu2Cochain
      simp only [and_self, ↓reduceDIte]
      obtain ⟨g, hloc⟩ := cov20_opensInter_isLocalization α
      exact totDiff_dt_mul_smul_omegaTK3_of_isLocalization (e20.symm (α 0)).2 _ g hloc _
    · -- All other bidegrees `(p, q)` with `p + q = 7` vanish on both sides!
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have hb : bridge6Cocycle 0 (q' + 1) hpq (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne hpq h43 _
          have hl : lambda3Cocycle 0 (q' + 1) hpq α = 0 := lambda3Cocycle_apply_eq_zero_of_ne hpq h43 α
          have hmc : cechDiff sU1xTK cov20.open_ 0 q' (mu2Cochain 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ (by omega)) α
          have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 0 (q' + 1) hpq bridge6Cocycle α
          have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
              le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) 0
              (bridge6Cocycle 0 (q' + 1) hpq (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
          change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle 0 (q' + 1) hpq α =
            lambda3Cocycle 0 (q' + 1) hpq α +
              ((0 : deRhamModule K (Sec sU1xTK (opensInter cov20.open_ α)) 0) +
                (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xTK cov20.open_ 0 q' (mu2Cochain 0 q' ⟨by omega⟩) α)
          refine (href.trans hzero).trans ?_
          rw [hl, hmc, smul_zero, add_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have hb : bridge6Cocycle (p' + 1) 0 hpq (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne hpq h43 _
          have hl : lambda3Cocycle (p' + 1) 0 hpq α = 0 := lambda3Cocycle_apply_eq_zero_of_ne hpq h43 α
          have hm : mu2Cochain p' 0 ⟨by omega⟩ α = 0 := mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ (by omega) α
          have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 (p' + 1) 0 hpq bridge6Cocycle α
          have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
              le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) (p' + 1)
              (bridge6Cocycle (p' + 1) 0 hpq (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
          change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle (p' + 1) 0 hpq α =
            lambda3Cocycle (p' + 1) 0 hpq α +
              (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) p' (mu2Cochain p' 0 ⟨by omega⟩ α) + 0)
          refine (href.trans hzero).trans ?_
          rw [hl, hm, map_zero, add_zero, add_zero]
        | succ q' =>
          funext α
          have hb : bridge6Cocycle (p' + 1) (q' + 1) hpq (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne hpq h43 _
          have hl : lambda3Cocycle (p' + 1) (q' + 1) hpq α = 0 := lambda3Cocycle_apply_eq_zero_of_ne hpq h43 α
          have h1 : ¬ (p' = 4 ∧ q' + 1 = 2) := fun h => h52 ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 4 ∧ q' = 2) := fun h => h43 ⟨h.1, by omega⟩
          have hm1 : mu2Cochain p' (q' + 1) ⟨by omega⟩ α = 0 := mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ h1 α
          have hm2c : cechDiff sU1xTK cov20.open_ (p' + 1) q' (mu2Cochain (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ h2) α
          have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 (p' + 1) (q' + 1) hpq bridge6Cocycle α
          have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
              le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) (p' + 1)
              (bridge6Cocycle (p' + 1) (q' + 1) hpq (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
          change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle (p' + 1) (q' + 1) hpq α =
            lambda3Cocycle (p' + 1) (q' + 1) hpq α +
              (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) p' (mu2Cochain p' (q' + 1) ⟨by omega⟩ α) +
                (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xTK cov20.open_ (p' + 1) q' (mu2Cochain (p' + 1) q' ⟨by omega⟩) α)
          refine (href.trans hzero).trans ?_
          rw [hl, hm1, hm2c, map_zero, smul_zero, add_zero, add_zero]

/-- Exact evaluation of `bridge6Cocycle` restricted to the Artinian cover `covArt16`:
on any 4-tuple `α : Fin 4 → Fin 16`, it equals `dt ∧ (sgn(j) * ft₁ * f₃ * R / (Q₂ h (3 Q₁²) g₂)) • Ω_{T_K}`! -/
theorem bridge6Cocycle_restrict_covArt16_apply (α : Fin 4 → Fin 16) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter covArt16.open_ α
    let hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
    ((refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle :
      (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (e16.symm (α 0)).1) (artIdx (e16.symm (α 1)).1)
        (artIdx (e16.symm (α 2)).1) (artIdx (e16.symm (α 3)).1)) := by
  intro k0 W hk0
  have href := refinementMap_apply sU1xTK cov24 covArt16 ρArt hρArt 7 4 3 ⟨rfl⟩ bridge6Cocycle α
  rw [href]
  let W' := opensInter cov24.open_ (ρArt ∘ α)
  let k' := (e24.symm ((ρArt ∘ α) 0)).2
  have hk' : W' ≤ rectOpen k' := (opensInter_le cov24.open_ (ρArt ∘ α) 0).trans (open24_le_rectOpen _)
  have hW_le' : W ≤ W' := le_iInf fun k => (opensInter_le covArt16.open_ α k).trans (hρArt (α k))
  have hb43 : bridge6Cocycle 4 3 ⟨rfl⟩ (ρArt ∘ α) =
      dtMulOmegaTK4 k' hk' (bridge6Scalar k' hk'
        (e24.symm ((ρArt ∘ α) 0)).1 (e24.symm ((ρArt ∘ α) 1)).1
        (e24.symm ((ρArt ∘ α) 2)).1 (e24.symm ((ρArt ∘ α) 3)).1) := by
    unfold bridge6Cocycle
    simp only [and_self, ↓reduceDIte]
    rfl
  change deRhamSecRes sU1xTK hW_le' 4 (bridge6Cocycle 4 3 ⟨rfl⟩ (ρArt ∘ α)) = _
  rw [hb43, dtMulOmegaTK4_res]
  have he0 : ∀ m : Fin 4, e24.symm (ρArt (α m)) = (artIdx (e16.symm (α m)).1, (e16.symm (α m)).2) :=
    fun m => Equiv.symm_apply_apply e24 _
  have hres_b : secRes sU1xTK hW_le' (bridge6Scalar k' hk'
      (e24.symm ((ρArt ∘ α) 0)).1 (e24.symm ((ρArt ∘ α) 1)).1
      (e24.symm ((ρArt ∘ α) 2)).1 (e24.symm ((ρArt ∘ α) 3)).1) =
      bridge6Scalar k' (hW_le'.trans hk')
        (e24.symm ((ρArt ∘ α) 0)).1 (e24.symm ((ρArt ∘ α) 1)).1
        (e24.symm ((ρArt ∘ α) 2)).1 (e24.symm ((ρArt ∘ α) 3)).1 := by
    dsimp only [bridge6Scalar]
    have huf : ∀ m : Fin 4, IsUnit (cov6Gen (secRes sU1xTK hk' ∘ fRect k')
        (secRes sU1xTK hk' (q5Rect k')) (e24.symm ((ρArt ∘ α) m)).1) := fun m => by
      have hu := isUnit_cov6Gen_on_inter hk' (opensInter_le cov24.open_ (ρArt ∘ α) m)
      have hgen : ∀ r : Fin 6, cov6Gen (secRes sU1xTK hk' ∘ fRect k') (secRes sU1xTK hk' (q5Rect k')) r =
          secRes sU1xTK hk' (cov6Gen (fRect k') (q5Rect k') r) := fun r => by fin_cases r <;> rfl
      rwa [hgen]
    rw [map_mul, map_mul, bridge6_map _ _ _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
    have hcomp : ∀ x, secRes sU1xTK hW_le' (secRes sU1xTK hk' x) = secRes sU1xTK (hW_le'.trans hk') x :=
      fun x => AlgHom.congr_fun (secRes_comp sU1xTK hW_le' hk') x
    have hcf : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ fRect k')) =
        (secRes sU1xTK (hW_le'.trans hk') ∘ fRect k') := funext fun m => hcomp (fRect k' m)
    rw [hcomp, hcomp, hcomp, hcomp, hcf]
  rw [hres_b, dtMulOmegaTK4_chart_change k0 k' hk0 (hW_le'.trans hk'),
    bridge6Scalar_chart_change k0 k' hk0 (hW_le'.trans hk')]
  simp only [Function.comp_apply, he0]

/-- Exact Artinian top-entry evaluation when `(e16.symm (α m)).1 = (0, 1, 2, 3)`:
`bridge6Scalar k0 hk0 0 1 5 4 = ft₁ * f₃ * R / (Q₂ * h * (3 Q₁²) * g₂)`! -/
theorem bridge6Scalar_art_0123 (k0 : Fin 4) {W : U1_x_TK.Opens} (hk0 : W ≤ rectOpen k0)
    (u0 : IsUnit (secRes sU1xTK hk0 (fRect k0 0)))
    (u1 : IsUnit (secRes sU1xTK hk0 (fRect k0 1)))
    (u4 : IsUnit (secRes sU1xTK hk0 (fRect k0 4)))
    (u5 : IsUnit (secRes sU1xTK hk0 (q5Rect k0))) :
    bridge6Scalar k0 hk0 (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) =
      secRes sU1xTK hk0 (ftRect k0 1) *
        (secRes sU1xTK hk0 (fRect k0 3) * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) *
        secRes sU1xTK hk0 (RRect k0) := by
  dsimp only [bridge6Scalar, artIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [bridge6_0154 (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 (q5Rect k0))
    (secRes sU1xTK hk0 (wuRect k0)) u0 u1 u4 u5]
  rfl

end SixOpenBridgeAndArtinianCover

end FptGysinBindChart
