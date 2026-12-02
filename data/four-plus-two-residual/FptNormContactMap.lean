import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Proposal.FptMonomials
import Proposal.FptSymbols
import Proposal.FptNormContactSeed

/-!
# Dominant Norm-Contact Map, Generic Smoothness, and Algebraic Geometry

This module is organized into two parts:

1. **General Algebraic & Graded-Cover Toolkit:**
   - `mvPolynomial_chain_rule` & `mvPolynomial_aeval_injective_of_jac_det_ne_zero`:
     elementary char-0 Jacobian criterion for injectivity of polynomial maps `F[X_0..X_{m-1}] → F[X_0..X_{n-1}]`.
   - `isAlgebraic_of_injective_mvPolynomial_hom`: elementary pigeonhole algebraicity over
     `Frac(range φ)` for any injective endomorphism `φ : F[X_0..X_{n-1}] → F[X_0..X_{n-1}]`.
   - `sylvester_degD_surj_of_seed`: universal seed-to-generic degree-`D` homogeneous ideal-membership
     lifting via a single nonvanishing polynomial minor `δ` (zero Nullstellensatz).
   - `CyclicGradRing K H`: explicit rank-3 free graded `K`-algebra `S ⊕ S·u ⊕ S·u²` (`u³ = -H`)
     with `GradedRing`, `Algebra.FiniteType K`, `μ₃`-automorphism `omegaAut`, `μ₂`-automorphism
     `sigmaAut`, and exact `μ₃` eigenspace projections.

2. **`four-plus-two-residual` Dominant Map, Generic Smoothness, and Smooth Open `R₁`:**
   - `zeta3K : K` (primitive 3rd root of unity in `K = FptSymbols.GenericField`).
   - `psiPoly_eq_sum_E44`, `map_universalH_psiPullback`, `pderiv_psiCoordPoly_eq_psiJac`.
   - `psiPullback_injective`, `psiPullbackExt_injective`, integral-domain base `R₀ = S_Ψ⁻¹ ℂ[z] ⊆ L_Γ`,
     transcendence of `t_param = z_43` over `K`, and `FiniteDimensional K(t) L_Γ`.
   - `genericH_deg65_homog_mem` (smoothness of universal `H_t` over `K`), `delta_jac`, `delta_C0`,
     `delta_Art`, Dedekind integral closures `O_0`, `O_inf` over `K[t]` / `K[t⁻¹]`, explicit
     principal open ring `R₁ = O_0[1/s] = R₀[1/s]` with `Ω¹_{R₁/K} ≃ₗ[R₁] R₁ · dt`, and exact
     polynomial kernel vector `v_poly` / `test_poly`.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

/-! ## Section 1: General Algebraic & Graded-Cover Toolkit -/

section GeneralAlgebra

private theorem mv_coeff_sum {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (m : σ →₀ ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-- Multivariate chain rule for `MvPolynomial.aeval` and `MvPolynomial.pderiv`. -/
theorem mvPolynomial_chain_rule {R : Type*} [CommRing R] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin m) R) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g P) =
      ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i P) * MvPolynomial.pderiv j (g i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k ih =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, ih,
      MvPolynomial.pderiv_X, Pi.single_apply, map_add]
    rw [Finset.mul_sum]
    have hsingle : ∑ i : Fin m, (MvPolynomial.aeval g p *
        MvPolynomial.aeval g (if i = k then (1 : MvPolynomial (Fin m) R) else 0)) *
        MvPolynomial.pderiv j (g i) =
      MvPolynomial.aeval g p * MvPolynomial.pderiv j (g k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, map_one, mul_one]; ring
    · have hki : k ≠ i := Ne.symm hik
      simp only [hik, hki, ↓reduceIte, map_zero, mul_zero]; ring

private theorem pderiv_totalDegree_lt {F : Type*} [Field F] {m : ℕ}
    {P : MvPolynomial (Fin m) F} {i : Fin m} (hne : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hsup : (MvPolynomial.pderiv i P).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hne
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
    obtain ⟨s, hs⟩ := hsup
    have hc : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_pderiv] at hc
    have hp : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h => by simp [h] at hc
    have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hp
    have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
      Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hmem
    have hpos : 0 < (s + Finsupp.single i 1).sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    exact Nat.lt_of_lt_of_le hpos hle)]
  intro s hs
  have hc : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hc
  have hp : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h => by simp [h] at hc
  have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hp
  have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private theorem exists_pderiv_ne_zero_of_totalDegree_pos {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {P : MvPolynomial (Fin m) F} (hpos : 0 < P.totalDegree) :
    ∃ i : Fin m, MvPolynomial.pderiv i P ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∀ s ∈ P.support, s.sum (fun _ e => e) = 0 := by
    intro s hs
    have hcs : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hzero : ∀ i : Fin m, s i = 0 := by
      intro i
      by_contra hsi
      have h1 : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hsi
      let t : Fin m →₀ ℕ := s - Finsupp.single i 1
      have hts : t + Finsupp.single i 1 = s := by
        ext j
        change s j - Finsupp.single i 1 j + Finsupp.single i 1 j = s j
        by_cases hji : i = j
        · subst hji; simp [Nat.sub_add_cancel h1]
        · simp [hji]
      have hcoeff := congrArg (fun q : MvPolynomial (Fin m) F => q.coeff t) (hall i)
      rw [MvPolynomial.coeff_pderiv, hts, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      have hti : (t i : F) + 1 = (s i : F) := by
        have hti' : t i + 1 = s i := by
          have := congrFun (congrArg DFunLike.coe hts) i
          simpa [Finsupp.single_apply] using this
        exact_mod_cast hti'
      rw [hti] at hcoeff
      have hsiF : (s i : F) ≠ 0 := Nat.cast_ne_zero.mpr hsi
      exact hcs (mul_left_cancel₀ hsiF (by rw [mul_comm, hcoeff, mul_zero]))
    have hs0 : s = 0 := by ext i; exact hzero i
    subst hs0; simp
  have htd0 : P.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    exact le_antisymm (Finset.sup_le fun s hs => le_of_eq (h0 s hs)) (Nat.zero_le _)
  omega

/-- Elementary char-0 Jacobian injectivity criterion: if the `m × m` Jacobian submatrix
`(∂_{piv j} g_i)` has nonzero determinant at some point `x₀ : Fin n → F`, then
`aeval g : F[X_0..X_{m-1}] →ₐ[F] F[X_0..X_{n-1}]` is injective. -/
theorem mvPolynomial_aeval_injective_of_jac_det_ne_zero {F : Type*} [Field F] [CharZero F]
    {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) F)
    (piv : Fin m → Fin n) (x₀ : Fin n → F)
    (hdet : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (piv j) (g i))).det ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := F) g) := by
  let J : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) F) :=
    Matrix.of fun i j => MvPolynomial.pderiv (piv j) (g i)
  have hdet_poly : J.det ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval x₀) h0
    rw [map_zero] at hev
    have hmap : MvPolynomial.eval x₀ J.det =
        ((MvPolynomial.eval x₀).mapMatrix J).det :=
      RingHom.map_det (MvPolynomial.eval x₀) J
    rw [hmap] at hev
    exact hdet hev
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  classical
  have hex : ∃ d : ℕ, ∃ Q : MvPolynomial (Fin m) F,
      Q ≠ 0 ∧ MvPolynomial.aeval g Q = 0 ∧ Q.totalDegree = d :=
    ⟨P.totalDegree, P, hPne, hP, rfl⟩
  let dmin := Nat.find hex
  obtain ⟨Q, hQne, hQ0, hQdeg⟩ := Nat.find_spec hex
  by_cases hd0 : dmin = 0
  · have hQt0 : Q.totalDegree = 0 := hQdeg.trans hd0
    have hQc : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQt0
    rw [hQc, MvPolynomial.aeval_C] at hQ0
    have hc0 : Q.coeff 0 = 0 := MvPolynomial.C_injective _ _ (hQ0.trans (map_zero _).symm)
    exact hQne (by rw [hQc, hc0, map_zero])
  · have hpos : 0 < Q.totalDegree := by omega
    obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_totalDegree_pos hpos
    let v : Fin m → MvPolynomial (Fin n) F := fun i => MvPolynomial.aeval g (MvPolynomial.pderiv i Q)
    have hJTv : J.transpose.mulVec v = 0 := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, J,
        Matrix.of_apply, v]
      have hcr := mvPolynomial_chain_rule g Q (piv j)
      rw [hQ0, map_zero] at hcr
      calc
        ∑ i : Fin m, MvPolynomial.pderiv (piv j) (g i) * MvPolynomial.aeval g (MvPolynomial.pderiv i Q)
          = ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i Q) * MvPolynomial.pderiv (piv j) (g i) :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := hcr.symm
    have hadj := congrArg (fun u => J.transpose.adjugate.mulVec u) hJTv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
    have hvi₀ : J.det * v i₀ = 0 := by
      have := congrFun hadj i₀
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    have hv0 : v i₀ = 0 := (mul_eq_zero.mp hvi₀).resolve_left hdet_poly
    have hlt : (MvPolynomial.pderiv i₀ Q).totalDegree < dmin := by
      dsimp only [dmin]; rw [← hQdeg]; exact pderiv_totalDegree_lt hi₀
    exact Nat.find_min hex hlt ⟨MvPolynomial.pderiv i₀ Q, hi₀, hv0, rfl⟩

/-- Elementary pigeonhole algebraicity: if `φ : F[X_0..X_{n-1}] →ₐ[F] F[X_0..X_{n-1}]` is
injective, then every `f ∈ F[X_0..X_{n-1}]` satisfies a nonzero polynomial over `range φ`. -/
theorem exists_nonzero_poly_relation_of_injective_mvPoly_end {F : Type*} [Field F] {n : ℕ}
    (φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F) (_hφ : Function.Injective φ)
    (f : MvPolynomial (Fin n) F) :
    ∃ (N : ℕ) (P : Fin (N + 1) → MvPolynomial (Fin n) F),
      (∃ k, P k ≠ 0) ∧ (∑ k : Fin (N + 1), φ (P k) * f ^ k.val) = 0 := by
  let D : ℕ := (Finset.univ.sup fun i : Fin n => (φ (MvPolynomial.X i)).totalDegree) + 1
  let d : ℕ := f.totalDegree + 1
  let B : ℕ := n * D + d + 1
  let N : ℕ := B ^ n
  let M : ℕ := N * (n * D + d)
  let Ix := (Fin n → Fin (N + 1)) × Fin (N + 1)
  let Targ := Fin n → Fin (M + 1)
  have hcard_lt : Fintype.card Targ < Fintype.card Ix := by
    simp only [Targ, Ix, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    have hBpos : 1 ≤ B := by omega
    have hNpos : 1 ≤ N := Nat.one_le_pow n B hBpos
    have hM1 : M + 1 ≤ N * B := by
      have : M + 1 = N * (n * D + d) + 1 := rfl
      have hle : 1 ≤ N := hNpos
      have hNB : N * B = N * (n * D + d) + N := by simp [B, mul_add]
      omega
    calc
      (M + 1) ^ n ≤ (N * B) ^ n := Nat.pow_le_pow_left hM1 n
      _ = N ^ n * B ^ n := mul_pow N B n
      _ = N ^ n * N := rfl
      _ = N ^ (n + 1) := (pow_succ N n).symm
      _ < (N + 1) ^ (n + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (Nat.succ_ne_zero n)
      _ = (N + 1) ^ n * (N + 1) := pow_succ (N + 1) n
  let monoOf : (Fin n → Fin (N + 1)) → MvPolynomial (Fin n) F :=
    fun α => ∏ i : Fin n, (MvPolynomial.X i) ^ (α i).val
  let img : Ix → MvPolynomial (Fin n) F := fun p => φ (monoOf p.1) * f ^ p.2.val
  have himg_deg : ∀ p : Ix, (img p).totalDegree ≤ M := by
    intro ⟨α, k⟩
    have hmono : (φ (monoOf α)).totalDegree ≤ n * (N * D) := by
      have hprod : φ (monoOf α) = ∏ i : Fin n, (φ (MvPolynomial.X i)) ^ (α i).val := by
        simp [monoOf, map_prod, map_pow]
      rw [hprod]
      calc
        (∏ i : Fin n, (φ (MvPolynomial.X i)) ^ (α i).val).totalDegree
          ≤ ∑ i : Fin n, ((φ (MvPolynomial.X i)) ^ (α i).val).totalDegree := by
            have hprod_deg : ∀ (s : Finset (Fin n)),
                (∏ i ∈ s, (φ (MvPolynomial.X i)) ^ (α i).val).totalDegree ≤
                  ∑ i ∈ s, ((φ (MvPolynomial.X i)) ^ (α i).val).totalDegree := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha]
                exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
            exact hprod_deg Finset.univ
        _ ≤ ∑ i : Fin n, (α i).val * (φ (MvPolynomial.X i)).totalDegree :=
            Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
        _ ≤ ∑ _i : Fin n, N * D := by
            refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt_succ (α i).isLt) ?_
            have hle : (φ (MvPolynomial.X i)).totalDegree ≤
                Finset.univ.sup (fun j : Fin n => (φ (MvPolynomial.X j)).totalDegree) :=
              Finset.le_sup (f := fun j : Fin n => (φ (MvPolynomial.X j)).totalDegree) (Finset.mem_univ i)
            omega
        _ = n * (N * D) := by simp
    have hfk : (f ^ k.val).totalDegree ≤ N * d := by
      calc
        (f ^ k.val).totalDegree ≤ k.val * f.totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ N * d := Nat.mul_le_mul (Nat.le_of_lt_succ k.isLt) (by omega)
    calc
      (img (α, k)).totalDegree ≤ (φ (monoOf α)).totalDegree + (f ^ k.val).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ n * (N * D) + N * d := Nat.add_le_add hmono hfk
      _ = M := by simp [M]; ring
  let L : (Ix → F) →ₗ[F] (Targ → F) :=
    { toFun := fun c β => (∑ p : Ix, c p • img p).coeff (Finsupp.equivFunOnFinite.symm fun i => (β i).val)
      map_add' := fun c₁ c₂ => by
        funext β
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply]
      map_smul' := fun r c => by
        funext β
        change (∑ p : Ix, (r * c p) • img p).coeff _ = r * (∑ p : Ix, c p • img p).coeff _
        have hsum : (∑ p : Ix, (r * c p) • img p) = r • ∑ p : Ix, c p • img p := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun p _ => mul_smul r (c p) (img p)
        rw [hsum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] }
  have hfin_lt : Module.finrank F (Targ → F) < Module.finrank F (Ix → F) := by
    simpa [Module.finrank_pi] using hcard_lt
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hcne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hLc : L c = 0 := LinearMap.mem_ker.mp hc_mem
  have hsum0 : (∑ p : Ix, c p • img p) = 0 := by
    ext e
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hbound : ∀ i : Fin n, e i ≤ M
    · let β : Targ := fun i => ⟨e i, Nat.lt_succ_of_le (hbound i)⟩
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (β i).val) = e := by
        ext i; simp [β]
      have h0 := congrFun hLc β
      simpa [L, heq] using h0
    · push Not at hbound
      obtain ⟨i, hi⟩ := hbound
      by_contra hne
      have hmem : e ∈ (∑ p : Ix, c p • img p).support := MvPolynomial.mem_support_iff.mpr hne
      have hdeg_e : e.sum (fun _ v => v) ≤ (∑ p : Ix, c p • img p).totalDegree :=
        Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ v => v) hmem
      have hsum_deg : (∑ p : Ix, c p • img p).totalDegree ≤ M := by
        have haux : ∀ s : Finset Ix, (∑ p ∈ s, c p • img p).totalDegree ≤ M := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact (MvPolynomial.totalDegree_add _ _).trans
              (max_le ((MvPolynomial.totalDegree_smul_le (c a) (img a)).trans (himg_deg a)) ih)
        exact haux Finset.univ
      have hei : e i ≤ e.sum (fun _ v => v) := by
        by_cases h0 : e i = 0
        · omega
        · exact Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
      omega
  let P : Fin (N + 1) → MvPolynomial (Fin n) F := fun k =>
    ∑ α : Fin n → Fin (N + 1), c (α, k) • monoOf α
  refine ⟨N, P, ?_, ?_⟩
  · have ⟨p0, hp0⟩ : ∃ p : Ix, c p ≠ 0 := Function.ne_iff.mp hcne
    refine ⟨p0.2, fun hPk0 => hp0 ?_⟩
    have hcoeff := congrArg (fun q : MvPolynomial (Fin n) F =>
      q.coeff (Finsupp.equivFunOnFinite.symm fun i => (p0.1 i).val)) hPk0
    dsimp only [P] at hcoeff
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mv_coeff_sum] at hcoeff
    have hmono_eq : ∀ α : Fin n → Fin (N + 1),
        monoOf α = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (α i).val) (1 : F) := by
      intro α
      simp only [monoOf, MvPolynomial.X_pow_eq_monomial]
      have hprod : ∀ (s : Finset (Fin n)),
          (∏ i ∈ s, MvPolynomial.monomial (Finsupp.single i (α i).val) (1 : F)) =
            MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (α i).val) (1 : F) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial, one_mul, Finset.sum_insert ha]
      rw [hprod Finset.univ]
      refine congrArg (fun m => MvPolynomial.monomial m (1 : F)) ?_
      ext j
      have hsumj : ∀ s : Finset (Fin n),
          (∑ i ∈ s, Finsupp.single i (α i).val) j = if j ∈ s then (α j).val else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · have haj : a ≠ j := Ne.symm hja
            simp [hja, haj]
      rw [hsumj Finset.univ]
      simp
    simp_rw [hmono_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single p0.1] at hcoeff
    · simpa using hcoeff
    · intro α _ hα
      have hneq : Finsupp.equivFunOnFinite.symm (fun i => (α i).val) ≠
          Finsupp.equivFunOnFinite.symm (fun i => (p0.1 i).val) := by
        intro heq
        apply hα; funext i; apply Fin.ext
        have := congrFun (congrArg DFunLike.coe heq) i
        simpa using this
      simp [hneq]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · calc
      ∑ k : Fin (N + 1), φ (P k) * f ^ k.val
        = ∑ k : Fin (N + 1), ∑ α : Fin n → Fin (N + 1), c (α, k) • img (α, k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [P, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, img]
      _ = ∑ p : Ix, c p • img p := by
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun p : Ix => c p • img p)).symm
      _ = 0 := hsum0

private abbrev ExpDeg (k : ℕ) := { e : Exp // e 0 + e 1 + e 2 + e 3 = k }

private instance (k : ℕ) : DecidableEq (ExpDeg k) := Classical.decEq _

private instance (k : ℕ) : Fintype (ExpDeg k) :=
  let emb : ExpDeg k ↪ (Fin 4 → Fin (k + 1)) :=
    ⟨fun e i => ⟨e.1 i, by have h := e.2; fin_cases i <;> dsimp at * <;> omega⟩,
     fun a b hab => by
      apply Subtype.ext; ext i
      simpa using congrArg Fin.val (congrFun hab i)⟩
  Fintype.ofInjective emb emb.injective

/-- Universal seed-to-generic Sylvester degree-`D` ideal membership lifting:
if homogeneous polynomials `g j ∈ (ℂ[z])[a,b,c,d]` of degrees `d j ≤ D` have the property that
at `z₀ : Fin n → ℂ` every degree-`D` monomial lies homogeneously in `∑ q_j g_j(z₀)`, then there
exists `δ ∈ ℂ[z]` with `eval z₀ δ ≠ 0` such that over ANY `CommRing B` with `θ : ℂ[z] →+* B`
mapping `δ` to a unit, every degree-`D` monomial in `B[a,b,c,d]` lies homogeneously in
`∑ q_j (map θ (g j))`. -/
theorem sylvester_degD_surj_of_seed {n r D : ℕ}
    (d : Fin r → ℕ) (hd : ∀ j, d j ≤ D)
    (g : Fin r → MvPolynomial (Fin 4) (MvPolynomial (Fin n) ℂ))
    (hg : ∀ j, (g j).IsHomogeneous (d j))
    (z₀ : Fin n → ℂ)
    (hseed : ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
      ∃ q : Fin r → MvPolynomial (Fin 4) ℂ,
        (∀ j, (q j).IsHomogeneous (D - d j)) ∧
        MvPolynomial.monomial e (1 : ℂ) =
          ∑ j : Fin r, q j * MvPolynomial.map (MvPolynomial.eval z₀) (g j)) :
    ∃ δ : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval z₀ δ ≠ 0 ∧
      ∀ {B : Type*} [CommRing B] (θ : MvPolynomial (Fin n) ℂ →+* B),
        IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
          ∃ q : Fin r → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (D - d j)) ∧
            MvPolynomial.monomial e (1 : B) =
              ∑ j : Fin r, q j * MvPolynomial.map θ (g j) := by
  let Col := Σ j : Fin r, ExpDeg (D - d j)
  let S : Matrix (ExpDeg D) Col (MvPolynomial (Fin n) ℂ) :=
    fun row col => (MvPolynomial.monomial col.2.1 1 * g col.1).coeff row.1
  let S0 : Matrix (ExpDeg D) Col ℂ := S.map (MvPolynomial.eval z₀)
  -- Express each standard basis vector `e : ExpDeg D` as `S0.mulVec (w e)` using `hseed`:
  have hcol_surj : ∀ row : ExpDeg D, ∃ w : Col → ℂ, S0.mulVec w = Pi.single row 1 := by
    intro row
    obtain ⟨q, hq_hom, hq_eq⟩ := hseed row.1 row.2
    refine ⟨fun col => (q col.1).coeff col.2.1, ?_⟩
    funext row'
    simp only [Matrix.mulVec, dotProduct, S0, Matrix.map_apply, Pi.single_apply]
    dsimp only [S]
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff row'.1) hq_eq
    rw [MvPolynomial.coeff_monomial, mv_coeff_sum] at hcoeff
    have hside : (∑ col : Col,
        (MvPolynomial.eval z₀) ((MvPolynomial.monomial col.2.1 1 * g col.1).coeff row'.1) *
          (q col.1).coeff col.2.1) =
        ∑ j : Fin r, (q j * MvPolynomial.map (MvPolynomial.eval z₀) (g j)).coeff row'.1 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hqj : q j = ∑ m : ExpDeg (D - d j), MvPolynomial.monomial m.1 ((q j).coeff m.1) := by
        ext e
        rw [mv_coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        by_cases he : e 0 + e 1 + e 2 + e 3 = D - d j
        · rw [Finset.sum_eq_single ⟨e, he⟩]
          · simp
          · intro b _ hb; simp [show b.1 ≠ e from fun h => hb (Subtype.ext h)]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · have h0 : (q j).coeff e = 0 := by
            by_contra hqne
            exact he (isHomogeneous_coeff_deg (hq_hom j) hqne)
          rw [h0]
          symm
          apply Finset.sum_eq_zero
          intro b _
          have hne : b.1 ≠ e := fun h => he (h ▸ b.2)
          simp [hne]
      conv_rhs => rw [hqj, Finset.sum_mul, mv_coeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsm : MvPolynomial.monomial m.1 ((q j).coeff m.1) =
          (q j).coeff m.1 • MvPolynomial.monomial m.1 (1 : ℂ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        ← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, RingHom.map_one, mul_comm]
    rw [hside, ← hcoeff]
    by_cases hrr : row' = row
    · subst hrr; simp
    · have hne : row.1 ≠ row'.1 := fun h => hrr (Subtype.ext h.symm)
      simp [hrr, hne]
  -- Extract a right inverse `W` of `S0`!
  choose wOf hwOf using hcol_surj
  let W : Matrix Col (ExpDeg D) ℂ := fun col row => wOf row col
  have hS0W : S0 * W = 1 := by
    ext r1 r2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := congrFun (hwOf r2) r1
    simpa [Matrix.mulVec, dotProduct, W, Pi.single_apply, eq_comm] using this
  -- Lift `W` to a constant matrix over `MvPolynomial (Fin n) ℂ`!
  let Wpoly : Matrix Col (ExpDeg D) (MvPolynomial (Fin n) ℂ) := W.map MvPolynomial.C
  let Mpoly : Matrix (ExpDeg D) (ExpDeg D) (MvPolynomial (Fin n) ℂ) := S * Wpoly
  let δ : MvPolynomial (Fin n) ℂ := Mpoly.det
  have hδ0 : MvPolynomial.eval z₀ δ ≠ 0 := by
    have hmap : MvPolynomial.eval z₀ Mpoly.det = ((MvPolynomial.eval z₀).mapMatrix Mpoly).det :=
      RingHom.map_det (MvPolynomial.eval z₀) Mpoly
    have hMeval : (MvPolynomial.eval z₀).mapMatrix Mpoly = 1 := by
      rw [← hS0W]
      ext r1 r2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.mul_apply, map_sum,
        map_mul, Wpoly, MvPolynomial.eval_C, S0]
    rw [show δ = Mpoly.det from rfl, hmap, hMeval, Matrix.det_one]
    exact one_ne_zero
  refine ⟨δ, hδ0, ?_⟩
  intro B _ θ hunit e he
  let SB : Matrix (ExpDeg D) Col B := S.map θ
  let WB : Matrix Col (ExpDeg D) B := Wpoly.map θ
  let MB : Matrix (ExpDeg D) (ExpDeg D) B := Mpoly.map θ
  have hMB_eq : MB = SB * WB := by
    ext r1 r2
    simp [MB, SB, WB, Mpoly, Matrix.mul_apply]
  have hMB_det : IsUnit MB.det := by
    have hdet : MB.det = θ δ := by
      change (θ.mapMatrix Mpoly).det = θ Mpoly.det
      exact (RingHom.map_det θ Mpoly).symm
    rw [hdet]; exact hunit
  let e' : ExpDeg D := ⟨e, he⟩
  -- `MB * MB⁻¹ = 1`, so `SB * (WB * MB⁻¹) = 1`!
  let invCol : Col → B := fun col => (WB * MB⁻¹) col e'
  refine ⟨fun j => ∑ m : ExpDeg (D - d j), MvPolynomial.monomial m.1 (invCol ⟨j, m⟩), ?_, ?_⟩
  · intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro m _
    apply MvPolynomial.isHomogeneous_monomial
    rw [exp_degree_eq]; exact m.2
  · ext m_exp
    rw [MvPolynomial.coeff_monomial, mv_coeff_sum]
    have hterm : ∀ j : Fin r,
        ((∑ m : ExpDeg (D - d j), MvPolynomial.monomial m.1 (invCol ⟨j, m⟩)) *
          MvPolynomial.map θ (g j)).coeff m_exp =
        ∑ m : ExpDeg (D - d j),
          invCol ⟨j, m⟩ * θ ((MvPolynomial.monomial m.1 1 * g j).coeff m_exp) := by
      intro j
      rw [Finset.sum_mul, mv_coeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsm : MvPolynomial.monomial m.1 (invCol ⟨j, m⟩) =
          invCol ⟨j, m⟩ • MvPolynomial.monomial m.1 (1 : B) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        ← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, θ.map_one]
    simp_rw [hterm]
    by_cases hmD : m_exp 0 + m_exp 1 + m_exp 2 + m_exp 3 = D
    · let m' : ExpDeg D := ⟨m_exp, hmD⟩
      have hprod : (∑ j : Fin r, ∑ m : ExpDeg (D - d j),
          invCol ⟨j, m⟩ * θ ((MvPolynomial.monomial m.1 1 * g j).coeff m_exp)) =
          (SB * (WB * MB⁻¹)) m' e' := by
        rw [Matrix.mul_apply, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        change invCol ⟨j, m⟩ * SB m' ⟨j, m⟩ = SB m' ⟨j, m⟩ * invCol ⟨j, m⟩
        exact mul_comm _ _
      rw [hprod, ← Matrix.mul_assoc, ← hMB_eq, Matrix.mul_nonsing_inv _ hMB_det, Matrix.one_apply]
      by_cases hme : m' = e'
      · have : e = m_exp := (congrArg Subtype.val hme).symm
        simp [hme, this]
      · have hne : e ≠ m_exp := fun h => hme (Subtype.ext h.symm)
        simp [hme, hne]
    · have hne : e ≠ m_exp := fun h => hmD (h ▸ he)
      simp only [hne, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro m _
      have hhom : (MvPolynomial.monomial m.1 (1 : MvPolynomial (Fin n) ℂ) * g j).IsHomogeneous D := by
        have hm1 : (MvPolynomial.monomial m.1 (1 : MvPolynomial (Fin n) ℂ)).IsHomogeneous (D - d j) := by
          apply MvPolynomial.isHomogeneous_monomial
          rw [exp_degree_eq]; exact m.2
        have hmul := hm1.mul (hg j)
        rwa [Nat.sub_add_cancel (hd j)] at hmul
      have hc0 : (MvPolynomial.monomial m.1 (1 : MvPolynomial (Fin n) ℂ) * g j).coeff m_exp = 0 := by
        by_contra hnz
        exact hmD (isHomogeneous_coeff_deg hhom hnz)
      rw [hc0, map_zero, mul_zero]

/-! ### Explicit Rank-3 Free Graded Ring `CyclicGradRing K H` (`u³ = -H`) -/

/-- Explicit rank-3 free graded `K`-algebra `S ⊕ S·u ⊕ S·u²` (`S = K[a,b,c,d]`, `u³ = -H`),
avoiding quotient boilerplate and making `μ₃` eigenspaces and deck trace literal projections. -/
@[ext]
structure CyclicGradRing (K : Type*) [CommRing K] (H : MvPolynomial (Fin 4) K) where
  p0 : MvPolynomial (Fin 4) K
  p1 : MvPolynomial (Fin 4) K
  p2 : MvPolynomial (Fin 4) K

namespace CyclicGradRing

variable {K : Type*} [CommRing K] {H : MvPolynomial (Fin 4) K}

instance : Zero (CyclicGradRing K H) := ⟨⟨0, 0, 0⟩⟩
instance : One (CyclicGradRing K H) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CyclicGradRing K H) := ⟨fun x y => ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2⟩⟩
instance : Neg (CyclicGradRing K H) := ⟨fun x => ⟨-x.p0, -x.p1, -x.p2⟩⟩
instance : Sub (CyclicGradRing K H) := ⟨fun x y => ⟨x.p0 - y.p0, x.p1 - y.p1, x.p2 - y.p2⟩⟩
instance : Mul (CyclicGradRing K H) :=
  ⟨fun x y =>
    ⟨x.p0 * y.p0 - H * (x.p1 * y.p2 + x.p2 * y.p1),
     x.p0 * y.p1 + x.p1 * y.p0 - H * (x.p2 * y.p2),
     x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0⟩⟩

@[simp] lemma zero_p0 : (0 : CyclicGradRing K H).p0 = 0 := rfl
@[simp] lemma zero_p1 : (0 : CyclicGradRing K H).p1 = 0 := rfl
@[simp] lemma zero_p2 : (0 : CyclicGradRing K H).p2 = 0 := rfl
@[simp] lemma one_p0 : (1 : CyclicGradRing K H).p0 = 1 := rfl
@[simp] lemma one_p1 : (1 : CyclicGradRing K H).p1 = 0 := rfl
@[simp] lemma one_p2 : (1 : CyclicGradRing K H).p2 = 0 := rfl
@[simp] lemma add_p0 (x y : CyclicGradRing K H) : (x + y).p0 = x.p0 + y.p0 := rfl
@[simp] lemma add_p1 (x y : CyclicGradRing K H) : (x + y).p1 = x.p1 + y.p1 := rfl
@[simp] lemma add_p2 (x y : CyclicGradRing K H) : (x + y).p2 = x.p2 + y.p2 := rfl
@[simp] lemma neg_p0 (x : CyclicGradRing K H) : (-x).p0 = -x.p0 := rfl
@[simp] lemma neg_p1 (x : CyclicGradRing K H) : (-x).p1 = -x.p1 := rfl
@[simp] lemma neg_p2 (x : CyclicGradRing K H) : (-x).p2 = -x.p2 := rfl
@[simp] lemma sub_p0 (x y : CyclicGradRing K H) : (x - y).p0 = x.p0 - y.p0 := rfl
@[simp] lemma sub_p1 (x y : CyclicGradRing K H) : (x - y).p1 = x.p1 - y.p1 := rfl
@[simp] lemma sub_p2 (x y : CyclicGradRing K H) : (x - y).p2 = x.p2 - y.p2 := rfl
@[simp] lemma mul_p0 (x y : CyclicGradRing K H) :
    (x * y).p0 = x.p0 * y.p0 - H * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
@[simp] lemma mul_p1 (x y : CyclicGradRing K H) :
    (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - H * (x.p2 * y.p2) := rfl
@[simp] lemma mul_p2 (x y : CyclicGradRing K H) :
    (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl

instance : CommRing (CyclicGradRing K H) where
  add_assoc a b c := by apply CyclicGradRing.ext <;> simp [add_assoc]
  zero_add a := by apply CyclicGradRing.ext <;> simp
  add_zero a := by apply CyclicGradRing.ext <;> simp
  add_comm a b := by apply CyclicGradRing.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply CyclicGradRing.ext <;> simp
  sub_eq_add_neg a b := by apply CyclicGradRing.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)
  one_mul a := by apply CyclicGradRing.ext <;> simp
  mul_one a := by apply CyclicGradRing.ext <;> simp
  left_distrib a b c := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  right_distrib a b c := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  zero_mul a := by apply CyclicGradRing.ext <;> simp
  mul_zero a := by apply CyclicGradRing.ext <;> simp
  mul_comm a b := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)

/-- Canonical inclusion `K[a,b,c,d] →+* CyclicGradRing K H`. -/
def ofBase : MvPolynomial (Fin 4) K →+* CyclicGradRing K H where
  toFun p := ⟨p, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by apply CyclicGradRing.ext <;> simp
  map_zero' := rfl
  map_add' p q := by apply CyclicGradRing.ext <;> simp

/-- The degree-2 cyclic generator `u = (0, 1, 0)` satisfying `u³ = -ofBase H`. -/
def uGen : CyclicGradRing K H := ⟨0, 1, 0⟩

theorem uGen_cube : (uGen (K := K) (H := H)) ^ 3 = -ofBase H := by
  apply CyclicGradRing.ext <;> simp [pow_succ, uGen, ofBase]

instance : Algebra K (CyclicGradRing K H) where
  algebraMap := ofBase.comp MvPolynomial.C
  smul c x := ⟨c • x.p0, c • x.p1, c • x.p2⟩
  commutes' c x := by
    apply CyclicGradRing.ext <;> (dsimp [ofBase]; ring)
  smul_def' c x := by
    apply CyclicGradRing.ext
    · change c • x.p0 = MvPolynomial.C c * x.p0 - H * (0 * x.p2 + 0 * x.p1)
      simp [MvPolynomial.smul_eq_C_mul]
    · change c • x.p1 = MvPolynomial.C c * x.p1 + 0 * x.p0 - H * (0 * x.p2)
      simp [MvPolynomial.smul_eq_C_mul]
    · change c • x.p2 = MvPolynomial.C c * x.p2 + 0 * x.p1 + 0 * x.p0
      simp [MvPolynomial.smul_eq_C_mul]

@[simp] lemma smul_p0 (c : K) (x : CyclicGradRing K H) : (c • x).p0 = c • x.p0 := rfl
@[simp] lemma smul_p1 (c : K) (x : CyclicGradRing K H) : (c • x).p1 = c • x.p1 := rfl
@[simp] lemma smul_p2 (c : K) (x : CyclicGradRing K H) : (c • x).p2 = c • x.p2 := rfl
@[simp] lemma algebraMap_p0 (c : K) : (algebraMap K (CyclicGradRing K H) c).p0 = MvPolynomial.C c := rfl
@[simp] lemma algebraMap_p1 (c : K) : (algebraMap K (CyclicGradRing K H) c).p1 = 0 := rfl
@[simp] lemma algebraMap_p2 (c : K) : (algebraMap K (CyclicGradRing K H) c).p2 = 0 := rfl

/-- Degree-`n` graded piece of `CyclicGradRing K H` (`deg(x_i) = 1`, `deg(u) = 2`). -/
def grade (K : Type*) [CommRing K] (H : MvPolynomial (Fin 4) K) (n : ℕ) :
    Submodule K (CyclicGradRing K H) where
  carrier := { x | x.p0.IsHomogeneous n ∧
      (if 2 ≤ n then x.p1.IsHomogeneous (n - 2) else x.p1 = 0) ∧
      (if 4 ≤ n then x.p2.IsHomogeneous (n - 4) else x.p2 = 0) }
  zero_mem' := by
    refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
    · split_ifs
      · exact MvPolynomial.isHomogeneous_zero _ _ _
      · rfl
    · split_ifs
      · exact MvPolynomial.isHomogeneous_zero _ _ _
      · rfl
  add_mem' := by
    rintro x y ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩
    refine ⟨hx0.add hy0, ?_, ?_⟩
    · split_ifs at hx1 hy1 ⊢
      · exact hx1.add hy1
      · simp [hx1, hy1]
    · split_ifs at hx2 hy2 ⊢
      · exact hx2.add hy2
      · simp [hx2, hy2]
  smul_mem' := by
    rintro c x ⟨hx0, hx1, hx2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [smul_p0, smul_eq_C_mul]; simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hx0
    · split_ifs at hx1 ⊢
      · rw [smul_p1, smul_eq_C_mul]; simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hx1
      · rw [smul_p1, hx1, smul_zero]
    · split_ifs at hx2 ⊢
      · rw [smul_p2, smul_eq_C_mul]; simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hx2
      · rw [smul_p2, hx2, smul_zero]

/-- Componentwise degree-`n` homogeneous projection on `CyclicGradRing K H`. -/
def gradeProj (n : ℕ) (x : CyclicGradRing K H) : grade K H n :=
  ⟨⟨MvPolynomial.homogeneousComponent n x.p0,
    if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) x.p1 else 0,
    if 4 ≤ n then MvPolynomial.homogeneousComponent (n - 4) x.p2 else 0⟩,
   ⟨MvPolynomial.homogeneousComponent_isHomogeneous n x.p0,
    by
      dsimp only
      by_cases h2 : 2 ≤ n
      · simp only [h2, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
      · simp only [h2, ↓reduceIte],
    by
      dsimp only
      by_cases h4 : 4 ≤ n
      · simp only [h4, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
      · simp only [h4, ↓reduceIte]⟩⟩

private theorem homogeneousComponent_eq_zero_of_gt {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 4) R) {n : ℕ} (hn : p.totalDegree < n) :
    MvPolynomial.homogeneousComponent n p = 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with he
  · by_contra hne
    have hmem : e ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : e.sum (fun _ v => v) ≤ p.totalDegree :=
      Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t.sum fun _ v => v) hmem
    have hdeg : e.degree = e.sum (fun _ v => v) := by
      rw [exp_degree_eq, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    omega
  · rfl

private theorem homogeneousComponent_eq_self_of_isHomogeneous {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 4) R} {k : ℕ} (hp : p.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent k p = p := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with he
  · rfl
  · by_contra hne
    exact he (by rw [exp_degree_eq]; exact isHomogeneous_coeff_deg hp (Ne.symm hne))

private theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 4) R} {k n : ℕ} (hp : p.IsHomogeneous k) (hkn : k ≠ n) :
    MvPolynomial.homogeneousComponent n p = 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with he
  · by_contra hne
    have hk := isHomogeneous_coeff_deg hp hne
    rw [exp_degree_eq] at he
    omega
  · rfl

private theorem directSum_finset_sum_apply {ι : Type*} {β : ℕ → Type*} [∀ n, AddCommMonoid (β n)]
    (s : Finset ι) (f : ι → DirectSum ℕ β) (n : ℕ) :
    (∑ m ∈ s, f m) n = ∑ m ∈ s, f m n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

/-- `GradedRing` instance on `CyclicGradRing K H` whenever `H` is homogeneous of degree `6`. -/
@[instance_reducible]
def gradedRing (hH : H.IsHomogeneous 6) : GradedRing (grade K H) where
  one_mem := by
    refine ⟨by simpa using MvPolynomial.isHomogeneous_C (Fin 4) (1 : K), by simp, by simp⟩
  mul_mem := by
    intro i j x y ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩
    refine ⟨?_, ?_, ?_⟩
    · have h00 : (x.p0 * y.p0).IsHomogeneous (i + j) := hx0.mul hy0
      have h12 : (H * (x.p1 * y.p2)).IsHomogeneous (i + j) := by
        by_cases hi : 2 ≤ i
        · by_cases hj : 4 ≤ j
          · simp only [hi, hj, ↓reduceIte] at hx1 hy2
            have hmul := hH.mul (hx1.mul hy2)
            rwa [show 6 + (i - 2 + (j - 4)) = i + j by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy2
            rw [hy2, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · simp only [hi, ↓reduceIte] at hx1
          rw [hx1, zero_mul, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      have h21 : (H * (x.p2 * y.p1)).IsHomogeneous (i + j) := by
        by_cases hi : 4 ≤ i
        · by_cases hj : 2 ≤ j
          · simp only [hi, hj, ↓reduceIte] at hx2 hy1
            have hmul := hH.mul (hx2.mul hy1)
            rwa [show 6 + (i - 4 + (j - 2)) = i + j by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy1
            rw [hy1, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · simp only [hi, ↓reduceIte] at hx2
          rw [hx2, zero_mul, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      rw [mul_p0, mul_add]
      exact h00.sub (h12.add h21)
    · split_ifs with hij
      · have h01 : (x.p0 * y.p1).IsHomogeneous (i + j - 2) := by
          by_cases hj : 2 ≤ j
          · simp only [hj, ↓reduceIte] at hy1
            have hmul := hx0.mul hy1
            rwa [show i + (j - 2) = i + j - 2 by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy1
            rw [hy1, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h10 : (x.p1 * y.p0).IsHomogeneous (i + j - 2) := by
          by_cases hi : 2 ≤ i
          · simp only [hi, ↓reduceIte] at hx1
            have hmul := hx1.mul hy0
            rwa [show i - 2 + j = i + j - 2 by omega] at hmul
          · simp only [hi, ↓reduceIte] at hx1
            rw [hx1, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h22 : (H * (x.p2 * y.p2)).IsHomogeneous (i + j - 2) := by
          by_cases hi : 4 ≤ i
          · by_cases hj : 4 ≤ j
            · simp only [hi, hj, ↓reduceIte] at hx2 hy2
              have hmul := hH.mul (hx2.mul hy2)
              rwa [show 6 + (i - 4 + (j - 4)) = i + j - 2 by omega] at hmul
            · simp only [hj, ↓reduceIte] at hy2
              rw [hy2, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
          · simp only [hi, ↓reduceIte] at hx2
            rw [hx2, zero_mul, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        exact (h01.add h10).sub h22
      · have hi2 : ¬ (2 ≤ i) := by omega
        have hj2 : ¬ (2 ≤ j) := by omega
        have hi4 : ¬ (4 ≤ i) := by omega
        simp only [hi2, hj2, hi4, ↓reduceIte] at hx1 hy1 hx2
        simp [hx1, hy1, hx2]
    · split_ifs with hij
      · have h02 : (x.p0 * y.p2).IsHomogeneous (i + j - 4) := by
          by_cases hj : 4 ≤ j
          · simp only [hj, ↓reduceIte] at hy2
            have hmul := hx0.mul hy2
            rwa [show i + (j - 4) = i + j - 4 by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy2
            rw [hy2, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h11 : (x.p1 * y.p1).IsHomogeneous (i + j - 4) := by
          by_cases hi : 2 ≤ i
          · by_cases hj : 2 ≤ j
            · simp only [hi, hj, ↓reduceIte] at hx1 hy1
              have hmul := hx1.mul hy1
              rwa [show i - 2 + (j - 2) = i + j - 4 by omega] at hmul
            · simp only [hj, ↓reduceIte] at hy1
              rw [hy1, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
          · simp only [hi, ↓reduceIte] at hx1
            rw [hx1, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h20 : (x.p2 * y.p0).IsHomogeneous (i + j - 4) := by
          by_cases hi : 4 ≤ i
          · simp only [hi, ↓reduceIte] at hx2
            have hmul := hx2.mul hy0
            rwa [show i - 4 + j = i + j - 4 by omega] at hmul
          · simp only [hi, ↓reduceIte] at hx2
            rw [hx2, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
        exact (h02.add h11).add h20
      · have hi4 : ¬ (4 ≤ i) := by omega
        have hj4 : ¬ (4 ≤ j) := by omega
        simp only [hi4, hj4, ↓reduceIte] at hx2 hy2
        have h11 : x.p1 * y.p1 = 0 := by
          by_cases hi2 : 2 ≤ i
          · have hj2 : ¬ (2 ≤ j) := by omega
            simp only [hj2, ↓reduceIte] at hy1; simp [hy1]
          · simp only [hi2, ↓reduceIte] at hx1; simp [hx1]
        simp [hx2, hy2, h11]
  decompose' x :=
    ∑ n ∈ Finset.range (max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1),
      DirectSum.of (fun n => grade K H n) n (gradeProj n x)
  left_inv x := by
    let N := max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1
    change DirectSum.coeAddMonoidHom (grade K H)
      (∑ n ∈ Finset.range N, DirectSum.of (fun n => grade K H n) n (gradeProj n x)) = x
    rw [map_sum]
    have hterm : ∀ n, DirectSum.coeAddMonoidHom (grade K H)
        (DirectSum.of (fun n => grade K H n) n (gradeProj n x)) = (gradeProj n x).1 :=
      fun n => DirectSum.coeAddMonoidHom_of (grade K H) n (gradeProj n x)
    simp_rw [hterm]
    have hp0 : (∑ n ∈ Finset.range N, (gradeProj n x).1).p0 = x.p0 := by
      have hmap : ∀ s : Finset ℕ, (∑ n ∈ s, (gradeProj n x).1).p0 =
          ∑ n ∈ s, MvPolynomial.homogeneousComponent n x.p0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_p0, ih]; rfl
      rw [hmap]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent x.p0]
      symm
      refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr ?_) (fun n _ hn => ?_)
      · rw [Finset.mem_range] at hn; omega
      · rw [Finset.mem_range] at hn
        exact homogeneousComponent_eq_zero_of_gt x.p0 (by omega)
    have hp1 : (∑ n ∈ Finset.range N, (gradeProj n x).1).p1 = x.p1 := by
      have hmap : ∀ s : Finset ℕ, (∑ n ∈ s, (gradeProj n x).1).p1 =
          ∑ n ∈ s, if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) x.p1 else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_p1, ih]; rfl
      rw [hmap]
      have hsum : ∑ n ∈ Finset.range N, (if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) x.p1 else 0) =
          ∑ k ∈ Finset.range (N - 2), MvPolynomial.homogeneousComponent k x.p1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
        · intro k hk
          refine ⟨k + 2, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro _ _; rfl
      rw [hsum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent x.p1]
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr ?_) (fun k _ hk => ?_)
      · rw [Finset.mem_range] at hk; omega
      · rw [Finset.mem_range] at hk
        exact homogeneousComponent_eq_zero_of_gt x.p1 (by omega)
    have hp2 : (∑ n ∈ Finset.range N, (gradeProj n x).1).p2 = x.p2 := by
      have hmap : ∀ s : Finset ℕ, (∑ n ∈ s, (gradeProj n x).1).p2 =
          ∑ n ∈ s, if 4 ≤ n then MvPolynomial.homogeneousComponent (n - 4) x.p2 else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_p2, ih]; rfl
      rw [hmap]
      have hsum : ∑ n ∈ Finset.range N, (if 4 ≤ n then MvPolynomial.homogeneousComponent (n - 4) x.p2 else 0) =
          ∑ k ∈ Finset.range (N - 4), MvPolynomial.homogeneousComponent k x.p2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun n _ => n - 4) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
        · intro k hk
          refine ⟨k + 4, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro _ _; rfl
      rw [hsum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent x.p2]
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr ?_) (fun k _ hk => ?_)
      · rw [Finset.mem_range] at hk; omega
      · rw [Finset.mem_range] at hk
        exact homogeneousComponent_eq_zero_of_gt x.p2 (by omega)
    exact CyclicGradRing.ext hp0 hp1 hp2
  right_inv d := by
    have hproj_mem : ∀ (k n : ℕ) (y : grade K H k),
        gradeProj n y.1 = if h : k = n then h ▸ y else 0 := by
      intro k n ⟨y, hy0, hy1, hy2⟩
      by_cases hkn : k = n
      · subst hkn
        simp only [↓reduceDIte]
        apply Subtype.ext; apply CyclicGradRing.ext
        · exact homogeneousComponent_eq_self_of_isHomogeneous hy0
        · dsimp [gradeProj]
          by_cases hk2 : 2 ≤ k
          · simp only [hk2, ↓reduceIte] at hy1 ⊢
            exact homogeneousComponent_eq_self_of_isHomogeneous hy1
          · simp only [hk2, ↓reduceIte] at hy1 ⊢; exact hy1.symm
        · dsimp [gradeProj]
          by_cases hk4 : 4 ≤ k
          · simp only [hk4, ↓reduceIte] at hy2 ⊢
            exact homogeneousComponent_eq_self_of_isHomogeneous hy2
          · simp only [hk4, ↓reduceIte] at hy2 ⊢; exact hy2.symm
      · simp only [hkn, ↓reduceDIte]
        apply Subtype.ext; apply CyclicGradRing.ext
        · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hy0 hkn
        · dsimp [gradeProj]
          by_cases hn2 : 2 ≤ n
          · simp only [hn2, ↓reduceIte]
            by_cases hk2 : 2 ≤ k
            · simp only [hk2, ↓reduceIte] at hy1
              exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hy1 (by omega)
            · simp only [hk2, ↓reduceIte] at hy1; simp [hy1]
          · simp only [hn2, ↓reduceIte]
        · dsimp [gradeProj]
          by_cases hn4 : 4 ≤ n
          · simp only [hn4, ↓reduceIte]
            by_cases hk4 : 4 ≤ k
            · simp only [hk4, ↓reduceIte] at hy2
              exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hy2 (by omega)
            · simp only [hk4, ↓reduceIte] at hy2; simp [hy2]
          · simp only [hn4, ↓reduceIte]
    have hproj_sum : ∀ (x : CyclicGradRing K H) (n : ℕ),
        (∑ m ∈ Finset.range (max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1),
          DirectSum.of (fun m => grade K H m) m (gradeProj m x)) n = gradeProj n x := by
      intro x n
      rw [directSum_finset_sum_apply]
      by_cases hn : n < max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1
      · rw [Finset.sum_eq_single n]
        · exact DirectSum.of_eq_same _ _
        · intro m _ hmn; exact DirectSum.of_eq_of_ne _ _ _ hmn.symm
        · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
      · have hz : gradeProj n x = 0 := by
          apply Subtype.ext; apply CyclicGradRing.ext
          · exact homogeneousComponent_eq_zero_of_gt x.p0 (by omega)
          · dsimp [gradeProj]
            by_cases hn2 : 2 ≤ n
            · simp only [hn2, ↓reduceIte]; exact homogeneousComponent_eq_zero_of_gt x.p1 (by omega)
            · simp only [hn2, ↓reduceIte]
          · dsimp [gradeProj]
            by_cases hn4 : 4 ≤ n
            · simp only [hn4, ↓reduceIte]; exact homogeneousComponent_eq_zero_of_gt x.p2 (by omega)
            · simp only [hn4, ↓reduceIte]
        rw [hz]
        apply Finset.sum_eq_zero
        intro m hm
        rw [Finset.mem_range] at hm
        exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    apply DirectSum.ext
    intro n
    change (∑ m ∈ Finset.range _, DirectSum.of (fun m => grade K H m) m (gradeProj m _)) n = d n
    rw [hproj_sum]
    induction d using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, DirectSum.zero_apply]
      apply Subtype.ext; apply CyclicGradRing.ext <;> simp [gradeProj]
    | of k y =>
      rw [DirectSum.coeAddMonoidHom_of, hproj_mem]
      by_cases hkn : k = n
      · subst hkn; simp [DirectSum.of_eq_same]
      · simp only [hkn, ↓reduceDIte]
        exact (DirectSum.of_eq_of_ne (β := fun i => grade K H i) k n y (Ne.symm hkn)).symm
    | add a b ha hb =>
      have hadd : gradeProj n (DirectSum.coeAddMonoidHom (grade K H) (a + b)) =
          gradeProj n (DirectSum.coeAddMonoidHom (grade K H) a) +
          gradeProj n (DirectSum.coeAddMonoidHom (grade K H) b) := by
        apply Subtype.ext; apply CyclicGradRing.ext
        · simp [gradeProj, map_add]
        · dsimp [gradeProj]; split_ifs <;> simp [map_add]
        · dsimp [gradeProj]; split_ifs <;> simp [map_add]
      rw [hadd, ha, hb]; rfl

/-- `μ₃`-automorphism `u ↦ ζ₃ · u` on `CyclicGradRing K H`. -/
def omegaAut (ζ : K) (hζ : ζ ^ 3 = 1) : CyclicGradRing K H ≃ₐ[K] CyclicGradRing K H where
  toFun x := ⟨x.p0, ζ • x.p1, (ζ ^ 2) • x.p2⟩
  invFun x := ⟨x.p0, (ζ ^ 2) • x.p1, ζ • x.p2⟩
  left_inv x := by
    have h1 : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ]
    have h2 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
    apply CyclicGradRing.ext
    · rfl
    · simp only [smul_smul, h1, one_smul]
    · simp only [smul_smul, h2, one_smul]
  right_inv x := by
    have h1 : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ]
    have h2 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
    apply CyclicGradRing.ext
    · rfl
    · simp only [smul_smul, h2, one_smul]
    · simp only [smul_smul, h1, one_smul]
  map_add' x y := by apply CyclicGradRing.ext <;> simp [smul_add]
  map_mul' x y := by
    have h1 : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ]
    have h2 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
    have hζ4 : ζ ^ 2 * ζ ^ 2 = ζ := by
      calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [hζ, one_mul]
    apply CyclicGradRing.ext
    · simp only [mul_p0, mul_smul_comm, smul_mul_assoc, smul_smul, h1, h2, one_smul]
    · simp only [mul_p1, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hζ4]
    · simp only [mul_p2, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, sq]
  commutes' c := by apply CyclicGradRing.ext <;> simp

/-- `μ₂`-involution `(a, b, c, d) ↦ (a, b, -c, -d)` on `K[a,b,c,d]`. -/
def sigmaPoly (K : Type*) [CommRing K] : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K where
  toFun := MvPolynomial.aeval (fun i : Fin 4 =>
      if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
  invFun := MvPolynomial.aeval (fun i : Fin 4 =>
      if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
  left_inv := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, ih]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg]
  right_inv := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, ih]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg]
  map_add' := map_add _
  map_mul' := map_mul _
  commutes' := MvPolynomial.aeval_C _

/-- `μ₂`-automorphism on `CyclicGradRing K H` when `H` is `σ`-even. -/
def sigmaAut (hH : sigmaPoly K H = H) : CyclicGradRing K H ≃ₐ[K] CyclicGradRing K H where
  toFun x := ⟨sigmaPoly K x.p0, sigmaPoly K x.p1, sigmaPoly K x.p2⟩
  invFun x := ⟨sigmaPoly K x.p0, sigmaPoly K x.p1, sigmaPoly K x.p2⟩
  left_inv x := by apply CyclicGradRing.ext <;> exact (sigmaPoly K).left_inv _
  right_inv x := by apply CyclicGradRing.ext <;> exact (sigmaPoly K).right_inv _
  map_add' x y := by apply CyclicGradRing.ext <;> simp [map_add]
  map_mul' x y := by apply CyclicGradRing.ext <;> simp [map_sub, map_add, map_mul, hH]
  commutes' c := by
    apply CyclicGradRing.ext
    · exact (sigmaPoly K).commutes c
    · exact map_zero (sigmaPoly K)
    · exact map_zero (sigmaPoly K)

end CyclicGradRing

end GeneralAlgebra

/-! ## Section 2: `four-plus-two-residual` Dominant Map & Generic Fiber Field `L_Γ / K` -/

section DominantMap

/-- Primitive 3rd root of unity `ω₃ = (-1 + i√3)/2 ∈ ℂ` (purely algebraic!). -/
def omega3C : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

theorem omega3C_sq_add_add_one : omega3C ^ 2 + omega3C + 1 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega3C, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith [hsq]
  · simp only [omega3C, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

theorem omega3C_cube : omega3C ^ 3 = 1 := by
  have h := omega3C_sq_add_add_one
  linear_combination (omega3C - 1) * h

theorem omega3C_ne_one : omega3C ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [omega3C, Complex.one_re] at hre
  norm_num at hre

/-- Base generic function field `K = Frac(ℂ[t_0, ..., t_43])`. -/
abbrev K := FptSymbols.GenericField

/-- Primitive 3rd root of unity in `K`. -/
def zeta3K : K := algebraMap ℂ K omega3C

theorem zeta3K_sq_add_add_one : zeta3K ^ 2 + zeta3K + 1 = 0 := by
  simp only [zeta3K, ← map_pow, ← map_add, ← map_one (algebraMap ℂ K),
    omega3C_sq_add_add_one, map_zero]

theorem zeta3K_cube : zeta3K ^ 3 = 1 := by
  simp only [zeta3K, ← map_pow, omega3C_cube, map_one]

theorem zeta3K_ne_one : zeta3K ≠ 1 := by
  intro h
  have hinj : Function.Injective (algebraMap ℂ K) := RingHom.injective (algebraMap ℂ K)
  exact omega3C_ne_one (hinj (h.trans (map_one _).symm))

/-- 45-variable polynomial ring `ℂ[z_0, ..., z_44]`. -/
abbrev ZPoly := MvPolynomial (Fin 45) ℂ

/-- Function field `L_Γ = ℂ(z_0, ..., z_44)` of the generic norm-contact fiber. -/
abbrev LGamma := FractionRing ZPoly

/-- Coordinate variables `z_j = X j ∈ ℂ[z_0, ..., z_44]`. -/
def zVars : Fin 45 → ZPoly := MvPolynomial.X

/-- Seed evaluation `ℂ[z_0, ..., z_44] →+* ℂ` at `seedZ`. -/
def evalSeedZ : ZPoly →+* ℂ := MvPolynomial.eval (fun j => (seedZ j : ℂ))

private theorem evalSeedZ_zVars :
    (fun k : Fin 45 => evalSeedZ (zVars k)) = (fun k => (seedZ k : ℂ)) := by
  funext k; exact MvPolynomial.eval_X k

private theorem map_evalSeedZ_psiJac :
    (psiJac zVars).map evalSeedZ = psiJac (fun k => (seedZ k : ℂ)) := by
  rw [map_psiJac evalSeedZ zVars, evalSeedZ_zVars]

private def IsEvenDeg {R : Type*} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin 4) R) : Prop :=
  ∀ e ∈ p.support, e 0 + e 1 + e 2 + e 3 = d ∧ Even (e 2 + e 3)

private def IsOddDeg {R : Type*} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin 4) R) : Prop :=
  ∀ e ∈ p.support, e 0 + e 1 + e 2 + e 3 = d ∧ Odd (e 2 + e 3)

private theorem isEvenDeg_monomial {R : Type*} [CommRing R] {t : Tuple} {c : R} {d : ℕ}
    (hd : totalDeg t = d) (he : yParity t = 0) :
    IsEvenDeg d (MvPolynomial.monomial (toExp t) c) := by
  intro e hmem
  have heq : e = toExp t := by
    have hne := MvPolynomial.mem_support_iff.mp hmem
    rw [MvPolynomial.coeff_monomial] at hne
    by_contra h; exact hne (by simp [Ne.symm h])
  subst heq
  refine ⟨hd, ?_⟩
  have hm : (t 2 + t 3) % 2 = 0 := he
  exact Nat.even_iff.mpr hm

private theorem isOddDeg_monomial {R : Type*} [CommRing R] {t : Tuple} {c : R} {d : ℕ}
    (hd : totalDeg t = d) (ho : yParity t = 1) :
    IsOddDeg d (MvPolynomial.monomial (toExp t) c) := by
  intro e hmem
  have heq : e = toExp t := by
    have hne := MvPolynomial.mem_support_iff.mp hmem
    rw [MvPolynomial.coeff_monomial] at hne
    by_contra h; exact hne (by simp [Ne.symm h])
  subst heq
  refine ⟨hd, ?_⟩
  have hm : (t 2 + t 3) % 2 = 1 := ho
  exact Nat.odd_iff.mpr hm

private theorem isEvenDeg_add {R : Type*} [CommRing R] {d : ℕ} {p q : MvPolynomial (Fin 4) R}
    (hp : IsEvenDeg d p) (hq : IsEvenDeg d q) : IsEvenDeg d (p + q) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hp e h
  · exact hq e h

private theorem isEvenDeg_sub {R : Type*} [CommRing R] {d : ℕ} {p q : MvPolynomial (Fin 4) R}
    (hp : IsEvenDeg d p) (hq : IsEvenDeg d q) : IsEvenDeg d (p - q) := by
  intro e he
  rw [sub_eq_add_neg] at he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hp e h
  · exact hq e (by simpa [MvPolynomial.support_neg] using h)

private theorem isEvenDeg_sum {R ι : Type*} [CommRing R] {d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) R) (hf : ∀ i ∈ s, IsEvenDeg d (f i)) :
    IsEvenDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isEvenDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isOddDeg_sum {R ι : Type*} [CommRing R] {d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) R) (hf : ∀ i ∈ s, IsOddDeg d (f i)) :
    IsOddDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hf a (Finset.mem_insert_self a s) e h
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) e h

private theorem isEvenDeg_mul_even {R : Type*} [CommRing R] {d1 d2 : ℕ}
    {p q : MvPolynomial (Fin 4) R} (hp : IsEvenDeg d1 p) (hq : IsEvenDeg d2 q) :
    IsEvenDeg (d1 + d2) (p * q) := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  obtain ⟨h1, he1⟩ := hp a ha
  obtain ⟨h2, he2⟩ := hq b hb
  refine ⟨by simp [Finsupp.add_apply]; omega, ?_⟩
  simp only [Finsupp.add_apply]
  have : a 2 + b 2 + (a 3 + b 3) = (a 2 + a 3) + (b 2 + b 3) := by omega
  rw [this]; exact he1.add he2

private theorem isEvenDeg_mul_odd {R : Type*} [CommRing R] {d1 d2 : ℕ}
    {p q : MvPolynomial (Fin 4) R} (hp : IsOddDeg d1 p) (hq : IsOddDeg d2 q) :
    IsEvenDeg (d1 + d2) (p * q) := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  obtain ⟨h1, ho1⟩ := hp a ha
  obtain ⟨h2, ho2⟩ := hq b hb
  refine ⟨by simp [Finsupp.add_apply]; omega, ?_⟩
  simp only [Finsupp.add_apply]
  have : a 2 + b 2 + (a 3 + b 3) = (a 2 + a 3) + (b 2 + b 3) := by omega
  rw [this]; exact ho1.add_odd ho2

private def e44Idx (a0 a1 a2 : ℕ) : Fin 44 :=
  let base : ℕ :=
    match a0, a1 with
    | 0, 0 => 0  | 0, 2 => 7  | 0, 4 => 12 | 0, 6 => 15
    | 1, 1 => 16 | 1, 3 => 21 | 1, 5 => 24
    | 2, 0 => 25 | 2, 2 => 30 | 2, 4 => 33
    | 3, 1 => 34 | 3, 3 => 37
    | 4, 0 => 38 | 4, 2 => 41
    | 5, 1 => 42 | 6, 0 => 43
    | _, _ => 0
  if h : base + a2 < 44 then ⟨base + a2, h⟩ else ⟨0, by omega⟩

private theorem e44Idx_spec :
    ∀ a0 : Fin 7, ∀ a1 : Fin 7, ∀ a2 : Fin 7,
      a0.val + a1.val + a2.val ≤ 6 → (a0.val + a1.val) % 2 = 0 →
      E44 (e44Idx a0.val a1.val a2.val) 0 = a0.val ∧
      E44 (e44Idx a0.val a1.val a2.val) 1 = a1.val ∧
      E44 (e44Idx a0.val a1.val a2.val) 2 = a2.val := by decide

private theorem E44_surj_even6 (a0 a1 a2 a3 : ℕ)
    (hdeg : a0 + a1 + a2 + a3 = 6) (hev : (a2 + a3) % 2 = 0) :
    ∃ e : Fin 44, E44 e = ![a0, a1, a2, a3] := by
  have ha0 : a0 < 7 := by omega
  have ha1 : a1 < 7 := by omega
  have ha2 : a2 < 7 := by omega
  have hsum : a0 + a1 + a2 ≤ 6 := by omega
  have h01 : (a0 + a1) % 2 = 0 := by omega
  obtain ⟨h0, h1, h2⟩ := e44Idx_spec ⟨a0, ha0⟩ ⟨a1, ha1⟩ ⟨a2, ha2⟩ hsum h01
  dsimp only at h0 h1 h2
  refine ⟨e44Idx a0 a1 a2, ?_⟩
  have hdk : E44 (e44Idx a0 a1 a2) 0 + E44 (e44Idx a0 a1 a2) 1 +
      E44 (e44Idx a0 a1 a2) 2 + E44 (e44Idx a0 a1 a2) 3 = 6 := E44_deg (e44Idx a0 a1 a2)
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change E44 (e44Idx a0 a1 a2) 3 = a3; omega

/-- Every polynomial `psiPoly z` lies in the 44-dimensional `σ`-even sextic span `E44`. -/
theorem psiPoly_eq_sum_E44 {R : Type*} [CommRing R] (z : Fin 45 → R) :
    psiPoly z = ∑ e : Fin 44, MvPolynomial.monomial (toExp (E44 e)) (psiCoord e z) := by
  have hQ1 : IsEvenDeg 2 (polyQ1 z) :=
    isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (Q1Mons_deg i) (Q1Mons_even i)
  have hQ2 : IsEvenDeg 2 (polyQ2 z) :=
    isEvenDeg_add (isEvenDeg_monomial (by decide) (by decide))
      (isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (Q2Mons_deg i) (Q2Mons_even i))
  have hg2 : IsEvenDeg 4 (polyG2 z) :=
    isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (g2Mons_deg i) (g2Mons_even i)
  have hA : IsEvenDeg 3 (polyA z) :=
    isEvenDeg_sum _ _ fun i _ => isEvenDeg_monomial (AMons_deg i) (AMons_even i)
  have hB : IsOddDeg 3 (polyB z) :=
    isOddDeg_sum _ _ fun i _ => isOddDeg_monomial (BMons_deg i) (BMons_odd i)
  have hpsi : IsEvenDeg 6 (psiPoly z) := by
    unfold psiPoly
    have h1 : IsEvenDeg 6 ((polyQ1 z) ^ 3) := by
      rw [pow_succ, pow_two]
      exact isEvenDeg_mul_even (isEvenDeg_mul_even hQ1 hQ1) hQ1
    have h2 : IsEvenDeg 6 (polyQ2 z * polyG2 z) := isEvenDeg_mul_even hQ2 hg2
    have h3 : IsEvenDeg 6 ((polyA z) ^ 2) := by rw [pow_two]; exact isEvenDeg_mul_even hA hA
    have h4 : IsEvenDeg 6 ((polyB z) ^ 2) := by rw [pow_two]; exact isEvenDeg_mul_odd hB hB
    exact isEvenDeg_sub (isEvenDeg_add (isEvenDeg_add h1 h2) h3) h4
  ext m
  rw [coeff_finset_sum]
  simp only [MvPolynomial.coeff_monomial, psiCoord]
  by_cases hm : m ∈ (psiPoly z).support
  · obtain ⟨hdeg, hev⟩ := hpsi m hm
    obtain ⟨e, he⟩ := E44_surj_even6 (m 0) (m 1) (m 2) (m 3) hdeg (Nat.even_iff.mp hev)
    have hmeq : toExp (E44 e) = m := by
      rw [he]; ext i; fin_cases i <;> rfl
    rw [Finset.sum_eq_single e]
    · simp [hmeq]
    · intro b _ hbe
      have hne : toExp (E44 b) ≠ m := fun h =>
        hbe (FptMonomials.E44_injective (toExp_injective (h.trans hmeq.symm)))
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with heq
    · subst heq; exact MvPolynomial.notMem_support_iff.mp hm
    · rfl

/-- Pulling `universalH ℂ` back along `psiPullback ℂ : ℂ[t] →ₐ[ℂ] ℂ[z]` yields `psiPoly zVars`. -/
theorem map_universalH_psiPullback :
    MvPolynomial.map (psiPullback ℂ).toRingHom (FptMonomials.universalH ℂ) = psiPoly zVars := by
  rw [psiPoly_eq_sum_E44 zVars]
  simp only [FptMonomials.universalH, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, psiPullback, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun e _ => ?_
  rfl

/-- Exact Jacobian identity `∂_j (psiCoordPoly ℂ e) = psiJac zVars e j`. -/
theorem pderiv_psiCoordPoly_eq_psiJac (e : Fin 44) (j : Fin 45) :
    MvPolynomial.pderiv j (psiCoordPoly ℂ e) = psiJac zVars e j := by
  let D : Derivation ℤ ZPoly ZPoly := @FptSymbols.pderivInt ℂ (Fin 45) _ _ (Ring.toIntAlgebra _) j
  let CD := @FptSymbols.coefficientDerivation ZPoly (Fin 4) _ _ (Ring.toIntAlgebra _) D
  have hCDm : ∀ (m : Exp) (a : ZPoly), CD (MvPolynomial.monomial m a) = MvPolynomial.monomial m (D a) :=
    fun m a => @FptSymbols.coefficientDerivation_monomial ZPoly (Fin 4) _ _ (Ring.toIntAlgebra _) D m a
  have hDz : ∀ k : Fin 45, D (zVars k) = if k = j then 1 else 0 := by
    intro k
    change MvPolynomial.pderiv j (MvPolynomial.X k : ZPoly) = _
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
  have hQ1 : CD (polyQ1 zVars) =
      if h0 : j.val < 5 then MvPolynomial.monomial (toExp (Q1Mons ⟨j.val, h0⟩)) 1 else 0 := by
    unfold polyQ1
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h0 : j.val < 5
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val, h0⟩]
      · have heq : (⟨j.val, by omega⟩ : Fin 45) = j := Fin.ext rfl
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext hv)
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h0, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : i.val = j.val := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte, map_zero]
  have hQ2 : CD (polyQ2 zVars) =
      if h1 : 5 ≤ j.val ∧ j.val < 10 then MvPolynomial.monomial (toExp (Q2Mons ⟨j.val - 5, by omega⟩)) 1 else 0 := by
    unfold polyQ2
    rw [map_add, map_sum, hCDm, Derivation.map_one_eq_zero, map_zero, zero_add]
    simp_rw [hCDm, hDz]
    by_cases h1 : 5 ≤ j.val ∧ j.val < 10
    · simp only [h1, and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 5, by omega⟩]
      · have heq : (⟨5 + (⟨j.val - 5, by omega⟩ : Fin 5).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨5 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 5 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h1, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨5 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 5 + i.val = j.val := congrArg Fin.val h
        exact h1 ⟨by omega, by omega⟩
      simp only [hne, ↓reduceIte, map_zero]
  have hg2 : CD (polyG2 zVars) =
      if h2 : 10 ≤ j.val ∧ j.val < 29 then MvPolynomial.monomial (toExp (g2Mons ⟨j.val - 10, by omega⟩)) 1 else 0 := by
    unfold polyG2
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h2 : 10 ≤ j.val ∧ j.val < 29
    · simp only [h2, and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 10, by omega⟩]
      · have heq : (⟨10 + (⟨j.val - 10, by omega⟩ : Fin 19).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨10 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 10 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h2, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨10 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 10 + i.val = j.val := congrArg Fin.val h
        exact h2 ⟨by omega, by omega⟩
      simp only [hne, ↓reduceIte, map_zero]
  have hA : CD (polyA zVars) =
      if h3 : 29 ≤ j.val ∧ j.val < 37 then MvPolynomial.monomial (toExp (AMons ⟨j.val - 29, by omega⟩)) 1 else 0 := by
    unfold polyA
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h3 : 29 ≤ j.val ∧ j.val < 37
    · simp only [h3, and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 29, by omega⟩]
      · have heq : (⟨29 + (⟨j.val - 29, by omega⟩ : Fin 8).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨29 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 29 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h3, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨29 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 29 + i.val = j.val := congrArg Fin.val h
        exact h3 ⟨by omega, by omega⟩
      simp only [hne, ↓reduceIte, map_zero]
  have hB : CD (polyB zVars) =
      if h4 : 37 ≤ j.val then MvPolynomial.monomial (toExp (BMons ⟨j.val - 37, by omega⟩)) 1 else 0 := by
    unfold polyB
    rw [map_sum]
    simp_rw [hCDm, hDz]
    by_cases h4 : 37 ≤ j.val
    · simp only [h4, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 37, by omega⟩]
      · have heq : (⟨37 + (⟨j.val - 37, by omega⟩ : Fin 8).val, by omega⟩ : Fin 45) = j := Fin.ext (by dsimp; omega)
        simp only [heq, ↓reduceIte]
      · intro i _ hi
        have hne : (⟨37 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
          have hv : 37 + i.val = j.val := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, map_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h4, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : (⟨37 + i.val, by omega⟩ : Fin 45) ≠ j := fun h => by
        have hv : 37 + i.val = j.val := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte, map_zero]
  have hCD : CD (psiPoly zVars) = psiJacCol zVars j := by
    unfold psiPoly psiJacCol
    rw [map_sub, map_add, map_add, Derivation.leibniz_pow, Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.leibniz_pow, hQ1, hQ2, hg2, hA, hB]
    generalize polyQ1 zVars = q1
    generalize polyQ2 zVars = q2
    generalize polyG2 zVars = g2
    generalize polyA zVars = a
    generalize polyB zVars = b
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases h0 : j.val < 5
    · have h1 : ¬ (5 ≤ j.val ∧ j.val < 10) := by omega
      have h2 : ¬ (10 ≤ j.val ∧ j.val < 29) := by omega
      have h3 : ¬ (29 ≤ j.val ∧ j.val < 37) := by omega
      have h4 : ¬ (37 ≤ j.val) := by omega
      simp only [h0, h1, h2, h3, h4, ↓reduceDIte, mul_zero, add_zero, sub_zero,
        MvPolynomial.smul_eq_C_mul]
      simp only [map_ofNat]
      ring
    · by_cases h1' : j.val < 10
      · have h1 : 5 ≤ j.val ∧ j.val < 10 := ⟨by omega, h1'⟩
        have h2 : ¬ (10 ≤ j.val ∧ j.val < 29) := by omega
        have h3 : ¬ (29 ≤ j.val ∧ j.val < 37) := by omega
        have h4 : ¬ (37 ≤ j.val) := by omega
        simp only [h0, h1', h1, and_self, h2, h3, h4, ↓reduceDIte, mul_zero, add_zero, zero_add, sub_zero]
      · by_cases h2' : j.val < 29
        · have h2 : 10 ≤ j.val ∧ j.val < 29 := ⟨by omega, h2'⟩
          have h3 : ¬ (29 ≤ j.val ∧ j.val < 37) := by omega
          have h4 : ¬ (37 ≤ j.val) := by omega
          simp only [h0, h1', h2', h2, and_self, and_false, h3, h4, ↓reduceDIte, mul_zero, add_zero, zero_add, sub_zero]
        · by_cases h3' : j.val < 37
          · have h3 : 29 ≤ j.val ∧ j.val < 37 := ⟨by omega, h3'⟩
            have h4 : ¬ (37 ≤ j.val) := by omega
            simp only [h0, h1', h2', h3', h3, and_self, and_false, h4, ↓reduceDIte, mul_zero, add_zero,
              zero_add, sub_zero, MvPolynomial.smul_eq_C_mul]
            simp only [map_ofNat]
            ring
          · have h4 : 37 ≤ j.val := by omega
            simp only [h0, h1', h2', h3', h4, and_false, ↓reduceDIte, mul_zero, add_zero,
              MvPolynomial.smul_eq_C_mul]
            simp only [map_neg, map_ofNat]
            ring
  calc
    MvPolynomial.pderiv j (psiCoordPoly ℂ e)
      = D ((psiPoly zVars).coeff (toExp (E44 e))) := rfl
    _ = (CD (psiPoly zVars)).coeff (toExp (E44 e)) :=
      (FptSymbols.coefficientDerivation_coeff D (psiPoly zVars) (toExp (E44 e))).symm
    _ = (psiJacCol zVars j).coeff (toExp (E44 e)) := by rw [hCD]
    _ = psiJac zVars e j := rfl

/-- `psiPullback ℂ : ℂ[t_0..t_43] →ₐ[ℂ] ℂ[z_0..z_44]` is injective (dominant norm-contact map!). -/
theorem psiPullback_injective : Function.Injective (psiPullback ℂ) := by
  refine mvPolynomial_aeval_injective_of_jac_det_ne_zero (psiCoordPoly ℂ) pivCols
    (fun j => (seedZ j : ℂ)) ?_
  have hmat : (Matrix.of fun i j : Fin 44 =>
      MvPolynomial.eval (fun k => (seedZ k : ℂ))
        (MvPolynomial.pderiv (pivCols j) (psiCoordPoly ℂ i))) =
      (psiJac (fun k => (seedZ k : ℂ))).submatrix id pivCols := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, pderiv_psiCoordPoly_eq_psiJac]
    exact congrFun (congrFun map_evalSeedZ_psiJac i) (pivCols j)
  rw [hmat]
  exact seed_jac_sub_det_ne_zero_field ℂ

/-- Extended 45-variable polynomial map `(z_43, Ψ_0, ..., Ψ_43)` on `ℂ[X_0..X_44]`. -/
def psiCoordExt : Fin 45 → ZPoly :=
  Fin.cons (MvPolynomial.X ⟨43, by omega⟩) (psiCoordPoly ℂ)

def psiPullbackExt : ZPoly →ₐ[ℂ] ZPoly := MvPolynomial.aeval psiCoordExt

private theorem pivCols_ne_43 : ∀ j : Fin 44, pivCols j ≠ ⟨43, by omega⟩ := by decide

/-- `psiPullbackExt : ℂ[s, t_0..t_43] →ₐ[ℂ] ℂ[z_0..z_44]` is injective (`z_43` is transcendental over `K`). -/
theorem psiPullbackExt_injective : Function.Injective psiPullbackExt := by
  let pivExt : Fin 45 → Fin 45 := Fin.cons ⟨43, by omega⟩ pivCols
  refine mvPolynomial_aeval_injective_of_jac_det_ne_zero psiCoordExt pivExt
    (fun j => (seedZ j : ℂ)) ?_
  let M : Matrix (Fin 45) (Fin 45) ℂ := Matrix.of fun i j =>
    MvPolynomial.eval (fun k => (seedZ k : ℂ)) (MvPolynomial.pderiv (pivExt j) (psiCoordExt i))
  have hrow0 : ∀ j : Fin 45, M 0 j = if j = 0 then 1 else 0 := by
    intro j
    simp only [M, Matrix.of_apply, psiCoordExt, Fin.cons_zero]
    cases j using Fin.cases with
    | zero =>
      simp only [↓reduceIte, pivExt, Fin.cons_zero, MvPolynomial.pderiv_X_self, map_one]
    | succ j' =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, pivExt, Fin.cons_succ]
      rw [MvPolynomial.pderiv_X_of_ne (pivCols_ne_43 j').symm, map_zero]
  have hdet_eq : M.det = ((psiJac (fun k => (seedZ k : ℂ))).submatrix id pivCols).det := by
    rw [Matrix.det_succ_row_zero M]
    rw [Finset.sum_eq_single 0]
    · rw [hrow0 0, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      simp only [Fin.val_zero, pow_zero, one_mul]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, M, Matrix.of_apply, psiCoordExt,
        pivExt, Fin.cons_succ, id_eq, pderiv_psiCoordPoly_eq_psiJac]
      exact congrFun (congrFun map_evalSeedZ_psiJac i) (pivCols j)
    · intro j _ hj
      simp only [hrow0 j, hj, ↓reduceIte, mul_zero, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hdet_eq]
  exact seed_jac_sub_det_ne_zero_field ℂ

/-- Multiplicative subset `Ψ^*(ℂ[t] \ {0}) ⊆ ℂ[z] \ {0}` defining `R₀ = K ⊗_{ℂ[t]} ℂ[z]`. -/
def psiSubmonoid : Submonoid ZPoly :=
  (nonZeroDivisors FptSymbols.ParamPoly).map (psiPullback ℂ).toRingHom.toMonoidHom

theorem psiSubmonoid_le_nonZeroDivisors : psiSubmonoid ≤ nonZeroDivisors ZPoly := by
  rintro _ ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at hp
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  exact hp (psiPullback_injective (h0.trans (map_zero _).symm))

/-- Generic fiber coordinate ring `R₀ = S_Ψ⁻¹ ℂ[z_0..z_44] ⊆ L_Γ` (automatically an integral domain!). -/
abbrev R0 := Localization psiSubmonoid

instance : IsDomain R0 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors R0 psiSubmonoid_le_nonZeroDivisors

/-- Canonical ring map `K →+* R₀` making `R₀` a `K`-algebra. -/
def kToR0 : K →+* R0 :=
  IsLocalization.map (M := nonZeroDivisors FptSymbols.ParamPoly) (T := psiSubmonoid)
    R0 (psiPullback ℂ).toRingHom (by
      intro x hx
      exact ⟨x, hx, rfl⟩)

instance : Algebra K R0 := kToR0.toAlgebra

/-- Canonical embedding `R₀ ↪ L_Γ = Frac(ℂ[z])`. -/
def r0ToLGamma : R0 →+* LGamma :=
  IsLocalization.map (M := psiSubmonoid) (T := nonZeroDivisors ZPoly)
    LGamma (RingHom.id ZPoly) (fun _ hx => psiSubmonoid_le_nonZeroDivisors hx)

theorem r0ToLGamma_algebraMap (p : ZPoly) :
    r0ToLGamma (algebraMap ZPoly R0 p) = algebraMap ZPoly LGamma p := by
  simpa [r0ToLGamma] using
    IsLocalization.map_eq (M := psiSubmonoid) (T := nonZeroDivisors ZPoly)
      (S := R0) (Q := LGamma) (g := RingHom.id ZPoly)
      (fun _ hx => psiSubmonoid_le_nonZeroDivisors hx) p

theorem r0ToLGamma_injective : Function.Injective r0ToLGamma := by
  intro x y hxy
  obtain ⟨⟨a1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid x
  obtain ⟨⟨a2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid y
  dsimp only at hxy ⊢
  have hmul : r0ToLGamma (algebraMap ZPoly R0 (a1 * s2.1)) =
      r0ToLGamma (algebraMap ZPoly R0 (a2 * s1.1)) := by
    have h1 : algebraMap ZPoly R0 a1 = IsLocalization.mk' R0 a1 s1 * algebraMap ZPoly R0 s1.1 :=
      (IsLocalization.mk'_spec' R0 a1 s1).symm.trans (mul_comm _ _)
    have h2 : algebraMap ZPoly R0 a2 = IsLocalization.mk' R0 a2 s2 * algebraMap ZPoly R0 s2.1 :=
      (IsLocalization.mk'_spec' R0 a2 s2).symm.trans (mul_comm _ _)
    simp only [map_mul, h1, h2, hxy]
    ring
  rw [r0ToLGamma_algebraMap, r0ToLGamma_algebraMap] at hmul
  have heq : a1 * s2.1 = a2 * s1.1 := IsFractionRing.injective ZPoly LGamma hmul
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap ZPoly R0) (by rw [mul_comm, mul_comm s1.1, heq])

/-- Canonical field embedding `K ↪ L_Γ`. -/
def kToLGamma : K →+* LGamma := r0ToLGamma.comp kToR0

theorem kToLGamma_algebraMap (a : FptSymbols.ParamPoly) :
    kToLGamma (algebraMap FptSymbols.ParamPoly K a) = algebraMap ZPoly LGamma (psiPullback ℂ a) := by
  change r0ToLGamma (kToR0 (algebraMap FptSymbols.ParamPoly K a)) = _
  have h1 : kToR0 (algebraMap FptSymbols.ParamPoly K a) = algebraMap ZPoly R0 (psiPullback ℂ a) :=
    IsLocalization.map_eq (M := nonZeroDivisors FptSymbols.ParamPoly) (T := psiSubmonoid)
      (S := K) (Q := R0) (g := (psiPullback ℂ).toRingHom) (fun x hx => ⟨x, hx, rfl⟩) a
  rw [h1, r0ToLGamma_algebraMap]

instance : Algebra K LGamma := kToLGamma.toAlgebra

/-- Free parameter `t = z_43` in `R₀` and `L_Γ`. -/
def tParamR0 : R0 := algebraMap ZPoly R0 (MvPolynomial.X ⟨43, by omega⟩)
def tParamL : LGamma := algebraMap ZPoly LGamma (MvPolynomial.X ⟨43, by omega⟩)

theorem r0ToLGamma_tParamR0 : r0ToLGamma tParamR0 = tParamL :=
  r0ToLGamma_algebraMap (MvPolynomial.X ⟨43, by omega⟩)

/-- `t = z_43` is transcendental over `K`: `aeval tParamL : K[X] →ₐ[K] L_Γ` is injective. -/
theorem tParamL_transcendental :
    Function.Injective (Polynomial.aeval (R := K) tParamL) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hpne
  let q : Polynomial FptSymbols.ParamPoly :=
    IsLocalization.integerNormalization (nonZeroDivisors FptSymbols.ParamPoly) p
  obtain ⟨d, _, hq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors FptSymbols.ParamPoly) p
  have hqne : q ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := FptSymbols.ParamPoly) (K := K)).not.mpr hpne
  let toZ : Polynomial FptSymbols.ParamPoly ≃ₐ[ℂ] ZPoly := (MvPolynomial.finSuccEquiv ℂ 44).symm
  have hfinSucc_rename : ∀ a : FptSymbols.ParamPoly,
      MvPolynomial.finSuccEquiv ℂ 44 (MvPolynomial.rename Fin.succ a) = Polynomial.C a := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C]
      change MvPolynomial.finSuccEquiv ℂ 44 (algebraMap ℂ ZPoly c) = Polynomial.C (algebraMap ℂ FptSymbols.ParamPoly c)
      rw [AlgEquiv.commutes]
      rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv, Polynomial.C_add]
    | mul_X u i ih =>
      rw [map_mul, map_mul, ih, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, Polynomial.C_mul]
  have hC : ∀ a : FptSymbols.ParamPoly, toZ (Polynomial.C a) = MvPolynomial.rename Fin.succ a := by
    intro a
    apply (MvPolynomial.finSuccEquiv ℂ 44).injective
    rw [AlgEquiv.apply_symm_apply, hfinSucc_rename]
  have hX : toZ Polynomial.X = MvPolynomial.X 0 := by
    apply (MvPolynomial.finSuccEquiv ℂ 44).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
  have hren : ∀ a : FptSymbols.ParamPoly, psiPullbackExt (MvPolynomial.rename Fin.succ a) = psiPullback ℂ a := by
    intro a
    simp only [psiPullbackExt, psiPullback, MvPolynomial.aeval_rename]
    rfl
  have hcomp : algebraMap ZPoly LGamma (psiPullbackExt (toZ q)) = 0 := by
    have hmap : algebraMap ZPoly LGamma (psiPullbackExt (toZ q)) =
        Polynomial.aeval (R := K) tParamL (Polynomial.map (algebraMap FptSymbols.ParamPoly K) q) := by
      induction q using Polynomial.induction_on with
      | C a =>
        rw [hC a, Polynomial.map_C, Polynomial.aeval_C, hren a]
        exact (kToLGamma_algebraMap a).symm
      | add p1 p2 hp1 hp2 =>
        simp only [map_add, Polynomial.map_add, hp1, hp2]
      | monomial n a _ =>
        rw [map_mul, map_pow, hC a, hX, map_mul, map_pow,
          map_mul, map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hren a]
        have h0 : psiPullbackExt (MvPolynomial.X 0) = MvPolynomial.X ⟨43, by omega⟩ := by
          simp [psiPullbackExt, psiCoordExt, Fin.cons_zero]
        rw [h0]
        congr 1
        exact (kToLGamma_algebraMap a).symm
    rw [hmap, hq, Algebra.smul_def, map_mul, hp, mul_zero]
  have hzero : psiPullbackExt (toZ q) = 0 :=
    IsFractionRing.injective ZPoly LGamma (hcomp.trans (map_zero _).symm)
  have htoZ0 : toZ q = 0 := psiPullbackExt_injective (hzero.trans (map_zero _).symm)
  exact hqne (toZ.injective (htoZ0.trans (map_zero _).symm))

/-- The rational function subfield `K(t) = Frac(K[t])` embedded in `L_Γ`. -/
abbrev KtField := FractionRing (Polynomial K)

/-- Canonical `K`-algebra embedding `K[t] ↪ L_Γ`. -/
def polyKToLGamma : Polynomial K →ₐ[K] LGamma := Polynomial.aeval tParamL

instance : Algebra (Polynomial K) LGamma := polyKToLGamma.toRingHom.toAlgebra
instance : IsScalarTower K (Polynomial K) LGamma :=
  IsScalarTower.of_algebraMap_eq fun c => (polyKToLGamma.commutes c).symm

/-- Canonical field embedding `K(t) ↪ L_Γ`. -/
def ktToLGamma : KtField →+* LGamma :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (g := polyKToLGamma.toRingHom)
    (fun ⟨p, hp⟩ => by
      have hpne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
      exact isUnit_iff_ne_zero.mpr (fun h0 => hpne (tParamL_transcendental (h0.trans (map_zero _).symm))))

instance : Algebra KtField LGamma := ktToLGamma.toAlgebra
instance : IsScalarTower (Polynomial K) KtField LGamma :=
  IsScalarTower.of_algebraMap_eq fun p =>
    (IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p).symm
instance : IsScalarTower K KtField LGamma :=
  IsScalarTower.of_algebraMap_eq fun c => by
    have h1 := IsScalarTower.algebraMap_apply K (Polynomial K) KtField c
    have h2 := IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma (algebraMap K (Polynomial K) c)
    rw [← h1] at h2
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) LGamma c).trans h2

/-- Every generator `z_j ∈ L_Γ` is algebraic over `K(t)`. -/
theorem isAlgebraic_zVar_over_Kt (j : Fin 45) :
    IsAlgebraic KtField (algebraMap ZPoly LGamma (MvPolynomial.X j)) := by
  obtain ⟨N, P, ⟨k0, hk0⟩, hrel⟩ :=
    exists_nonzero_poly_relation_of_injective_mvPoly_end psiPullbackExt psiPullbackExt_injective
      (MvPolynomial.X j)
  -- Convert each `P k ∈ ℂ[X_0..X_44]` into `q_k ∈ K[t]` by mapping `X_0 ↦ X` and `X_{i+1} ↦ t_i ∈ K`:
  let toPolyK : ZPoly →ₐ[ℂ] Polynomial K :=
    MvPolynomial.aeval (Fin.cons Polynomial.X
      (fun i : Fin 44 => Polynomial.C (algebraMap FptSymbols.ParamPoly K (MvPolynomial.X i))))
  have htoPolyK_compat : ∀ f : ZPoly,
      algebraMap ZPoly LGamma (psiPullbackExt f) = polyKToLGamma (toPolyK f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have h1 : psiPullbackExt (MvPolynomial.C c) = psiPullback ℂ (MvPolynomial.C c) := by
        simp [psiPullbackExt, psiPullback]
      have h2 : toPolyK (MvPolynomial.C c) = Polynomial.C (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c)) := by
        simp only [toPolyK, MvPolynomial.aeval_C]
        rw [← Polynomial.algebraMap_eq]
        exact (IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly (Polynomial K) c).symm
      rw [h1, h2, polyKToLGamma, Polynomial.aeval_C]
      exact (kToLGamma_algebraMap (MvPolynomial.C c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, ih]
      congr 1
      cases i using Fin.cases with
      | zero =>
        simp [psiPullbackExt, psiCoordExt, toPolyK, Fin.cons_zero, polyKToLGamma, tParamL]
      | succ i' =>
        simp only [psiPullbackExt, psiCoordExt, toPolyK, Fin.cons_succ, MvPolynomial.aeval_X,
          polyKToLGamma, Polynomial.aeval_C]
        have hX : psiCoordPoly ℂ i' = psiPullback ℂ (MvPolynomial.X i') := by simp [psiPullback]
        rw [hX]
        exact (kToLGamma_algebraMap (MvPolynomial.X i')).symm
  let Q : Polynomial KtField :=
    ∑ k : Fin (N + 1), Polynomial.monomial k.val (algebraMap (Polynomial K) KtField (toPolyK (P k)))
  have hQne : Q ≠ 0 := by
    intro h0
    have hc : (Polynomial.lcoeff KtField k0.val) Q = 0 := by rw [h0, map_zero]
    rw [show Q = ∑ k : Fin (N + 1),
        Polynomial.monomial k.val (algebraMap (Polynomial K) KtField (toPolyK (P k))) from rfl,
      map_sum] at hc
    rw [Finset.sum_eq_single k0] at hc
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        ↓reduceIte] at hc
      have hPk0 : toPolyK (P k0) = 0 :=
        IsFractionRing.injective (Polynomial K) KtField (hc.trans (map_zero _).symm)
      have hpsi0 : algebraMap ZPoly LGamma (psiPullbackExt (P k0)) = 0 := by
        rw [htoPolyK_compat, hPk0, map_zero]
      have hpe0 : psiPullbackExt (P k0) = 0 :=
        IsFractionRing.injective ZPoly LGamma (hpsi0.trans (map_zero _).symm)
      exact hk0 (psiPullbackExt_injective (hpe0.trans (map_zero _).symm))
    · intro k _ hk
      have hne : k.val ≠ k0.val := fun h => hk (Fin.ext h)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        hne, ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨Q, hQne, ?_⟩
  simp only [Q, map_sum, Polynomial.aeval_monomial]
  have hsum : (∑ k : Fin (N + 1),
      (algebraMap KtField LGamma) ((algebraMap (Polynomial K) KtField) (toPolyK (P k))) *
        (algebraMap ZPoly LGamma (MvPolynomial.X j)) ^ k.val) =
      algebraMap ZPoly LGamma (∑ k : Fin (N + 1), psiPullbackExt (P k) * (MvPolynomial.X j) ^ k.val) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma]
    change polyKToLGamma (toPolyK (P k)) * _ = _
    rw [← htoPolyK_compat]
  rw [hsum, hrel, map_zero]

/-- `L_Γ` is a finite (hence separable, in char 0) field extension of `K(t)`. -/
theorem finiteDimensional_LGamma_over_Kt : FiniteDimensional KtField LGamma := by
  let S : Set LGamma := Set.range (fun j : Fin 45 => algebraMap ZPoly LGamma (MvPolynomial.X j))
  have : Finite S := Set.finite_range _
  have halg : ∀ x ∈ S, IsIntegral KtField x := by
    rintro _ ⟨j, rfl⟩
    exact (isAlgebraic_zVar_over_Kt j).isIntegral
  have : FiniteDimensional KtField (IntermediateField.adjoin KtField S) :=
    IntermediateField.finiteDimensional_adjoin halg
  have htop : IntermediateField.adjoin KtField S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ZPoly) x
    dsimp only
    have hmem_poly : ∀ p : ZPoly, algebraMap ZPoly LGamma p ∈ IntermediateField.adjoin KtField S := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : algebraMap ZPoly LGamma (MvPolynomial.C c) =
            algebraMap KtField LGamma (algebraMap K KtField (algebraMap ℂ K c)) := by
          rw [← IsScalarTower.algebraMap_apply K KtField LGamma]
          have h1 : algebraMap ℂ K c = algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c) :=
            IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly K c
          rw [h1]
          change algebraMap ZPoly LGamma (MvPolynomial.C c) = kToLGamma (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c))
          rw [kToLGamma_algebraMap]
          simp [psiPullback]
        rw [hC]
        exact IntermediateField.algebraMap_mem _ _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p j ih =>
        rw [map_mul]
        exact mul_mem ih (IntermediateField.subset_adjoin KtField S ⟨j, rfl⟩)
    rw [IsFractionRing.mk'_eq_div]
    exact div_mem (hmem_poly a) (hmem_poly b)
  exact Module.Finite.of_surjective
    ((IntermediateField.adjoin KtField S).val.toLinearMap)
    (fun x => ⟨⟨x, htop.symm ▸ trivial⟩, rfl⟩)

end DominantMap

/-! ## Section 3: Generic Smoothness, Dedekind Rings `O_0, O_inf`, Smooth Open Ring `R₁`, and `Ω¹_{R₁/K} ≅ R₁ · dt` -/

section SmoothOpenRing

/-- Auxiliary definitions for generic smoothness (kept out of `let` to avoid WHNF expansion). -/
private def univHJac (j : Fin 4) : MvPolynomial (Fin 4) FptSymbols.ParamPoly :=
  MvPolynomial.pderiv j (FptMonomials.universalH ℂ)

private def seedZ0 : Fin 44 → ℂ := fun idx => psiCoord idx (fun k => (seedZ k : ℂ))

private theorem univHJac_homog (j : Fin 4) : (univHJac j).IsHomogeneous 5 := by
  have hH6 : (FptMonomials.universalH ℂ).IsHomogeneous 6 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro idx _
    exact isHomogeneous_monomial_toExp (E44 idx) _ 6 (E44_deg idx)
  exact pderiv_isHomogeneous hH6 j

private theorem map_eval_seedZ0_univHJac (j : Fin 4) :
    MvPolynomial.map (MvPolynomial.eval seedZ0) (univHJac j) =
      MvPolynomial.map (Int.castRingHom ℂ) (gensZ_H0 j) := by
  have hH : MvPolynomial.map (MvPolynomial.eval seedZ0) (FptMonomials.universalH ℂ) =
      MvPolynomial.map (Int.castRingHom ℂ) seedH := by
    have h1 : MvPolynomial.eval seedZ0 = evalSeedZ.comp (psiPullback ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          psiPullback, MvPolynomial.aeval_C, MvPolynomial.eval_C, evalSeedZ,
          MvPolynomial.algebraMap_eq]
      · intro idx
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          psiPullback, MvPolynomial.aeval_X, MvPolynomial.eval_X, seedZ0]
        have h2 := (map_psiCoord evalSeedZ idx zVars).symm
        rwa [evalSeedZ_zVars] at h2
    rw [h1, ← MvPolynomial.map_map, map_universalH_psiPullback]
    rw [map_psiPoly evalSeedZ zVars, evalSeedZ_zVars, seedH, map_psiPoly (Int.castRingHom ℂ) seedZ]
    have hcast : (fun k : Fin 45 => (Int.castRingHom ℂ) (seedZ k)) = (fun k => (seedZ k : ℂ)) := rfl
    rw [hcast]
  have hg0 : gensZ_H0 j = MvPolynomial.pderiv j seedH := by fin_cases j <;> rfl
  rw [univHJac, hg0, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, hH]

private theorem exists_deltaH0 :
    ∃ δ : FptSymbols.ParamPoly, MvPolynomial.eval seedZ0 δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : FptSymbols.ParamPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 65 →
          ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (65 - 5)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (univHJac j) :=
  sylvester_degD_surj_of_seed (n := 44) (r := 4) (D := 65)
    (fun _ => 5) (fun _ => by omega) univHJac univHJac_homog seedZ0 (fun e' he' => by
      obtain ⟨q, hqh, hqe⟩ := seed_H0_deg65_homog_mem (K := ℂ) e' he'
      refine ⟨q, fun j => by have := hqh j; fin_cases j <;> exact this,
        hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [map_eval_seedZ0_univHJac j])

/-- Over `K = Frac(ℂ[t])`, EVERY degree-65 monomial in `K[a,b,c,d]` lies homogeneously in the
Jacobian ideal `(∂_0 H_t, ∂_1 H_t, ∂_2 H_t, ∂_3 H_t)` (universal smoothness of `H_t`!). -/
theorem genericH_deg65_homog_mem (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 65) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j : Fin 4, (q j).IsHomogeneous (65 - 5)) ∧
      MvPolynomial.monomial e (1 : K) =
        ∑ j : Fin 4, q j * MvPolynomial.pderiv j FptSymbols.genericH := by
  obtain ⟨δ, hδ0, hlift⟩ := exists_deltaH0
  have hδne : δ ≠ 0 := fun h0 => hδ0 (by rw [h0, map_zero])
  have hunit : IsUnit (algebraMap FptSymbols.ParamPoly K δ) :=
    isUnit_iff_ne_zero.mpr (fun h0 => hδne (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm)))
  obtain ⟨q, hqh, hqe⟩ := hlift (algebraMap FptSymbols.ParamPoly K) hunit e he
  refine ⟨q, hqh, hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  congr 1
  rw [univHJac, FptSymbols.genericH, ← MvPolynomial.pderiv_map]

/-- Universal `H_t` has no nontrivial Jacobian zero over any field extension `L / K`. -/
theorem genericH_smooth {L : Type*} [Field L] [Algebra K L] (x : Fin 4 → L)
    (hx : ∀ j : Fin 4, MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv j FptSymbols.genericH)) = 0) :
    x = 0 := by
  ext i
  have hi : (Finsupp.single i 65) 0 + (Finsupp.single i 65) 1 +
      (Finsupp.single i 65) 2 + (Finsupp.single i 65) 3 = 65 := by
    fin_cases i <;> simp
  obtain ⟨q, _, hq⟩ := genericH_deg65_homog_mem (Finsupp.single i 65) hi
  have hev := congrArg (fun p => MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) p)) hq
  simp only [← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.map_X, map_sum, map_mul,
    MvPolynomial.eval_X, hx, mul_zero, Finset.sum_const_zero] at hev
  exact eq_zero_of_pow_eq_zero hev

/-- Polynomial Jacobian pivot determinant `δ_jac ∈ ℂ[z]`, nonzero at `seedZ`. -/
def deltaJac : ZPoly := ((psiJac zVars).submatrix id pivCols).det

theorem evalSeedZ_deltaJac_ne_zero : evalSeedZ deltaJac ≠ 0 := by
  have hmap : evalSeedZ deltaJac = ((evalSeedZ.mapMatrix ((psiJac zVars).submatrix id pivCols))).det :=
    RingHom.map_det evalSeedZ _
  rw [hmap]
  have hsub : evalSeedZ.mapMatrix ((psiJac zVars).submatrix id pivCols) =
      (psiJac (fun j => (seedZ j : ℂ))).submatrix id pivCols := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrFun map_evalSeedZ_psiJac i) (pivCols j)
  rw [hsub]
  exact seed_jac_sub_det_ne_zero_field ℂ

/-- Generic smooth-curve minor `δ_C0 ∈ ℂ[z]` certifying degree-21 ideal membership of
`(Q2, h, minors of d(Q2, h))`. -/
def gensC0ZPoly : Fin 8 → MvPolynomial (Fin 4) ZPoly :=
  ![polyQ2 zVars, polyCurveH zVars,
    MvPolynomial.pderiv 0 (polyQ2 zVars) * MvPolynomial.pderiv 1 (polyCurveH zVars) -
      MvPolynomial.pderiv 1 (polyQ2 zVars) * MvPolynomial.pderiv 0 (polyCurveH zVars),
    MvPolynomial.pderiv 0 (polyQ2 zVars) * MvPolynomial.pderiv 2 (polyCurveH zVars) -
      MvPolynomial.pderiv 2 (polyQ2 zVars) * MvPolynomial.pderiv 0 (polyCurveH zVars),
    MvPolynomial.pderiv 0 (polyQ2 zVars) * MvPolynomial.pderiv 3 (polyCurveH zVars) -
      MvPolynomial.pderiv 3 (polyQ2 zVars) * MvPolynomial.pderiv 0 (polyCurveH zVars),
    MvPolynomial.pderiv 1 (polyQ2 zVars) * MvPolynomial.pderiv 2 (polyCurveH zVars) -
      MvPolynomial.pderiv 2 (polyQ2 zVars) * MvPolynomial.pderiv 1 (polyCurveH zVars),
    MvPolynomial.pderiv 1 (polyQ2 zVars) * MvPolynomial.pderiv 3 (polyCurveH zVars) -
      MvPolynomial.pderiv 3 (polyQ2 zVars) * MvPolynomial.pderiv 1 (polyCurveH zVars),
    MvPolynomial.pderiv 2 (polyQ2 zVars) * MvPolynomial.pderiv 3 (polyCurveH zVars) -
      MvPolynomial.pderiv 3 (polyQ2 zVars) * MvPolynomial.pderiv 2 (polyCurveH zVars)]

/-- Generic Artinian generators `(Q2, h, 3 Q1^2, g2)` over `ℂ[z]`. -/
def gensArtZPoly : Fin 4 → MvPolynomial (Fin 4) ZPoly :=
  ![polyQ2 zVars, polyCurveH zVars, (3 : ZPoly) • (polyQ1 zVars) ^ 2, polyG2 zVars]

private theorem gensC0ZPoly_homog : ∀ j : Fin 8, (gensC0ZPoly j).IsHomogeneous (degs_C0 j) := by
  intro j
  have hQ2 := polyQ2_isHomogeneous zVars
  have hh := polyCurveH_isHomogeneous zVars
  fin_cases j
  · exact hQ2
  · exact hh
  · exact ((pderiv_isHomogeneous hQ2 0).mul (pderiv_isHomogeneous hh 1)).sub
      ((pderiv_isHomogeneous hQ2 1).mul (pderiv_isHomogeneous hh 0))
  · exact ((pderiv_isHomogeneous hQ2 0).mul (pderiv_isHomogeneous hh 2)).sub
      ((pderiv_isHomogeneous hQ2 2).mul (pderiv_isHomogeneous hh 0))
  · exact ((pderiv_isHomogeneous hQ2 0).mul (pderiv_isHomogeneous hh 3)).sub
      ((pderiv_isHomogeneous hQ2 3).mul (pderiv_isHomogeneous hh 0))
  · exact ((pderiv_isHomogeneous hQ2 1).mul (pderiv_isHomogeneous hh 2)).sub
      ((pderiv_isHomogeneous hQ2 2).mul (pderiv_isHomogeneous hh 1))
  · exact ((pderiv_isHomogeneous hQ2 1).mul (pderiv_isHomogeneous hh 3)).sub
      ((pderiv_isHomogeneous hQ2 3).mul (pderiv_isHomogeneous hh 1))
  · exact ((pderiv_isHomogeneous hQ2 2).mul (pderiv_isHomogeneous hh 3)).sub
      ((pderiv_isHomogeneous hQ2 3).mul (pderiv_isHomogeneous hh 2))

private theorem gensArtZPoly_homog : ∀ j : Fin 4, (gensArtZPoly j).IsHomogeneous (degs_Art j) := by
  intro j
  fin_cases j
  · exact polyQ2_isHomogeneous zVars
  · exact polyCurveH_isHomogeneous zVars
  · change ((3 : ZPoly) • (polyQ1 zVars) ^ 2).IsHomogeneous 4
    rw [smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (3 : ZPoly)).mul
      (by simpa using (polyQ1_isHomogeneous zVars).pow 2)
  · exact polyG2_isHomogeneous zVars

private theorem map_evalSeedZ_gensC0 (j : Fin 8) :
    MvPolynomial.map evalSeedZ (gensC0ZPoly j) = MvPolynomial.map (Int.castRingHom ℂ) (gensZ_C0 j) := by
  have hQ2 : MvPolynomial.map evalSeedZ (polyQ2 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ2 := by
    rw [map_polyQ2 evalSeedZ zVars, evalSeedZ_zVars, seedQ2, map_polyQ2 (Int.castRingHom ℂ) seedZ]; rfl
  have hh : MvPolynomial.map evalSeedZ (polyCurveH zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedCurveH := by
    rw [map_polyCurveH evalSeedZ zVars, evalSeedZ_zVars, seedCurveH, map_polyCurveH (Int.castRingHom ℂ) seedZ]; rfl
  fin_cases j
  · exact hQ2
  · exact hh
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]

private theorem map_evalSeedZ_gensArt (j : Fin 4) :
    MvPolynomial.map evalSeedZ (gensArtZPoly j) = MvPolynomial.map (Int.castRingHom ℂ) (gensZ_Art j) := by
  have hQ1 : MvPolynomial.map evalSeedZ (polyQ1 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ1 := by
    rw [map_polyQ1 evalSeedZ zVars, evalSeedZ_zVars, seedQ1, map_polyQ1 (Int.castRingHom ℂ) seedZ]; rfl
  have hQ2 : MvPolynomial.map evalSeedZ (polyQ2 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ2 := by
    rw [map_polyQ2 evalSeedZ zVars, evalSeedZ_zVars, seedQ2, map_polyQ2 (Int.castRingHom ℂ) seedZ]; rfl
  have hh : MvPolynomial.map evalSeedZ (polyCurveH zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedCurveH := by
    rw [map_polyCurveH evalSeedZ zVars, evalSeedZ_zVars, seedCurveH, map_polyCurveH (Int.castRingHom ℂ) seedZ]; rfl
  have hg2 : MvPolynomial.map evalSeedZ (polyG2 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedG2 := by
    rw [map_polyG2 evalSeedZ zVars, evalSeedZ_zVars, seedG2, map_polyG2 (Int.castRingHom ℂ) seedZ]; rfl
  fin_cases j
  · exact hQ2
  · exact hh
  · change MvPolynomial.map evalSeedZ ((3 : ZPoly) • (polyQ1 zVars) ^ 2) =
      MvPolynomial.map (Int.castRingHom ℂ) ((3 : ℤ) • seedQ1 ^ 2)
    simp only [smul_eq_C_mul, map_mul, map_pow, map_ofNat, hQ1]
  · exact hg2

theorem exists_deltaC0 :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 21 →
          ∃ q : Fin 8 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 8, q j * MvPolynomial.map θ (gensC0ZPoly j) :=
  sylvester_degD_surj_of_seed degs_C0 (by decide) gensC0ZPoly gensC0ZPoly_homog
    (fun k => (seedZ k : ℂ)) (fun e he => by
      obtain ⟨q, hqh, hqe⟩ := seed_C0_deg21_homog_mem (K := ℂ) e he
      refine ⟨q, hqh, hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      change q j * MvPolynomial.map (Int.castRingHom ℂ) (gensZ_C0 j) =
        q j * MvPolynomial.map evalSeedZ (gensC0ZPoly j)
      rw [map_evalSeedZ_gensC0 j])

theorem exists_deltaArt :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 37 →
          ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (gensArtZPoly j) :=
  sylvester_degD_surj_of_seed degs_Art (by decide) gensArtZPoly gensArtZPoly_homog
    (fun k => (seedZ k : ℂ)) (fun e he => by
      obtain ⟨q, hqh, hqe⟩ := seed_Art_deg37_homog_mem (K := ℂ) e he
      refine ⟨q, hqh, hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      change q j * MvPolynomial.map (Int.castRingHom ℂ) (gensZ_Art j) =
        q j * MvPolynomial.map evalSeedZ (gensArtZPoly j)
      rw [map_evalSeedZ_gensArt j])

def deltaC0 : ZPoly := Classical.choose exists_deltaC0
def deltaArt : ZPoly := Classical.choose exists_deltaArt

theorem evalSeedZ_deltaC0_ne_zero : evalSeedZ deltaC0 ≠ 0 := (Classical.choose_spec exists_deltaC0).1
theorem evalSeedZ_deltaArt_ne_zero : evalSeedZ deltaArt ≠ 0 := (Classical.choose_spec exists_deltaArt).1

theorem deg21_C0_of_unit {B : Type} [CommRing B] (θ : ZPoly →+* B) (hu : IsUnit (θ deltaC0))
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 21) :
    ∃ q : Fin 8 → MvPolynomial (Fin 4) B,
      (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
      MvPolynomial.monomial e (1 : B) = ∑ j : Fin 8, q j * MvPolynomial.map θ (gensC0ZPoly j) :=
  (Classical.choose_spec exists_deltaC0).2 θ hu e he

theorem deg37_Art_of_unit {B : Type} [CommRing B] (θ : ZPoly →+* B) (hu : IsUnit (θ deltaArt))
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 37) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
      (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
      MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (gensArtZPoly j) :=
  (Classical.choose_spec exists_deltaArt).2 θ hu e he

/-! ### Polynomial Kernel Vector `v_poly` & Nonvanishing Seed Comparison -/

/-- Exact polynomial kernel vector of `psiJac zVars` over `ℂ[z]`, with `vPoly 43 = deltaJac`. -/
def vPoly (j : Fin 45) : ZPoly :=
  if h : j.val = 43 then deltaJac
  else
    -((((psiJac zVars).submatrix id pivCols).adjugate.mulVec
      (fun e : Fin 44 => psiJac zVars e ⟨43, by omega⟩))
      (if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩))

private theorem pivCols_injective : Function.Injective pivCols := by decide

private theorem pivCols_of_ne_43 : ∀ j : Fin 45, j.val ≠ 43 →
    pivCols (if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩) = j := by decide

private theorem pivCols_idx_of_i : ∀ i : Fin 44,
    (if hlt : (pivCols i).val < 43 then (⟨(pivCols i).val, by omega⟩ : Fin 44) else ⟨43, by omega⟩) = i := by
  decide

/-- `psiJac zVars *ᵥ vPoly = 0` identically over `ℂ[z]`. -/
theorem psiJac_mulVec_vPoly : (psiJac zVars).mulVec vPoly = 0 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨43, by omega⟩ : Fin 45))]
  have h43 : psiJac zVars e ⟨43, by omega⟩ * vPoly ⟨43, by omega⟩ =
      psiJac zVars e ⟨43, by omega⟩ * deltaJac := by simp [vPoly]
  rw [h43]
  have hbij : ∑ j ∈ Finset.univ.erase (⟨43, by omega⟩ : Fin 45), psiJac zVars e j * vPoly j =
      ∑ i : Fin 44, ((psiJac zVars).submatrix id pivCols) e i * vPoly (pivCols i) := by
    refine (Finset.sum_bij (fun i _ => pivCols i) ?_ ?_ ?_ ?_).symm
    · intro i _; exact Finset.mem_erase.mpr ⟨pivCols_ne_43 i, Finset.mem_univ _⟩
    · intro a _ b _ hab; exact pivCols_injective hab
    · intro j hj
      have hne : j.val ≠ 43 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      refine ⟨if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩, Finset.mem_univ _,
        pivCols_of_ne_43 j hne⟩
    · intro i _; rfl
  rw [hbij]
  have hv_piv : ∀ i : Fin 44, vPoly (pivCols i) =
      -(((psiJac zVars).submatrix id pivCols).adjugate.mulVec
        (fun e' => psiJac zVars e' ⟨43, by omega⟩)) i := by
    intro i
    have hne : (pivCols i).val ≠ 43 := fun h => pivCols_ne_43 i (Fin.ext h)
    simp only [vPoly, hne, ↓reduceDIte, pivCols_idx_of_i]
  simp_rw [hv_piv, mul_neg, Finset.sum_neg_distrib]
  have hmul : ∑ i : Fin 44, ((psiJac zVars).submatrix id pivCols) e i *
      (((psiJac zVars).submatrix id pivCols).adjugate.mulVec
        (fun e' => psiJac zVars e' ⟨43, by omega⟩)) i =
      deltaJac * psiJac zVars e ⟨43, by omega⟩ := by
    change (((psiJac zVars).submatrix id pivCols).mulVec
      (((psiJac zVars).submatrix id pivCols).adjugate.mulVec
        (fun e' => psiJac zVars e' ⟨43, by omega⟩))) e = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hmul]; ring

/-- At `seedZ`, `vPoly` agrees with a nonzero `ℂ`-scalar multiple of `seedTangentZ`. -/
theorem evalSeedZ_vPoly_eq_smul_seedTangentZ :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin 45, evalSeedZ (vPoly j) = c * (seedTangentZ j : ℂ) := by
  let c : ℂ := evalSeedZ deltaJac / (seedTangentZ ⟨43, by omega⟩ : ℂ)
  have ht43 : (seedTangentZ ⟨43, by omega⟩ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr seedTangentZ_free_ne_zero
  have hcne : c ≠ 0 := div_ne_zero evalSeedZ_deltaJac_ne_zero ht43
  refine ⟨c, hcne, ?_⟩
  let J0 : Matrix (Fin 44) (Fin 45) ℂ := psiJac (fun k => (seedZ k : ℂ))
  let diff : Fin 45 → ℂ := fun j => evalSeedZ (vPoly j) - c * (seedTangentZ j : ℂ)
  have hdiff43 : diff ⟨43, by omega⟩ = 0 := by
    simp only [diff, vPoly, ↓reduceDIte, c]
    field_simp [ht43]; ring
  have hJdiff : J0.mulVec diff = 0 := by
    ext e
    have hv0 : J0.mulVec (fun j => evalSeedZ (vPoly j)) = 0 := by
      ext e'
      have h0 := congrArg evalSeedZ (congrFun psiJac_mulVec_vPoly e')
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h0 ⊢
      convert h0 using 2 with j
      congr 1
      exact (congrFun (congrFun map_evalSeedZ_psiJac e') j).symm
    have ht0 : J0.mulVec (fun j => (seedTangentZ j : ℂ)) = 0 := by
      ext e'
      have h0 := congrArg (Int.castRingHom ℂ) (congrFun seed_jac_mulVec_tangentZ e')
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h0 ⊢
      convert h0 using 2 with j
      congr 1
      exact (congrFun (congrFun (map_psiJac (Int.castRingHom ℂ) seedZ) e') j).symm
    change ∑ j : Fin 45, J0 e j * (evalSeedZ (vPoly j) - c * (seedTangentZ j : ℂ)) = 0
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
    have h1 := congrFun hv0 e
    have h2 := congrFun ht0 e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 h2
    rw [h1, h2, mul_zero, sub_zero]
  have hsub0 : (J0.submatrix id pivCols).mulVec (fun i => diff (pivCols i)) = 0 := by
    ext e
    have h0 := congrFun hJdiff e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨43, by omega⟩ : Fin 45)), hdiff43,
      mul_zero, zero_add] at h0
    rw [← h0]
    refine Finset.sum_bij (fun i _ => pivCols i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_erase.mpr ⟨pivCols_ne_43 i, Finset.mem_univ _⟩
    · intro a _ b _ hab; exact pivCols_injective hab
    · intro j hj
      have hne : j.val ≠ 43 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      exact ⟨if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩, Finset.mem_univ _,
        pivCols_of_ne_43 j hne⟩
    · intro i _; rfl
  have hdet0 : (J0.submatrix id pivCols).det ≠ 0 := seed_jac_sub_det_ne_zero_field ℂ
  have hpiv0 : (fun i : Fin 44 => diff (pivCols i)) = 0 := by
    have hinv := congrArg (fun u => (J0.submatrix id pivCols)⁻¹.mulVec u) hsub0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  intro j
  apply sub_eq_zero.mp
  change diff j = 0
  by_cases hj : j.val = 43
  · have : j = ⟨43, by omega⟩ := Fin.ext hj
    rw [this]; exact hdiff43
  · let i : Fin 44 := if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩
    have := congrFun hpiv0 i
    rwa [pivCols_of_ne_43 j hj] at this

/-- Polynomial test numerator `-Q1 * a^3*c * (d/dt_poly h)` over `ℂ[z]`. -/
def testPolyZ : MvPolynomial (Fin 4) ZPoly :=
  -(polyQ1 zVars) * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * polyCurveH vPoly

/-- At `seedZ`, `testPolyZ` evaluates to a nonzero scalar multiple of `seedTestZ`, hence lies
outside the Artinian ideal `(Q2, h, 3 Q1^2, g2)`. -/
theorem evalSeedZ_testPolyZ_not_mem_artinian :
    MvPolynomial.map evalSeedZ testPolyZ ∉
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map evalSeedZ (gensArtZPoly j)) := by
  obtain ⟨c, hcne, hvc⟩ := evalSeedZ_vPoly_eq_smul_seedTangentZ
  have htest : MvPolynomial.map evalSeedZ testPolyZ =
      c • MvPolynomial.map (Int.castRingHom ℂ) seedTestZ := by
    have hQ1 : MvPolynomial.map evalSeedZ (polyQ1 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ1 := by
      rw [map_polyQ1 evalSeedZ zVars, evalSeedZ_zVars, seedQ1, map_polyQ1 (Int.castRingHom ℂ) seedZ]; rfl
    have hdh : MvPolynomial.map evalSeedZ (polyCurveH vPoly) =
        c • MvPolynomial.map (Int.castRingHom ℂ) seedDhZ := by
      rw [map_polyCurveH, seedDhZ, map_polyCurveH]
      have hA : polyA (fun j => evalSeedZ (vPoly j)) = c • polyA (fun j => (seedTangentZ j : ℂ)) := by
        simp only [polyA, Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hvc]
      have hB : polyB (fun j => evalSeedZ (vPoly j)) = c • polyB (fun j => (seedTangentZ j : ℂ)) := by
        simp only [polyB, Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hvc]
      simp only [polyCurveH, hA, hB, smul_add]
      rfl
    simp only [testPolyZ, seedTestZ, map_mul, map_neg, map_pow, MvPolynomial.map_X, hQ1, hdh,
      mul_smul_comm]
  rw [htest]
  have hspan : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map evalSeedZ (gensArtZPoly j)) =
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map (Int.castRingHom ℂ) (artinianGensZ j)) := by
    congr 1; ext p
    simp only [Set.mem_range, map_evalSeedZ_gensArt]
    have hgens : ∀ j : Fin 4, gensZ_Art j = artinianGensZ j := by intro j; fin_cases j <;> rfl
    simp_rw [hgens]
  rw [hspan]
  intro hmem
  have h1 : MvPolynomial.map (Int.castRingHom ℂ) seedTestZ ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map (Int.castRingHom ℂ) (artinianGensZ j)) := by
    have := Submodule.smul_mem _ (MvPolynomial.C c⁻¹) hmem
    rw [smul_eq_mul, ← MvPolynomial.smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
    exact this
  exact seed_test_not_mem_artinian ℂ h1

/-! ### Dedekind Integral Closures `O_0`, `O_inf` and Smooth Open Ring `R₁ = O_0[1/s] = R₀[1/s]` -/

/-- Integral closure of `K[t]` in `L_Γ` (opaque `def` wrapper for instant typeclass synthesis). -/
def O0Ring : Type := integralClosure (Polynomial K) LGamma

instance : CommRing O0Ring := inferInstanceAs (CommRing (integralClosure (Polynomial K) LGamma))
instance : IsDomain O0Ring := inferInstanceAs (IsDomain (integralClosure (Polynomial K) LGamma))
instance : Algebra (Polynomial K) O0Ring :=
  inferInstanceAs (Algebra (Polynomial K) (integralClosure (Polynomial K) LGamma))
instance : Algebra O0Ring LGamma :=
  inferInstanceAs (Algebra (integralClosure (Polynomial K) LGamma) LGamma)
instance : Algebra K O0Ring :=
  ((algebraMap (Polynomial K) O0Ring).comp (algebraMap K (Polynomial K))).toAlgebra
instance : IsScalarTower K (Polynomial K) O0Ring :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance : IsScalarTower (Polynomial K) O0Ring LGamma :=
  inferInstanceAs (IsScalarTower (Polynomial K) (integralClosure (Polynomial K) LGamma) LGamma)
instance : IsScalarTower K O0Ring LGamma :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) O0Ring c,
      ← IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma]
    exact IsScalarTower.algebraMap_apply K (Polynomial K) LGamma c
instance : IsIntegralClosure O0Ring (Polynomial K) LGamma :=
  inferInstanceAs (IsIntegralClosure (integralClosure (Polynomial K) LGamma) (Polynomial K) LGamma)

theorem o0_algebraMap_injective : Function.Injective (algebraMap O0Ring LGamma) :=
  Subtype.val_injective

open Classical in
instance : IsPrincipalIdealRing (Polynomial K) :=
  @EuclideanDomain.instIsPrincipalIdealRing (Polynomial K) inferInstance

instance : IsDedekindDomain (Polynomial K) :=
  IsPrincipalIdealRing.isDedekindDomain (Polynomial K)

instance : IsDedekindDomain O0Ring := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  exact integralClosure.isDedekindDomain (Polynomial K) KtField LGamma

instance : Module.Finite (Polynomial K) O0Ring := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  exact IsIntegralClosure.finite (Polynomial K) KtField LGamma O0Ring

instance : IsFractionRing O0Ring LGamma := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  exact IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) KtField LGamma O0Ring

theorem tParamL_ne_zero : tParamL ≠ 0 := by
  intro h
  have hX : Polynomial.aeval (R := K) tParamL (Polynomial.X : Polynomial K) = 0 := by
    simp [h]
  exact Polynomial.X_ne_zero (tParamL_transcendental (hX.trans (map_zero _).symm))

/-- Helper: every `p ∈ K[t]` maps into `R₀` via `aeval tParamR0`, agreeing with `polyKToLGamma p`. -/
private theorem r0ToLGamma_aeval_tParamR0 (p : Polynomial K) :
    r0ToLGamma (Polynomial.aeval tParamR0 p) = algebraMap (Polynomial K) LGamma p := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.aeval_C]
    change r0ToLGamma (kToR0 c) = polyKToLGamma (Polynomial.C c)
    rw [polyKToLGamma, Polynomial.aeval_C]
    rfl
  | add p1 p2 hp1 hp2 =>
    simp only [map_add, hp1, hp2]
  | monomial n c _ =>
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, r0ToLGamma_tParamR0]
    congr 1
    · change r0ToLGamma (kToR0 c) = polyKToLGamma (Polynomial.C c)
      rw [polyKToLGamma, Polynomial.aeval_C]
      rfl
    · congr 1
      change tParamL = polyKToLGamma Polynomial.X
      simp [polyKToLGamma]

/-- Every `x ∈ L_Γ` that is algebraic over `K(t)` becomes integral over `K[t]` after multiplying
by a nonzero polynomial `g ∈ K[t]`. -/
private theorem exists_polyK_mul_mem_O0 (x : LGamma) (hx : IsAlgebraic KtField x) :
    ∃ g : Polynomial K, g ≠ 0 ∧ algebraMap (Polynomial K) LGamma g * x ∈ integralClosure (Polynomial K) LGamma := by
  obtain ⟨P, hPne, hPx⟩ := hx
  let Q : Polynomial (Polynomial K) :=
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) P
  have hQne : Q ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := Polynomial K) (K := KtField)).not.mpr hPne
  have hQx : Polynomial.aeval x Q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors (Polynomial K)) P hPx
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hQne, ?_⟩
  rw [mem_integralClosure_iff]
  exact isIntegral_leadingCoeff_smul _ _ hQx

/-- Existence of a single nonzero element `s ∈ O0Ring` that simultaneously:
1. clears all `K[t]`-denominators of the 45 generators `z_0, …, z_44` (so `ZPoly ⊆ O0Ring[1/s]`),
2. is divisible in `O0Ring` by `gAll^{kΔ} * deltaJac * deltaC0 * deltaArt` (so all three are units in `O0Ring[1/s]`),
3. clears all `R₀`-denominators of `O0Ring` (so `O0Ring ⊆ R₀[1/s]`),
4. lies in `R₀` itself (so `O0Ring[1/s] ≃ₐ[K] R₀[1/s]`), and also is divisible by `tParamL`. -/
theorem exists_smoothOpenDenom :
    ∃ s : O0Ring, s ≠ 0 ∧
      (∀ j : Fin 45, ∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
          algebraMap O0Ring LGamma a) ∧
      (∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k =
          algebraMap O0Ring LGamma a * algebraMap ZPoly LGamma (deltaJac * deltaC0 * deltaArt)) ∧
      (∃ (a : O0Ring),
        algebraMap O0Ring LGamma s = algebraMap O0Ring LGamma a * tParamL) ∧
      (∀ b : O0Ring, ∃ (n : R0) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap O0Ring LGamma b = r0ToLGamma n) ∧
      (∃ (r : R0), r0ToLGamma r = algebraMap O0Ring LGamma s) := by
  classical
  -- Step 1: For each `j : Fin 45`, pick nonzero `g j ∈ K[t]` with `g j * z_j ∈ O0Ring`.
  choose gOf hgOf hgzOf using fun j : Fin 45 =>
    exists_polyK_mul_mem_O0 (algebraMap ZPoly LGamma (MvPolynomial.X j)) (isAlgebraic_zVar_over_Kt j)
  let gAll : Polynomial K := ∏ j : Fin 45, gOf j
  have hgAll_ne : gAll ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hgOf j
  have hpolyO0 : ∀ p : Polynomial K,
      algebraMap O0Ring LGamma (algebraMap (Polynomial K) O0Ring p) = algebraMap (Polynomial K) LGamma p :=
    fun p => (IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma p).symm
  -- Every polynomial `p ∈ ZPoly` lies in `O0Ring[1/gAll]`:
  have hz_mem : ∀ p : ZPoly, ∃ (a : O0Ring) (k : ℕ),
      (algebraMap (Polynomial K) LGamma gAll) ^ k * algebraMap ZPoly LGamma p =
        algebraMap O0Ring LGamma a := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap (Polynomial K) O0Ring (Polynomial.C (algebraMap ℂ K c)), 0, ?_⟩
      simp only [pow_zero, one_mul, hpolyO0]
      have h1 : algebraMap (Polynomial K) LGamma (Polynomial.C (algebraMap ℂ K c)) =
          algebraMap K LGamma (algebraMap ℂ K c) :=
        (IsScalarTower.algebraMap_apply K (Polynomial K) LGamma (algebraMap ℂ K c)).symm
      rw [h1]
      have h2 : algebraMap ℂ K c = algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c) :=
        IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly K c
      rw [h2]
      change algebraMap ZPoly LGamma (MvPolynomial.C c) = kToLGamma (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c))
      rw [kToLGamma_algebraMap]
      simp [psiPullback]
    | add p q hp hq =>
      obtain ⟨ap, kp, hkp⟩ := hp
      obtain ⟨aq, kq, hkq⟩ := hq
      let gO : O0Ring := algebraMap (Polynomial K) O0Ring gAll
      have hgO : algebraMap O0Ring LGamma gO = algebraMap (Polynomial K) LGamma gAll := hpolyO0 gAll
      refine ⟨gO ^ kq * ap + gO ^ kp * aq, kp + kq, ?_⟩
      simp only [map_add, map_mul, map_pow, hgO, mul_add]
      have h1 : algebraMap (Polynomial K) LGamma gAll ^ (kp + kq) * algebraMap ZPoly LGamma p =
          algebraMap (Polynomial K) LGamma gAll ^ kq *
            (algebraMap (Polynomial K) LGamma gAll ^ kp * algebraMap ZPoly LGamma p) := by
        rw [pow_add]; ring
      have h2 : algebraMap (Polynomial K) LGamma gAll ^ (kp + kq) * algebraMap ZPoly LGamma q =
          algebraMap (Polynomial K) LGamma gAll ^ kp *
            (algebraMap (Polynomial K) LGamma gAll ^ kq * algebraMap ZPoly LGamma q) := by
        rw [pow_add]; ring
      rw [h1, h2, hkp, hkq]
    | mul_X p j ih =>
      obtain ⟨ap, kp, hkp⟩ := ih
      let gRest : O0Ring := algebraMap (Polynomial K) O0Ring (∏ i ∈ Finset.univ.erase j, gOf i)
      let zjO : O0Ring := ⟨algebraMap (Polynomial K) LGamma (gOf j) * algebraMap ZPoly LGamma (MvPolynomial.X j),
        hgzOf j⟩
      refine ⟨ap * (gRest * zjO), kp + 1, ?_⟩
      have hsplit : algebraMap (Polynomial K) LGamma gAll =
          algebraMap O0Ring LGamma gRest * algebraMap (Polynomial K) LGamma (gOf j) := by
        have : gAll = (∏ i ∈ Finset.univ.erase j, gOf i) * gOf j := by
          rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ gOf (Finset.mem_univ j)).symm
        rw [this, map_mul, hpolyO0]
      have hzjL : algebraMap O0Ring LGamma zjO =
          algebraMap (Polynomial K) LGamma (gOf j) * algebraMap ZPoly LGamma (MvPolynomial.X j) := rfl
      rw [map_mul, map_mul, map_mul, hzjL, pow_succ]
      calc
        algebraMap (Polynomial K) LGamma gAll ^ kp * algebraMap (Polynomial K) LGamma gAll *
            (algebraMap ZPoly LGamma p * algebraMap ZPoly LGamma (MvPolynomial.X j))
          = (algebraMap (Polynomial K) LGamma gAll ^ kp * algebraMap ZPoly LGamma p) *
            (algebraMap (Polynomial K) LGamma gAll * algebraMap ZPoly LGamma (MvPolynomial.X j)) := by ring
        _ = algebraMap O0Ring LGamma ap *
            (algebraMap O0Ring LGamma gRest * algebraMap (Polynomial K) LGamma (gOf j) *
              algebraMap ZPoly LGamma (MvPolynomial.X j)) := by rw [hkp, hsplit]
        _ = algebraMap O0Ring LGamma ap *
            (algebraMap O0Ring LGamma gRest *
              (algebraMap (Polynomial K) LGamma (gOf j) * algebraMap ZPoly LGamma (MvPolynomial.X j))) := by ring
  -- Step 2: Obtain `aΔ ∈ O0Ring` representing `gAll^kΔ * (deltaJac * deltaC0 * deltaArt)`.
  let Δ := deltaJac * deltaC0 * deltaArt
  have hΔne : Δ ≠ 0 := by
    have h0 : evalSeedZ Δ ≠ 0 := by
      simp only [Δ, map_mul]
      exact mul_ne_zero (mul_ne_zero evalSeedZ_deltaJac_ne_zero evalSeedZ_deltaC0_ne_zero)
        evalSeedZ_deltaArt_ne_zero
    intro h; exact h0 (by rw [h, map_zero])
  obtain ⟨aΔ, kΔ, haΔ⟩ := hz_mem Δ
  have haΔne : aΔ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at haΔ
    have hg0 : algebraMap (Polynomial K) LGamma gAll ≠ 0 :=
      fun h => hgAll_ne (tParamL_transcendental (h.trans (map_zero _).symm))
    have hΔL : algebraMap ZPoly LGamma Δ ≠ 0 :=
      fun h => hΔne (IsFractionRing.injective ZPoly LGamma (h.trans (map_zero _).symm))
    exact mul_ne_zero (pow_ne_zero kΔ hg0) hΔL haΔ
  -- Step 3: Pick a finite `K[t]`-generating set `Bfin` of `O0Ring` and clear their `ZPoly`-denominators!
  have hfg : (⊤ : Submodule (Polynomial K) O0Ring).FG := Module.Finite.fg_top
  obtain ⟨Bfin, hBspan⟩ := hfg
  have hfrac : ∀ b : Bfin, ∃ (n d : ZPoly), d ≠ 0 ∧
      algebraMap O0Ring LGamma b.1 * algebraMap ZPoly LGamma d = algebraMap ZPoly LGamma n := by
    intro b
    obtain ⟨⟨n, d⟩, heq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ZPoly) (algebraMap O0Ring LGamma b.1)
    dsimp only at heq
    refine ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
    rw [← heq, mul_comm]
    exact IsLocalization.mk'_spec' LGamma n d
  choose nB dB hdB hEqB using hfrac
  let dAll : ZPoly := ∏ b : Bfin, dB b
  have hdAll_ne : dAll ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hdB b
  obtain ⟨adAll, kdAll, hadAll⟩ := hz_mem dAll
  have hadAll_ne : adAll ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hadAll
    have hg0 : algebraMap (Polynomial K) LGamma gAll ≠ 0 :=
      fun h => hgAll_ne (tParamL_transcendental (h.trans (map_zero _).symm))
    have hdL : algebraMap ZPoly LGamma dAll ≠ 0 :=
      fun h => hdAll_ne (IsFractionRing.injective ZPoly LGamma (h.trans (map_zero _).symm))
    exact mul_ne_zero (pow_ne_zero kdAll hg0) hdL hadAll
  let rgAll : R0 := Polynomial.aeval tParamR0 gAll
  have hrgAll : r0ToLGamma rgAll = algebraMap (Polynomial K) LGamma gAll :=
    r0ToLGamma_aeval_tParamR0 gAll
  -- Set `s := tO * gO * aΔ * adAll ∈ O0Ring`:
  let tO : O0Ring := algebraMap (Polynomial K) O0Ring Polynomial.X
  have htOL : algebraMap O0Ring LGamma tO = tParamL := by
    rw [hpolyO0]
    change polyKToLGamma Polynomial.X = tParamL
    simp [polyKToLGamma]
  have htO_ne : tO ≠ 0 := fun h0 => tParamL_ne_zero (by rw [← htOL, h0, map_zero])
  let gO : O0Ring := algebraMap (Polynomial K) O0Ring gAll
  have hgOL : algebraMap O0Ring LGamma gO = algebraMap (Polynomial K) LGamma gAll := hpolyO0 gAll
  have hgO_ne : gO ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap O0Ring LGamma) h0
    rw [map_zero, hgOL] at h1
    exact hgAll_ne (tParamL_transcendental (h1.trans (map_zero _).symm))
  let s : O0Ring := tO * gO * aΔ * adAll
  have hs_ne : s ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htO_ne hgO_ne) haΔne) hadAll_ne
  have hsL : algebraMap O0Ring LGamma s =
      tParamL * algebraMap (Polynomial K) LGamma gAll * algebraMap O0Ring LGamma aΔ *
        algebraMap O0Ring LGamma adAll := by
    simp only [s, map_mul, htOL, hgOL]
  let rs : R0 :=
    tParamR0 * rgAll * (rgAll ^ kΔ * algebraMap ZPoly R0 Δ) * (rgAll ^ kdAll * algebraMap ZPoly R0 dAll)
  have hrs : r0ToLGamma rs = algebraMap O0Ring LGamma s := by
    rw [hsL, ← haΔ, ← hadAll]
    simp only [rs, map_mul, map_pow, r0ToLGamma_tParamR0, hrgAll, r0ToLGamma_algebraMap]
  refine ⟨s, hs_ne, ?_, ?_, ?_, ?_, ⟨rs, hrs⟩⟩
  · -- (1) Every `z_j` has denominator a power of `s`:
    intro j
    obtain ⟨aj, kj, haj⟩ := hz_mem (MvPolynomial.X j)
    refine ⟨(tO * aΔ * adAll) ^ kj * aj, kj, ?_⟩
    have hs_eq : algebraMap O0Ring LGamma s =
        algebraMap (Polynomial K) LGamma gAll * algebraMap O0Ring LGamma (tO * aΔ * adAll) := by
      rw [hsL, map_mul, map_mul, htOL]; ring
    rw [hs_eq, mul_pow, mul_comm (algebraMap (Polynomial K) LGamma gAll ^ kj), mul_assoc, haj]
    simp only [map_mul, map_pow]
  · -- (2) `Δ = deltaJac * deltaC0 * deltaArt` divides `s` (`k = 1`):
    refine ⟨tO * gO ^ (kΔ + 1) * adAll, 1, ?_⟩
    rw [pow_one, hsL, ← haΔ]
    simp only [Δ, map_mul, map_pow, htOL, hgOL, pow_succ]
    ring
  · -- (3) `tParamL` divides `s`:
    refine ⟨gO * aΔ * adAll, ?_⟩
    rw [hsL]; simp only [map_mul, hgOL]; ring
  · -- (4) Every `b ∈ O0Ring` becomes an element of `R₀` after multiplying by a power of `s`:
    intro b
    have hb_mem : b ∈ Submodule.span (Polynomial K) (Bfin : Set O0Ring) := by
      rw [hBspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb_mem
    · intro x hx
      let xb : Bfin := ⟨x, hx⟩
      let rRest : R0 := algebraMap ZPoly R0 (∏ c ∈ Finset.univ.erase xb, dB c)
      let rNum : R0 := algebraMap ZPoly R0 (nB xb)
      let rDelta : R0 := rgAll ^ kΔ * algebraMap ZPoly R0 Δ
      refine ⟨tParamR0 * rgAll * rDelta * (rgAll ^ kdAll * (rNum * rRest)), 1, ?_⟩
      rw [pow_one, hsL, ← haΔ, ← hadAll]
      have hdSplit : algebraMap ZPoly LGamma dAll * algebraMap O0Ring LGamma x =
          algebraMap ZPoly LGamma (nB xb) * algebraMap ZPoly LGamma (∏ c ∈ Finset.univ.erase xb, dB c) := by
        have h1 : dAll = dB xb * ∏ c ∈ Finset.univ.erase xb, dB c :=
          (Finset.mul_prod_erase Finset.univ dB (Finset.mem_univ xb)).symm
        rw [h1, map_mul, mul_comm (algebraMap ZPoly LGamma (dB xb)), mul_assoc,
          mul_comm _ (algebraMap O0Ring LGamma x), hEqB xb, mul_comm]
      simp only [rDelta, rNum, rRest, map_mul, map_pow, r0ToLGamma_tParamR0, hrgAll, r0ToLGamma_algebraMap]
      calc
        tParamL * algebraMap (Polynomial K) LGamma gAll *
            (algebraMap (Polynomial K) LGamma gAll ^ kΔ * algebraMap ZPoly LGamma Δ) *
            (algebraMap (Polynomial K) LGamma gAll ^ kdAll * algebraMap ZPoly LGamma dAll) *
            algebraMap O0Ring LGamma x
          = tParamL * algebraMap (Polynomial K) LGamma gAll *
            (algebraMap (Polynomial K) LGamma gAll ^ kΔ * algebraMap ZPoly LGamma Δ) *
            (algebraMap (Polynomial K) LGamma gAll ^ kdAll *
              (algebraMap ZPoly LGamma dAll * algebraMap O0Ring LGamma x)) := by ring
        _ = _ := by rw [hdSplit]
    · exact ⟨0, 0, by simp⟩
    · intro x y _ _ ⟨nx, kx, hkx⟩ ⟨ny, ky, hky⟩
      refine ⟨rs ^ ky * nx + rs ^ kx * ny, kx + ky, ?_⟩
      simp only [map_add, map_mul, map_pow, hrs, mul_add]
      have h1 : algebraMap O0Ring LGamma s ^ (kx + ky) * algebraMap O0Ring LGamma x =
          algebraMap O0Ring LGamma s ^ ky * (algebraMap O0Ring LGamma s ^ kx * algebraMap O0Ring LGamma x) := by
        rw [pow_add]; ring
      have h2 : algebraMap O0Ring LGamma s ^ (kx + ky) * algebraMap O0Ring LGamma y =
          algebraMap O0Ring LGamma s ^ kx * (algebraMap O0Ring LGamma s ^ ky * algebraMap O0Ring LGamma y) := by
        rw [pow_add]; ring
      rw [h1, h2, hkx, hky]
    · intro p x _ ⟨nx, kx, hkx⟩
      refine ⟨Polynomial.aeval tParamR0 p * nx, kx, ?_⟩
      have hsm : algebraMap O0Ring LGamma (p • x) =
          algebraMap (Polynomial K) LGamma p * algebraMap O0Ring LGamma x := by
        rw [Algebra.smul_def, map_mul, hpolyO0]
      rw [hsm, map_mul r0ToLGamma, r0ToLGamma_aeval_tParamR0, ← hkx]
      ring

/-! ### Seed-Compatible Base `B₀`, Smooth Open Ring `R₁`, `derR1`, and `Ω¹_{R₁/K} ≃ R₁` -/

/-- The single polynomial denominator `Δ_seed = deltaJac * deltaC0 * deltaArt ∈ ℂ[z]` which is
nonzero at `seedZ`. -/
def deltaSeed : ZPoly := deltaJac * deltaC0 * deltaArt

theorem evalSeedZ_deltaSeed_ne_zero : evalSeedZ deltaSeed ≠ 0 := by
  simp only [deltaSeed, map_mul]
  exact mul_ne_zero (mul_ne_zero evalSeedZ_deltaJac_ne_zero evalSeedZ_deltaC0_ne_zero)
    evalSeedZ_deltaArt_ne_zero

theorem deltaSeed_ne_zero : deltaSeed ≠ 0 :=
  fun h0 => evalSeedZ_deltaSeed_ne_zero (by rw [h0, map_zero])

/-- Seed-compatible localization `B₀ = ℂ[z][1 / (deltaJac * deltaC0 * deltaArt)]`, admitting both
the seed evaluation `evalSeedB0 : B₀ →+* ℂ` and the injective inclusion `b0ToR1 : B₀ ↪ R₁`. -/
def B0 : Type := Localization.Away deltaSeed

instance : CommRing B0 := inferInstanceAs (CommRing (Localization.Away deltaSeed))
instance : Algebra ZPoly B0 := inferInstanceAs (Algebra ZPoly (Localization.Away deltaSeed))
instance : IsLocalization.Away deltaSeed B0 :=
  inferInstanceAs (IsLocalization.Away deltaSeed (Localization.Away deltaSeed))
instance : IsDomain B0 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors B0
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr deltaSeed_ne_zero))

/-- Seed evaluation `evalSeedB0 : B₀ →+* ℂ` extending `evalSeedZ`. -/
def evalSeedB0 : B0 →+* ℂ :=
  IsLocalization.Away.lift deltaSeed (g := evalSeedZ) (isUnit_iff_ne_zero.mpr evalSeedZ_deltaSeed_ne_zero)

theorem evalSeedB0_algebraMap (p : ZPoly) :
    evalSeedB0 (algebraMap ZPoly B0 p) = evalSeedZ p :=
  IsLocalization.Away.lift_eq deltaSeed _ p

/-- Chosen nonzero smooth-open denominator `sOpen ∈ O0Ring`. -/
def sOpen : O0Ring := Classical.choose exists_smoothOpenDenom

theorem sOpen_ne_zero : sOpen ≠ 0 := (Classical.choose_spec exists_smoothOpenDenom).1

theorem sOpen_clears_zVar (j : Fin 45) :
    ∃ (a : O0Ring) (k : ℕ),
      (algebraMap O0Ring LGamma sOpen) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
        algebraMap O0Ring LGamma a :=
  (Classical.choose_spec exists_smoothOpenDenom).2.1 j

theorem sOpen_div_deltaSeed :
    ∃ (a : O0Ring) (k : ℕ),
      (algebraMap O0Ring LGamma sOpen) ^ k =
        algebraMap O0Ring LGamma a * algebraMap ZPoly LGamma deltaSeed :=
  (Classical.choose_spec exists_smoothOpenDenom).2.2.1

theorem sOpen_div_tParam :
    ∃ (a : O0Ring),
      algebraMap O0Ring LGamma sOpen = algebraMap O0Ring LGamma a * tParamL :=
  (Classical.choose_spec exists_smoothOpenDenom).2.2.2.1

theorem sOpen_clears_O0_to_R0 (b : O0Ring) :
    ∃ (n : R0) (k : ℕ),
      (algebraMap O0Ring LGamma sOpen) ^ k * algebraMap O0Ring LGamma b = r0ToLGamma n :=
  (Classical.choose_spec exists_smoothOpenDenom).2.2.2.2.1 b

/-- Representative `sOpenR0 ∈ R₀` of `sOpen`. -/
def sOpenR0 : R0 := Classical.choose (Classical.choose_spec exists_smoothOpenDenom).2.2.2.2.2

theorem r0ToLGamma_sOpenR0 : r0ToLGamma sOpenR0 = algebraMap O0Ring LGamma sOpen :=
  Classical.choose_spec (Classical.choose_spec exists_smoothOpenDenom).2.2.2.2.2

theorem sOpenR0_ne_zero : sOpenR0 ≠ 0 := by
  intro h0
  have h1 := r0ToLGamma_sOpenR0
  rw [h0, map_zero] at h1
  exact sOpen_ne_zero (o0_algebraMap_injective (h1.symm.trans (map_zero _).symm))

/-- Smooth affine open coordinate ring `R₁ = O0Ring[1 / sOpen]`. -/
def R1 : Type := Localization.Away sOpen

instance : CommRing R1 := inferInstanceAs (CommRing (Localization.Away sOpen))
instance : Algebra O0Ring R1 := inferInstanceAs (Algebra O0Ring (Localization.Away sOpen))
instance : IsLocalization.Away sOpen R1 :=
  inferInstanceAs (IsLocalization.Away sOpen (Localization.Away sOpen))
instance : IsDomain R1 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors R1
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr sOpen_ne_zero))
instance : Algebra K R1 :=
  ((algebraMap O0Ring R1).comp (algebraMap K O0Ring)).toAlgebra
instance : IsScalarTower K O0Ring R1 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Canonical embedding `R₁ ↪ L_Γ`. -/
def r1ToLGamma : R1 →+* LGamma :=
  IsLocalization.Away.lift sOpen (g := algebraMap O0Ring LGamma)
    (isUnit_iff_ne_zero.mpr (fun h0 => sOpen_ne_zero (o0_algebraMap_injective (h0.trans (map_zero _).symm))))

theorem r1ToLGamma_algebraMap (a : O0Ring) :
    r1ToLGamma (algebraMap O0Ring R1 a) = algebraMap O0Ring LGamma a :=
  IsLocalization.Away.lift_eq sOpen _ a

theorem r1ToLGamma_algebraMap_K (c : K) :
    r1ToLGamma (algebraMap K R1 c) = algebraMap K LGamma c := by
  rw [IsScalarTower.algebraMap_apply K O0Ring R1, r1ToLGamma_algebraMap]
  exact (IsScalarTower.algebraMap_apply K O0Ring LGamma c).symm

theorem r1ToLGamma_injective : Function.Injective r1ToLGamma := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpen) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpen) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers sOpen := ⟨sOpen ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers sOpen := ⟨sOpen ^ k2, ⟨k2, rfl⟩⟩
  have hmul : r1ToLGamma (algebraMap O0Ring R1 (a1 * sOpen ^ k2)) =
      r1ToLGamma (algebraMap O0Ring R1 (a2 * sOpen ^ k1)) := by
    have h1 : algebraMap O0Ring R1 a1 =
        IsLocalization.mk' R1 a1 m1 * algebraMap O0Ring R1 (sOpen ^ k1) :=
      (IsLocalization.mk'_spec' R1 a1 m1).symm.trans (mul_comm _ _)
    have h2 : algebraMap O0Ring R1 a2 =
        IsLocalization.mk' R1 a2 m2 * algebraMap O0Ring R1 (sOpen ^ k2) :=
      (IsLocalization.mk'_spec' R1 a2 m2).symm.trans (mul_comm _ _)
    simp only [map_mul, h1, h2]
    change (r1ToLGamma (IsLocalization.mk' R1 a1 m1) * r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k1))) *
        r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k2)) =
      (r1ToLGamma (IsLocalization.mk' R1 a2 m2) * r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k2))) *
        r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k1))
    rw [hxy]; ring
  rw [r1ToLGamma_algebraMap, r1ToLGamma_algebraMap] at hmul
  have heq : a1 * sOpen ^ k2 = a2 * sOpen ^ k1 := o0_algebraMap_injective hmul
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap O0Ring R1) (by
    change sOpen ^ k2 * a1 = sOpen ^ k1 * a2
    rw [mul_comm, mul_comm (sOpen ^ k1), heq])

/-- The 45 norm-contact coordinates `z_j ∈ R₁`. -/
def zVarsR1 (j : Fin 45) : R1 :=
  let a := Classical.choose (sOpen_clears_zVar j)
  let k := Classical.choose (Classical.choose_spec (sOpen_clears_zVar j))
  IsLocalization.mk' R1 a (⟨sOpen ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers sOpen)

theorem r1ToLGamma_zVarsR1 (j : Fin 45) :
    r1ToLGamma (zVarsR1 j) = algebraMap ZPoly LGamma (MvPolynomial.X j) := by
  let a := Classical.choose (sOpen_clears_zVar j)
  let k := Classical.choose (Classical.choose_spec (sOpen_clears_zVar j))
  have hspec : (algebraMap O0Ring LGamma sOpen) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
      algebraMap O0Ring LGamma a :=
    Classical.choose_spec (Classical.choose_spec (sOpen_clears_zVar j))
  have hsne : (algebraMap O0Ring LGamma sOpen) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => sOpen_ne_zero (o0_algebraMap_injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hsne
  rw [hspec]
  have hmk : algebraMap O0Ring R1 (sOpen ^ k) * zVarsR1 j = algebraMap O0Ring R1 a :=
    IsLocalization.mk'_spec' R1 a (⟨sOpen ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers sOpen)
  have hmap := congrArg r1ToLGamma hmk
  rw [map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, map_pow] at hmap
  exact hmap

/-- Canonical embedding `ℂ[z_0..z_44] ↪ R₁`. -/
def zPolyToR1 : ZPoly →+* R1 :=
  MvPolynomial.eval₂Hom ((algebraMap K R1).comp (algebraMap ℂ K)) zVarsR1

theorem r1ToLGamma_zPolyToR1 (p : ZPoly) :
    r1ToLGamma (zPolyToR1 p) = algebraMap ZPoly LGamma p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : zPolyToR1 (MvPolynomial.C c) = algebraMap K R1 (algebraMap ℂ K c) :=
      MvPolynomial.eval₂Hom_C _ _ c
    rw [hC, r1ToLGamma_algebraMap_K]
    have h1 : algebraMap ℂ K c = algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c) :=
      IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly K c
    rw [h1]
    change kToLGamma (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c)) = _
    rw [kToLGamma_algebraMap]
    simp [psiPullback]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    have hX : zPolyToR1 (MvPolynomial.X j) = zVarsR1 j := MvPolynomial.eval₂Hom_X' _ _ j
    rw [map_mul, map_mul, map_mul, ih, hX, r1ToLGamma_zVarsR1]

theorem zPolyToR1_injective : Function.Injective zPolyToR1 := fun p q h =>
  IsFractionRing.injective ZPoly LGamma (by
    rw [← r1ToLGamma_zPolyToR1, ← r1ToLGamma_zPolyToR1, h])

theorem zPolyToR1_comp_psiPullback (a : FptSymbols.ParamPoly) :
    zPolyToR1 (psiPullback ℂ a) = algebraMap K R1 (algebraMap FptSymbols.ParamPoly K a) := by
  apply r1ToLGamma_injective
  rw [r1ToLGamma_zPolyToR1, r1ToLGamma_algebraMap_K]
  exact (kToLGamma_algebraMap a).symm

/-- Canonical `K`-algebra embedding `R₀ ↪ R₁`. -/
def r0ToR1 : R0 →+* R1 :=
  IsLocalization.lift (M := psiSubmonoid) (g := zPolyToR1) (by
    rintro ⟨_, p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at hp
    change IsUnit (zPolyToR1 (psiPullback ℂ p))
    rw [zPolyToR1_comp_psiPullback]
    have hpK : algebraMap FptSymbols.ParamPoly K p ≠ 0 :=
      fun h0 => hp (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hpK).map (algebraMap K R1))

theorem r0ToR1_algebraMap (p : ZPoly) : r0ToR1 (algebraMap ZPoly R0 p) = zPolyToR1 p :=
  IsLocalization.lift_eq (M := psiSubmonoid) _ p

theorem r1ToLGamma_r0ToR1 (x : R0) : r1ToLGamma (r0ToR1 x) = r0ToLGamma x := by
  obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid x
  dsimp only
  have hmne : algebraMap ZPoly LGamma m.1 ≠ 0 :=
    fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp (psiSubmonoid_le_nonZeroDivisors m.2)
      (IsFractionRing.injective ZPoly LGamma (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ hmne
  have hspec := IsLocalization.mk'_spec' R0 p m
  have h1 := congrArg (fun u => r1ToLGamma (r0ToR1 u)) hspec
  have h2 := congrArg r0ToLGamma hspec
  simp only [map_mul, r0ToR1_algebraMap, r1ToLGamma_zPolyToR1, r0ToLGamma_algebraMap] at h1 h2
  rw [h1, h2]

theorem r0ToR1_injective : Function.Injective r0ToR1 := fun x y h =>
  r0ToLGamma_injective (by rw [← r1ToLGamma_r0ToR1, ← r1ToLGamma_r0ToR1, h])

theorem r0ToR1_sOpenR0 : r0ToR1 sOpenR0 = algebraMap O0Ring R1 sOpen := by
  apply r1ToLGamma_injective
  rw [r1ToLGamma_r0ToR1, r0ToLGamma_sOpenR0, r1ToLGamma_algebraMap]

theorem r0ToR1_algebraMap_K (c : K) : r0ToR1 (algebraMap K R0 c) = algebraMap K R1 c := by
  apply r1ToLGamma_injective
  rw [r1ToLGamma_r0ToR1, r1ToLGamma_algebraMap_K]
  rfl

/-- `K`-algebra hom `R₀ →ₐ[K] R₁`. -/
def r0ToR1Alg : R0 →ₐ[K] R1 where
  __ := r0ToR1
  commutes' := r0ToR1_algebraMap_K

/-- `K`-algebra isomorphism `R₀[1/sOpenR0] ≃ₐ[K] R₁ = O0Ring[1/sOpen]`. -/
def locR0ToR1 : Localization.Away sOpenR0 →+* R1 :=
  IsLocalization.Away.lift (S := Localization.Away sOpenR0) sOpenR0 (g := r0ToR1) (by
    rw [r0ToR1_sOpenR0]
    exact IsLocalization.Away.algebraMap_isUnit sOpen)

theorem locR0ToR1_algebraMap (x : R0) :
    locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) x) = r0ToR1 x :=
  IsLocalization.Away.lift_eq (S := Localization.Away sOpenR0) sOpenR0 _ x

theorem locR0ToR1_bijective : Function.Bijective locR0ToR1 := by
  constructor
  · intro x y hxy
    obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpenR0) x
    obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpenR0) y
    dsimp only at hxy ⊢
    let m1 : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ k1, ⟨k1, rfl⟩⟩
    let m2 : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ k2, ⟨k2, rfl⟩⟩
    have hmul : r0ToR1 (a1 * sOpenR0 ^ k2) = r0ToR1 (a2 * sOpenR0 ^ k1) := by
      have h1 : algebraMap R0 (Localization.Away sOpenR0) a1 =
          IsLocalization.mk' (Localization.Away sOpenR0) a1 m1 *
            algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k1) :=
        (IsLocalization.mk'_spec' (Localization.Away sOpenR0) a1 m1).symm.trans (mul_comm _ _)
      have h2 : algebraMap R0 (Localization.Away sOpenR0) a2 =
          IsLocalization.mk' (Localization.Away sOpenR0) a2 m2 *
            algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k2) :=
        (IsLocalization.mk'_spec' (Localization.Away sOpenR0) a2 m2).symm.trans (mul_comm _ _)
      rw [← locR0ToR1_algebraMap, ← locR0ToR1_algebraMap]
      simp only [map_mul, h1, h2]
      change (locR0ToR1 (IsLocalization.mk' (Localization.Away sOpenR0) a1 m1) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k1))) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k2)) =
        (locR0ToR1 (IsLocalization.mk' (Localization.Away sOpenR0) a2 m2) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k2))) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k1))
      rw [hxy]; ring
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap R0 (Localization.Away sOpenR0)) (by
      change sOpenR0 ^ k2 * a1 = sOpenR0 ^ k1 * a2
      rw [mul_comm, mul_comm (sOpenR0 ^ k1), r0ToR1_injective hmul])
  · intro y
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpen) y
    dsimp only
    obtain ⟨n, j, hnj⟩ := sOpen_clears_O0_to_R0 b
    let mjk : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ (j + k), ⟨j + k, rfl⟩⟩
    refine ⟨IsLocalization.mk' (Localization.Away sOpenR0) n mjk, ?_⟩
    apply r1ToLGamma_injective
    have hsne : (algebraMap O0Ring LGamma sOpen) ^ (j + k) ≠ 0 :=
      pow_ne_zero (j + k) (fun h0 => sOpen_ne_zero (o0_algebraMap_injective (h0.trans (map_zero _).symm)))
    apply mul_left_cancel₀ hsne
    have h1 := congrArg (fun u => r1ToLGamma (locR0ToR1 u))
      (IsLocalization.mk'_spec' (Localization.Away sOpenR0) n mjk)
    rw [map_mul, map_mul, locR0ToR1_algebraMap, locR0ToR1_algebraMap, map_pow, map_pow,
      r0ToR1_sOpenR0, r1ToLGamma_algebraMap, r1ToLGamma_r0ToR1] at h1
    have h2 := congrArg r1ToLGamma (IsLocalization.mk'_spec' R1 b (⟨sOpen ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers sOpen))
    rw [map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, map_pow] at h2
    rw [h1, ← hnj, pow_add, mul_assoc, h2]

/-- Units `deltaSeed`, `deltaJac`, `deltaC0`, `deltaArt`, and `t = z_43` in `R₁`. -/
theorem isUnit_zPolyToR1_deltaSeed : IsUnit (zPolyToR1 deltaSeed) := by
  obtain ⟨a, k, hak⟩ := sOpen_div_deltaSeed
  have heq : (algebraMap O0Ring R1 sOpen) ^ k = algebraMap O0Ring R1 a * zPolyToR1 deltaSeed := by
    apply r1ToLGamma_injective
    rw [map_pow, map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, r1ToLGamma_zPolyToR1, hak]
  have hu : IsUnit ((algebraMap O0Ring R1 sOpen) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit sOpen).pow k
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem isUnit_zPolyToR1_deltaJac : IsUnit (zPolyToR1 deltaJac) := by
  have hu := isUnit_zPolyToR1_deltaSeed
  simp only [deltaSeed, map_mul] at hu
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)

theorem isUnit_zPolyToR1_deltaC0 : IsUnit (zPolyToR1 deltaC0) := by
  have hu := isUnit_zPolyToR1_deltaSeed
  simp only [deltaSeed, map_mul] at hu
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)

theorem isUnit_zPolyToR1_deltaArt : IsUnit (zPolyToR1 deltaArt) := by
  have hu := isUnit_zPolyToR1_deltaSeed
  simp only [deltaSeed, map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

def tParamR1 : R1 := zVarsR1 ⟨43, by omega⟩

theorem isUnit_tParamR1 : IsUnit tParamR1 := by
  obtain ⟨a, ha⟩ := sOpen_div_tParam
  have heq : algebraMap O0Ring R1 sOpen = algebraMap O0Ring R1 a * tParamR1 := by
    apply r1ToLGamma_injective
    rw [map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, tParamR1, r1ToLGamma_zVarsR1, ha]
    rfl
  have hu : IsUnit (algebraMap O0Ring R1 sOpen) := IsLocalization.Away.algebraMap_isUnit sOpen
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- Canonical injective ring hom `b0ToR1 : B₀ ↪ R₁`. -/
def b0ToR1 : B0 →+* R1 :=
  IsLocalization.Away.lift deltaSeed (g := zPolyToR1) isUnit_zPolyToR1_deltaSeed

theorem b0ToR1_algebraMap (p : ZPoly) : b0ToR1 (algebraMap ZPoly B0 p) = zPolyToR1 p :=
  IsLocalization.Away.lift_eq deltaSeed _ p

theorem b0ToR1_injective : Function.Injective b0ToR1 := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers deltaSeed) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers deltaSeed) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers deltaSeed := ⟨deltaSeed ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers deltaSeed := ⟨deltaSeed ^ k2, ⟨k2, rfl⟩⟩
  have hmul : zPolyToR1 (a1 * deltaSeed ^ k2) = zPolyToR1 (a2 * deltaSeed ^ k1) := by
    have h1 : algebraMap ZPoly B0 a1 =
        IsLocalization.mk' B0 a1 m1 * algebraMap ZPoly B0 (deltaSeed ^ k1) :=
      (IsLocalization.mk'_spec' B0 a1 m1).symm.trans (mul_comm _ _)
    have h2 : algebraMap ZPoly B0 a2 =
        IsLocalization.mk' B0 a2 m2 * algebraMap ZPoly B0 (deltaSeed ^ k2) :=
      (IsLocalization.mk'_spec' B0 a2 m2).symm.trans (mul_comm _ _)
    rw [← b0ToR1_algebraMap, ← b0ToR1_algebraMap]
    simp only [map_mul, h1, h2]
    change (b0ToR1 (IsLocalization.mk' B0 a1 m1) * b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k1))) *
        b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k2)) =
      (b0ToR1 (IsLocalization.mk' B0 a2 m2) * b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k2))) *
        b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k1))
    rw [hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap ZPoly B0) (by
    change deltaSeed ^ k2 * a1 = deltaSeed ^ k1 * a2
    rw [mul_comm, mul_comm (deltaSeed ^ k1), zPolyToR1_injective hmul])

/-- The universal norm-contact polynomials lifted to `R₁[a, b, c, d]`. -/
def Q1_R1 : MvPolynomial (Fin 4) R1 := polyQ1 zVarsR1
def Q2_R1 : MvPolynomial (Fin 4) R1 := polyQ2 zVarsR1
def g2_R1 : MvPolynomial (Fin 4) R1 := polyG2 zVarsR1
def A_R1 : MvPolynomial (Fin 4) R1 := polyA zVarsR1
def B_R1 : MvPolynomial (Fin 4) R1 := polyB zVarsR1
def h_R1 : MvPolynomial (Fin 4) R1 := polyCurveH zVarsR1

theorem psiPoly_zVarsR1_eq_genericH :
    psiPoly zVarsR1 = MvPolynomial.map (algebraMap K R1) FptSymbols.genericH := by
  have hz : (fun j : Fin 45 => zPolyToR1 (zVars j)) = zVarsR1 := by
    funext j; simp [zVars, zPolyToR1]
  have h1 : MvPolynomial.map zPolyToR1 (psiPoly zVars) = psiPoly zVarsR1 := by
    rw [map_psiPoly, hz]
  rw [← h1, ← map_universalH_psiPullback, MvPolynomial.map_map]
  have hcomp : zPolyToR1.comp (psiPullback ℂ).toRingHom =
      (algebraMap K R1).comp (algebraMap FptSymbols.ParamPoly K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; exact zPolyToR1_comp_psiPullback (MvPolynomial.C c)
    · intro e; exact zPolyToR1_comp_psiPullback (MvPolynomial.X e)
  rw [hcomp, ← MvPolynomial.map_map]
  rfl

/-- Elementary quotient-rule extension of any `R`-derivation `D : A → B` along an `R`-algebra
localization `A → S`, returning both the extended derivation and its agreement on `A`. -/
theorem exists_derivation_of_localization {R A S B : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A S] [IsScalarTower R A S]
    (M : Submonoid A) [IsLocalization M S]
    (f : A →+* B) (hfM : ∀ m ∈ M, IsUnit (f m))
    (hfR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r)
    (D : A → B) (hD_add : ∀ x y, D (x + y) = D x + D y)
    (hD_mul : ∀ x y, D (x * y) = f x * D y + f y * D x)
    (hD_alg : ∀ r : R, D (algebraMap R A r) = 0) :
    letI : Algebra S B := (IsLocalization.lift (M := M) (g := f) (fun y => hfM y.1 y.2)).toAlgebra
    ∃ D' : Derivation R S B, ∀ a : A, D' (algebraMap A S a) = D a := by
  let g : S →+* B := IsLocalization.lift (M := M) (g := f) (fun y => hfM y.1 y.2)
  let _ : Algebra S B := g.toAlgebra
  have hg_alg : ∀ a : A, g (algebraMap A S a) = f a := IsLocalization.lift_eq (M := M) _
  have hD_lift : ∀ (a1 a2 : A) (m1 m2 : M),
      IsLocalization.mk' S a1 m1 = IsLocalization.mk' S a2 m2 →
      (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) =
        (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by
    intro a1 a2 m1 m2 hmk
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := M) (S := S) (IsLocalization.mk'_eq_iff_eq.mp hmk)
    have hc' : c.1 * (a1 * m2.1) = c.1 * (a2 * m1.1) := by
      have hc1 : c.1 * (m2.1 * a1) = c.1 * (m1.1 * a2) := hc
      linear_combination hc1
    have hD_eq := congrArg D hc'
    simp only [hD_mul, map_mul] at hD_eq
    have hfc_eq : f c.1 * (f a1 * f m2.1) = f c.1 * (f a2 * f m1.1) := by
      simpa only [map_mul] using congrArg f hc'
    have huC := hfM c.1 c.2
    have hfm : f a1 * f m2.1 = f a2 * f m1.1 := huC.mul_left_cancel hfc_eq
    have hstep1 : f c.1 * (f a1 * D m2.1 + f m2.1 * D a1) =
        f c.1 * (f a2 * D m1.1 + f m1.1 * D a2) := by
      have h1 : f c.1 * (f a1 * D m2.1 + f m2.1 * D a1) + f a1 * f m2.1 * D c.1 =
          f c.1 * (f a2 * D m1.1 + f m1.1 * D a2) + f a2 * f m1.1 * D c.1 := by
        linear_combination hD_eq
      rw [hfm] at h1
      exact add_right_cancel h1
    have hstep2 : f a1 * D m2.1 + f m2.1 * D a1 = f a2 * D m1.1 + f m1.1 * D a2 :=
      huC.mul_left_cancel hstep1
    have hcross : f m2.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) =
        f m1.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by
      calc
        f m2.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1)
          = f m1.1 * f m2.1 * (f m2.1 * D a1) - f m2.1 * (f a1 * f m2.1) * D m1.1 := by ring
        _ = f m1.1 * f m2.1 * (f m2.1 * D a1) - f m2.1 * (f a2 * f m1.1) * D m1.1 := by rw [hfm]
        _ = f m1.1 * f m2.1 * (f m2.1 * D a1 - f a2 * D m1.1) := by ring
        _ = f m1.1 * f m2.1 * (f m1.1 * D a2 - f a1 * D m2.1) := by
          congr 1; linear_combination hstep2
        _ = f m1.1 ^ 2 * (f m2.1 * D a2) - f m1.1 * (f a1 * f m2.1) * D m2.1 := by ring
        _ = f m1.1 ^ 2 * (f m2.1 * D a2) - f m1.1 * (f a2 * f m1.1) * D m2.1 := by rw [hfm]
        _ = f m1.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by ring
    have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
    have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
    have hinv := congrArg (fun z => (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * z) hcross
    have hL : (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 *
        (f m2.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1)) =
        (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) := by
      have : ((hfM m2.1 m2.2).unit⁻¹.1 * f m2.1) ^ 2 = 1 := by rw [hu2, one_pow]
      linear_combination (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) * this
    have hR : (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 *
        (f m1.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1)) =
        (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by
      have : ((hfM m1.1 m1.2).unit⁻¹.1 * f m1.1) ^ 2 = 1 := by rw [hu1, one_pow]
      linear_combination (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) * this
    rw [hL, hR] at hinv
    exact hinv
  let toFun : S → B := fun s =>
    let p := Classical.choose (IsLocalization.mk'_surjective M s)
    (hfM p.2.1 p.2.2).unit⁻¹.1 ^ 2 * (f p.2.1 * D p.1 - f p.1 * D p.2.1)
  have htoFun_mk' : ∀ (a : A) (m : M),
      toFun (IsLocalization.mk' S a m) =
        (hfM m.1 m.2).unit⁻¹.1 ^ 2 * (f m.1 * D a - f a * D m.1) := by
    intro a m
    let p := Classical.choose (IsLocalization.mk'_surjective M (IsLocalization.mk' S a m))
    have hspec : IsLocalization.mk' S p.1 p.2 = IsLocalization.mk' S a m :=
      Classical.choose_spec (IsLocalization.mk'_surjective M (IsLocalization.mk' S a m))
    exact hD_lift p.1 a p.2 m hspec
  have htoFun_alg : ∀ a : A, toFun (algebraMap A S a) = D a := by
    intro a
    rw [← IsLocalization.mk'_one (M := M) S a, htoFun_mk']
    have hD1 : D 1 = 0 := by
      have := hD_alg 1
      rwa [map_one] at this
    have hu1 : (hfM (1 : M).1 (1 : M).2).unit⁻¹.1 = 1 := by
      have h := (hfM (1 : M).1 (1 : M).2).val_inv_mul
      change (hfM (1 : M).1 (1 : M).2).unit⁻¹.1 * f 1 = 1 at h
      rwa [map_one, mul_one] at h
    rw [hu1, one_pow, one_mul]
    change f 1 * D a - f a * D 1 = D a
    rw [map_one, hD1, one_mul, mul_zero, sub_zero]
  have hadd : ∀ x y : S, toFun (x + y) = toFun x + toFun y := by
    intro x y
    obtain ⟨⟨a1, m1⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a2, m2⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only
    rw [← IsLocalization.mk'_add, htoFun_mk', htoFun_mk', htoFun_mk']
    have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
    have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
    have hu12 : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 * (f m1.1 * f m2.1) = 1 := by
      simpa only [Submonoid.coe_mul, map_mul] using (hfM (m1 * m2).1 (m1 * m2).2).val_inv_mul
    have hinv12 : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 =
        (hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1 := by
      have hu12_eq : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 * f (m1 * m2).1 =
          ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1 * m2).1 := by
        rw [(hfM (m1 * m2).1 (m1 * m2).2).val_inv_mul]
        change 1 = ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1.1 * m2.1)
        rw [map_mul]
        linear_combination -hu1 - (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 * hu2
      exact (hfM (m1 * m2).1 (m1 * m2).2).mul_right_cancel hu12_eq
    rw [hinv12]
    simp only [Submonoid.coe_mul, map_add, map_mul, hD_add, hD_mul]
    linear_combination
      ((hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1)) *
        ((hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 + 1) * hu2 +
      ((hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1)) *
        ((hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 + 1) * hu1
  have hleib : ∀ x y : S, toFun (x * y) = x • toFun y + y • toFun x := by
    intro x y
    obtain ⟨⟨a1, m1⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a2, m2⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only
    rw [← IsLocalization.mk'_mul, htoFun_mk', htoFun_mk', htoFun_mk']
    have hg1 : g (IsLocalization.mk' S a1 m1) = f a1 * (hfM m1.1 m1.2).unit⁻¹.1 := by
      have hspec := congrArg g (IsLocalization.mk'_spec' S a1 m1)
      rw [map_mul, hg_alg, hg_alg] at hspec
      have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
      calc
        g (IsLocalization.mk' S a1 m1)
          = ((hfM m1.1 m1.2).unit⁻¹.1 * f m1.1) * g (IsLocalization.mk' S a1 m1) := by rw [hu1, one_mul]
        _ = (hfM m1.1 m1.2).unit⁻¹.1 * (f m1.1 * g (IsLocalization.mk' S a1 m1)) := by ring
        _ = (hfM m1.1 m1.2).unit⁻¹.1 * f a1 := by rw [hspec]
        _ = f a1 * (hfM m1.1 m1.2).unit⁻¹.1 := mul_comm _ _
    have hg2 : g (IsLocalization.mk' S a2 m2) = f a2 * (hfM m2.1 m2.2).unit⁻¹.1 := by
      have hspec := congrArg g (IsLocalization.mk'_spec' S a2 m2)
      rw [map_mul, hg_alg, hg_alg] at hspec
      have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
      calc
        g (IsLocalization.mk' S a2 m2)
          = ((hfM m2.1 m2.2).unit⁻¹.1 * f m2.1) * g (IsLocalization.mk' S a2 m2) := by rw [hu2, one_mul]
        _ = (hfM m2.1 m2.2).unit⁻¹.1 * (f m2.1 * g (IsLocalization.mk' S a2 m2)) := by ring
        _ = (hfM m2.1 m2.2).unit⁻¹.1 * f a2 := by rw [hspec]
        _ = f a2 * (hfM m2.1 m2.2).unit⁻¹.1 := mul_comm _ _
    have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
    have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
    have hinv12 : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 =
        (hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1 := by
      have hu12_eq : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 * f (m1 * m2).1 =
          ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1 * m2).1 := by
        rw [(hfM (m1 * m2).1 (m1 * m2).2).val_inv_mul]
        change 1 = ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1.1 * m2.1)
        rw [map_mul]
        linear_combination -hu1 - (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 * hu2
      exact (hfM (m1 * m2).1 (m1 * m2).2).mul_right_cancel hu12_eq
    change _ = g (IsLocalization.mk' S a1 m1) * _ + g (IsLocalization.mk' S a2 m2) * _
    rw [hg1, hg2, hinv12]
    simp only [Submonoid.coe_mul, map_mul, hD_mul]
    linear_combination
      (hfM m1.1 m1.2).unit⁻¹.1 * f a1 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) * hu1 +
      (hfM m2.1 m2.2).unit⁻¹.1 * f a2 * (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) * hu2
  have hmap_smul : ∀ (r : R) (x : S), toFun (r • x) = r • toFun x := by
    intro r x
    rw [Algebra.smul_def, hleib, IsScalarTower.algebraMap_apply R A S, htoFun_alg, hD_alg,
      smul_zero, add_zero, Algebra.smul_def, Algebra.smul_def]
    change g (algebraMap A S (algebraMap R A r)) * toFun x = algebraMap R B r * toFun x
    rw [hg_alg, hfR]
  exact
    ⟨{ toFun := toFun
       map_add' := hadd
       map_smul' := hmap_smul
       map_one_eq_zero' := by
         have := htoFun_alg 1
         rw [map_one] at this
         have hD1 := hD_alg 1
         rw [map_one] at hD1
         exact this.trans hD1
       leibniz' := hleib }, htoFun_alg⟩

/-- Existence of the exact `K`-derivation `d/dt : Derivation K R₁ R₁` along `U₁`. -/
theorem exists_derR1 :
    ∃ D : Derivation K R1 R1,
      ∀ j : Fin 45, D (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1 := by
  let invΔ : R1 := isUnit_zPolyToR1_deltaJac.unit⁻¹.1
  let dZ : ZPoly → R1 := fun p =>
    ∑ j : Fin 45, zPolyToR1 (vPoly j) * invΔ * zPolyToR1 (MvPolynomial.pderiv j p)
  have hdZ_add : ∀ x y, dZ (x + y) = dZ x + dZ y := fun x y => by
    simp only [dZ, map_add, mul_add, Finset.sum_add_distrib]
  have hdZ_mul : ∀ x y, dZ (x * y) = zPolyToR1 x * dZ y + zPolyToR1 y * dZ x := fun x y => by
    simp only [dZ, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  have hdZ_C : ∀ c : ℂ, dZ (algebraMap ℂ ZPoly c) = 0 := fun c => by
    apply Finset.sum_eq_zero; intro j _
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, map_zero, mul_zero]
  have hdZ_psi : ∀ a : FptSymbols.ParamPoly, dZ (psiPullback ℂ a) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simpa [psiPullback, MvPolynomial.aeval_C] using hdZ_C c
    | add p q hp hq => rw [map_add, hdZ_add, hp, hq, add_zero]
    | mul_X p e ih =>
      rw [map_mul, hdZ_mul, ih, mul_zero, add_zero]
      have hX : dZ (psiPullback ℂ (MvPolynomial.X e)) = 0 := by
        simp only [psiPullback, MvPolynomial.aeval_X, dZ, pderiv_psiCoordPoly_eq_psiJac]
        have h0 := congrArg zPolyToR1 (congrFun psiJac_mulVec_vPoly e)
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h0
        have h1 : (∑ j : Fin 45, zPolyToR1 (vPoly j) * invΔ * zPolyToR1 (psiJac zVars e j)) =
            invΔ * ∑ j : Fin 45, zPolyToR1 (psiJac zVars e j) * zPolyToR1 (vPoly j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h0, mul_zero]
      rw [hX, mul_zero]
  have hpsiUnit : ∀ m ∈ psiSubmonoid, IsUnit (zPolyToR1 m) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at hp
    change IsUnit (zPolyToR1 (psiPullback ℂ p))
    rw [zPolyToR1_comp_psiPullback]
    have hpK : algebraMap FptSymbols.ParamPoly K p ≠ 0 :=
      fun h0 => hp (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hpK).map (algebraMap K R1)
  let _ : Algebra ℂ R1 := ((algebraMap K R1).comp (algebraMap ℂ K)).toAlgebra
  let _ : Algebra R0 R1 := (IsLocalization.lift (M := psiSubmonoid) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2)).toAlgebra
  obtain ⟨derR0C, hderR0_alg⟩ :=
    exists_derivation_of_localization (R := ℂ) (A := ZPoly) (S := R0) (B := R1) psiSubmonoid
      zPolyToR1 hpsiUnit (fun c => by
        rw [MvPolynomial.algebraMap_eq, zPolyToR1, MvPolynomial.eval₂Hom_C]; rfl)
      dZ hdZ_add hdZ_mul hdZ_C
  have hderR0_K : ∀ c : K, derR0C (algebraMap K R0 c) = 0 := by
    intro c
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors FptSymbols.ParamPoly) c
    dsimp only
    have hspec := congrArg (fun u => algebraMap K R0 u) (IsLocalization.mk'_spec' K a b)
    rw [map_mul] at hspec
    have hD := congrArg derR0C hspec
    rw [Derivation.leibniz] at hD
    have hkb : ∀ p : FptSymbols.ParamPoly,
        algebraMap K R0 (algebraMap FptSymbols.ParamPoly K p) = algebraMap ZPoly R0 (psiPullback ℂ p) :=
      fun p => IsLocalization.map_eq (M := nonZeroDivisors FptSymbols.ParamPoly) (T := psiSubmonoid)
        (S := K) (Q := R0) (g := (psiPullback ℂ).toRingHom) (fun x hx => ⟨x, hx, rfl⟩) p
    rw [hkb a, hkb b, hderR0_alg, hderR0_alg, hdZ_psi, hdZ_psi, smul_zero, add_zero] at hD
    have hbUnit : IsUnit (zPolyToR1 (psiPullback ℂ b.1)) := hpsiUnit _ ⟨b.1, b.2, rfl⟩
    have hsmul : algebraMap ZPoly R0 (psiPullback ℂ b.1) • derR0C (algebraMap K R0 (IsLocalization.mk' K a b)) =
        zPolyToR1 (psiPullback ℂ b.1) * derR0C (algebraMap K R0 (IsLocalization.mk' K a b)) := by
      change (IsLocalization.lift (M := psiSubmonoid) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2))
        (algebraMap ZPoly R0 (psiPullback ℂ b.1)) * _ = _
      rw [IsLocalization.lift_eq]
    rw [hsmul] at hD
    exact hbUnit.mul_left_cancel (hD.trans (mul_zero _).symm)
  -- Lift from `R0` to `Localization.Away sOpenR0`, then transport across `locR0ToR1`:
  have hsOpenUnit : ∀ m ∈ Submonoid.powers sOpenR0, IsUnit (r0ToR1 m) := by
    rintro _ ⟨k, rfl⟩
    rw [map_pow, r0ToR1_sOpenR0]
    exact (IsLocalization.Away.algebraMap_isUnit sOpen).pow k
  obtain ⟨derLoc, hderLoc_alg⟩ :=
    exists_derivation_of_localization (R := K) (A := R0) (S := Localization.Away sOpenR0) (B := R1)
      (Submonoid.powers sOpenR0) r0ToR1 hsOpenUnit r0ToR1_algebraMap_K
      (fun x => derR0C x) (fun x y => map_add derR0C x y)
      (fun x y => by
        rw [Derivation.leibniz]
        have hl : IsLocalization.lift (M := psiSubmonoid) (S := R0) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2) = r0ToR1 := by
          apply IsLocalization.ringHom_ext psiSubmonoid
          apply RingHom.ext; intro p
          rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq, r0ToR1_algebraMap]
        change (IsLocalization.lift (M := psiSubmonoid) (S := R0) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2) x) * derR0C y +
          (IsLocalization.lift (M := psiSubmonoid) (S := R0) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2) y) * derR0C x = _
        rw [congrArg (fun φ => φ x) hl, congrArg (fun φ => φ y) hl])
      hderR0_K
  let e : Localization.Away sOpenR0 ≃+* R1 := RingEquiv.ofBijective locR0ToR1 locR0ToR1_bijective
  have he_eq : ∀ u, e u = locR0ToR1 u := fun _ => rfl
  have hlift_eq : IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
      (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2) = locR0ToR1 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers sOpenR0)
    apply RingHom.ext; intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq, locR0ToR1_algebraMap]
  have he_K : ∀ c : K, e.symm (algebraMap K R1 c) = algebraMap K (Localization.Away sOpenR0) c := by
    intro c
    apply e.injective
    rw [e.apply_symm_apply, he_eq, IsScalarTower.algebraMap_apply K R0 (Localization.Away sOpenR0),
      locR0ToR1_algebraMap, r0ToR1_algebraMap_K]
  let _ : Algebra (Localization.Away sOpenR0) R1 :=
    (IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
      (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2)).toAlgebra
  let D : Derivation K R1 R1 :=
    { toFun := fun x => derLoc (e.symm x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        change derLoc (e.symm (c • x)) = c • derLoc (e.symm x)
        rw [Algebra.smul_def, map_mul, he_K, ← Algebra.smul_def, Derivation.map_smul]
      map_one_eq_zero' := by
        change derLoc (e.symm 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun x y => by
        change derLoc (e.symm (x * y)) = x • derLoc (e.symm y) + y • derLoc (e.symm x)
        rw [map_mul, Derivation.leibniz]
        change IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
            (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2) (e.symm x) * derLoc (e.symm y) +
          IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
            (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2) (e.symm y) * derLoc (e.symm x) =
          x * derLoc (e.symm y) + y * derLoc (e.symm x)
        rw [congrArg (fun φ => φ (e.symm x)) hlift_eq, congrArg (fun φ => φ (e.symm y)) hlift_eq]
        have h1 : locR0ToR1 (e.symm x) = x := e.apply_symm_apply x
        have h2 : locR0ToR1 (e.symm y) = y := e.apply_symm_apply y
        rw [h1, h2] }
  refine ⟨D, fun j => ?_⟩
  have hz_eq : e.symm (zVarsR1 j) = algebraMap R0 (Localization.Away sOpenR0) (algebraMap ZPoly R0 (MvPolynomial.X j)) := by
    apply e.injective
    rw [e.apply_symm_apply, he_eq, locR0ToR1_algebraMap, r0ToR1_algebraMap]
    simp [zPolyToR1]
  change derLoc (e.symm (zVarsR1 j)) = _
  rw [hz_eq, hderLoc_alg, hderR0_alg]
  simp only [dZ]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
  · intro i _ hi
    rw [MvPolynomial.pderiv_X_of_ne hi.symm, map_zero, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- The canonical `K`-derivation `d/dt` on the smooth affine open `U₁ = Spec R₁`. -/
def derR1 : Derivation K R1 R1 := Classical.choose exists_derR1

theorem derR1_zVarsR1 (j : Fin 45) :
    derR1 (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1 :=
  Classical.choose_spec exists_derR1 j

theorem derR1_tParamR1 : derR1 tParamR1 = 1 := by
  rw [tParamR1, derR1_zVarsR1]
  have hv43 : vPoly ⟨43, by omega⟩ = deltaJac := by simp [vPoly]
  rw [hv43]
  exact isUnit_zPolyToR1_deltaJac.mul_val_inv

/-- Chain rule for `KaehlerDifferential.D K R1` on `zPolyToR1 p`. -/
private theorem kaehler_D_zPolyToR1 (p : ZPoly) :
    KaehlerDifferential.D K R1 (zPolyToR1 p) =
      ∑ j : Fin 45, zPolyToR1 (MvPolynomial.pderiv j p) • KaehlerDifferential.D K R1 (zVarsR1 j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : zPolyToR1 (MvPolynomial.C c) = algebraMap K R1 (algebraMap ℂ K c) :=
      MvPolynomial.eval₂Hom_C _ _ c
    rw [hC, Derivation.map_algebraMap]
    symm; apply Finset.sum_eq_zero; intro j _
    rw [MvPolynomial.pderiv_C, map_zero, zero_smul]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j ih =>
    have hX : zPolyToR1 (MvPolynomial.X j) = zVarsR1 j := MvPolynomial.eval₂Hom_X' _ _ j
    rw [map_mul, Derivation.leibniz, ih, hX]
    simp_rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hX, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
      smul_smul]
    have h1 : (∑ i : Fin 45, (zPolyToR1 p * zPolyToR1 (MvPolynomial.pderiv i (MvPolynomial.X j))) •
        KaehlerDifferential.D K R1 (zVarsR1 i)) =
        zPolyToR1 p • KaehlerDifferential.D K R1 (zVarsR1 j) := by
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
      · intro i _ hi
        rw [MvPolynomial.pderiv_X_of_ne hi.symm, map_zero, mul_zero, zero_smul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have h2 : (∑ i : Fin 45, (zVarsR1 j * zPolyToR1 (MvPolynomial.pderiv i p)) •
        KaehlerDifferential.D K R1 (zVarsR1 i)) =
        ∑ i : Fin 45, (zPolyToR1 (MvPolynomial.pderiv i p) * zVarsR1 j) •
          KaehlerDifferential.D K R1 (zVarsR1 i) :=
      Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [h1, h2, add_comm]

/-- Universal `R₁`-linear trivialization `Ω¹_{R₁/K} ≃ₗ[R₁] R₁` sending `dt ↦ 1`, proved via
elementary 44×44 Cramer inversion of `psiJac` over `R₁`. -/
def omega1R1Equiv : KaehlerDifferential K R1 ≃ₗ[R1] R1 := by
  let phi : KaehlerDifferential K R1 →ₗ[R1] R1 := derR1.liftKaehlerDifferential
  let psi : R1 →ₗ[R1] KaehlerDifferential K R1 :=
    { toFun := fun r => r • KaehlerDifferential.D K R1 tParamR1
      map_add' := fun r s => add_smul r s _
      map_smul' := fun r s => by simp [smul_smul] }
  have hright : ∀ r : R1, phi (psi r) = r := fun r => by
    change derR1.liftKaehlerDifferential (r • KaehlerDifferential.D K R1 tParamR1) = r
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, derR1_tParamR1, smul_eq_mul, mul_one]
  -- Show `D x = derR1 x • D tParamR1` for all `x : R₁`:
  let Δ : Derivation K R1 (KaehlerDifferential K R1) :=
    { toFun := fun x => KaehlerDifferential.D K R1 x - derR1 x • KaehlerDifferential.D K R1 tParamR1
      map_add' := fun x y => by simp only [map_add, add_smul]; abel
      map_smul' := fun c x => by
        rw [Derivation.map_smul, Derivation.map_smul, smul_sub, smul_assoc]
        rfl
      map_one_eq_zero' := by
        change KaehlerDifferential.D K R1 1 - derR1 1 • KaehlerDifferential.D K R1 tParamR1 = 0
        rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, zero_smul, sub_zero]
      leibniz' := fun x y => by
        change KaehlerDifferential.D K R1 (x * y) - derR1 (x * y) • KaehlerDifferential.D K R1 tParamR1 =
          x • (KaehlerDifferential.D K R1 y - derR1 y • KaehlerDifferential.D K R1 tParamR1) +
          y • (KaehlerDifferential.D K R1 x - derR1 x • KaehlerDifferential.D K R1 tParamR1)
        rw [Derivation.leibniz, Derivation.leibniz]
        simp only [smul_eq_mul, add_smul, smul_sub, mul_smul]
        abel }
  have hΔ_zVar : ∀ j : Fin 45, Δ (zVarsR1 j) = 0 := by
    have hrel : ∀ e : Fin 44,
        ∑ j : Fin 45, zPolyToR1 (psiJac zVars e j) • KaehlerDifferential.D K R1 (zVarsR1 j) = 0 := by
      intro e
      have h0 : KaehlerDifferential.D K R1 (zPolyToR1 (psiCoordPoly ℂ e)) = 0 := by
        have hp : psiCoordPoly ℂ e = psiPullback ℂ (MvPolynomial.X e) := by simp [psiPullback]
        rw [hp, zPolyToR1_comp_psiPullback, Derivation.map_algebraMap]
      rw [kaehler_D_zPolyToR1] at h0
      simpa only [pderiv_psiCoordPoly_eq_psiJac] using h0
    let M : Matrix (Fin 44) (Fin 44) R1 :=
      zPolyToR1.mapMatrix ((psiJac zVars).submatrix id pivCols)
    have hMdet : M.det = zPolyToR1 deltaJac := (RingHom.map_det zPolyToR1 _).symm
    have hMrel : ∀ e : Fin 44,
        ∑ i : Fin 44, M e i • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i)) =
          -(zPolyToR1 (psiJac zVars e ⟨43, by omega⟩) • KaehlerDifferential.D K R1 tParamR1) := by
      intro e
      have he := hrel e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨43, by omega⟩ : Fin 45))] at he
      have hbij : ∑ j ∈ Finset.univ.erase (⟨43, by omega⟩ : Fin 45),
            zPolyToR1 (psiJac zVars e j) • KaehlerDifferential.D K R1 (zVarsR1 j) =
          ∑ i : Fin 44, M e i • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i)) := by
        refine (Finset.sum_bij (fun i _ => pivCols i) ?_ ?_ ?_ ?_).symm
        · intro i _; exact Finset.mem_erase.mpr ⟨pivCols_ne_43 i, Finset.mem_univ _⟩
        · intro a _ b _ hab; exact pivCols_injective hab
        · intro j hj
          have hne : j.val ≠ 43 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
          exact ⟨if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩, Finset.mem_univ _,
            pivCols_of_ne_43 j hne⟩
        · intro i _; rfl
      rw [hbij] at he
      exact eq_neg_of_add_eq_zero_right he
    intro j
    by_cases hj : j.val = 43
    · have hj' : j = ⟨43, by omega⟩ := Fin.ext hj
      rw [hj']
      change KaehlerDifferential.D K R1 tParamR1 - derR1 tParamR1 • KaehlerDifferential.D K R1 tParamR1 = 0
      rw [derR1_tParamR1, one_smul, sub_self]
    · let i0 : Fin 44 := if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩
      have hpiv : pivCols i0 = j := pivCols_of_ne_43 j hj
      rw [← hpiv]
      have hcramer : M.det • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i0)) =
          zPolyToR1 (vPoly (pivCols i0)) • KaehlerDifferential.D K R1 tParamR1 := by
        have hsumL : ∑ e : Fin 44, M.adjugate i0 e •
            (∑ i : Fin 44, M e i • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i))) =
            M.det • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i0)) := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_smul]
          rw [Finset.sum_eq_single i0]
          · congr 1
            have hEntry := congrFun (congrFun (Matrix.adjugate_mul M) i0) i0
            simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
              mul_one] using hEntry
          · intro i _ hi
            have hEntry := congrFun (congrFun (Matrix.adjugate_mul M) i0) i
            have h0 : ∑ e : Fin 44, M.adjugate i0 e * M e i = 0 := by
              simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hi),
                smul_eq_mul, mul_zero] using hEntry
            rw [h0, zero_smul]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hsumR : ∑ e : Fin 44, M.adjugate i0 e •
            (-(zPolyToR1 (psiJac zVars e ⟨43, by omega⟩) • KaehlerDifferential.D K R1 tParamR1)) =
            zPolyToR1 (vPoly (pivCols i0)) • KaehlerDifferential.D K R1 tParamR1 := by
          simp_rw [smul_neg, smul_smul, Finset.sum_neg_distrib, ← Finset.sum_smul, ← neg_smul]
          congr 1
          have hne : (pivCols i0).val ≠ 43 := fun h => pivCols_ne_43 i0 (Fin.ext h)
          simp only [vPoly, hne, ↓reduceDIte, pivCols_idx_of_i]
          rw [map_neg]
          congr 1
          have hadj : M.adjugate = zPolyToR1.mapMatrix ((psiJac zVars).submatrix id pivCols).adjugate :=
            (RingHom.map_adjugate zPolyToR1 _).symm
          rw [hadj]
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
            Matrix.map_apply]
        rw [← hsumL, ← hsumR]
        exact Finset.sum_congr rfl fun e _ => by rw [hMrel e]
      rw [hMdet] at hcramer
      have hsc := congrArg (fun ω => isUnit_zPolyToR1_deltaJac.unit⁻¹.1 • ω) hcramer
      rw [smul_smul, smul_smul, isUnit_zPolyToR1_deltaJac.val_inv_mul, one_smul, mul_comm] at hsc
      change KaehlerDifferential.D K R1 (zVarsR1 (pivCols i0)) -
        derR1 (zVarsR1 (pivCols i0)) • KaehlerDifferential.D K R1 tParamR1 = 0
      rw [derR1_zVarsR1, hsc, sub_self]
  have hΔ_zPoly : ∀ p : ZPoly, Δ (zPolyToR1 p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : zPolyToR1 (MvPolynomial.C c) = algebraMap K R1 (algebraMap ℂ K c) :=
        MvPolynomial.eval₂Hom_C _ _ c
      rw [hC, Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j ih =>
      have hX : zPolyToR1 (MvPolynomial.X j) = zVarsR1 j := MvPolynomial.eval₂Hom_X' _ _ j
      rw [map_mul, Derivation.leibniz, hX, ih, hΔ_zVar, smul_zero, smul_zero, add_zero]
  have hΔ_r0 : ∀ r : R0, Δ (r0ToR1 r) = 0 := by
    intro r
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid r
    dsimp only
    have hspec := congrArg (fun u => Δ (r0ToR1 u)) (IsLocalization.mk'_spec' R0 p m)
    rw [map_mul, r0ToR1_algebraMap, r0ToR1_algebraMap, Derivation.leibniz, hΔ_zPoly, hΔ_zPoly,
      smul_zero, add_zero] at hspec
    have hmUnit : IsUnit (zPolyToR1 m.1) := by
      obtain ⟨a, ha, ham⟩ := m.2
      rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at ha
      rw [← ham]
      change IsUnit (zPolyToR1 (psiPullback ℂ a))
      rw [zPolyToR1_comp_psiPullback]
      have haK : algebraMap FptSymbols.ParamPoly K a ≠ 0 :=
        fun h0 => ha (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm))
      exact (isUnit_iff_ne_zero.mpr haK).map (algebraMap K R1)
    have hsc := congrArg (fun ω => hmUnit.unit⁻¹.1 • ω) hspec
    rwa [smul_smul, hmUnit.val_inv_mul, one_smul, smul_zero] at hsc
  have hΔ_all : ∀ x : R1, Δ x = 0 := by
    intro x
    let e : Localization.Away sOpenR0 ≃+* R1 := RingEquiv.ofBijective locR0ToR1 locR0ToR1_bijective
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpenR0) (e.symm x)
    dsimp only at hmk
    let mk : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ k, ⟨k, rfl⟩⟩
    have hspec := congrArg (fun u => locR0ToR1 u) (IsLocalization.mk'_spec' (Localization.Away sOpenR0) r mk)
    rw [hmk, map_mul, show locR0ToR1 (e.symm x) = x from e.apply_symm_apply x,
      locR0ToR1_algebraMap, locR0ToR1_algebraMap, show mk.1 = sOpenR0 ^ k from rfl,
      map_pow, r0ToR1_sOpenR0] at hspec
    have hD := congrArg Δ hspec
    rw [Derivation.leibniz, hΔ_r0] at hD
    have hpow : Δ ((algebraMap O0Ring R1 sOpen) ^ k) = 0 := by
      rw [← r0ToR1_sOpenR0, ← map_pow, hΔ_r0]
    rw [hpow, smul_zero, add_zero] at hD
    have hu : IsUnit ((algebraMap O0Ring R1 sOpen) ^ k) :=
      (IsLocalization.Away.algebraMap_isUnit sOpen).pow k
    have hsc := congrArg (fun ω => hu.unit⁻¹.1 • ω) hD
    rwa [smul_smul, hu.val_inv_mul, one_smul, smul_zero] at hsc
  have hleft : ∀ ω : KaehlerDifferential K R1, psi (phi ω) = ω := by
    have hcomp : psi.comp phi = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      ext x
      change (derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 x)) • KaehlerDifferential.D K R1 tParamR1 =
        KaehlerDifferential.D K R1 x
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact (sub_eq_zero.mp (hΔ_all x)).symm
    intro ω
    exact congrFun (congrArg DFunLike.coe hcomp) ω
  exact LinearEquiv.ofLinearMap phi psi (LinearMap.ext hright) (LinearMap.ext hleft)

end SmoothOpenRing

/-! ## Section 4: Schemes over `Spec K` (`P3_K`, `T_K`, `π`, `ω_T`, `σ_T`, and Smooth Proper Curve `C`) -/

section SchemesOverK

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
open scoped TensorProduct

/-- Base point `Spec K` in `Scheme.{0}`. -/
abbrev SpecK : Scheme.{0} := Spec (CommRingCat.of K)

/-! ### 4.1 Projective Space `ℙ³_K`, Weighted Threefold `T_K`, Cover `π`, and `G₆ = ⟨ω_T, σ_T⟩` -/

/-- Homogeneous grading of `K[a, b, c, d]`. -/
abbrev P3Grad := MvPolynomial.homogeneousSubmodule (Fin 4) K

instance : GradedRing P3Grad := MvPolynomial.gradedAlgebra

/-- Projective 3-space `ℙ³_K = Proj K[a, b, c, d]` in `Scheme.{0}`. -/
abbrev P3_K : Scheme.{0} := Proj P3Grad

/-- Ring isomorphism `K ≃+* (P3Grad 0)`. -/
def p3ZeroEquiv : K ≃+* P3Grad 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 4) c⟩
  invFun x := x.1.coeff 0
  left_inv c := by simp [MvPolynomial.coeff_C]
  right_inv x := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.coeff_C]
    · have hne0 : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
      change (MvPolynomial.C (x.1.coeff 0)).coeff m = x.1.coeff m
      rw [MvPolynomial.coeff_C]; simp only [hne0, ↓reduceIte]
      symm
      by_contra hne
      have hdeg := x.2 hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
      exact hm (Finsupp.ext fun i =>
        if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
  map_mul' c d := Subtype.ext (map_mul MvPolynomial.C c d)
  map_add' c d := Subtype.ext (map_add MvPolynomial.C c d)

/-- Structure morphism `sP3 : ℙ³_K ⟶ Spec K`. -/
def sP3 : P3_K ⟶ SpecK :=
  Proj.toSpecZero P3Grad ≫ Spec.map (CommRingCat.ofHom p3ZeroEquiv.toRingHom)

instance : P3_K.IsSeparated := inferInstance

instance : Algebra.FiniteType (P3Grad 0) (MvPolynomial (Fin 4) K) := by
  refine ⟨⟨Finset.univ.image (fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) K)), ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.C c = algebraMap (P3Grad 0) (MvPolynomial (Fin 4) K) (p3ZeroEquiv c) := rfl
    rw [hC]; exact Subalgebra.algebraMap_mem _ _
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u i hu =>
    exact mul_mem (hu trivial)
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))

instance : IsProper sP3 := by
  have : IsIso (CommRingCat.ofHom (R := K) (S := P3Grad 0) p3ZeroEquiv.toRingHom) :=
    ⟨CommRingCat.ofHom (R := P3Grad 0) (S := K) p3ZeroEquiv.symm.toRingHom,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact p3ZeroEquiv.left_inv x,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact p3ZeroEquiv.right_inv x⟩
  have : IsIso (Spec.map (CommRingCat.ofHom (R := K) (S := P3Grad 0) p3ZeroEquiv.toRingHom)) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- Standard 4-open affine cover `{D_+(x_i)}` of `ℙ³_K`. -/
def p3Open (i : Fin 4) : P3_K.Opens := Proj.basicOpen P3Grad (MvPolynomial.X i)

theorem isAffineOpen_p3Open (i : Fin 4) : IsAffineOpen (p3Open i) :=
  Proj.isAffineOpen_basicOpen P3Grad (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X K i) Nat.zero_lt_one

theorem iSup_p3Open_eq_top : ⨆ i : Fin 4, p3Open i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' P3Grad (fun i : Fin 4 => MvPolynomial.X i)
    (fun i => ⟨1, MvPolynomial.isHomogeneous_X K i⟩) ?_
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.C c = algebraMap (P3Grad 0) (MvPolynomial (Fin 4) K) (p3ZeroEquiv c) := rfl
    rw [hC]; exact Subalgebra.algebraMap_mem _ _
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u i hu => exact mul_mem (hu trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Smooth sextic complement `U_H = D_+(H_t) ⊂ ℙ³_K` (affine!). -/
def U_H : P3_K.Opens := Proj.basicOpen P3Grad FptSymbols.genericH

theorem genericH_isHomogeneous : FptSymbols.genericH.IsHomogeneous 6 := by
  change (MvPolynomial.map (algebraMap FptSymbols.ParamPoly K) (FptMonomials.universalH ℂ)).IsHomogeneous 6
  apply MvPolynomial.IsHomogeneous.map
  apply MvPolynomial.IsHomogeneous.sum
  intro idx _
  exact isHomogeneous_monomial_toExp (E44 idx) _ 6 (E44_deg idx)

theorem isAffineOpen_U_H : IsAffineOpen U_H :=
  Proj.isAffineOpen_basicOpen P3Grad FptSymbols.genericH genericH_isHomogeneous (by omega)

/-- Weighted homogeneous grading of `S(T_K) = K[a, b, c, d, u] / (u³ + H_t)`. -/
abbrev TKGrad := CyclicGradRing.grade K FptSymbols.genericH

instance : GradedRing TKGrad := CyclicGradRing.gradedRing genericH_isHomogeneous

/-- Smooth weighted-projective Calabi-Yau threefold `T_K = Proj S(T_K)` in `Scheme.{0}`. -/
abbrev T_K : Scheme.{0} := Proj TKGrad

/-- Degree-2 cyclic generator `u` in `CyclicGradRing K genericH`. -/
abbrev uTK : CyclicGradRing K FptSymbols.genericH := CyclicGradRing.uGen

/-- Ring isomorphism `K ≃+* (TKGrad 0)`. -/
def tkZeroEquiv : K ≃+* TKGrad 0 where
  toFun c := ⟨CyclicGradRing.ofBase (MvPolynomial.C c), by
    refine ⟨MvPolynomial.isHomogeneous_C (Fin 4) c, ?_, ?_⟩
    · change (if 2 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp
    · change (if 4 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp⟩
  invFun x := x.1.p0.coeff 0
  left_inv c := by simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
  right_inv x := by
    apply Subtype.ext
    apply CyclicGradRing.ext
    · ext m
      by_cases hm : m = 0
      · subst hm; simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
      · have hne0 : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
        change (MvPolynomial.C (x.1.p0.coeff 0)).coeff m = x.1.p0.coeff m
        rw [MvPolynomial.coeff_C]; simp only [hne0, ↓reduceIte]
        symm
        by_contra hne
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
  map_mul' c d := Subtype.ext (by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.mul_p0,
      CyclicGradRing.mul_p1, CyclicGradRing.mul_p2])
  map_add' c d := Subtype.ext (by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase])

/-- Structure morphism `sTK : T_K ⟶ Spec K`. -/
def sTK : T_K ⟶ SpecK :=
  Proj.toSpecZero TKGrad ≫ Spec.map (CommRingCat.ofHom tkZeroEquiv.toRingHom)

instance : T_K.IsSeparated := inferInstance

instance : Algebra.FiniteType (TKGrad 0) (CyclicGradRing K FptSymbols.genericH) := by
  classical
  let Sgen : Finset (CyclicGradRing K FptSymbols.genericH) :=
    insert uTK
      (Finset.univ.image fun i : Fin 4 => CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i))
  refine ⟨⟨Sgen, ?_⟩⟩
  rw [eq_top_iff]
  have hbase : ∀ p : MvPolynomial (Fin 4) K,
      CyclicGradRing.ofBase (H := FptSymbols.genericH) p ∈ Algebra.adjoin (TKGrad 0) (Sgen : Set _) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C c) =
          algebraMap (TKGrad 0) (CyclicGradRing K FptSymbols.genericH) (tkZeroEquiv c) := rfl
      rw [hC]; exact Subalgebra.algebraMap_mem _ _
    | add u v hu hv =>
      have : CyclicGradRing.ofBase (H := FptSymbols.genericH) (u + v) =
          CyclicGradRing.ofBase u + CyclicGradRing.ofBase v := map_add _ u v
      rw [this]; exact add_mem hu hv
    | mul_X u i hu =>
      have : CyclicGradRing.ofBase (H := FptSymbols.genericH) (u * MvPolynomial.X i) =
          CyclicGradRing.ofBase u * CyclicGradRing.ofBase (MvPolynomial.X i) := map_mul _ u _
      rw [this]
      refine mul_mem hu (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_)))
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hu : uTK ∈ Algebra.adjoin (TKGrad 0) (Sgen : Set _) :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  intro x _
  have hdecomp : x = CyclicGradRing.ofBase x.p0 +
      CyclicGradRing.ofBase x.p1 * uTK +
      CyclicGradRing.ofBase x.p2 * uTK ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, uTK, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  rw [hdecomp]
  exact add_mem (add_mem (hbase x.p0) (mul_mem (hbase x.p1) hu))
    (mul_mem (hbase x.p2) (pow_mem hu 2))

instance : IsProper sTK := by
  have : IsIso (CommRingCat.ofHom (R := K) (S := TKGrad 0) tkZeroEquiv.toRingHom) :=
    ⟨CommRingCat.ofHom (R := TKGrad 0) (S := K) tkZeroEquiv.symm.toRingHom,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact tkZeroEquiv.left_inv x,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact tkZeroEquiv.right_inv x⟩
  have : IsIso (Spec.map (CommRingCat.ofHom (R := K) (S := TKGrad 0) tkZeroEquiv.toRingHom)) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- Helper: every positive-degree homogeneous polynomial lies in any ideal containing `ofBase (X i)`. -/
private theorem ofBase_homog_mem_of_X_mem (I : Ideal (CyclicGradRing K FptSymbols.genericH))
    (hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ I)
    {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) p ∈ I := by
  rw [p.as_sum]
  have hsum : CyclicGradRing.ofBase (H := FptSymbols.genericH)
      (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) =
      ∑ m ∈ p.support, CyclicGradRing.ofBase (MvPolynomial.monomial m (p.coeff m)) := map_sum _ _ _
  rw [hsum]
  refine Ideal.sum_mem I fun m hm => ?_
  have hm_deg := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_deg
  have hne : m ≠ 0 := fun h0 => by rw [h0] at hm_deg; simp at hm_deg; omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : i = j
    · subst hji; simp only [↓reduceIte]; omega
    · simp only [hji, ↓reduceIte, tsub_zero, add_zero]
  have hm_split : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
  rw [hm_split, map_mul]
  exact Ideal.mul_mem_left I _ (hX i)

/-- Helper: any homogeneous ideal of `CyclicGradRing K H` containing `{ofBase (X i)}` and `uTK`
contains the irrelevant ideal `TKGrad₊`. -/
private theorem irrelevant_le_of_mem_X_and_u (I : Ideal (CyclicGradRing K FptSymbols.genericH))
    (hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ I)
    (hu : uTK ∈ I) :
    (HomogeneousIdeal.irrelevant TKGrad).toIdeal ≤ I := by
  classical
  intro x hx
  have h0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff TKGrad x).mp hx
    simpa [GradedRing.proj_apply] using this
  have hx_sum : x = ∑ d ∈ (DirectSum.decompose TKGrad x).support,
      (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) :=
    (DirectSum.sum_support_decompose TKGrad x).symm
  rw [hx_sum]
  refine Ideal.sum_mem I fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    have hmem : (DirectSum.decompose TKGrad x 0 : TKGrad 0) ≠ 0 := DFinsupp.mem_support_iff.mp hd
    exact hmem (Subtype.ext h0)
  let y : CyclicGradRing K FptSymbols.genericH := (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)
  have hy_mem : y ∈ TKGrad d := (DirectSum.decompose TKGrad x d).2
  have hy_decomp : y = CyclicGradRing.ofBase y.p0 +
      CyclicGradRing.ofBase y.p1 * uTK +
      CyclicGradRing.ofBase y.p2 * uTK ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, uTK, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  change y ∈ I
  rw [hy_decomp]
  refine Ideal.add_mem I (Ideal.add_mem I ?_ ?_) ?_
  · exact ofBase_homog_mem_of_X_mem I hX hd_pos y.p0 hy_mem.1
  · exact Ideal.mul_mem_left I _ hu
  · rw [pow_two, ← mul_assoc]; exact Ideal.mul_mem_left I _ hu

/-- Standard 4-open affine cover `{D_+(ofBase x_i)}` of `T_K`. -/
def tkOpen4 (i : Fin 4) : T_K.Opens :=
  Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i))

theorem ofBase_X_mem_TKGrad (i : Fin 4) :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ TKGrad 1 := by
  refine ⟨MvPolynomial.isHomogeneous_X K i, ?_, ?_⟩
  · simp [CyclicGradRing.ofBase]
  · simp [CyclicGradRing.ofBase]

theorem isAffineOpen_tkOpen4 (i : Fin 4) : IsAffineOpen (tkOpen4 i) :=
  Proj.isAffineOpen_basicOpen TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one

theorem iSup_tkOpen4_eq_top : ⨆ i : Fin 4, tkOpen4 i = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    have hi := hnot i
    have hi' : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal := by
      simpa only [tkOpen4, Proj.mem_basicOpen, not_not] using hi
    exact hi'
  have hH_mem : CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH ∈ x.asHomogeneousIdeal.toIdeal :=
    ofBase_homog_mem_of_X_mem x.asHomogeneousIdeal.toIdeal hX (by omega) FptSymbols.genericH genericH_isHomogeneous
  have hu3 : uTK ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [uTK, CyclicGradRing.uGen_cube]
    exact neg_mem hH_mem
  have hu : uTK ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 3 hu3
  exact x.not_irrelevant_le (irrelevant_le_of_mem_X_and_u x.asHomogeneousIdeal.toIdeal hX hu)

/-- The 5 Jacobian generators of `T_K`: `G_0..G_3 = ∂_j H_t` (deg 5) and `G_4 = 3 u²` (deg 4). -/
def tkJacGen : Fin 5 → CyclicGradRing K FptSymbols.genericH
  | ⟨0, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 0 FptSymbols.genericH)
  | ⟨1, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 1 FptSymbols.genericH)
  | ⟨2, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 2 FptSymbols.genericH)
  | ⟨3, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 3 FptSymbols.genericH)
  | ⟨4, _⟩ => (3 : K) • uTK ^ 2

def tkJacDeg : Fin 5 → ℕ := ![5, 5, 5, 5, 4]

theorem tkJacGen_mem_TKGrad (i : Fin 5) : tkJacGen i ∈ TKGrad (tkJacDeg i) := by
  fin_cases i
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 0,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 1,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 2,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 3,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · refine ⟨by simp [tkJacGen, uTK, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · simp [tkJacGen, tkJacDeg, uTK, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero]
    · have h1 : ((3 : K) • uTK ^ 2).p2 = MvPolynomial.C (3 : K) := by
        simp [uTK, CyclicGradRing.uGen, pow_two, MvPolynomial.C_eq_smul_one]
      change (if 4 ≤ 4 then ((3 : K) • uTK ^ 2).p2.IsHomogeneous (4 - 4) else _)
      simp only [le_refl, ↓reduceIte, tsub_self, h1]
      exact MvPolynomial.isHomogeneous_C (Fin 4) (3 : K)

/-- Smooth 5-open Jacobian affine cover `{D_+(G_i)}` of `T_K`. -/
def tkOpen5 (i : Fin 5) : T_K.Opens := Proj.basicOpen TKGrad (tkJacGen i)

theorem isAffineOpen_tkOpen5 (i : Fin 5) : IsAffineOpen (tkOpen5 i) :=
  Proj.isAffineOpen_basicOpen TKGrad (tkJacGen i) (tkJacGen_mem_TKGrad i) (by fin_cases i <;> decide)

theorem iSup_tkOpen5_eq_top : ⨆ i : Fin 5, tkOpen5 i = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hG : ∀ i : Fin 5, tkJacGen i ∈ x.asHomogeneousIdeal.toIdeal := fun i => by
    have hi := hnot i
    have hi' : tkJacGen i ∈ x.asHomogeneousIdeal := by
      simpa only [tkOpen5, Proj.mem_basicOpen, not_not] using hi
    exact hi'
  have hu2 : uTK ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
    have h4 : (3 : K) • uTK ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := hG 4
    have h3 : (3 : K) ≠ 0 := by norm_num
    have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
      (CyclicGradRing.ofBase (MvPolynomial.C (3 : K)⁻¹)) h4
    have heq : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (3 : K)⁻¹) *
        ((3 : K) • uTK ^ 2) = uTK ^ 2 := by
      rw [mul_smul_comm]
      have hsc : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (3 : K)⁻¹) =
          algebraMap K (CyclicGradRing K FptSymbols.genericH) (3 : K)⁻¹ := rfl
      rw [hsc, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ h3, one_smul]
    rwa [heq] at hsm
  have hu : uTK ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 2 hu2
  have hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    have hi : (Finsupp.single i 65) 0 + (Finsupp.single i 65) 1 +
        (Finsupp.single i 65) 2 + (Finsupp.single i 65) 3 = 65 := by fin_cases i <;> simp
    obtain ⟨q, _, hq⟩ := genericH_deg65_homog_mem (Finsupp.single i 65) hi
    have h65 : (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i)) ^ 65 ∈
        x.asHomogeneousIdeal.toIdeal := by
      rw [← map_pow, MvPolynomial.X_pow_eq_monomial, hq, map_sum]
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [map_mul]
      refine Ideal.mul_mem_left _ _ ?_
      fin_cases j
      · exact hG 0
      · exact hG 1
      · exact hG 2
      · exact hG 3
    exact x.isPrime.mem_of_pow_mem 65 h65
  exact x.not_irrelevant_le (irrelevant_le_of_mem_X_and_u x.asHomogeneousIdeal.toIdeal hX hu)

/-- Graded ring hom `ofBase : P3Grad →+*ᵍ TKGrad`. -/
def ofBaseGraded : P3Grad →+*ᵍ TKGrad where
  __ := CyclicGradRing.ofBase (H := FptSymbols.genericH)
  map_mem {d x} hx := by
    refine ⟨hx, ?_, ?_⟩
    · by_cases h : 2 ≤ d <;> simp [CyclicGradRing.ofBase, h, MvPolynomial.isHomogeneous_zero]
    · by_cases h : 4 ≤ d <;> simp [CyclicGradRing.ofBase, h, MvPolynomial.isHomogeneous_zero]

private lemma x_mem_P3Grad (i : Fin 4) : MvPolynomial.X i ∈ P3Grad 1 :=
  MvPolynomial.isHomogeneous_X K i

private def ofBaseAwayMap (i : Fin 4) :
    HomogeneousLocalization.Away P3Grad (MvPolynomial.X i) →+*
      HomogeneousLocalization.Away TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i)) :=
  HomogeneousLocalization.map ofBaseGraded (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp only [map_pow]; rfl⟩)

private theorem awayMap_away_mk {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {f g x : A} {df dg : ℕ} (hf : f ∈ 𝒜 df) (hg : g ∈ 𝒜 dg) (hx : x = f * g)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • df)) :
    HomogeneousLocalization.awayMap 𝒜 hg hx (HomogeneousLocalization.Away.mk 𝒜 hf n a ha) =
      HomogeneousLocalization.mk (⟨n • df + n • dg,
        ⟨a * g ^ n, SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg)⟩,
        ⟨x ^ n, by
          rw [hx, mul_pow]
          exact SetLike.mul_mem_graded (SetLike.pow_mem_graded n hf) (SetLike.pow_mem_graded n hg)⟩,
        ⟨n, rfl⟩⟩ : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers x)) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk]
  exact HomogeneousLocalization.val_awayMap_mk 𝒜 hg hx (n • df) ⟨a, ha⟩ n (SetLike.pow_mem_graded n hf)

/-- 4-open affine cover of `T_K` as a `Scheme.OpenCover`. -/
@[simps! I₀ X f]
def tkOpen4Cover : T_K.OpenCover where
  I₀ := Fin 4
  X i := Spec (CommRingCat.of (HomogeneousLocalization.Away TKGrad
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i))))
  f i := Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    have hx : x ∈ ⨆ i : Fin 4, tkOpen4 i := by rw [iSup_tkOpen4_eq_top]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have hrange : (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one).opensRange = tkOpen4 i :=
      Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
    rw [← hrange] at hi
    exact ⟨i, hi⟩

private theorem piTK_glue_compat (i j : Fin 4) :
    pullback.fst (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one)
        (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one) ≫
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap i)) ≫
        Proj.awayι P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one =
    pullback.snd (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one)
        (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one) ≫
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap j)) ≫
        Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad j) Nat.zero_lt_one := by
  let iso := Proj.pullbackAwayιIso TKGrad (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
    (ofBase_X_mem_TKGrad j) Nat.zero_lt_one rfl
  rw [← cancel_epi iso.inv]
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  let gL : HomogeneousLocalization.Away P3Grad (MvPolynomial.X i * MvPolynomial.X j) →+*
      HomogeneousLocalization.Away TKGrad
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) *
         CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j)) :=
    HomogeneousLocalization.map ofBaseGraded (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, by simp only [map_pow, map_mul]; rfl⟩)
  have hL : CommRingCat.ofHom (ofBaseAwayMap i) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad j) rfl) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad j) rfl) ≫
      CommRingCat.ofHom gL := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective _ (x_mem_P3Grad i)
    have hmap : ofBaseAwayMap i (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad i) n a ha) =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad i) n (ofBaseGraded a)
          (ofBaseGraded.map_mem ha) := by
      apply HomogeneousLocalization.val_injective
      rw [ofBaseAwayMap, HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
      simp only [map_pow]; rfl
    change HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad j) rfl
        (ofBaseAwayMap i (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad i) n a ha)) =
      gL (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad j) rfl
        (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad i) n a ha))
    rw [hmap, awayMap_away_mk (ofBase_X_mem_TKGrad i) (ofBase_X_mem_TKGrad j) rfl,
      awayMap_away_mk (x_mem_P3Grad i) (x_mem_P3Grad j) rfl]
    apply HomogeneousLocalization.val_injective
    simp only [gL, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, map_mul, map_pow]
    rfl
  have hR : CommRingCat.ofHom (ofBaseAwayMap j) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad i) (mul_comm _ _)) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad i) (mul_comm _ _)) ≫
      CommRingCat.ofHom gL := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective _ (x_mem_P3Grad j)
    have hmap : ofBaseAwayMap j (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad j) n a ha) =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad j) n (ofBaseGraded a)
          (ofBaseGraded.map_mem ha) := by
      apply HomogeneousLocalization.val_injective
      rw [ofBaseAwayMap, HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
      simp only [map_pow]; rfl
    change HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad i) (mul_comm _ _)
        (ofBaseAwayMap j (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad j) n a ha)) =
      gL (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad i) (mul_comm _ _)
        (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad j) n a ha))
    rw [hmap, awayMap_away_mk (ofBase_X_mem_TKGrad j) (ofBase_X_mem_TKGrad i) (mul_comm _ _),
      awayMap_away_mk (x_mem_P3Grad j) (x_mem_P3Grad i) (mul_comm _ _)]
    apply HomogeneousLocalization.val_injective
    simp only [gL, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, map_mul, map_pow]
    rfl
  rw [hL, hR, Spec.map_comp_assoc, Spec.map_comp_assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

/-- Degree-3 branched covering morphism `π : T_K ⟶ ℙ³_K` constructed by gluing over `tkOpen4Cover`. -/
def piTK : T_K ⟶ P3_K :=
  tkOpen4Cover.glueMorphisms
    (fun (i : Fin 4) =>
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap i)) ≫
        Proj.awayι P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one)
    piTK_glue_compat

theorem awayι_comp_piTK (i : Fin 4) :
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ piTK =
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap i)) ≫
        Proj.awayι P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one :=
  tkOpen4Cover.ι_glueMorphisms _ _ i

theorem piTK_comp_sP3 : piTK ≫ sP3 = sTK := by
  apply tkOpen4Cover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ (piTK ≫ sP3) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ sTK
  rw [← Category.assoc, awayι_comp_piTK i, sP3, sTK]
  have h1 := Proj.awayι_toSpecZero_assoc P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one
    (Spec.map (CommRingCat.ofHom p3ZeroEquiv.toRingHom))
  have h2 := Proj.awayι_toSpecZero_assoc TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
    (Spec.map (CommRingCat.ofHom tkZeroEquiv.toRingHom))
  rw [Category.assoc, h1, h2, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg (fun φ => Spec.map φ) ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    p3ZeroEquiv, tkZeroEquiv, HomogeneousLocalization.fromZeroRingHom, ofBaseAwayMap]
  rfl

/-- Action of `CyclicGradRing.sigmaPoly` on any monomial over any commutative ring `R`. -/
private theorem sigmaPoly_monomial {R : Type*} [CommRing R] (m : Fin 4 →₀ ℕ) (c : R) :
    CyclicGradRing.sigmaPoly R (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m (((-1 : R) ^ (m 2 + m 3)) * c) := by
  have hdef : ∀ p, CyclicGradRing.sigmaPoly R p =
      MvPolynomial.aeval (fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i) p :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
    show ¬((2 : Fin 4).val < 2) by decide, show ¬((3 : Fin 4).val < 2) by decide, ↓reduceIte]
  rw [neg_pow, neg_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
    Fin.prod_univ_four, MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg,
    MvPolynomial.C_1, pow_add]
  ring

/-- `genericH` is invariant under `σ : (a, b, c, d) ↦ (a, b, -c, -d)`. -/
theorem genericH_sigma_even : CyclicGradRing.sigmaPoly K FptSymbols.genericH = FptSymbols.genericH := by
  have hsum : FptSymbols.genericH =
      ∑ idx : Fin 44, MvPolynomial.monomial (toExp (E44 idx))
        (algebraMap FptSymbols.ParamPoly K (MvPolynomial.X idx)) := by
    change MvPolynomial.map (algebraMap FptSymbols.ParamPoly K) (FptMonomials.universalH ℂ) = _
    simp only [FptMonomials.universalH, map_sum, MvPolynomial.map_monomial]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [sigmaPoly_monomial]
  have hev : (toExp (E44 idx) 2 + toExp (E44 idx) 3) % 2 = 0 := FptMonomials.E44_even idx
  rw [Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul]

/-- `ω_T` graded automorphism of `CyclicGradRing K genericH` (`u ↦ ζ₃ u`). -/
def omegaGraded : TKGrad →+*ᵍ TKGrad where
  __ := (CyclicGradRing.omegaAut (K := K) (H := FptSymbols.genericH) zeta3K zeta3K_cube).toRingHom
  map_mem {d x} hx := by
    refine ⟨hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      by_cases h : 2 ≤ d
      · simp only [h, ↓reduceIte] at hx1 ⊢
        change (zeta3K • x.p1).IsHomogeneous (d - 2)
        rw [MvPolynomial.smul_eq_C_mul]
        have hmul := (MvPolynomial.isHomogeneous_C (Fin 4) zeta3K).mul hx1
        rwa [zero_add] at hmul
      · simp only [h, ↓reduceIte] at hx1 ⊢
        change zeta3K • x.p1 = 0
        rw [hx1, smul_zero]
    · have hx2 := hx.2.2
      by_cases h : 4 ≤ d
      · simp only [h, ↓reduceIte] at hx2 ⊢
        change (zeta3K ^ 2 • x.p2).IsHomogeneous (d - 4)
        rw [MvPolynomial.smul_eq_C_mul]
        have hmul := (MvPolynomial.isHomogeneous_C (Fin 4) (zeta3K ^ 2)).mul hx2
        rwa [zero_add] at hmul
      · simp only [h, ↓reduceIte] at hx2 ⊢
        change zeta3K ^ 2 • x.p2 = 0
        rw [hx2, smul_zero]

/-- `σ_T` graded automorphism of `CyclicGradRing K genericH` (`(a,b,c,d,u) ↦ (a,b,-c,-d,u)`). -/
def sigmaGraded : TKGrad →+*ᵍ TKGrad where
  __ := (CyclicGradRing.sigmaAut (K := K) (H := FptSymbols.genericH) genericH_sigma_even).toRingHom
  map_mem {d x} hx := by
    have hsig_hom : ∀ (n : ℕ) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous n →
        (CyclicGradRing.sigmaPoly K p).IsHomogeneous n := by
      intro n p hp
      rw [p.as_sum, map_sum]
      apply MvPolynomial.IsHomogeneous.sum
      intro m hm
      rw [sigmaPoly_monomial]
      apply MvPolynomial.isHomogeneous_monomial
      rw [exp_degree_eq]
      exact isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hm)
    refine ⟨hsig_hom d x.p0 hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      by_cases h : 2 ≤ d
      · simp only [h, ↓reduceIte] at hx1 ⊢; exact hsig_hom (d - 2) x.p1 hx1
      · simp only [h, ↓reduceIte] at hx1 ⊢; change CyclicGradRing.sigmaPoly K x.p1 = 0; rw [hx1, map_zero]
    · have hx2 := hx.2.2
      by_cases h : 4 ≤ d
      · simp only [h, ↓reduceIte] at hx2 ⊢; exact hsig_hom (d - 4) x.p2 hx2
      · simp only [h, ↓reduceIte] at hx2 ⊢; change CyclicGradRing.sigmaPoly K x.p2 = 0; rw [hx2, map_zero]

private theorem irrelevant_le_map_of_graded_bij (f : TKGrad →+*ᵍ TKGrad)
    (hf : Function.Bijective f) :
    HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map f := by
  classical
  intro y hy
  obtain ⟨x, rfl⟩ := hf.2 y
  refine Ideal.mem_map_of_mem f.toRingHom ?_
  have hy' : GradedRing.proj TKGrad 0 (f x) = 0 := (HomogeneousIdeal.mem_irrelevant_iff TKGrad (f x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant TKGrad
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose TKGrad (f x) 0 =
      ⟨f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH),
        f.map_mem (DirectSum.decompose TKGrad x 0).2⟩ := by
    have hsum : f x = ∑ d ∈ (DirectSum.decompose TKGrad x).support,
        f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose TKGrad x]
      exact map_sum f _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => TKGrad i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose TKGrad (f x) 0 =
        ∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad (f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv TKGrad) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]
      rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose TKGrad x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same TKGrad (f.map_mem (DirectSum.decompose TKGrad x 0).2))
      · intro d _ hd0
        have hmem : f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) ∈ TKGrad d :=
          f.map_mem (DirectSum.decompose TKGrad x d).2
        exact Subtype.ext (DirectSum.decompose_of_mem_ne TKGrad hmem hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
        have := DFinsupp.notMem_support_iff.mp h0
        exact congrArg Subtype.val this
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad (f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 : TKGrad 0).1 =
        f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad (f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 : TKGrad 0) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        have hmem : f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) ∈ TKGrad d :=
          f.map_mem (DirectSum.decompose TKGrad x d).2
        exact Subtype.ext (DirectSum.decompose_of_mem_ne TKGrad hmem hd0)
      rw [hsum0]; rfl
  have h0eq : f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
    have hval : (DirectSum.decompose TKGrad (f x) 0 : CyclicGradRing K FptSymbols.genericH) =
        f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) := congrArg Subtype.val hdec
    rw [← hval]
    simpa [GradedRing.proj_apply] using hy'
  have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 :=
    hf.1 (h0eq.trans (map_zero f).symm)
  simpa [GradedRing.proj_apply] using hx0

theorem omegaGraded_bijective : Function.Bijective omegaGraded :=
  (CyclicGradRing.omegaAut (K := K) (H := FptSymbols.genericH) zeta3K zeta3K_cube).bijective

theorem sigmaGraded_bijective : Function.Bijective sigmaGraded :=
  (CyclicGradRing.sigmaAut (K := K) (H := FptSymbols.genericH) genericH_sigma_even).bijective

/-- Automorphism `ω_T : T_K ⟶ T_K` (`u ↦ ζ₃ u`). -/
def omegaTK : T_K ⟶ T_K :=
  Proj.map omegaGraded (irrelevant_le_map_of_graded_bij omegaGraded omegaGraded_bijective)

/-- Automorphism `σ_T : T_K ⟶ T_K` (`(a,b,c,d,u) ↦ (a,b,-c,-d,u)`). -/
def sigmaTK : T_K ⟶ T_K :=
  Proj.map sigmaGraded (irrelevant_le_map_of_graded_bij sigmaGraded sigmaGraded_bijective)

private theorem proj_map_congr {f g : TKGrad →+*ᵍ TKGrad} (h : f = g)
    (hf : HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map f)
    (hg : HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

theorem omegaTK_pow_three : omegaTK ≫ omegaTK ≫ omegaTK = 𝟙 T_K := by
  have hcomp : omegaGraded.comp (omegaGraded.comp omegaGraded) = GradedRingHom.id TKGrad := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · rfl
    · change zeta3K • (zeta3K • (zeta3K • x.p1)) = x.p1
      rw [smul_smul, smul_smul, show zeta3K * zeta3K * zeta3K = zeta3K ^ 3 by ring,
        zeta3K_cube, one_smul]
    · change zeta3K ^ 2 • (zeta3K ^ 2 • (zeta3K ^ 2 • x.p2)) = x.p2
      rw [smul_smul, smul_smul, show zeta3K ^ 2 * zeta3K ^ 2 * zeta3K ^ 2 = (zeta3K ^ 3) ^ 2 by ring,
        zeta3K_cube, one_pow, one_smul]
  rw [omegaTK, ← Proj.map_comp, ← Proj.map_comp]
  exact (proj_map_congr hcomp _ _).trans Proj.map_id

theorem sigmaTK_sq : sigmaTK ≫ sigmaTK = 𝟙 T_K := by
  have hcomp : sigmaGraded.comp sigmaGraded = GradedRingHom.id TKGrad := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · change CyclicGradRing.sigmaPoly K (CyclicGradRing.sigmaPoly K x.p0) = x.p0
      exact (CyclicGradRing.sigmaPoly K).left_inv x.p0
    · change CyclicGradRing.sigmaPoly K (CyclicGradRing.sigmaPoly K x.p1) = x.p1
      exact (CyclicGradRing.sigmaPoly K).left_inv x.p1
    · change CyclicGradRing.sigmaPoly K (CyclicGradRing.sigmaPoly K x.p2) = x.p2
      exact (CyclicGradRing.sigmaPoly K).left_inv x.p2
  rw [sigmaTK, ← Proj.map_comp]
  exact (proj_map_congr hcomp _ _).trans Proj.map_id

theorem omegaTK_comm_sigmaTK : omegaTK ≫ sigmaTK = sigmaTK ≫ omegaTK := by
  have hcomp : omegaGraded.comp sigmaGraded = sigmaGraded.comp omegaGraded := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · rfl
    · change zeta3K • CyclicGradRing.sigmaPoly K x.p1 = CyclicGradRing.sigmaPoly K (zeta3K • x.p1)
      exact (map_smul (CyclicGradRing.sigmaPoly K) zeta3K x.p1).symm
    · change zeta3K ^ 2 • CyclicGradRing.sigmaPoly K x.p2 = CyclicGradRing.sigmaPoly K (zeta3K ^ 2 • x.p2)
      exact (map_smul (CyclicGradRing.sigmaPoly K) (zeta3K ^ 2) x.p2).symm
  rw [omegaTK, sigmaTK, ← Proj.map_comp, ← Proj.map_comp]
  exact proj_map_congr hcomp _ _

/-! ### 4.2 Smooth Proper 2-Open Curve `C` over `Spec K` (`V_0 = Spec O0Ring`, `V_∞ = Spec OInfRing`) -/

/-- Type-wrapper copy of `L_Γ` carrying the `K[t⁻¹]`-algebra structure without any diamond. -/
def LGammaInf : Type := LGamma

instance : Field LGammaInf := inferInstanceAs (Field LGamma)

/-- Canonical ring equivalence `LGamma ≃+* LGammaInf`. -/
def lGammaEquivInf : LGamma ≃+* LGammaInf := RingEquiv.refl LGamma

instance : Algebra K LGammaInf := (lGammaEquivInf.toRingHom.comp kToLGamma).toAlgebra

/-- `K[X] →ₐ[K] LGammaInf` sending `X ↦ t⁻¹`. -/
def polyKInfToLGammaInf : Polynomial K →ₐ[K] LGammaInf :=
  Polynomial.aeval (lGammaEquivInf tParamL⁻¹)

instance : Algebra (Polynomial K) LGammaInf := polyKInfToLGammaInf.toRingHom.toAlgebra
instance : IsScalarTower K (Polynomial K) LGammaInf :=
  IsScalarTower.of_algebraMap_eq fun c => (polyKInfToLGammaInf.commutes c).symm

/-- `t⁻¹` is transcendental over `K`. -/
theorem tParamL_inv_transcendental :
    Function.Injective (Polynomial.aeval (R := K) (lGammaEquivInf tParamL⁻¹)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hpne
  -- Multiply `p(t⁻¹) = 0` by `t^(p.natDegree)` to get `p.reverse(t) = 0`:
  let N := p.natDegree
  let q : Polynomial K := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (N - i) (p.coeff i)
  have hq_eval : Polynomial.aeval (R := K) tParamL q = 0 := by
    have hmul : tParamL ^ N * (lGammaEquivInf.symm (Polynomial.aeval (R := K) (lGammaEquivInf tParamL⁻¹) p)) = 0 := by
      rw [hp, map_zero, mul_zero]
    have hsum_eq : Polynomial.aeval (R := K) tParamL q =
        tParamL ^ N * (lGammaEquivInf.symm (Polynomial.aeval (R := K) (lGammaEquivInf tParamL⁻¹) p)) := by
      rw [Polynomial.as_sum_range_C_mul_X_pow p]
      simp only [q, map_sum, Polynomial.aeval_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hinv : tParamL ^ N * (tParamL⁻¹) ^ i = tParamL ^ (N - i) := by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero i tParamL_ne_zero),
          ← pow_add, Nat.sub_add_cancel hiN]
      change algebraMap K LGamma (p.coeff i) * tParamL ^ (N - i) =
        tParamL ^ N * (algebraMap K LGamma (p.coeff i) * tParamL⁻¹ ^ i)
      rw [← hinv]; ring
    rw [hsum_eq, hmul]
  have hq0 : q = 0 := tParamL_transcendental (hq_eval.trans (map_zero _).symm)
  have hc0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
  have hlead : q.coeff 0 = p.coeff N := by
    have h1 : (Polynomial.lcoeff K 0) q =
        ∑ i ∈ Finset.range (N + 1), (Polynomial.lcoeff K 0) (Polynomial.monomial (N - i) (p.coeff i)) :=
      map_sum _ _ _
    rw [Polynomial.lcoeff_apply] at h1
    rw [h1, Finset.sum_eq_single N]
    · simp [Polynomial.lcoeff_apply]
    · intro i hi hne
      have hiN : i < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      have hpos : N - i ≠ 0 := by omega
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hpos]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))).elim
  rw [hlead] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hpne hc0

/-- Field embedding `K(t) ↪ LGammaInf` sending `t ↦ t⁻¹`. -/
def ktToLGammaInf : KtField →+* LGammaInf :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (g := polyKInfToLGammaInf.toRingHom)
    (fun ⟨p, hp⟩ => by
      have hpne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
      exact isUnit_iff_ne_zero.mpr (fun h0 => hpne (tParamL_inv_transcendental (h0.trans (map_zero _).symm))))

instance : Algebra KtField LGammaInf := ktToLGammaInf.toAlgebra
instance : IsScalarTower (Polynomial K) KtField LGammaInf :=
  IsScalarTower.of_algebraMap_eq fun p =>
    (IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p).symm

private theorem ktToLGamma_algebraMap_poly (p : Polynomial K) :
    ktToLGamma (algebraMap (Polynomial K) KtField p) = polyKToLGamma p :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p

private theorem ktToLGamma_algebraMap_K (c : K) :
    ktToLGamma (algebraMap K KtField c) = algebraMap K LGamma c := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) KtField c, ktToLGamma_algebraMap_poly]
  exact polyKToLGamma.commutes c

/-- Involution `t ↦ t⁻¹` on `KtField = K(t)`. -/
def ktInvHom : KtField →+* KtField :=
  let g : Polynomial K →+* KtField :=
    (Polynomial.aeval (R := K) (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹).toRingHom
  have hX : ktToLGamma (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ = tParamL⁻¹ := by
    rw [map_inv₀, ktToLGamma_algebraMap_poly]
    congr 1; exact Polynomial.aeval_X _
  have hcomp : ∀ p : Polynomial K, ktToLGamma (g p) = lGammaEquivInf.symm (polyKInfToLGammaInf p) := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      simp only [g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, polyKInfToLGammaInf]
      exact ktToLGamma_algebraMap_K c
    | add u v hu hv => simp only [map_add, hu, hv]
    | monomial n c _ =>
      simp only [g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, polyKInfToLGammaInf]
      rw [hX, ktToLGamma_algebraMap_K c]
      rfl
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 := hcomp p
    rw [hp, map_zero] at h0
    have h1 : polyKInfToLGammaInf p = 0 :=
      lGammaEquivInf.symm.injective (h0.symm.trans (map_zero _).symm)
    exact tParamL_inv_transcendental (h1.trans (map_zero _).symm)
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (S := KtField) (g := g) (fun ⟨p, hp⟩ => by
    have hpne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
    exact isUnit_iff_ne_zero.mpr (fun h0 => hpne (hg_inj (h0.trans (map_zero _).symm))))

private theorem ktToLGammaInf_algebraMap_poly (p : Polynomial K) :
    ktToLGammaInf (algebraMap (Polynomial K) KtField p) = polyKInfToLGammaInf p :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p

theorem ktToLGamma_comp_ktInvHom (u : KtField) :
    lGammaEquivInf (ktToLGamma (ktInvHom u)) = ktToLGammaInf u := by
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) u
  dsimp only
  have hX : lGammaEquivInf (ktToLGamma (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹) =
      lGammaEquivInf tParamL⁻¹ := by
    congr 1; rw [map_inv₀, ktToLGamma_algebraMap_poly]; congr 1; exact Polynomial.aeval_X _
  have hpoly : ∀ f : Polynomial K,
      lGammaEquivInf (ktToLGamma (ktInvHom (algebraMap (Polynomial K) KtField f))) =
        polyKInfToLGammaInf f := by
    intro f
    rw [show ktInvHom (algebraMap (Polynomial K) KtField f) =
        Polynomial.aeval (R := K) (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ f from
      IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ f]
    induction f using Polynomial.induction_on with
    | C c =>
      simp only [Polynomial.aeval_C, polyKInfToLGammaInf]
      rw [ktToLGamma_algebraMap_K c]; rfl
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c _ =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, polyKInfToLGammaInf]
      rw [hX, ktToLGamma_algebraMap_K c]; rfl
  have hqne : polyKInfToLGammaInf q.1 ≠ 0 := fun h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.2 (tParamL_inv_transcendental (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ hqne
  have hspec := IsLocalization.mk'_spec' KtField p q
  have hL := congrArg (fun z => lGammaEquivInf (ktToLGamma (ktInvHom z))) hspec
  have hR := congrArg ktToLGammaInf hspec
  simp only [map_mul] at hL hR
  rw [hpoly q.1, hpoly p] at hL
  rw [ktToLGammaInf_algebraMap_poly q.1, ktToLGammaInf_algebraMap_poly p] at hR
  rw [hL, hR]

theorem ktInvHom_involutive (u : KtField) : ktInvHom (ktInvHom u) = u := by
  apply (ktToLGamma : KtField →+* LGamma).injective
  apply lGammaEquivInf.injective
  rw [ktToLGamma_comp_ktInvHom]
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) u
  dsimp only
  have hX : ktToLGammaInf (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ = lGammaEquivInf tParamL := by
    rw [map_inv₀, ktToLGammaInf_algebraMap_poly]
    have h1 : polyKInfToLGammaInf Polynomial.X = lGammaEquivInf tParamL⁻¹ := Polynomial.aeval_X _
    rw [h1]; exact inv_inv _
  have hC : ∀ c : K, ktToLGammaInf (algebraMap K KtField c) = lGammaEquivInf (algebraMap K LGamma c) := fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) KtField c, ktToLGammaInf_algebraMap_poly]
    exact polyKInfToLGammaInf.commutes c
  have hpoly : ∀ f : Polynomial K,
      ktToLGammaInf (ktInvHom (algebraMap (Polynomial K) KtField f)) =
        lGammaEquivInf (polyKToLGamma f) := by
    intro f
    rw [show ktInvHom (algebraMap (Polynomial K) KtField f) =
        Polynomial.aeval (R := K) (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ f from
      IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ f]
    induction f using Polynomial.induction_on with
    | C c =>
      simp only [Polynomial.aeval_C, polyKToLGamma]
      exact hC c
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c _ =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, polyKToLGamma]
      rw [hX, hC c]
  have hqne : lGammaEquivInf (polyKToLGamma q.1) ≠ 0 := fun h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.2
      (tParamL_transcendental (lGammaEquivInf.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  apply mul_left_cancel₀ hqne
  have hspec := IsLocalization.mk'_spec' KtField p q
  have hL := congrArg (fun z => ktToLGammaInf (ktInvHom z)) hspec
  have hR := congrArg (fun z => lGammaEquivInf (ktToLGamma z)) hspec
  simp only [map_mul] at hL hR
  rw [hpoly q.1, hpoly p] at hL
  rw [ktToLGamma_algebraMap_poly q.1, ktToLGamma_algebraMap_poly p] at hR
  rw [hL, hR]

theorem finiteDimensional_LGammaInf_over_Kt : FiniteDimensional KtField LGammaInf := by
  classical
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  have hfg : (⊤ : Submodule KtField LGamma).FG := Module.Finite.fg_top
  obtain ⟨B, hB⟩ := hfg
  refine ⟨⟨B.image lGammaEquivInf, ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  have hy0 : lGammaEquivInf.symm y ∈ Submodule.span KtField (B : Set LGamma) := by
    rw [hB]; trivial
  have hmem : lGammaEquivInf (lGammaEquivInf.symm y) ∈ Submodule.span KtField ((B.image lGammaEquivInf : Finset LGammaInf) : Set LGammaInf) := by
    refine Submodule.span_induction
      (p := fun x _ => lGammaEquivInf x ∈ Submodule.span KtField ((B.image lGammaEquivInf : Finset LGammaInf) : Set LGammaInf))
      ?_ ?_ ?_ ?_ hy0
    · intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro u x _ hx
      have hsm : lGammaEquivInf (u • x) = (ktInvHom u) • lGammaEquivInf x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        have := ktToLGamma_comp_ktInvHom (ktInvHom u)
        rw [ktInvHom_involutive] at this
        exact this
      rw [hsm]
      exact Submodule.smul_mem _ _ hx
  simpa using hmem

/-- Integral closure of `K[t⁻¹]` in `LGammaInf` (opaque `def` wrapper, Dedekind domain). -/
def OInfRing : Type := integralClosure (Polynomial K) LGammaInf

instance : CommRing OInfRing := inferInstanceAs (CommRing (integralClosure (Polynomial K) LGammaInf))
instance : IsDomain OInfRing := inferInstanceAs (IsDomain (integralClosure (Polynomial K) LGammaInf))
instance : Algebra (Polynomial K) OInfRing :=
  inferInstanceAs (Algebra (Polynomial K) (integralClosure (Polynomial K) LGammaInf))
instance : Algebra OInfRing LGammaInf :=
  inferInstanceAs (Algebra (integralClosure (Polynomial K) LGammaInf) LGammaInf)
instance : Algebra K OInfRing :=
  ((algebraMap (Polynomial K) OInfRing).comp (algebraMap K (Polynomial K))).toAlgebra
instance : IsScalarTower K (Polynomial K) OInfRing :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance : IsScalarTower (Polynomial K) OInfRing LGammaInf :=
  inferInstanceAs (IsScalarTower (Polynomial K) (integralClosure (Polynomial K) LGammaInf) LGammaInf)
instance : IsScalarTower K OInfRing LGammaInf :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) OInfRing c,
      ← IsScalarTower.algebraMap_apply (Polynomial K) OInfRing LGammaInf]
    exact IsScalarTower.algebraMap_apply K (Polynomial K) LGammaInf c
instance : IsIntegralClosure OInfRing (Polynomial K) LGammaInf :=
  inferInstanceAs (IsIntegralClosure (integralClosure (Polynomial K) LGammaInf) (Polynomial K) LGammaInf)

theorem oInf_algebraMap_injective : Function.Injective (algebraMap OInfRing LGammaInf) :=
  Subtype.val_injective

instance : IsDedekindDomain OInfRing := by
  classical
  have : FiniteDimensional KtField LGammaInf := finiteDimensional_LGammaInf_over_Kt
  exact integralClosure.isDedekindDomain (Polynomial K) KtField LGammaInf

instance : Module.Finite (Polynomial K) OInfRing := by
  classical
  have : FiniteDimensional KtField LGammaInf := finiteDimensional_LGammaInf_over_Kt
  exact IsIntegralClosure.finite (Polynomial K) KtField LGammaInf OInfRing

instance : IsFractionRing OInfRing LGammaInf := by
  classical
  have : FiniteDimensional KtField LGammaInf := finiteDimensional_LGammaInf_over_Kt
  exact IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) KtField LGammaInf OInfRing

/-- Coordinate `t ∈ O0Ring` and `t⁻¹ ∈ OInfRing`. -/
def tO0 : O0Ring := algebraMap (Polynomial K) O0Ring Polynomial.X
def tOInf : OInfRing := algebraMap (Polynomial K) OInfRing Polynomial.X

theorem algebraMap_tO0 : algebraMap O0Ring LGamma tO0 = tParamL := by
  rw [tO0, ← IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma]
  exact Polynomial.aeval_X _

theorem algebraMap_tOInf : algebraMap OInfRing LGammaInf tOInf = lGammaEquivInf tParamL⁻¹ := by
  rw [tOInf, ← IsScalarTower.algebraMap_apply (Polynomial K) OInfRing LGammaInf]
  exact Polynomial.aeval_X _

theorem tO0_ne_zero : tO0 ≠ 0 :=
  fun h0 => tParamL_ne_zero (by rw [← algebraMap_tO0, h0, map_zero])

theorem tOInf_ne_zero : tOInf ≠ 0 :=
  fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (by
    rw [← algebraMap_tOInf, h0, map_zero, map_zero]))

/-- Every `x ∈ O0Ring` becomes integral over `K[t⁻¹]` after multiplying by a power of `t⁻¹`. -/
theorem exists_pow_tInv_mul_mem_OInf (x : O0Ring) :
    ∃ (N : ℕ) (y : OInfRing),
      lGammaEquivInf (tParamL⁻¹ ^ N * algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y := by
  have hx_int : IsIntegral (Polynomial K) (algebraMap O0Ring LGamma x) := x.2
  obtain ⟨P, hPmon, hPx⟩ := hx_int
  let d := P.natDegree
  let M : ℕ := (Finset.range d).sup (fun i => (P.coeff i).natDegree) + 1
  -- Construct monic `Q ∈ K[t⁻¹][Y]` satisfied by `t^(-M) * x`:
  have hshift : ∀ (i : ℕ), i < d → ∃ q : Polynomial K,
      polyKInfToLGammaInf q =
        lGammaEquivInf (tParamL⁻¹ ^ (M * (d - i)) * polyKToLGamma (P.coeff i)) := by
    intro i hi
    have hdeg_le : (P.coeff i).natDegree ≤ M * (d - i) := by
      have h1 : (P.coeff i).natDegree ≤ (Finset.range d).sup (fun j => (P.coeff j).natDegree) :=
        Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Finset.mem_range.mpr hi)
      have hM : (P.coeff i).natDegree ≤ M := Nat.le_succ_of_le h1
      have h2 : 1 ≤ d - i := by omega
      calc
        (P.coeff i).natDegree ≤ M := hM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (d - i) := Nat.mul_le_mul_left M h2
    let f := P.coeff i
    let E := M * (d - i)
    refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial (E - j) (f.coeff j), ?_⟩
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (P.coeff i)]
    simp only [map_sum, Polynomial.aeval_monomial, map_mul, map_pow, polyKInfToLGammaInf,
      polyKToLGamma, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjE : j ≤ E := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hdeg_le
    have hpow : tParamL⁻¹ ^ E * tParamL ^ j = tParamL⁻¹ ^ (E - j) := by
      apply mul_left_cancel₀ (pow_ne_zero E tParamL_ne_zero)
      have h1 : tParamL ^ E * tParamL⁻¹ ^ E = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ tParamL_ne_zero, one_pow]
      have h2 : tParamL ^ E * tParamL⁻¹ ^ (E - j) = tParamL ^ j := by
        conv_lhs => arg 1; rw [show E = j + (E - j) by omega]
        rw [pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ tParamL_ne_zero, one_pow, mul_one]
      rw [← mul_assoc, h1, one_mul, h2]
    change algebraMap K LGammaInf (f.coeff j) * (lGammaEquivInf tParamL⁻¹) ^ (E - j) =
      lGammaEquivInf (tParamL⁻¹ ^ E * (algebraMap K LGamma (f.coeff j) * tParamL ^ j))
    rw [map_mul, map_mul, ← map_pow, ← hpow, map_mul]
    have hK : algebraMap K LGammaInf (f.coeff j) = lGammaEquivInf (algebraMap K LGamma (f.coeff j)) := rfl
    rw [hK]; ring
  let qCoeff : ℕ → Polynomial K := fun i =>
    if h : i < d then Classical.choose (hshift i h) else 0
  let Q : Polynomial (Polynomial K) :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)
  have hQmon : Q.Monic := by
    have hlt : (∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)).degree < (Polynomial.X ^ d : Polynomial (Polynomial K)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi =>
        lt_of_le_of_lt (Polynomial.degree_monomial_le i (qCoeff i)) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hQeval : Polynomial.aeval (lGammaEquivInf (tParamL⁻¹ ^ M * algebraMap O0Ring LGamma x)) Q = 0 := by
    have hP0 : (algebraMap O0Ring LGamma x) ^ d +
        ∑ i ∈ Finset.range d, polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i = 0 := by
      have hsum := Polynomial.as_sum_range_C_mul_X_pow P
      have hev := congrArg (Polynomial.aeval (algebraMap O0Ring LGamma x)) hsum
      have hPx' : Polynomial.aeval (algebraMap O0Ring LGamma x) P = 0 := hPx
      simp only [hPx', Finset.sum_range_succ, hPmon.coeff_natDegree, map_add, map_sum, map_mul,
        map_one, one_mul, map_pow, Polynomial.aeval_X] at hev
      have hterms : ∑ i ∈ Finset.range d,
          Polynomial.aeval (algebraMap O0Ring LGamma x) (Polynomial.C (P.coeff i)) *
            (algebraMap O0Ring LGamma x) ^ i =
          ∑ i ∈ Finset.range d, polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.aeval_C]; rfl
      rw [hterms, add_comm] at hev
      exact hev.symm
    simp only [Q, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_monomial]
    have hterms : ∑ i ∈ Finset.range d,
        algebraMap (Polynomial K) LGammaInf (qCoeff i) *
          (lGammaEquivInf (tParamL⁻¹ ^ M * algebraMap O0Ring LGamma x)) ^ i =
        lGammaEquivInf (tParamL⁻¹ ^ (M * d) *
          ∑ i ∈ Finset.range d, polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      simp only [qCoeff, hid, ↓reduceDIte]
      have hspec : polyKInfToLGammaInf (Classical.choose (hshift i hid)) =
          lGammaEquivInf (tParamL⁻¹ ^ (M * (d - i)) * polyKToLGamma (P.coeff i)) :=
        Classical.choose_spec (hshift i hid)
      change polyKInfToLGammaInf (Classical.choose (hshift i hid)) * _ = _
      rw [hspec, ← map_pow, ← map_mul]
      congr 1
      rw [mul_pow, ← pow_mul]
      have hexp : M * (d - i) + M * i = M * d := by
        rw [← mul_add, Nat.sub_add_cancel (le_of_lt hid)]
      calc
        tParamL⁻¹ ^ (M * (d - i)) * polyKToLGamma (P.coeff i) *
            (tParamL⁻¹ ^ (M * i) * (algebraMap O0Ring LGamma x) ^ i)
          = (tParamL⁻¹ ^ (M * (d - i)) * tParamL⁻¹ ^ (M * i)) *
              (polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i) := by ring
        _ = tParamL⁻¹ ^ (M * d) * (polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i) := by
          rw [← pow_add, hexp]
    rw [hterms, ← map_pow, ← map_add, mul_pow, ← pow_mul, ← mul_add, hP0, mul_zero, map_zero]
  exact ⟨M, ⟨lGammaEquivInf (tParamL⁻¹ ^ M * algebraMap O0Ring LGamma x), ⟨Q, hQmon, hQeval⟩⟩, rfl⟩

/-- Symmetrically, every `y ∈ OInfRing` becomes integral over `K[t]` after multiplying by a power of `t`. -/
theorem exists_pow_t_mul_mem_O0 (y : OInfRing) :
    ∃ (N : ℕ) (x : O0Ring),
      tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y) = algebraMap O0Ring LGamma x := by
  have hy_int : IsIntegral (Polynomial K) (algebraMap OInfRing LGammaInf y) := y.2
  obtain ⟨P, hPmon, hPy⟩ := hy_int
  let d := P.natDegree
  let M : ℕ := (Finset.range d).sup (fun i => (P.coeff i).natDegree) + 1
  have hshift : ∀ (i : ℕ), i < d → ∃ q : Polynomial K,
      polyKToLGamma q =
        tParamL ^ (M * (d - i)) * lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) := by
    intro i hi
    have hdeg_le : (P.coeff i).natDegree ≤ M * (d - i) := by
      have h1 : (P.coeff i).natDegree ≤ (Finset.range d).sup (fun j => (P.coeff j).natDegree) :=
        Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Finset.mem_range.mpr hi)
      have hM : (P.coeff i).natDegree ≤ M := Nat.le_succ_of_le h1
      have h2 : 1 ≤ d - i := by omega
      calc
        (P.coeff i).natDegree ≤ M := hM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (d - i) := Nat.mul_le_mul_left M h2
    let f := P.coeff i
    let E := M * (d - i)
    refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial (E - j) (f.coeff j), ?_⟩
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (P.coeff i)]
    simp only [map_sum, Polynomial.aeval_monomial, map_mul, map_pow, polyKInfToLGammaInf,
      polyKToLGamma, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjE : j ≤ E := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hdeg_le
    have hpow : tParamL ^ E * tParamL⁻¹ ^ j = tParamL ^ (E - j) := by
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero j tParamL_ne_zero),
        ← pow_add, Nat.sub_add_cancel hjE]
    change algebraMap K LGamma (f.coeff j) * tParamL ^ (E - j) =
      tParamL ^ E * (algebraMap K LGamma (f.coeff j) * tParamL⁻¹ ^ j)
    rw [← hpow]; ring
  let qCoeff : ℕ → Polynomial K := fun i =>
    if h : i < d then Classical.choose (hshift i h) else 0
  let Q : Polynomial (Polynomial K) :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)
  have hQmon : Q.Monic := by
    have hlt : (∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)).degree < (Polynomial.X ^ d : Polynomial (Polynomial K)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi =>
        lt_of_le_of_lt (Polynomial.degree_monomial_le i (qCoeff i)) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hQeval : Polynomial.aeval (tParamL ^ M * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) Q = 0 := by
    have hP0 : (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ d +
        ∑ i ∈ Finset.range d, lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
          (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i = 0 := by
      have hsum := Polynomial.as_sum_range_C_mul_X_pow P
      have hev := congrArg (fun z => lGammaEquivInf.symm (Polynomial.aeval (algebraMap OInfRing LGammaInf y) z)) hsum
      have hPy' : Polynomial.aeval (algebraMap OInfRing LGammaInf y) P = 0 := hPy
      simp only [hPy', map_zero, Finset.sum_range_succ, hPmon.coeff_natDegree, map_add, map_sum,
        map_mul, map_one, one_mul, map_pow, Polynomial.aeval_X] at hev
      have hterms : ∑ i ∈ Finset.range d,
          lGammaEquivInf.symm (Polynomial.aeval (algebraMap OInfRing LGammaInf y) (Polynomial.C (P.coeff i))) *
            (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i =
          ∑ i ∈ Finset.range d, lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
            (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.aeval_C]; rfl
      rw [hterms, add_comm] at hev
      exact hev.symm
    simp only [Q, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_monomial]
    have hterms : ∑ i ∈ Finset.range d,
        algebraMap (Polynomial K) LGamma (qCoeff i) *
          (tParamL ^ M * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i =
        tParamL ^ (M * d) *
          ∑ i ∈ Finset.range d, lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
            (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      simp only [qCoeff, hid, ↓reduceDIte]
      have hspec : polyKToLGamma (Classical.choose (hshift i hid)) =
          tParamL ^ (M * (d - i)) * lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) :=
        Classical.choose_spec (hshift i hid)
      change polyKToLGamma (Classical.choose (hshift i hid)) * _ = _
      rw [hspec, mul_pow, ← pow_mul]
      have hexp : M * (d - i) + M * i = M * d := by
        rw [← mul_add, Nat.sub_add_cancel (le_of_lt hid)]
      calc
        tParamL ^ (M * (d - i)) * lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
            (tParamL ^ (M * i) * (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i)
          = (tParamL ^ (M * (d - i)) * tParamL ^ (M * i)) *
              (lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
                (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i) := by ring
        _ = tParamL ^ (M * d) * (lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
              (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i) := by
          rw [← pow_add, hexp]
    rw [hterms, mul_pow, ← pow_mul, ← mul_add, hP0, mul_zero]
  exact ⟨M, ⟨tParamL ^ M * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y), ⟨Q, hQmon, hQeval⟩⟩, rfl⟩

/-- Overlap rings `O0Ring[1/t]` and `OInfRing[1/t⁻¹]`. -/
abbrev O0AwayT := Localization.Away tO0
abbrev OInfAwayT := Localization.Away tOInf

/-- Embedding `O0AwayT ↪ LGamma`. -/
def o0AwayTToLGamma : O0AwayT →+* LGamma :=
  IsLocalization.Away.lift (S := O0AwayT) tO0 (g := algebraMap O0Ring LGamma)
    (by rw [algebraMap_tO0]; exact isUnit_iff_ne_zero.mpr tParamL_ne_zero)

private theorem o0AwayTToLGamma_algebraMap (a : O0Ring) :
    o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a :=
  IsLocalization.Away.lift_eq tO0 _ a

theorem o0AwayTToLGamma_injective : Function.Injective o0AwayTToLGamma := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers tO0 := ⟨tO0 ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers tO0 := ⟨tO0 ^ k2, ⟨k2, rfl⟩⟩
  have h1 := congrArg o0AwayTToLGamma (IsLocalization.mk'_spec' O0AwayT a1 m1)
  have h2 := congrArg o0AwayTToLGamma (IsLocalization.mk'_spec' O0AwayT a2 m2)
  simp only [map_mul, o0AwayTToLGamma_algebraMap] at h1 h2
  have hmul : algebraMap O0Ring LGamma (a1 * tO0 ^ k2) = algebraMap O0Ring LGamma (a2 * tO0 ^ k1) := by
    rw [map_mul, map_mul, ← h1, ← h2]
    change (algebraMap O0Ring LGamma (tO0 ^ k1) * o0AwayTToLGamma (IsLocalization.mk' O0AwayT a1 m1)) *
        algebraMap O0Ring LGamma (tO0 ^ k2) =
      (algebraMap O0Ring LGamma (tO0 ^ k2) * o0AwayTToLGamma (IsLocalization.mk' O0AwayT a2 m2)) *
        algebraMap O0Ring LGamma (tO0 ^ k1)
    rw [hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap O0Ring O0AwayT) (by
    change tO0 ^ k2 * a1 = tO0 ^ k1 * a2
    rw [mul_comm, mul_comm (tO0 ^ k1), o0_algebraMap_injective hmul])

/-- Embedding `OInfAwayT ↪ LGammaInf`. -/
def oInfAwayTToLGammaInf : OInfAwayT →+* LGammaInf :=
  IsLocalization.Away.lift (S := OInfAwayT) tOInf (g := algebraMap OInfRing LGammaInf)
    (by rw [algebraMap_tOInf]; exact isUnit_iff_ne_zero.mpr (fun h0 =>
      inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm))))

private theorem oInfAwayTToLGammaInf_algebraMap (b : OInfRing) :
    oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT b) = algebraMap OInfRing LGammaInf b :=
  IsLocalization.Away.lift_eq tOInf _ b

theorem oInfAwayTToLGammaInf_injective : Function.Injective oInfAwayTToLGammaInf := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers tOInf := ⟨tOInf ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers tOInf := ⟨tOInf ^ k2, ⟨k2, rfl⟩⟩
  have h1 := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT a1 m1)
  have h2 := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT a2 m2)
  simp only [map_mul, oInfAwayTToLGammaInf_algebraMap] at h1 h2
  have hmul : algebraMap OInfRing LGammaInf (a1 * tOInf ^ k2) = algebraMap OInfRing LGammaInf (a2 * tOInf ^ k1) := by
    rw [map_mul, map_mul, ← h1, ← h2]
    change (algebraMap OInfRing LGammaInf (tOInf ^ k1) * oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT a1 m1)) *
        algebraMap OInfRing LGammaInf (tOInf ^ k2) =
      (algebraMap OInfRing LGammaInf (tOInf ^ k2) * oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT a2 m2)) *
        algebraMap OInfRing LGammaInf (tOInf ^ k1)
    rw [hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap OInfRing OInfAwayT) (by
    change tOInf ^ k2 * a1 = tOInf ^ k1 * a2
    rw [mul_comm, mul_comm (tOInf ^ k1), oInf_algebraMap_injective hmul])

private def o0ToOInfAwayTFun (x : O0Ring) : OInfAwayT :=
  let N := Classical.choose (exists_pow_tInv_mul_mem_OInf x)
  let y := Classical.choose (Classical.choose_spec (exists_pow_tInv_mul_mem_OInf x))
  IsLocalization.mk' OInfAwayT y (⟨tOInf ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers tOInf)

private theorem oInfAwayTToLGammaInf_o0ToOInfAwayTFun (x : O0Ring) :
    oInfAwayTToLGammaInf (o0ToOInfAwayTFun x) = lGammaEquivInf (algebraMap O0Ring LGamma x) := by
  let N := Classical.choose (exists_pow_tInv_mul_mem_OInf x)
  let y := Classical.choose (Classical.choose_spec (exists_pow_tInv_mul_mem_OInf x))
  have hspec : lGammaEquivInf (tParamL⁻¹ ^ N * algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y :=
    Classical.choose_spec (Classical.choose_spec (exists_pow_tInv_mul_mem_OInf x))
  let mN : Submonoid.powers tOInf := ⟨tOInf ^ N, ⟨N, rfl⟩⟩
  have hmk := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT y mN)
  rw [map_mul, oInfAwayTToLGammaInf_algebraMap, oInfAwayTToLGammaInf_algebraMap] at hmk
  change algebraMap OInfRing LGammaInf (tOInf ^ N) * oInfAwayTToLGammaInf (o0ToOInfAwayTFun x) =
      algebraMap OInfRing LGammaInf y at hmk
  rw [map_pow, algebraMap_tOInf] at hmk
  have hne : (lGammaEquivInf tParamL⁻¹) ^ N ≠ 0 :=
    pow_ne_zero N (fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  rw [hmk, ← hspec, map_mul, map_pow]

/-- Overlap ring homomorphism `o0ToOInfAwayT : O0Ring →+* OInfRing[1/t⁻¹]`. -/
def o0ToOInfAwayT : O0Ring →+* OInfAwayT where
  toFun := o0ToOInfAwayTFun
  map_one' := oInfAwayTToLGammaInf_injective (by
    rw [oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_one, map_one, map_one])
  map_mul' x1 x2 := oInfAwayTToLGammaInf_injective (by
    rw [map_mul, oInfAwayTToLGammaInf_o0ToOInfAwayTFun, oInfAwayTToLGammaInf_o0ToOInfAwayTFun,
      oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_mul, map_mul])
  map_zero' := oInfAwayTToLGammaInf_injective (by
    rw [oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_zero, map_zero, map_zero])
  map_add' x1 x2 := oInfAwayTToLGammaInf_injective (by
    rw [map_add, oInfAwayTToLGammaInf_o0ToOInfAwayTFun, oInfAwayTToLGammaInf_o0ToOInfAwayTFun,
      oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_add, map_add])

theorem oInfAwayTToLGammaInf_o0ToOInfAwayT (x : O0Ring) :
    oInfAwayTToLGammaInf (o0ToOInfAwayT x) = lGammaEquivInf (algebraMap O0Ring LGamma x) :=
  oInfAwayTToLGammaInf_o0ToOInfAwayTFun x

theorem isUnit_o0ToOInfAwayT_tO0 : IsUnit (o0ToOInfAwayT tO0) := by
  have heq : o0ToOInfAwayT tO0 * algebraMap OInfRing OInfAwayT tOInf = 1 := by
    apply oInfAwayTToLGammaInf_injective
    rw [map_mul, map_one, oInfAwayTToLGammaInf_o0ToOInfAwayT, algebraMap_tO0,
      oInfAwayTToLGammaInf_algebraMap, algebraMap_tOInf, ← map_mul, mul_inv_cancel₀ tParamL_ne_zero,
      map_one]
  exact IsUnit.of_mul_eq_one _ heq

/-- Ring homomorphism `overlapHom : O0AwayT →+* OInfAwayT`. -/
def overlapHom : O0AwayT →+* OInfAwayT :=
  IsLocalization.Away.lift (S := O0AwayT) tO0 (g := o0ToOInfAwayT) isUnit_o0ToOInfAwayT_tO0

private theorem overlapHom_algebraMap (a : O0Ring) :
    overlapHom (algebraMap O0Ring O0AwayT a) = o0ToOInfAwayT a :=
  IsLocalization.Away.lift_eq tO0 _ a

theorem oInfAwayTToLGammaInf_overlapHom (z : O0AwayT) :
    oInfAwayTToLGammaInf (overlapHom z) = lGammaEquivInf (o0AwayTToLGamma z) := by
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) z
  dsimp only
  let mk : Submonoid.powers tO0 := ⟨tO0 ^ k, ⟨k, rfl⟩⟩
  have hne : (lGammaEquivInf tParamL) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  have hspec := IsLocalization.mk'_spec' O0AwayT a mk
  have h1 := congrArg (fun u => oInfAwayTToLGammaInf (overlapHom u)) hspec
  have h2 := congrArg (fun u => lGammaEquivInf (o0AwayTToLGamma u)) hspec
  simp only [map_mul, overlapHom_algebraMap, oInfAwayTToLGammaInf_o0ToOInfAwayT,
    o0AwayTToLGamma_algebraMap] at h1 h2
  have ht1 : lGammaEquivInf (algebraMap O0Ring LGamma mk.1) = (lGammaEquivInf tParamL) ^ k := by
    change lGammaEquivInf (algebraMap O0Ring LGamma (tO0 ^ k)) = _
    rw [map_pow, algebraMap_tO0, map_pow]
  rw [ht1] at h1 h2
  exact h1.trans h2.symm

theorem overlapHom_bijective : Function.Bijective overlapHom := by
  constructor
  · intro x y hxy
    apply o0AwayTToLGamma_injective
    apply lGammaEquivInf.injective
    rw [← oInfAwayTToLGammaInf_overlapHom, ← oInfAwayTToLGammaInf_overlapHom, hxy]
  · intro w
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) w
    dsimp only
    let mkInf : Submonoid.powers tOInf := ⟨tOInf ^ k, ⟨k, rfl⟩⟩
    obtain ⟨N, a, hNa⟩ := exists_pow_t_mul_mem_O0 b
    let mN : Submonoid.powers tO0 := ⟨tO0 ^ N, ⟨N, rfl⟩⟩
    refine ⟨IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN, ?_⟩
    apply oInfAwayTToLGammaInf_injective
    rw [oInfAwayTToLGammaInf_overlapHom]
    have h1 := congrArg o0AwayTToLGamma (IsLocalization.mk'_spec' O0AwayT (a * tO0 ^ k) mN)
    rw [map_mul, o0AwayTToLGamma_algebraMap, o0AwayTToLGamma_algebraMap] at h1
    change algebraMap O0Ring LGamma (tO0 ^ N) * o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN) =
        algebraMap O0Ring LGamma (a * tO0 ^ k) at h1
    simp only [map_mul, map_pow, algebraMap_tO0] at h1
    have h2 := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT b mkInf)
    rw [map_mul, oInfAwayTToLGammaInf_algebraMap, oInfAwayTToLGammaInf_algebraMap] at h2
    change algebraMap OInfRing LGammaInf (tOInf ^ k) * oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT b mkInf) =
        algebraMap OInfRing LGammaInf b at h2
    rw [map_pow, algebraMap_tOInf] at h2
    have hne : (lGammaEquivInf tParamL) ^ N * (lGammaEquivInf tParamL⁻¹) ^ k ≠ 0 :=
      mul_ne_zero
        (pow_ne_zero N (fun h0 => tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm))))
        (pow_ne_zero k (fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm))))
    apply mul_left_cancel₀ hne
    have hL : (lGammaEquivInf tParamL) ^ N * (lGammaEquivInf tParamL⁻¹) ^ k *
        lGammaEquivInf (o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN)) =
        lGammaEquivInf (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b)) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      have hmul : tParamL ^ N * tParamL⁻¹ ^ k *
          o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN) =
          tParamL⁻¹ ^ k * (tParamL ^ N * o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN)) := by ring
      rw [hmul, h1, ← hNa]
      have hinvk : tParamL⁻¹ ^ k * tParamL ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ tParamL_ne_zero, one_pow]
      calc
        tParamL⁻¹ ^ k * (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b) * tParamL ^ k)
          = (tParamL⁻¹ ^ k * tParamL ^ k) * (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b)) := by ring
        _ = tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b) := by rw [hinvk, one_mul]
    have hR : (lGammaEquivInf tParamL) ^ N * (lGammaEquivInf tParamL⁻¹) ^ k *
        oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT b mkInf) =
        lGammaEquivInf (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b)) := by
      rw [mul_assoc, h2, map_mul, map_pow, lGammaEquivInf.apply_symm_apply]
    exact hL.trans hR.symm

/-- Ring equivalence `overlapEquiv : O0Ring[1/t] ≃+* OInfRing[1/t⁻¹]`. -/
def overlapEquiv : O0AwayT ≃+* OInfAwayT := RingEquiv.ofBijective overlapHom overlapHom_bijective

/-- Glue two schemes `U₀, U₁` along open immersions `f₀ : V₀ ⟶ U₀`,
`f₁ : V₁ ⟶ U₁` identified by an isomorphism `e : V₀ ≅ V₁`. -/
abbrev glueTwo {U₀ U₁ V₀ V₁ : Scheme.{0}}
    (f₀ : V₀ ⟶ U₀) (f₁ : V₁ ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (e : V₀ ≅ V₁) : Scheme.GlueData.{0} where
  J := Bool
  U b := if b then U₁ else U₀
  V ij := match ij.1, ij.2 with
    | false, false => U₀
    | true, true => U₁
    | false, true => V₀
    | true, false => V₁
  f i j := match i, j with
    | false, false => 𝟙 U₀
    | true, true => 𝟙 U₁
    | false, true => f₀
    | true, false => f₁
  f_mono i j := match i, j with
    | false, false => inferInstance
    | true, true => inferInstance
    | false, true => inferInstance
    | true, false => inferInstance
  f_open i j := match i, j with
    | false, false => inferInstance
    | true, true => inferInstance
    | false, true => inferInstance
    | true, false => inferInstance
  f_id i := match i with
    | false => inferInstance
    | true => inferInstance
  t i j := match i, j with
    | false, false => 𝟙 U₀
    | true, true => 𝟙 U₁
    | false, true => e.hom
    | true, false => e.inv
  t_id i := match i with
    | false => rfl
    | true => rfl
  t' i j k := match i, j, k with
    | false, false, false => 𝟙 _
    | true, true, true => 𝟙 _
    | false, false, true => (pullbackSymmetry (𝟙 U₀) f₀).hom
    | true, true, false => (pullbackSymmetry (𝟙 U₁) f₁).hom
    | false, true, false => pullback.lift (pullback.fst f₀ (𝟙 U₀) ≫ e.hom) (pullback.fst f₀ (𝟙 U₀) ≫ e.hom) rfl
    | true, false, true => pullback.lift (pullback.fst f₁ (𝟙 U₁) ≫ e.inv) (pullback.fst f₁ (𝟙 U₁) ≫ e.inv) rfl
    | false, true, true => pullback.lift (pullback.fst f₀ f₀ ≫ e.hom ≫ f₁) (pullback.fst f₀ f₀ ≫ e.hom) (by simp)
    | true, false, false => pullback.lift (pullback.fst f₁ f₁ ≫ e.inv ≫ f₀) (pullback.fst f₁ f₁ ≫ e.inv) (by simp)
  t_fac i j k := by
    cases i <;> cases j <;> cases k
    · simp only [Category.id_comp, Category.comp_id]
      exact (cancel_mono (𝟙 U₀)).mp pullback.condition.symm
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp only [Category.id_comp, Category.comp_id]
      exact (cancel_mono (𝟙 U₁)).mp pullback.condition.symm
  cocycle i j k := by
    cases i <;> cases j <;> cases k
    · simp
    · apply pullback.hom_ext <;> simp [Category.assoc]
      have hmono : pullback.fst (𝟙 U₀) f₀ = pullback.snd (𝟙 U₀) f₀ ≫ f₀ := by
        simpa using pullback.condition (f := 𝟙 U₀) (g := f₀)
      rw [hmono]
    · apply pullback.hom_ext <;> simp [Category.assoc]
      have hmono : pullback.snd f₀ (𝟙 U₀) = pullback.fst f₀ (𝟙 U₀) ≫ f₀ := by
        simpa using (pullback.condition (f := f₀) (g := 𝟙 U₀)).symm
      rw [hmono]
    · apply pullback.hom_ext
      · simp [Category.assoc]
      · simp only [Category.assoc, pullback.lift_snd, pullbackSymmetry_hom_comp_fst_assoc]
        rw [pullback.lift_snd_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        exact (cancel_mono f₀).mp (pullback.condition (f := f₀) (g := f₀))
    · apply pullback.hom_ext
      · simp [Category.assoc]
      · simp only [Category.assoc, pullback.lift_snd, pullbackSymmetry_hom_comp_fst_assoc]
        rw [pullback.lift_snd_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        exact (cancel_mono f₁).mp (pullback.condition (f := f₁) (g := f₁))
    · apply pullback.hom_ext <;> simp [Category.assoc]
      have hmono : pullback.snd f₁ (𝟙 U₁) = pullback.fst f₁ (𝟙 U₁) ≫ f₁ := by
        simpa using (pullback.condition (f := f₁) (g := 𝟙 U₁)).symm
      rw [hmono]
    · apply pullback.hom_ext <;> simp [Category.assoc]
      have hmono : pullback.fst (𝟙 U₁) f₁ = pullback.snd (𝟙 U₁) f₁ ≫ f₁ := by
        simpa using pullback.condition (f := 𝟙 U₁) (g := f₁)
      rw [hmono]
    · simp

/-- Glue data for the smooth proper curve `C = Spec O0Ring ∪_{Spec O0Ring[1/t]} Spec OInfRing`. -/
abbrev curveGlueData : Scheme.GlueData.{0} :=
  glueTwo
    (Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)))
    (Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)))
    (Scheme.Spec.mapIso overlapEquiv.symm.toCommRingCatIso.op)

/-- The smooth proper curve `C` over `Spec K` normalizing the generic norm-contact fiber `Γ_K`. -/
abbrev curveC : Scheme.{0} := curveGlueData.glued

instance (b : Bool) : IsOpenImmersion (curveGlueData.ι b) := curveGlueData.ι_isOpenImmersion b

/-- Explicit 2-chart open cover `{V_0, V_∞}` of `curveC` indexed by `Bool`. -/
@[simps! I₀ X f]
def curveOpenCover : curveC.OpenCover where
  I₀ := Bool
  X b := if b then Spec (CommRingCat.of OInfRing) else Spec (CommRingCat.of O0Ring)
  f b := curveGlueData.ι b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => curveGlueData.ι_isOpenImmersion b⟩
    obtain ⟨b, y, hy⟩ := curveGlueData.ι_jointly_surjective x
    exact ⟨b, y, hy⟩

private def sCChart (b : Bool) :
    (if b then Spec (CommRingCat.of OInfRing) else Spec (CommRingCat.of O0Ring)) ⟶ SpecK :=
  match b with
  | false => Spec.map (CommRingCat.ofHom (algebraMap K O0Ring))
  | true => Spec.map (CommRingCat.ofHom (algebraMap K OInfRing))

private theorem sC_glue_compat (i j : Bool) :
    pullback.fst (curveGlueData.ι i) (curveGlueData.ι j) ≫ sCChart i =
      pullback.snd (curveGlueData.ι i) (curveGlueData.ι j) ≫ sCChart j := by
  let iso := Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) (curveGlueData.vPullbackConeIsLimit i j)
  rw [← cancel_epi iso.inv]
  have hfst : iso.inv ≫ pullback.fst _ _ = curveGlueData.f i j :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingCospan.left
  have hsnd : iso.inv ≫ pullback.snd _ _ = curveGlueData.t i j ≫ curveGlueData.f j i :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingCospan.right
  rw [reassoc_of% hfst, reassoc_of% hsnd]
  cases i <;> cases j
  · rfl
  · change Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) =
      Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K OInfRing))
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    apply overlapEquiv.injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    have hinv : overlapEquiv (overlapEquiv.symm.toRingHom
        (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c))) =
        algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c) :=
      overlapEquiv.apply_symm_apply _
    rw [hinv]
    apply oInfAwayTToLGammaInf_injective
    change oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c))) =
      oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c))
    rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap,
      oInfAwayTToLGammaInf_algebraMap,
      ← IsScalarTower.algebraMap_apply K O0Ring LGamma,
      ← IsScalarTower.algebraMap_apply K OInfRing LGammaInf]
    rfl
  · change Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K OInfRing)) =
      Spec.map (CommRingCat.ofHom overlapEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K O0Ring))
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    apply oInfAwayTToLGammaInf_injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    change oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c)) =
      oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c)))
    rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap,
      oInfAwayTToLGammaInf_algebraMap,
      ← IsScalarTower.algebraMap_apply K O0Ring LGamma,
      ← IsScalarTower.algebraMap_apply K OInfRing LGammaInf]
    rfl
  · rfl

/-- Structure morphism `sC : curveC ⟶ Spec K`. -/
def sC : curveC ⟶ SpecK :=
  curveOpenCover.glueMorphisms sCChart sC_glue_compat

/-- The 2-open affine cover `{V_0, V_∞}` of `curveC`. -/
def curveOpen (b : Bool) : curveC.Opens := (curveGlueData.ι b).opensRange

theorem isAffineOpen_curveOpen (b : Bool) : IsAffineOpen (curveOpen b) := by
  cases b
  · have : IsAffine (curveGlueData.U false) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O0Ring)))
    exact AlgebraicGeometry.isAffineOpen_opensRange (curveGlueData.ι false)
  · have : IsAffine (curveGlueData.U true) := inferInstanceAs (IsAffine (Spec (CommRingCat.of OInfRing)))
    exact AlgebraicGeometry.isAffineOpen_opensRange (curveGlueData.ι true)

theorem iSup_curveOpen_eq_top : ⨆ b : Bool, curveOpen b = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  obtain ⟨b, y, rfl⟩ := curveGlueData.ι_jointly_surjective x
  exact ⟨b, Set.mem_range_self y⟩

/-- Smooth affine open `U₁ = Spec R₁ ↪ V₀ ↪ curveC`. -/
def curveU1Hom : Spec (CommRingCat.of R1) ⟶ curveC :=
  Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) ≫ curveGlueData.ι false

instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1))) :=
  AlgebraicGeometry.IsOpenImmersion.of_isLocalization sOpen

instance : IsOpenImmersion curveU1Hom :=
  @AlgebraicGeometry.IsOpenImmersion.comp _ _ _ _ _ inferInstance (curveGlueData.ι_isOpenImmersion false)

def curveU1 : curveC.Opens := curveU1Hom.opensRange

theorem isAffineOpen_curveU1 : IsAffineOpen curveU1 :=
  AlgebraicGeometry.isAffineOpen_opensRange curveU1Hom

theorem curveU1_le_curveOpen_false : curveU1 ≤ curveOpen false := by
  rintro x ⟨y, rfl⟩
  change _ ∈ Set.range _
  exact ⟨Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) y, rfl⟩

/-- `K`-algebra equivalence `overlapAlgEquiv : O0AwayT ≃ₐ[K] OInfAwayT`. -/
def overlapAlgEquiv : O0AwayT ≃ₐ[K] OInfAwayT where
  __ := overlapEquiv
  commutes' c := by
    apply oInfAwayTToLGammaInf_injective
    change oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c))) =
      oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c))
    rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap, oInfAwayTToLGammaInf_algebraMap,
      ← IsScalarTower.algebraMap_apply K O0Ring LGamma,
      ← IsScalarTower.algebraMap_apply K OInfRing LGammaInf]
    rfl

private theorem overlapEquiv_symm_tOInf_pow (k : ℕ) :
    overlapEquiv.symm (algebraMap OInfRing OInfAwayT (tOInf ^ k)) =
      IsLocalization.mk' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0) := by
  apply overlapEquiv.injective
  rw [overlapEquiv.apply_symm_apply]
  apply oInfAwayTToLGammaInf_injective
  change oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (tOInf ^ k)) =
    oInfAwayTToLGammaInf (overlapHom (IsLocalization.mk' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0)))
  rw [oInfAwayTToLGammaInf_overlapHom, oInfAwayTToLGammaInf_algebraMap, map_pow, algebraMap_tOInf]
  have hne : (lGammaEquivInf tParamL) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  have hmk := congrArg o0AwayTToLGamma
    (IsLocalization.mk'_spec' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0))
  rw [map_mul, o0AwayTToLGamma_algebraMap, o0AwayTToLGamma_algebraMap, map_one] at hmk
  change algebraMap O0Ring LGamma (tO0 ^ k) *
      o0AwayTToLGamma (IsLocalization.mk' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0)) = 1 at hmk
  rw [map_pow, algebraMap_tO0] at hmk
  rw [← map_pow, ← map_mul, hmk, map_one, map_pow, ← mul_pow, ← map_mul, mul_inv_cancel₀ tParamL_ne_zero,
    map_one, one_pow]

private theorem overlapEquiv_tO0_pow (k : ℕ) :
    overlapEquiv (algebraMap O0Ring O0AwayT (tO0 ^ k)) =
      IsLocalization.mk' OInfAwayT 1 (⟨tOInf ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tOInf) := by
  apply oInfAwayTToLGammaInf_injective
  change oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (tO0 ^ k))) = _
  rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap, map_pow, algebraMap_tO0]
  have hne : (lGammaEquivInf tParamL⁻¹) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  have hmk := congrArg oInfAwayTToLGammaInf
    (IsLocalization.mk'_spec' OInfAwayT 1 (⟨tOInf ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tOInf))
  rw [map_mul, oInfAwayTToLGammaInf_algebraMap, oInfAwayTToLGammaInf_algebraMap, map_one] at hmk
  change algebraMap OInfRing LGammaInf (tOInf ^ k) *
      oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT 1 (⟨tOInf ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tOInf)) = 1 at hmk
  rw [map_pow, algebraMap_tOInf] at hmk
  rw [hmk, map_pow, ← mul_pow, ← map_mul, inv_mul_cancel₀ tParamL_ne_zero, map_one, one_pow]

private theorem curveGlueData_ι_comp_sC_false :
    curveGlueData.ι false ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
  curveOpenCover.ι_glueMorphisms _ _ false

private theorem curveGlueData_ι_comp_sC_true :
    curveGlueData.ι true ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K OInfRing)) :=
  curveOpenCover.ι_glueMorphisms _ _ true

open TensorProduct in
private theorem isClosedImmersion_diag_pullback (i j : Bool) :
    IsClosedImmersion
      ((Limits.pullbackDiagonalMapIdIso (curveGlueData.ι i) (curveGlueData.ι j) sC).inv ≫
        Limits.pullback.snd (Limits.pullback.diagonal sC)
          (Limits.pullback.map (curveGlueData.ι i ≫ sC) (curveGlueData.ι j ≫ sC) sC sC
            (curveGlueData.ι i) (curveGlueData.ι j) (𝟙 SpecK) (Category.comp_id _)
            (Category.comp_id _))) := by
  let e₂ : Limits.pullback (curveGlueData.ι i) (curveGlueData.ι j) ≅ curveGlueData.V (i, j) :=
    Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) (curveGlueData.vPullbackConeIsLimit i j)
  have he₂_fst : e₂.inv ≫ Limits.pullback.fst (curveGlueData.ι i) (curveGlueData.ι j) = curveGlueData.f i j :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.left
  have he₂_snd : e₂.inv ≫ Limits.pullback.snd (curveGlueData.ι i) (curveGlueData.ι j) =
      curveGlueData.t i j ≫ curveGlueData.f j i :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.right
  cases i <;> cases j
  · -- Case `(false, false)`: `O0Ring ⊗_K O0Ring → O0Ring`
    let e₁ : Limits.pullback (curveGlueData.ι false ≫ sC) (curveGlueData.ι false ≫ sC) ≅
        Spec (CommRingCat.of (O0Ring ⊗[K] O0Ring)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_false curveGlueData_ι_comp_sC_false ≪≫
        pullbackSpecIso K O0Ring O0Ring
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : O0Ring ⊗[K] O0Ring →+* O0Ring :=
      (Algebra.TensorProduct.lift (AlgHom.id K O0Ring) (AlgHom.id K O0Ring) (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := fun a => ⟨a ⊗ₜ 1, by simp [F]⟩
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := O0Ring ⊗[K] O0Ring) (S := O0Ring) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K O0Ring O0Ring).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change 𝟙 (Spec (CommRingCat.of O0Ring)) = Spec.map _
      rw [← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 (Spec (CommRingCat.of O0Ring)) ≫ 𝟙 _ = Spec.map _
      rw [Category.comp_id, ← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
  · -- Case `(false, true)`: `O0Ring ⊗_K OInfRing → O0AwayT`
    let e₁ : Limits.pullback (curveGlueData.ι false ≫ sC) (curveGlueData.ι true ≫ sC) ≅
        Spec (CommRingCat.of (O0Ring ⊗[K] OInfRing)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_false curveGlueData_ι_comp_sC_true ≪≫
        pullbackSpecIso K O0Ring OInfRing
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let fL : O0Ring →ₐ[K] O0AwayT := IsScalarTower.toAlgHom K O0Ring O0AwayT
    let fR : OInfRing →ₐ[K] O0AwayT := overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)
    let F : O0Ring ⊗[K] OInfRing →+* O0AwayT :=
      (Algebra.TensorProduct.lift fL fR (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := by
      intro z
      obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) z
      refine ⟨a ⊗ₜ (tOInf ^ k), ?_⟩
      change algebraMap O0Ring O0AwayT a * overlapEquiv.symm (algebraMap OInfRing OInfAwayT (tOInf ^ k)) = _
      rw [overlapEquiv_symm_tOInf_pow k]
      have h1 : algebraMap O0Ring O0AwayT a = IsLocalization.mk' O0AwayT a (1 : Submonoid.powers tO0) :=
        (IsLocalization.mk'_one O0AwayT a).symm
      rw [h1, ← IsLocalization.mk'_mul, mul_one, one_mul]
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := O0Ring ⊗[K] OInfRing) (S := O0AwayT) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K O0Ring OInfRing).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) = Spec.map _
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fL]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) = Spec.map _
      rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fR, overlapAlgEquiv]; rfl
  · -- Case `(true, false)`: `OInfRing ⊗_K O0Ring → OInfAwayT`
    let e₁ : Limits.pullback (curveGlueData.ι true ≫ sC) (curveGlueData.ι false ≫ sC) ≅
        Spec (CommRingCat.of (OInfRing ⊗[K] O0Ring)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_true curveGlueData_ι_comp_sC_false ≪≫
        pullbackSpecIso K OInfRing O0Ring
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let fL : OInfRing →ₐ[K] OInfAwayT := IsScalarTower.toAlgHom K OInfRing OInfAwayT
    let fR : O0Ring →ₐ[K] OInfAwayT := overlapAlgEquiv.toAlgHom.comp (IsScalarTower.toAlgHom K O0Ring O0AwayT)
    let F : OInfRing ⊗[K] O0Ring →+* OInfAwayT :=
      (Algebra.TensorProduct.lift fL fR (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := by
      intro w
      obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) w
      refine ⟨b ⊗ₜ (tO0 ^ k), ?_⟩
      change algebraMap OInfRing OInfAwayT b * overlapEquiv (algebraMap O0Ring O0AwayT (tO0 ^ k)) = _
      rw [overlapEquiv_tO0_pow k]
      have h1 : algebraMap OInfRing OInfAwayT b = IsLocalization.mk' OInfAwayT b (1 : Submonoid.powers tOInf) :=
        (IsLocalization.mk'_one OInfAwayT b).symm
      rw [h1, ← IsLocalization.mk'_mul, mul_one, one_mul]
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := OInfRing ⊗[K] O0Ring) (S := OInfAwayT) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K OInfRing O0Ring).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) = Spec.map _
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fL]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change Spec.map (CommRingCat.ofHom overlapEquiv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) = Spec.map _
      rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fR, overlapAlgEquiv]
  · -- Case `(true, true)`: `OInfRing ⊗_K OInfRing → OInfRing`
    let e₁ : Limits.pullback (curveGlueData.ι true ≫ sC) (curveGlueData.ι true ≫ sC) ≅
        Spec (CommRingCat.of (OInfRing ⊗[K] OInfRing)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_true curveGlueData_ι_comp_sC_true ≪≫
        pullbackSpecIso K OInfRing OInfRing
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : OInfRing ⊗[K] OInfRing →+* OInfRing :=
      (Algebra.TensorProduct.lift (AlgHom.id K OInfRing) (AlgHom.id K OInfRing) (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := fun b => ⟨b ⊗ₜ 1, by simp [F]⟩
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := OInfRing ⊗[K] OInfRing) (S := OInfRing) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K OInfRing OInfRing).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change 𝟙 (Spec (CommRingCat.of OInfRing)) = Spec.map _
      rw [← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.limit.lift_π, Limits.PullbackCone.mk_π_app, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 (Spec (CommRingCat.of OInfRing)) ≫ 𝟙 _ = Spec.map _
      rw [Category.comp_id, ← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]

/-- `sC : curveC ⟶ Spec K` is separated (proved on the 4 affine opens of `V_i ×_K V_j`). -/
instance isSeparated_sC : IsSeparated sC := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight
    curveOpenCover curveOpenCover sC sC) ?_⟩
  intro ⟨i, j⟩
  dsimp [Scheme, Scheme.Cover.pullbackHom]
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (Limits.pullbackDiagonalMapIdIso ..).inv) _).mp ?_
  exact isClosedImmersion_diag_pullback i j

instance : curveC.IsSeparated := ⟨by
  have : IsSeparated (sC ≫ Limits.terminal.from SpecK) := inferInstance
  rwa [Subsingleton.elim (sC ≫ Limits.terminal.from SpecK) (Limits.terminal.from curveC)] at this⟩

/-- Elementary algebraic lemma: `K[t] ∩ K[t⁻¹] = K` inside `K(t)`. -/
private theorem poly_eq_C_of_ktInvHom_eq (p q : Polynomial K)
    (hpq : ktInvHom (algebraMap (Polynomial K) KtField p) = algebraMap (Polynomial K) KtField q) :
    p = Polynomial.C (p.coeff 0) := by
  by_cases hdeg0 : p.natDegree = 0
  · exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  · exfalso
    have hpne : p ≠ 0 := fun h0 => hdeg0 (by rw [h0, Polynomial.natDegree_zero])
    let N := p.natDegree
    have hNpos : 0 < N := Nat.pos_of_ne_zero hdeg0
    let rev : Polynomial K := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (N - i) (p.coeff i)
    have hL : polyKToLGamma (Polynomial.X ^ N * q) = polyKToLGamma rev := by
      have h1 : tParamL ^ N * lGammaEquivInf.symm (polyKInfToLGammaInf p) = polyKToLGamma rev := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
        simp only [rev, map_sum, Polynomial.aeval_monomial, map_mul, map_pow, polyKInfToLGammaInf,
          polyKToLGamma, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hinv : tParamL ^ N * (tParamL⁻¹) ^ i = tParamL ^ (N - i) := by
          rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero i tParamL_ne_zero),
            ← pow_add, Nat.sub_add_cancel hiN]
        change tParamL ^ N * (algebraMap K LGamma (p.coeff i) * (tParamL⁻¹) ^ i) =
          algebraMap K LGamma (p.coeff i) * tParamL ^ (N - i)
        rw [← hinv]; ring
      have h2 : polyKToLGamma q = lGammaEquivInf.symm (polyKInfToLGammaInf p) := by
        have h := congrArg (fun u => lGammaEquivInf (ktToLGamma u)) hpq
        rw [ktToLGamma_comp_ktInvHom] at h
        have hq' : ktToLGamma (algebraMap (Polynomial K) KtField q) = polyKToLGamma q :=
          ktToLGamma_algebraMap_poly q
        have hp' : ktToLGammaInf (algebraMap (Polynomial K) KtField p) = polyKInfToLGammaInf p :=
          IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p
        rw [hp', hq'] at h
        apply lGammaEquivInf.injective
        rw [lGammaEquivInf.apply_symm_apply]
        exact h.symm
      rw [map_mul, map_pow, show polyKToLGamma Polynomial.X = tParamL from Polynomial.aeval_X _, h2, h1]
    have hpoly : Polynomial.X ^ N * q = rev := tParamL_transcendental hL
    have hc0 := congrArg (fun f : Polynomial K => f.coeff 0) hpoly
    have hLHS : (Polynomial.X ^ N * q).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr hNpos]
    have hRHS : rev.coeff 0 = p.coeff N := by
      have h1 : (Polynomial.lcoeff K 0) rev =
          ∑ i ∈ Finset.range (N + 1), (Polynomial.lcoeff K 0) (Polynomial.monomial (N - i) (p.coeff i)) :=
        map_sum _ _ _
      rw [Polynomial.lcoeff_apply] at h1
      rw [h1, Finset.sum_eq_single N]
      · simp [Polynomial.lcoeff_apply]
      · intro i hi hne
        have hiN : i < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
        have hpos : N - i ≠ 0 := by omega
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hpos]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))).elim
    rw [hLHS, hRHS] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hpne hc0.symm

/-- Every global regular function on `curveC` (an element in `O0Ring ∩ OInfRing ⊂ L_Γ`) is
algebraic over `K`! Zero properness/cohomology needed! -/
theorem globalFunc_isAlgebraic_over_K (x : O0Ring) (y : OInfRing)
    (hxy : lGammaEquivInf (algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y) :
    IsAlgebraic K (algebraMap O0Ring LGamma x) := by
  let α : LGamma := algebraMap O0Ring LGamma x
  have hα0 : IsIntegral (Polynomial K) α := x.2
  have hαInf : IsIntegral (Polynomial K) (lGammaEquivInf α) := by rw [hxy]; exact y.2
  let P0 : Polynomial (Polynomial K) := minpoly (Polynomial K) α
  let PInf : Polynomial (Polynomial K) := minpoly (Polynomial K) (lGammaEquivInf α)
  have hm0 : minpoly KtField α = P0.map (algebraMap (Polynomial K) KtField) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' KtField hα0
  have hmInf : minpoly KtField (lGammaEquivInf α) = PInf.map (algebraMap (Polynomial K) KtField) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' KtField hαInf
  have haeval_map : ∀ (f : Polynomial KtField),
      Polynomial.aeval (lGammaEquivInf α) (f.map ktInvHom) = lGammaEquivInf (Polynomial.aeval α f) := by
    intro f
    induction f using Polynomial.induction_on with
    | C c =>
      simp only [Polynomial.map_C, Polynomial.aeval_C]
      change ktToLGammaInf (ktInvHom c) = lGammaEquivInf (ktToLGamma c)
      rw [← ktToLGamma_comp_ktInvHom, ktInvHom_involutive]
    | add u v hu hv => simp only [Polynomial.map_add, map_add, hu, hv]
    | monomial n c _ =>
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1
      change ktToLGammaInf (ktInvHom c) = lGammaEquivInf (ktToLGamma c)
      rw [← ktToLGamma_comp_ktInvHom, ktInvHom_involutive]
  have hdvd1 : minpoly KtField (lGammaEquivInf α) ∣ (minpoly KtField α).map ktInvHom := by
    apply minpoly.dvd KtField (lGammaEquivInf α)
    rw [haeval_map, minpoly.aeval, map_zero]
  have hdvd2 : (minpoly KtField α).map ktInvHom ∣ minpoly KtField (lGammaEquivInf α) := by
    have h1 : minpoly KtField α ∣ (minpoly KtField (lGammaEquivInf α)).map ktInvHom := by
      apply minpoly.dvd KtField α
      apply lGammaEquivInf.injective
      rw [map_zero, ← haeval_map, Polynomial.map_map]
      have hcomp : ktInvHom.comp ktInvHom = RingHom.id KtField := by
        apply RingHom.ext; exact ktInvHom_involutive
      rw [hcomp, Polynomial.map_id, minpoly.aeval]
    obtain ⟨q, hq⟩ := h1
    refine ⟨q.map ktInvHom, ?_⟩
    have h2 := congrArg (Polynomial.map ktInvHom) hq
    rw [Polynomial.map_mul, Polynomial.map_map] at h2
    have hcomp : ktInvHom.comp ktInvHom = RingHom.id KtField := by
      apply RingHom.ext; exact ktInvHom_involutive
    rw [hcomp, Polynomial.map_id] at h2
    exact h2
  have hα0_kt : IsIntegral KtField α := IsIntegral.tower_top hα0
  have hαInf_kt : IsIntegral KtField (lGammaEquivInf α) := IsIntegral.tower_top hαInf
  have hmon1 : (minpoly KtField (lGammaEquivInf α)).Monic := minpoly.monic hαInf_kt
  have hmon2 : ((minpoly KtField α).map ktInvHom).Monic := (minpoly.monic hα0_kt).map ktInvHom
  have heq_min : (minpoly KtField α).map ktInvHom = minpoly KtField (lGammaEquivInf α) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd1
      (Polynomial.natDegree_le_of_dvd hdvd2 hmon1.ne_zero)
  have hcoeff_C : ∀ i : ℕ, P0.coeff i = Polynomial.C ((P0.coeff i).coeff 0) := by
    intro i
    have hi := congrArg (fun f : Polynomial KtField => f.coeff i) heq_min
    rw [hm0, hmInf, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map] at hi
    exact poly_eq_C_of_ktInvHom_eq (P0.coeff i) (PInf.coeff i) hi
  let Q : Polynomial K :=
    ∑ i ∈ Finset.range (P0.natDegree + 1), Polynomial.monomial i ((P0.coeff i).coeff 0)
  have hQmap : Q.map (algebraMap K (Polynomial K)) = P0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [Polynomial.coeff_map]
    have hQcoeff : Q.coeff i = if i < P0.natDegree + 1 then (P0.coeff i).coeff 0 else 0 := by
      have h1 : (Polynomial.lcoeff K i) Q =
          ∑ j ∈ Finset.range (P0.natDegree + 1), (Polynomial.lcoeff K i) (Polynomial.monomial j ((P0.coeff j).coeff 0)) :=
        map_sum _ _ _
      rw [Polynomial.lcoeff_apply] at h1
      rw [h1]
      by_cases hi : i < P0.natDegree + 1
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [Polynomial.lcoeff_apply]
        · intro j _ hji; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hi)).elim
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero; intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_range.mp hj)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
    rw [hQcoeff]
    by_cases hi : i < P0.natDegree + 1
    · simp only [hi, ↓reduceIte]
      exact (hcoeff_C i).symm
    · simp only [hi, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hQne : Q ≠ 0 := by
    intro h0
    have hP00 : P0 = 0 := by rw [← hQmap, h0, Polynomial.map_zero]
    exact (minpoly.monic hα0).ne_zero hP00
  refine ⟨Q, hQne, ?_⟩
  have h1 : Polynomial.aeval α Q = Polynomial.aeval α (Q.map (algebraMap K (Polynomial K))) := by
    rw [Polynomial.aeval_map_algebraMap]
  rw [h1, hQmap]
  exact minpoly.aeval (Polynomial K) α

/-! ### 4.3 Off-Graph Divisor `F_Z` and `G₆`-Invariant Affine Open `A₀ ⊂ π⁻¹(U_H)` -/

/-- Simple 1-variable shear `d ↦ d + c` (`a, b, c` fixed), preserving homogeneity. -/
private def shear1 (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R where
  toFun := MvPolynomial.aeval (fun i : Fin 4 =>
    if i = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X i)
  invFun := MvPolynomial.aeval (fun i : Fin 4 =>
    if i = 3 then MvPolynomial.X 3 - MvPolynomial.X 2 else MvPolynomial.X i)
  left_inv p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u i ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X]
      fin_cases i <;> simp
  right_inv p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u i ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X]
      fin_cases i <;> simp
  map_add' := map_add _
  map_mul' := map_mul _
  commutes' := MvPolynomial.aeval_C _

private theorem shear1_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) :
    (shear1 R p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m 0 + m 1 + m 2 + m 3 = d := isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hm)
  have hdef : ∀ q, shear1 R q =
      MvPolynomial.aeval (fun i : Fin 4 => if i = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X i) q :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
  have h0 : (MvPolynomial.X 0 ^ m 0 : MvPolynomial (Fin 4) R).IsHomogeneous (m 0) := by
    simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 4)).pow (m 0)
  have h1 : (MvPolynomial.X 1 ^ m 1 : MvPolynomial (Fin 4) R).IsHomogeneous (m 1) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 4)).pow (m 1)
  have h2 : (MvPolynomial.X 2 ^ m 2 : MvPolynomial (Fin 4) R).IsHomogeneous (m 2) := by
    simpa using (MvPolynomial.isHomogeneous_X R (2 : Fin 4)).pow (m 2)
  have h3 : ((MvPolynomial.X 3 + MvPolynomial.X 2) ^ m 3 : MvPolynomial (Fin 4) R).IsHomogeneous (m 3) := by
    simpa using ((MvPolynomial.isHomogeneous_X R (3 : Fin 4)).add (MvPolynomial.isHomogeneous_X R (2 : Fin 4))).pow (m 3)
  have hall := (MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff m)).mul (((h0.mul h1).mul h2).mul h3)
  rwa [show 0 + (m 0 + m 1 + m 2 + m 3) = d by omega] at hall

private theorem shear1_symm_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) :
    ((shear1 R).symm p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m 0 + m 1 + m 2 + m 3 = d := isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hm)
  have hdef : ∀ q, (shear1 R).symm q =
      MvPolynomial.aeval (fun i : Fin 4 => if i = 3 then MvPolynomial.X 3 - MvPolynomial.X 2 else MvPolynomial.X i) q :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
  have h0 : (MvPolynomial.X 0 ^ m 0 : MvPolynomial (Fin 4) R).IsHomogeneous (m 0) := by
    simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 4)).pow (m 0)
  have h1 : (MvPolynomial.X 1 ^ m 1 : MvPolynomial (Fin 4) R).IsHomogeneous (m 1) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 4)).pow (m 1)
  have h2 : (MvPolynomial.X 2 ^ m 2 : MvPolynomial (Fin 4) R).IsHomogeneous (m 2) := by
    simpa using (MvPolynomial.isHomogeneous_X R (2 : Fin 4)).pow (m 2)
  have h3 : ((MvPolynomial.X 3 - MvPolynomial.X 2) ^ m 3 : MvPolynomial (Fin 4) R).IsHomogeneous (m 3) := by
    simpa using ((MvPolynomial.isHomogeneous_X R (3 : Fin 4)).sub (MvPolynomial.isHomogeneous_X R (2 : Fin 4))).pow (m 3)
  have hall := (MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff m)).mul (((h0.mul h1).mul h2).mul h3)
  rwa [show 0 + (m 0 + m 1 + m 2 + m 3) = d by omega] at hall

private theorem shear1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : MvPolynomial (Fin 4) R) :
    shear1 S (MvPolynomial.map φ p) = MvPolynomial.map φ (shear1 R p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C]
    change MvPolynomial.aeval _ (MvPolynomial.C (φ c)) = MvPolynomial.map φ (MvPolynomial.aeval _ (MvPolynomial.C c))
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i ih =>
    simp only [map_mul, ih, MvPolynomial.map_X]
    congr 1
    change MvPolynomial.aeval (fun j : Fin 4 => if j = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X j) (MvPolynomial.X i) =
      MvPolynomial.map φ (MvPolynomial.aeval (fun j : Fin 4 => if j = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X j) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    fin_cases i <;> simp

/-- Curve equations `Q2_L, h_L ∈ L_Γ[a, b, c, d]` on the generic fiber `Spec L_Γ`. -/
def Q2_L : MvPolynomial (Fin 4) LGamma := polyQ2 (fun j => algebraMap ZPoly LGamma (zVars j))
def h_L : MvPolynomial (Fin 4) LGamma := polyCurveH (fun j => algebraMap ZPoly LGamma (zVars j))

private theorem map_eval_eq_eval_map {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : σ → R) (p : MvPolynomial σ R) :
    φ (MvPolynomial.eval v p) = MvPolynomial.eval (φ ∘ v) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add u w hu hw => simp [hu, hw]
  | mul_X u i ih => simp [ih]

private theorem finSuccEquiv_C' {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using
    (MvPolynomial.finSuccEquiv R n).commutes a

private theorem coeff_finSuccEquiv_homog {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) (k : ℕ) :
    (k ≤ d → ((MvPolynomial.finSuccEquiv R 3 p).coeff k).IsHomogeneous (d - k)) ∧
    (d < k → (MvPolynomial.finSuccEquiv R 3 p).coeff k = 0) := by
  constructor
  · intro hkd m hm
    rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
    have hdeg := isHomogeneous_coeff_deg hp hm
    have h0 : (Finsupp.cons k m) 0 = k := Finsupp.cons_zero k m
    have h1 : (Finsupp.cons k m) 1 = m 0 := Finsupp.cons_succ 0 k m
    have h2 : (Finsupp.cons k m) 2 = m 1 := Finsupp.cons_succ 1 k m
    have h3 : (Finsupp.cons k m) 3 = m 2 := Finsupp.cons_succ 2 k m
    rw [h0, h1, h2, h3] at hdeg
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    omega
  · intro hdk
    ext m
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    have hdeg := isHomogeneous_coeff_deg hp hne
    have h0 : (Finsupp.cons k m) 0 = k := Finsupp.cons_zero k m
    rw [h0] at hdeg
    omega

/-- Step 1 of the off-graph divisor construction: in sheared coordinates `(a, b, c, d + c)`,
construct homogeneous generators `Q2_monic` (degree 2, `a²`-coeff = `1`) and `R_monic`
(degree 6, no `a`, `c⁶`-coeff = `1`, from the 3-term resultant `R₃` whose `c⁶`-coeff evaluates
to `8 ≠ 0` at `seedZ`) inside `(shear1 Q2_L, shear1 h_L)`. -/
private theorem exists_sheared_monic_generators :
    ∃ (Q2_monic R_monic : MvPolynomial (Fin 4) LGamma),
      Q2_monic.IsHomogeneous 2 ∧
      R_monic.IsHomogeneous 6 ∧
      Q2_monic.coeff (Finsupp.single 0 2) = 1 ∧
      R_monic.coeff (Finsupp.single 2 6) = 1 ∧
      (∀ m ∈ R_monic.support, m 0 = 0) ∧
      Q2_monic ∈ Ideal.span ({shear1 LGamma Q2_L, shear1 LGamma h_L} : Set (MvPolynomial (Fin 4) LGamma)) ∧
      R_monic ∈ Ideal.span ({shear1 LGamma Q2_L, shear1 LGamma h_L} : Set (MvPolynomial (Fin 4) LGamma)) := by
  classical
  let Q2Z : MvPolynomial (Fin 4) ZPoly := polyQ2 zVars
  let hZ : MvPolynomial (Fin 4) ZPoly := polyCurveH zVars
  let Q2shZ : MvPolynomial (Fin 4) ZPoly := shear1 ZPoly Q2Z
  let hshZ : MvPolynomial (Fin 4) ZPoly := shear1 ZPoly hZ
  let Q2shL : MvPolynomial (Fin 4) LGamma := shear1 LGamma Q2_L
  let hshL : MvPolynomial (Fin 4) LGamma := shear1 LGamma h_L
  have hQ2sh_map : MvPolynomial.map (algebraMap ZPoly LGamma) Q2shZ = Q2shL := by
    rw [← shear1_map, show MvPolynomial.map (algebraMap ZPoly LGamma) Q2Z = Q2_L from map_polyQ2 _ _]
  have hhsh_map : MvPolynomial.map (algebraMap ZPoly LGamma) hshZ = hshL := by
    rw [← shear1_map, show MvPolynomial.map (algebraMap ZPoly LGamma) hZ = h_L from map_polyCurveH _ _]
  have hQ2shL_hom : Q2shL.IsHomogeneous 2 := shear1_isHomogeneous (polyQ2_isHomogeneous _)
  have hhshL_hom : hshL.IsHomogeneous 3 := shear1_isHomogeneous (polyCurveH_isHomogeneous _)
  let eZ := MvPolynomial.finSuccEquiv ZPoly 3
  let eL := MvPolynomial.finSuccEquiv LGamma 3
  let ptC : Fin 3 → ZPoly := ![0, 1, 0]
  let q2_2Z : ZPoly := MvPolynomial.eval ptC ((eZ Q2shZ).coeff 2)
  let q2_1Z : ZPoly := MvPolynomial.eval ptC ((eZ Q2shZ).coeff 1)
  let q2_0Z : ZPoly := MvPolynomial.eval ptC ((eZ Q2shZ).coeff 0)
  let h_3Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 3)
  let h_2Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 2)
  let h_1Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 1)
  let h_0Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 0)
  have heval_coeff : ∀ (p : MvPolynomial (Fin 4) ZPoly) (k : ℕ),
      evalSeedZ (MvPolynomial.eval ptC ((eZ (shear1 ZPoly p)).coeff k)) =
        MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)
          ((MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map evalSeedZ p))).coeff k) := by
    intro p k
    have hmap1 : MvPolynomial.map evalSeedZ (shear1 ZPoly p) = shear1 ℂ (MvPolynomial.map evalSeedZ p) :=
      (shear1_map evalSeedZ p).symm
    rw [← hmap1, map_eval_eq_eval_map]
    have hpt : evalSeedZ ∘ ptC = (![0, 1, 0] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [ptC]
    rw [hpt]
    congr 1
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.finSuccEquiv_coeff_coeff,
      MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_map]
  have hQ2_seed : MvPolynomial.map evalSeedZ Q2Z =
      MvPolynomial.map (Int.castRingHom ℂ) seedQ2 := by
    rw [show Q2Z = polyQ2 zVars from rfl, map_polyQ2, evalSeedZ_zVars]
    change polyQ2 (fun j => (seedZ j : ℂ)) = MvPolynomial.map (Int.castRingHom ℂ) (polyQ2 seedZ)
    rw [map_polyQ2]; rfl
  have hh_seed : MvPolynomial.map evalSeedZ hZ =
      MvPolynomial.map (Int.castRingHom ℂ) seedCurveH := by
    rw [show hZ = polyCurveH zVars from rfl, map_polyCurveH, evalSeedZ_zVars]
    change polyCurveH (fun j => (seedZ j : ℂ)) = MvPolynomial.map (Int.castRingHom ℂ) (polyCurveH seedZ)
    rw [map_polyCurveH]; rfl
  let evalLineZ : MvPolynomial (Fin 4) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1, 1]
  have heval_line_eq : ∀ (p : MvPolynomial (Fin 4) ℤ) (k : ℕ),
      MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)
        ((MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map (Int.castRingHom ℂ) p))).coeff k) =
        ((evalLineZ p).coeff k : ℂ) := by
    let φ1 : MvPolynomial (Fin 4) ℤ →+* Polynomial ℂ :=
      (Polynomial.mapRingHom (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))).comp
        (((MvPolynomial.finSuccEquiv ℂ 3).toRingHom.comp (shear1 ℂ).toRingHom).comp
          (MvPolynomial.map (Int.castRingHom ℂ)))
    let φ2 : MvPolynomial (Fin 4) ℤ →+* Polynomial ℂ :=
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).comp evalLineZ
    have hφ : φ1 = φ2 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.C c)))).map
            (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)) = (evalLineZ (MvPolynomial.C c)).map (Int.castRingHom ℂ)
        rw [MvPolynomial.map_C]
        have hshC : shear1 ℂ (MvPolynomial.C ((Int.castRingHom ℂ) c)) = MvPolynomial.C ((Int.castRingHom ℂ) c) :=
          AlgEquiv.commutes (shear1 ℂ) ((Int.castRingHom ℂ) c)
        rw [hshC, finSuccEquiv_C', Polynomial.map_C, MvPolynomial.eval_C]
        change Polynomial.C ((c : ℂ)) =
          (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1, 1] (MvPolynomial.C c)).map (Int.castRingHom ℂ)
        rw [MvPolynomial.eval₂Hom_C, Polynomial.map_C]
        rfl
      · intro i
        change (MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.X i)))).map
            (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)) = (evalLineZ (MvPolynomial.X i)).map (Int.castRingHom ℂ)
        have hshX : shear1 ℂ (MvPolynomial.X i) =
            if i = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X i :=
          MvPolynomial.aeval_X _ i
        rw [MvPolynomial.map_X, hshX]
        change _ = (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1, 1] (MvPolynomial.X i)).map (Int.castRingHom ℂ)
        rw [MvPolynomial.eval₂Hom_X']
        fin_cases i
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (0 : Fin 4) = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X 0)) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 0)
          simp only [show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, MvPolynomial.finSuccEquiv_X_zero,
            Polynomial.map_X, Matrix.cons_val_zero]
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (1 : Fin 4) = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X (Fin.succ 0))) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 1)
          simp only [show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte, MvPolynomial.finSuccEquiv_X_succ,
            Polynomial.map_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Polynomial.C_0, Polynomial.map_zero]
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (2 : Fin 4) = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X (Fin.succ 1))) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 2)
          simp only [show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, MvPolynomial.finSuccEquiv_X_succ,
            Polynomial.map_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Polynomial.C_1,
            Polynomial.map_one]
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (3 : Fin 4) = 3 then MvPolynomial.X (Fin.succ 2) + MvPolynomial.X (Fin.succ 1) else MvPolynomial.X 3)) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 3)
          simp only [↓reduceIte, map_add, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_add,
            Polynomial.map_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
            Polynomial.C_0, Polynomial.C_1, zero_add, Polynomial.map_one]
    intro p k
    have hc := congrArg (fun f : Polynomial ℂ => f.coeff k) (congrArg (fun f => f p) hφ)
    simp only [φ1, φ2, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, eq_intCast] at hc
    exact hc
  have hevalLineZ_mon : ∀ (e : Fin 4 → ℕ) (c : ℤ),
      evalLineZ (MvPolynomial.monomial (toExp e) c) =
        if e 1 = 0 then Polynomial.C c * Polynomial.X ^ (e 0) else 0 := by
    intro e c
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_four]
    simp only [toExp_apply, map_mul, map_pow, evalLineZ, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    by_cases h1 : e 1 = 0
    · rw [h1]; simp
    · simp [h1, zero_pow h1]
  have hQ2_line : evalLineZ seedQ2 = -(Polynomial.X ^ 2) + 1 := by
    change evalLineZ (polyQ2 seedZ) = _
    simp only [polyQ2, map_add, Fin.sum_univ_five, hevalLineZ_mon]
    dsimp only [Q2Mons, seedZ, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
    ring
  have hh_line : evalLineZ seedCurveH = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 1 := by
    change evalLineZ (polyA seedZ + polyB seedZ) = _
    simp only [polyA, polyB, map_add, Fin.sum_univ_eight, hevalLineZ_mon]
    dsimp only [AMons, BMons, seedZ, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
    ring
  have hq2_2_eval : evalSeedZ q2_2Z = -1 := by
    rw [heval_coeff Q2Z 2, hQ2_seed, heval_line_eq seedQ2 2, hQ2_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hq2_1_eval : evalSeedZ q2_1Z = 0 := by
    rw [heval_coeff Q2Z 1, hQ2_seed, heval_line_eq seedQ2 1, hQ2_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hq2_0_eval : evalSeedZ q2_0Z = 1 := by
    rw [heval_coeff Q2Z 0, hQ2_seed, heval_line_eq seedQ2 0, hQ2_line]
    simp [Polynomial.coeff_X_pow]
  have hh_3_eval : evalSeedZ h_3Z = 1 := by
    rw [heval_coeff hZ 3, hh_seed, heval_line_eq seedCurveH 3, hh_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hh_2_eval : evalSeedZ h_2Z = 2 := by
    rw [heval_coeff hZ 2, hh_seed, heval_line_eq seedCurveH 2, hh_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hh_1_eval : evalSeedZ h_1Z = 0 := by
    rw [heval_coeff hZ 1, hh_seed, heval_line_eq seedCurveH 1, hh_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hh_0_eval : evalSeedZ h_0Z = 1 := by
    rw [heval_coeff hZ 0, hh_seed, heval_line_eq seedCurveH 0, hh_line]
    simp [Polynomial.coeff_X_pow]
  let c2 : LGamma := Q2shL.coeff (Finsupp.single 0 2)
  have hC2_eq : (eL Q2shL).coeff 2 = MvPolynomial.C c2 := by
    have hdeg0 : ((eL Q2shL).coeff 2).IsHomogeneous 0 := (coeff_finSuccEquiv_homog hQ2shL_hom 2).1 le_rfl
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [MvPolynomial.coeff_C]; simp only [↓reduceIte]
      change ((MvPolynomial.finSuccEquiv LGamma 3 Q2shL).coeff 2).coeff 0 = Q2shL.coeff (Finsupp.single 0 2)
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      refine congrArg Q2shL.coeff (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp
      · exact (Finsupp.cons_succ (0 : Fin 3) 2 0).trans (by simp)
      · exact (Finsupp.cons_succ (1 : Fin 3) 2 0).trans (by simp)
      · exact (Finsupp.cons_succ (2 : Fin 3) 2 0).trans (by simp)
    · have hm' : (0 : Fin 3 →₀ ℕ) ≠ m := Ne.symm hm
      rw [MvPolynomial.coeff_C]; simp only [hm', ↓reduceIte]
      by_contra hne
      have hdeg := hdeg0 hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
      exact hm (Finsupp.ext fun i => if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
  have hc2_eq : c2 = algebraMap ZPoly LGamma q2_2Z := by
    have hevL : MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma) ((eL Q2shL).coeff 2) = c2 := by
      rw [hC2_eq, MvPolynomial.eval_C]
    rw [← hevL, map_eval_eq_eval_map]
    have hptL : (algebraMap ZPoly LGamma) ∘ ptC = (![0, 1, 0] : Fin 3 → LGamma) := by
      funext i; fin_cases i <;> simp [ptC]
    rw [hptL]
    congr 1
    ext m
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_map,
      MvPolynomial.finSuccEquiv_coeff_coeff, ← hQ2sh_map, MvPolynomial.coeff_map]
  have hc2_ne : c2 ≠ 0 := by
    rw [hc2_eq]
    intro h0
    have hZ0 : q2_2Z = 0 := IsFractionRing.injective ZPoly LGamma (h0.trans (map_zero _).symm)
    rw [hZ0, map_zero] at hq2_2_eval
    norm_num at hq2_2_eval
  let c1 : MvPolynomial (Fin 3) LGamma := c2⁻¹ • (eL Q2shL).coeff 1
  let c0 : MvPolynomial (Fin 3) LGamma := c2⁻¹ • (eL Q2shL).coeff 0
  let h3 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 3
  let h2 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 2
  let h1 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 1
  let h0 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 0
  let r1 : MvPolynomial (Fin 3) LGamma := h1 - c1 * h2 + (c1 ^ 2 - c0) * h3
  let r0 : MvPolynomial (Fin 3) LGamma := h0 - c0 * h2 + c1 * c0 * h3
  let R3 : MvPolynomial (Fin 3) LGamma := r0 ^ 2 - c1 * r0 * r1 + c0 * r1 ^ 2
  have hc1_hom : c1.IsHomogeneous 1 := by
    rw [show c1 = MvPolynomial.C c2⁻¹ * (eL Q2shL).coeff 1 from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) c2⁻¹).mul
      ((coeff_finSuccEquiv_homog hQ2shL_hom 1).1 (by omega))
  have hc0_hom : c0.IsHomogeneous 2 := by
    rw [show c0 = MvPolynomial.C c2⁻¹ * (eL Q2shL).coeff 0 from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) c2⁻¹).mul
      ((coeff_finSuccEquiv_homog hQ2shL_hom 0).1 (by omega))
  have hh3_hom : h3.IsHomogeneous 0 := (coeff_finSuccEquiv_homog hhshL_hom 3).1 (by omega)
  have hh2_hom : h2.IsHomogeneous 1 := (coeff_finSuccEquiv_homog hhshL_hom 2).1 (by omega)
  have hh1_hom : h1.IsHomogeneous 2 := (coeff_finSuccEquiv_homog hhshL_hom 1).1 (by omega)
  have hh0_hom : h0.IsHomogeneous 3 := (coeff_finSuccEquiv_homog hhshL_hom 0).1 (by omega)
  have hr1_hom : r1.IsHomogeneous 2 := by
    have h12 : (c1 * h2).IsHomogeneous 2 := by simpa using hc1_hom.mul hh2_hom
    have hc1sq : (c1 ^ 2).IsHomogeneous 2 := by simpa using hc1_hom.pow 2
    have h3t : ((c1 ^ 2 - c0) * h3).IsHomogeneous 2 := by simpa using (hc1sq.sub hc0_hom).mul hh3_hom
    exact (hh1_hom.sub h12).add h3t
  have hr0_hom : r0.IsHomogeneous 3 := by
    have h02 : (c0 * h2).IsHomogeneous 3 := by simpa using hc0_hom.mul hh2_hom
    have h10 : (c1 * c0).IsHomogeneous 3 := by simpa using hc1_hom.mul hc0_hom
    have h3t : (c1 * c0 * h3).IsHomogeneous 3 := by simpa using h10.mul hh3_hom
    exact (hh0_hom.sub h02).add h3t
  have hR3_hom : R3.IsHomogeneous 6 := by
    have t1 : (r0 ^ 2).IsHomogeneous 6 := by simpa using hr0_hom.pow 2
    have t2 : (c1 * r0 * r1).IsHomogeneous 6 := by
      have := (hc1_hom.mul hr0_hom).mul hr1_hom
      simpa using this
    have t3 : (c0 * r1 ^ 2).IsHomogeneous 6 := by
      have := hc0_hom.mul (hr1_hom.pow 2)
      simpa using this
    exact (t1.sub t2).add t3
  let Q2_monic : MvPolynomial (Fin 4) LGamma := c2⁻¹ • Q2shL
  have heL_Q2 : eL Q2_monic = Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    change (eL Q2_monic).coeff k = (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0).coeff k
    have hsm : (eL Q2_monic).coeff k = c2⁻¹ • (eL Q2shL).coeff k := by
      rw [show Q2_monic = MvPolynomial.C c2⁻¹ * Q2shL from MvPolynomial.smul_eq_C_mul _ _,
        map_mul, finSuccEquiv_C', Polynomial.coeff_C_mul, ← MvPolynomial.smul_eq_C_mul]
    rw [hsm]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    match k with
    | 0 => simp [c0]
    | 1 => simp [c1]
    | 2 =>
      simp only [hC2_eq, MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hc2_ne, map_one,
        ↓reduceIte, mul_zero, add_zero, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide]
    | n + 3 =>
      have hz : (eL Q2shL).coeff (n + 3) = 0 := (coeff_finSuccEquiv_homog hQ2shL_hom (n + 3)).2 (by omega)
      simp [hz]
  have heL_h : eL hshL = Polynomial.C h3 * Polynomial.X ^ 3 + Polynomial.C h2 * Polynomial.X ^ 2 +
      Polynomial.C h1 * Polynomial.X + Polynomial.C h0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    change (eL hshL).coeff k = (Polynomial.C h3 * Polynomial.X ^ 3 + Polynomial.C h2 * Polynomial.X ^ 2 +
      Polynomial.C h1 * Polynomial.X + Polynomial.C h0).coeff k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    match k with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | 2 => simp [h2]
    | 3 => simp [h3]
    | n + 4 =>
      have hz : (eL hshL).coeff (n + 4) = 0 := (coeff_finSuccEquiv_homog hhshL_hom (n + 4)).2 (by omega)
      simp [hz]
  let R4 : MvPolynomial (Fin 4) LGamma := MvPolynomial.rename Fin.succ R3
  have hQ2m_mem : Q2_monic ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) := by
    rw [show Q2_monic = MvPolynomial.C c2⁻¹ * Q2shL from MvPolynomial.smul_eq_C_mul _ _]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hR4_mem : R4 ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) := by
    have hpoly_id : Polynomial.C R3 =
        (Polynomial.C r0 - Polynomial.C r1 * (Polynomial.X + Polynomial.C c1)) *
          (eL hshL - (Polynomial.C h3 * Polynomial.X + Polynomial.C (h2 - c1 * h3)) * eL Q2_monic) +
        Polynomial.C (r1 ^ 2) * eL Q2_monic := by
      rw [heL_Q2, heL_h]
      simp only [R3, r1, r0, map_sub, map_add, map_mul, map_pow]
      ring
    have h4 : R4 = eL.symm (Polynomial.C R3) := by
      apply eL.injective
      rw [eL.apply_symm_apply]
      change eL (MvPolynomial.rename Fin.succ R3) = Polynomial.C R3
      induction R3 using MvPolynomial.induction_on with
      | C a => simp only [eL, MvPolynomial.rename_C, finSuccEquiv_C']
      | add u v hu hv => simp [eL, map_add, hu, hv]
      | mul_X u i ih => simp [eL, map_mul, ih, MvPolynomial.finSuccEquiv_X_succ]
    rw [h4, hpoly_id]
    simp only [map_add, map_mul, map_sub, eL.symm_apply_apply]
    have hh_mem : hshL ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hh_mem (Ideal.mul_mem_left _ _ hQ2m_mem)))
      (Ideal.mul_mem_left _ _ hQ2m_mem)
  let c6 : LGamma := R3.coeff (Finsupp.single 1 6)
  have hc6_ne : c6 ≠ 0 := by
    have hev_eq : MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma) R3 = c6 := by
      rw [R3.as_sum, map_sum]
      rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 3) 6)]
      · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
        simp [c6]
      · intro m hm hne
        have hdeg := hR3_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons]
        by_cases h0 : m 0 = 0
        · by_cases h2 : m 2 = 0
          · exfalso; apply hne; ext i; fin_cases i <;> simp [h0, h2]; omega
          · rw [zero_pow h2, mul_zero, mul_zero]
        · rw [zero_pow h0, zero_mul, zero_mul, mul_zero]
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    have hev_coeff_L : ∀ (pZ : MvPolynomial (Fin 4) ZPoly) (pL : MvPolynomial (Fin 4) LGamma)
        (hp : MvPolynomial.map (algebraMap ZPoly LGamma) pZ = pL) (k : ℕ),
        MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma) ((eL pL).coeff k) =
          algebraMap ZPoly LGamma (MvPolynomial.eval ptC ((eZ pZ).coeff k)) := by
      intro pZ pL hp k
      rw [map_eval_eq_eval_map]
      have hptL : (algebraMap ZPoly LGamma) ∘ ptC = (![0, 1, 0] : Fin 3 → LGamma) := by
        funext i; fin_cases i <;> simp [ptC]
      rw [hptL]
      congr 1; ext m
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_map,
        MvPolynomial.finSuccEquiv_coeff_coeff, ← hp, MvPolynomial.coeff_map]
    let r1Z : ZPoly := q2_2Z ^ 2 * h_1Z - q2_2Z * q2_1Z * h_2Z + (q2_1Z ^ 2 - q2_2Z * q2_0Z) * h_3Z
    let r0Z : ZPoly := q2_2Z ^ 2 * h_0Z - q2_2Z * q2_0Z * h_2Z + q2_1Z * q2_0Z * h_3Z
    let R3Z : ZPoly := q2_2Z * r0Z ^ 2 - q2_1Z * r0Z * r1Z + q2_0Z * r1Z ^ 2
    have hR3_clear : c2 ^ 5 * c6 = algebraMap ZPoly LGamma R3Z := by
      rw [← hev_eq]
      simp only [R3, r1, r0, c1, c0, h3, h2, h1, h0, MvPolynomial.smul_eq_C_mul,
        map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C,
        hev_coeff_L Q2shZ Q2shL hQ2sh_map, hev_coeff_L hshZ hshL hhsh_map]
      simp only [R3Z, r1Z, r0Z, q2_2Z, q2_1Z, q2_0Z, h_3Z, h_2Z, h_1Z, h_0Z,
        map_sub, map_add, map_mul, map_pow, ← hc2_eq]
      field_simp [hc2_ne]
    intro h0
    rw [h0, mul_zero] at hR3_clear
    have hZ0 : R3Z = 0 := IsFractionRing.injective ZPoly LGamma (hR3_clear.symm.trans (map_zero _).symm)
    have hev0 := congrArg evalSeedZ hZ0
    simp only [R3Z, r1Z, r0Z, map_sub, map_add, map_mul, map_pow, map_zero,
      hq2_2_eval, hq2_1_eval, hq2_0_eval, hh_3_eval, hh_2_eval, hh_1_eval, hh_0_eval] at hev0
    norm_num at hev0
  let R_monic : MvPolynomial (Fin 4) LGamma := c6⁻¹ • R4
  have hQ2m_hom : Q2_monic.IsHomogeneous 2 := by
    rw [show Q2_monic = MvPolynomial.C c2⁻¹ * Q2shL from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c2⁻¹).mul hQ2shL_hom
  have hR4_hom : R4.IsHomogeneous 6 := by
    rw [show R4 = MvPolynomial.rename Fin.succ R3 from rfl, R3.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    rw [MvPolynomial.rename_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    have hdeg := hR3_hom (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [exp_degree_eq]
    have hms : ∀ j : Fin 3, (Finsupp.mapDomain Fin.succ m) j.succ = m j := by
      intro j
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        exact Finsupp.single_eq_of_ne (fun h => hbj (Fin.succ_injective 3 h.symm))
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    have hm0' : (Finsupp.mapDomain Fin.succ m) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range m 0 (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
    rw [hm0']
    change 0 + (Finsupp.mapDomain Fin.succ m) (Fin.succ 0) +
        (Finsupp.mapDomain Fin.succ m) (Fin.succ 1) + (Finsupp.mapDomain Fin.succ m) (Fin.succ 2) = 6
    rw [hms 0, hms 1, hms 2]; omega
  have hRm_hom : R_monic.IsHomogeneous 6 := by
    rw [show R_monic = MvPolynomial.C c6⁻¹ * R4 from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c6⁻¹).mul hR4_hom
  have hQ2m_a2 : Q2_monic.coeff (Finsupp.single 0 2) = 1 := by
    simp [Q2_monic, c2, inv_mul_cancel₀ hc2_ne]
  have hRm_c6 : R_monic.coeff (Finsupp.single 2 6) = 1 := by
    have hR4_c6 : R4.coeff (Finsupp.single 2 6) = c6 := by
      have h1 : Finsupp.single (2 : Fin 4) 6 = Finsupp.mapDomain Fin.succ (Finsupp.single (1 : Fin 3) 6) := by
        rw [Finsupp.mapDomain_single]; rfl
      rw [h1, show R4 = MvPolynomial.rename Fin.succ R3 from rfl,
        MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective 3)]
    simp [R_monic, hR4_c6, inv_mul_cancel₀ hc6_ne]
  have hRm_no_a : ∀ m ∈ R_monic.support, m 0 = 0 := by
    intro m hm
    have hne : R_monic.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hne4 : R4.coeff m ≠ 0 := fun h0 => hne (by simp [R_monic, h0])
    by_contra hm0
    have hnotin : m ∉ Set.range (Finsupp.mapDomain Fin.succ) := by
      rintro ⟨n, rfl⟩
      exact hm0 (Finsupp.mapDomain_of_notMem_range n 0 (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj))
    have hz : R4.coeff m = 0 := by
      rw [show R4 = MvPolynomial.rename Fin.succ R3 from rfl, R3.as_sum, map_sum, mv_coeff_sum]
      apply Finset.sum_eq_zero; intro n _
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.mapDomain Fin.succ n ≠ m := fun h => hnotin ⟨n, h⟩
      simp [hne']
    exact hne4 hz
  have hRm_mem : R_monic ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) := by
    rw [show R_monic = MvPolynomial.C c6⁻¹ * R4 from MvPolynomial.smul_eq_C_mul _ _]
    exact Ideal.mul_mem_left _ _ hR4_mem
  exact ⟨Q2_monic, R_monic, hQ2m_hom, hRm_hom, hQ2m_a2, hRm_c6, hRm_no_a, hQ2m_mem, hRm_mem⟩

/-- Existence of a nonzero homogeneous `K`-polynomial `F₀` in `(Q2_L, h_L)` proved via the
sheared monic generators `(Q2_monic, R_monic)` and `O(D²) < Θ(D³)` pigeonhole over `K`. -/
private theorem exists_offGraph_poly_raw :
    ∃ (D : ℕ) (F0 : MvPolynomial (Fin 4) K),
      0 < D ∧ F0 ≠ 0 ∧ F0.IsHomogeneous D ∧
      MvPolynomial.map kToLGamma F0 ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) := by
  classical
  let Q2shL : MvPolynomial (Fin 4) LGamma := shear1 LGamma Q2_L
  let hshL : MvPolynomial (Fin 4) LGamma := shear1 LGamma h_L
  let I_sh : Ideal (MvPolynomial (Fin 4) LGamma) := Ideal.span {Q2shL, hshL}
  obtain ⟨Q2_monic, R_monic, hQ2m_hom, hRm_hom, hQ2m_a2, hRm_c6, hRm_no_a, hQ2m_I, hRm_I⟩ :=
    exists_sheared_monic_generators
  -- Build a finite `KtField`-spanning set `e : Fin r → LGamma` and clear all structure constants +
  -- coefficients of `Q2_monic, R_monic` with a single `g0 ∈ Polynomial K` (`g0 ≠ 0`)!
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  have hfgL : (⊤ : Submodule KtField LGamma).FG := Module.Finite.fg_top
  obtain ⟨BL, hBL⟩ := hfgL
  let r : ℕ := BL.card
  let e : Fin r → LGamma := fun i => (BL.equivFin.symm i).1
  have he_span : ∀ x : LGamma, ∃ u : Fin r → KtField, x = ∑ i : Fin r, ktToLGamma (u i) * e i := by
    intro x
    have hx : x ∈ Submodule.span KtField (BL : Set LGamma) := by rw [hBL]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨f, hf⟩ := hx
    refine ⟨fun i => f (BL.equivFin.symm i), ?_⟩
    rw [← hf, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (fun i => zero_smul KtField i.1)]
    exact (Fintype.sum_equiv BL.equivFin.symm _ _ (fun i => by
      simp only [e, Algebra.smul_def]; rfl)).symm
  -- Express `1`, `e i * e j`, and every coeff of `Q2_monic` and `R_monic` in the spanning set `e`:
  choose u1 hu1 using he_span 1
  choose uMul huMul using fun p : Fin r × Fin r => he_span (e p.1 * e p.2)
  let Scoef : Finset LGamma :=
    (Q2_monic.support.image Q2_monic.coeff) ∪ (R_monic.support.image R_monic.coeff)
  choose uCoef huCoef using fun x : Scoef => he_span x.1
  -- Clear denominators of every `KtField` scalar into `Polynomial K`:
  have hfrac_kt : ∀ u : KtField, ∃ (n d : Polynomial K), d ≠ 0 ∧
      algebraMap (Polynomial K) KtField d * u = algebraMap (Polynomial K) KtField n := by
    intro u
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) u
    exact ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, IsLocalization.mk'_spec' KtField n d⟩
  choose n1 d1 hd1 hEq1 using fun i => hfrac_kt (u1 i)
  choose nM dM hdM hEqM using fun p : (Fin r × Fin r) × Fin r => hfrac_kt (uMul p.1 p.2)
  choose nC dC hdC hEqC using fun p : Scoef × Fin r => hfrac_kt (uCoef p.1 p.2)
  let g0 : Polynomial K :=
    (∏ i : Fin r, d1 i) * (∏ p : (Fin r × Fin r) × Fin r, dM p) * (∏ p : Scoef × Fin r, dC p)
  have hg0_ne : g0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd1 i)
      (Finset.prod_ne_zero_iff.mpr fun p _ => hdM p))
      (Finset.prod_ne_zero_iff.mpr fun p _ => hdC p)
  have hg0L_ne : polyKToLGamma g0 ≠ 0 := fun h0 => hg0_ne (tParamL_transcendental (h0.trans (map_zero _).symm))
  have hclear_prod : ∀ {ι : Type} [Fintype ι] (dF : ι → Polynomial K) (nF : ι → Polynomial K)
      (uF : ι → KtField) (hEq : ∀ i, algebraMap (Polynomial K) KtField (dF i) * uF i = algebraMap (Polynomial K) KtField (nF i))
      (mulRest : Polynomial K) (i : ι),
      ∃ num : Polynomial K,
        polyKToLGamma (mulRest * ∏ j : ι, dF j) * ktToLGamma (uF i) = polyKToLGamma num := by
    intro ι _ dF nF uF hEq mulRest i
    refine ⟨mulRest * (∏ j ∈ Finset.univ.erase i, dF j) * nF i, ?_⟩
    have hsplit : ∏ j : ι, dF j = dF i * ∏ j ∈ Finset.univ.erase i, dF j :=
      (Finset.mul_prod_erase Finset.univ dF (Finset.mem_univ i)).symm
    have hEqL := congrArg ktToLGamma (hEq i)
    rw [map_mul, ktToLGamma_algebraMap_poly, ktToLGamma_algebraMap_poly] at hEqL
    rw [hsplit, map_mul, map_mul, map_mul, map_mul]
    calc
      polyKToLGamma mulRest * (polyKToLGamma (dF i) * polyKToLGamma (∏ j ∈ Finset.univ.erase i, dF j)) *
          ktToLGamma (uF i)
        = polyKToLGamma mulRest * polyKToLGamma (∏ j ∈ Finset.univ.erase i, dF j) *
            (polyKToLGamma (dF i) * ktToLGamma (uF i)) := by ring
      _ = polyKToLGamma mulRest * polyKToLGamma (∏ j ∈ Finset.univ.erase i, dF j) * polyKToLGamma (nF i) := by
          rw [hEqL]
  have h1_clear : ∀ i : Fin r, ∃ num : Polynomial K, polyKToLGamma g0 * ktToLGamma (u1 i) = polyKToLGamma num := by
    intro i
    obtain ⟨num, hnum⟩ := hclear_prod d1 n1 u1 hEq1 ((∏ p, dM p) * (∏ p, dC p)) i
    refine ⟨num, ?_⟩
    rw [show g0 = ((∏ p, dM p) * (∏ p, dC p)) * ∏ j, d1 j by simp only [g0]; ring]
    exact hnum
  have hM_clear : ∀ p : (Fin r × Fin r) × Fin r, ∃ num : Polynomial K,
      polyKToLGamma g0 * ktToLGamma (uMul p.1 p.2) = polyKToLGamma num := by
    intro p
    obtain ⟨num, hnum⟩ := hclear_prod dM nM (fun q => uMul q.1 q.2) hEqM ((∏ i, d1 i) * (∏ q, dC q)) p
    refine ⟨num, ?_⟩
    rw [show g0 = ((∏ i, d1 i) * (∏ q, dC q)) * ∏ q, dM q by simp only [g0]; ring]
    exact hnum
  have hC_clear : ∀ p : Scoef × Fin r, ∃ num : Polynomial K,
      polyKToLGamma g0 * ktToLGamma (uCoef p.1 p.2) = polyKToLGamma num := by
    intro p
    obtain ⟨num, hnum⟩ := hclear_prod dC nC (fun q => uCoef q.1 q.2) hEqC ((∏ i, d1 i) * (∏ q, dM q)) p
    refine ⟨num, ?_⟩
    exact hnum
  choose p1 hp1 using h1_clear
  choose pM hpM using hM_clear
  choose pC hpC using hC_clear
  let N0 : ℕ := max g0.natDegree
    (max (Finset.univ.sup fun i => (p1 i).natDegree)
      (max (Finset.univ.sup fun p => (pM p).natDegree)
        (Finset.univ.sup fun p => (pC p).natDegree))) + 1
  -- Define `W_mem k x` = `x` has the form `g0^(-k) * ∑ i, p_i(t) * e_i` with `deg p_i ≤ k * N0`:
  let W_mem (k : ℕ) (x : LGamma) : Prop :=
    ∃ q : Fin r → Polynomial K,
      (∀ i, (q i).natDegree ≤ k * N0) ∧
      (polyKToLGamma g0) ^ k * x = ∑ i : Fin r, polyKToLGamma (q i) * e i
  have hW_zero : ∀ k, W_mem k 0 := fun k =>
    ⟨fun _ => 0, fun _ => by simp, by simp⟩
  have hW_add : ∀ {k x y}, W_mem k x → W_mem k y → W_mem k (x + y) := by
    rintro k x y ⟨qx, hqx, hEx⟩ ⟨qy, hqy, hEy⟩
    refine ⟨fun i => qx i + qy i, fun i => le_trans (Polynomial.natDegree_add_le _ _) (max_le (hqx i) (hqy i)), ?_⟩
    rw [mul_add, hEx, hEy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_add, add_mul]
  have hW_neg : ∀ {k x}, W_mem k x → W_mem k (-x) := by
    rintro k x ⟨qx, hqx, hEx⟩
    refine ⟨fun i => -qx i, fun i => by rw [Polynomial.natDegree_neg]; exact hqx i, ?_⟩
    rw [mul_neg, hEx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_neg, neg_mul]
  have hW_mono : ∀ {k₁ k₂ x}, k₁ ≤ k₂ → W_mem k₁ x → W_mem k₂ x := by
    rintro k₁ k₂ x hle ⟨q, hq, hEq⟩
    refine ⟨fun i => g0 ^ (k₂ - k₁) * q i, fun i => ?_, ?_⟩
    · calc
        (g0 ^ (k₂ - k₁) * q i).natDegree
          ≤ (g0 ^ (k₂ - k₁)).natDegree + (q i).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (k₂ - k₁) * g0.natDegree + k₁ * N0 := Nat.add_le_add Polynomial.natDegree_pow_le (hq i)
        _ ≤ (k₂ - k₁) * N0 + k₁ * N0 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
        _ = k₂ * N0 := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    · have hk : k₂ = (k₂ - k₁) + k₁ := by omega
      conv_lhs => rw [hk]
      rw [pow_add, mul_assoc, hEq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg0p : polyKToLGamma g0 ^ (k₂ - k₁) = polyKToLGamma (g0 ^ (k₂ - k₁)) :=
        (map_pow polyKToLGamma g0 (k₂ - k₁)).symm
      rw [hg0p, ← mul_assoc, ← map_mul]
  have hW_one : W_mem 1 1 := by
    refine ⟨p1, fun i => ?_, ?_⟩
    · have hle : (p1 i).natDegree ≤ Finset.univ.sup (fun j => (p1 j).natDegree) :=
        Finset.le_sup (f := fun j => (p1 j).natDegree) (Finset.mem_univ i)
      omega
    · rw [pow_one]
      conv_lhs => arg 2; rw [hu1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hp1 i]
  have hW_mul_Scoef : ∀ {k x α}, α ∈ Scoef → W_mem k x → W_mem (k + 2) (α * x) := by
    rintro k x α hα ⟨q, hq, hEq⟩
    let α' : Scoef := ⟨α, hα⟩
    refine ⟨fun l => ∑ i : Fin r, ∑ j : Fin r, pC (α', i) * q j * pM ((i, j), l), fun l => ?_, ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have hiC : (pC (α', i)).natDegree ≤ N0 := by
        have := Finset.le_sup (f := fun p => (pC p).natDegree) (Finset.mem_univ (α', i))
        omega
      have hijM : (pM ((i, j), l)).natDegree ≤ N0 := by
        have := Finset.le_sup (f := fun p => (pM p).natDegree) (Finset.mem_univ ((i, j), l))
        omega
      have hqj := hq j
      calc
        (pC (α', i) * q j * pM ((i, j), l)).natDegree
          ≤ (pC (α', i) * q j).natDegree + (pM ((i, j), l)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (pC (α', i)).natDegree + (q j).natDegree + (pM ((i, j), l)).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ N0 + k * N0 + N0 := by omega
        _ = (k + 2) * N0 := by ring
    · have hα_eq : polyKToLGamma g0 * α = ∑ i : Fin r, polyKToLGamma (pC (α', i)) * e i := by
        have hα1 : α = ∑ i : Fin r, ktToLGamma (uCoef α' i) * e i := huCoef α'
        rw [hα1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hpC (α', i)]
      have heij : ∀ i j : Fin r, polyKToLGamma g0 * (e i * e j) =
          ∑ l : Fin r, polyKToLGamma (pM ((i, j), l)) * e l := by
        intro i j
        conv_lhs => arg 2; rw [huMul (i, j)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, hpM ((i, j), l)]
      calc
        polyKToLGamma g0 ^ (k + 2) * (α * x)
          = polyKToLGamma g0 * ((polyKToLGamma g0 * α) * (polyKToLGamma g0 ^ k * x)) := by
              rw [pow_add, pow_two]; ring
        _ = polyKToLGamma g0 * ((∑ i, polyKToLGamma (pC (α', i)) * e i) * (∑ j, polyKToLGamma (q j) * e j)) := by
              rw [hα_eq, hEq]
        _ = ∑ i, ∑ j, polyKToLGamma (pC (α', i)) * polyKToLGamma (q j) * (polyKToLGamma g0 * (e i * e j)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ l, (polyKToLGamma (pC (α', i)) * polyKToLGamma (q j) * polyKToLGamma (pM ((i, j), l))) * e l := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [heij i j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l, polyKToLGamma (∑ i, ∑ j, pC (α', i) * q j * pM ((i, j), l)) * e l := by
              simp only [map_sum, map_mul, Finset.sum_mul]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
  -- Step 3: Strong-induction normal form mod `(Q2_monic, R_monic)` with explicit `W`-index bound!
  let inWPoly (k : ℕ) (P : MvPolynomial (Fin 4) LGamma) : Prop := ∀ m, W_mem k (P.coeff m)
  have hinW_add : ∀ {k P Q}, inWPoly k P → inWPoly k Q → inWPoly k (P + Q) := by
    intro k P Q hP hQ m
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) m]
    exact hW_add (hP m) (hQ m)
  have hinW_mono : ∀ {k₁ k₂ P}, k₁ ≤ k₂ → inWPoly k₁ P → inWPoly k₂ P :=
    fun hle hP m => hW_mono hle (hP m)
  have hinW_sum : ∀ {ι : Type} (s : Finset ι) (k : ℕ) (f : ι → MvPolynomial (Fin 4) LGamma),
      (∀ i ∈ s, inWPoly k (f i)) → inWPoly k (∑ i ∈ s, f i) := by
    intro ι s k f hf
    induction s using Finset.induction_on with
    | empty => intro m; simp [hW_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hinW_add (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  -- Step 1: Reduce `a`-degree of a degree-`D` monomial down to `< 2` mod `Q2_monic`.
  have hredA : ∀ (D aDeg : ℕ) (m : Exp),
      m 0 + m 1 + m 2 + m 3 = D → m 0 ≤ aDeg →
      ∃ P : MvPolynomial (Fin 4) LGamma,
        P.IsHomogeneous D ∧ (∀ e' ∈ P.support, e' 0 < 2) ∧
        inWPoly (2 * aDeg + 1) P ∧
        MvPolynomial.monomial m (1 : LGamma) - P ∈ I_sh := by
    intro D aDeg
    induction aDeg with
    | zero =>
      intro m hdeg hm0
      refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
        fun e' he' => by
          have h1 : e' = m := by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_monomial] at hne
            by_contra hne'
            have hne'' : m ≠ e' := Ne.symm hne'
            simp only [hne'', ↓reduceIte] at hne
            exact hne rfl
          subst h1; omega,
        fun e' => by
          rw [MvPolynomial.coeff_monomial]
          by_cases h : m = e'
          · subst h; simp [hW_one]
          · simp [h, hW_zero],
        by simp⟩
    | succ k ih =>
      intro m hdeg hm0
      by_cases hlt : m 0 < 2
      · refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_monomial] at hne
            by_cases h : m = e'
            · subst h; exact hlt
            · simp only [h, ↓reduceIte] at hne; exact (hne rfl).elim,
          fun e' => by
            rw [MvPolynomial.coeff_monomial]
            by_cases h : m = e'
            · subst h; simp [hW_mono (by omega : 1 ≤ 2 * (k + 1) + 1) hW_one]
            · simp [h, hW_zero],
          by simp⟩
      · -- Subtract `monomial (m - 2*e_0) 1 * Q2_monic`!
        let m' : Exp := m - Finsupp.single 0 2
        have hm_eq : m' + Finsupp.single 0 2 = m := by
          ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          fin_cases i <;> (simp; try omega)
        let Qrem : MvPolynomial (Fin 4) LGamma := Q2_monic - MvPolynomial.monomial (Finsupp.single 0 2) 1
        have hsub : MvPolynomial.monomial m (1 : LGamma) -
            (-(MvPolynomial.monomial m' 1 * Qrem)) = MvPolynomial.monomial m' 1 * Q2_monic := by
          simp only [Qrem, mul_sub, MvPolynomial.monomial_mul_monomial, hm_eq, mul_one]; ring
        -- Every term `t ∈ Qrem.support` has `t 0 < 2` and `t 0 + t 1 + t 2 + t 3 = 2`:
        have ht_info : ∀ t ∈ Qrem.support,
            t 0 + t 1 + t 2 + t 3 = 2 ∧ t 0 < 2 ∧ Qrem.coeff t = Q2_monic.coeff t ∧ Q2_monic.coeff t ∈ Scoef := by
          intro t ht
          have hne := MvPolynomial.mem_support_iff.mp ht
          have hne2 : t ≠ Finsupp.single 0 2 := by
            intro h; subst h; simp [Qrem, hQ2m_a2] at hne
          have hceq : Qrem.coeff t = Q2_monic.coeff t := by simp [Qrem, MvPolynomial.coeff_monomial, hne2.symm]
          have hneQ : Q2_monic.coeff t ≠ 0 := by rwa [← hceq]
          have hdegQ := isHomogeneous_coeff_deg hQ2m_hom hneQ
          have ht0 : t 0 < 2 := by
            by_contra hge
            have ht2 : t 0 = 2 := by omega
            apply hne2; ext i; fin_cases i <;> simp <;> omega
          exact ⟨hdegQ, ht0, hceq, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, MvPolynomial.mem_support_iff.mpr hneQ, rfl⟩)⟩
        have hstep : ∀ t : Qrem.support,
            ∃ Pt : MvPolynomial (Fin 4) LGamma,
              Pt.IsHomogeneous D ∧ (∀ e' ∈ Pt.support, e' 0 < 2) ∧
              inWPoly (2 * (k + 1) + 1) Pt ∧
              MvPolynomial.monomial (m' + t.1) (-Qrem.coeff t.1) - Pt ∈ I_sh := by
          intro ⟨t, ht⟩
          obtain ⟨htdeg, ht0, hceq, hmemS⟩ := ht_info t ht
          have hmt_deg : (m' + t) 0 + (m' + t) 1 + (m' + t) 2 + (m' + t) 3 = D := by
            have hm'deg : m' 0 + m' 1 + m' 2 + m' 3 = D - 2 := by
              have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
              have h1 := congrFun (congrArg DFunLike.coe hm_eq) 1
              have h2 := congrFun (congrArg DFunLike.coe hm_eq) 2
              have h3 := congrFun (congrArg DFunLike.coe hm_eq) 3
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
                show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
                show (0 : Fin 4) ≠ 3 by decide] at h0 h1 h2 h3
              omega
            simp only [Finsupp.add_apply]; omega
          have hmt0 : (m' + t) 0 ≤ k := by
            have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h0
            simp only [Finsupp.add_apply]; omega
          obtain ⟨P0, hP0hom, hP0lt, hP0W, hP0I⟩ := ih (m' + t) hmt_deg hmt0
          refine ⟨(-Qrem.coeff t) • P0, ?_, ?_, ?_, ?_⟩
          · rw [MvPolynomial.smul_eq_C_mul]
            simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (-Qrem.coeff t)).mul hP0hom
          · intro e' he'
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
            exact hP0lt e' (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, mul_zero]))
          · intro e'
            rw [MvPolynomial.coeff_smul, smul_eq_mul, neg_mul, hceq]
            exact hW_neg (hW_mul_Scoef hmemS (hP0W e'))
          · have h1 : MvPolynomial.monomial (m' + t) (-Qrem.coeff t) - (-Qrem.coeff t) • P0 =
                MvPolynomial.C (-Qrem.coeff t) * (MvPolynomial.monomial (m' + t) 1 - P0) := by
              rw [mul_sub, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
                MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [h1]; exact Ideal.mul_mem_left _ _ hP0I
        choose Pt hPthom hPtlt hPtW hPtI using hstep
        refine ⟨∑ t : Qrem.support, Pt t,
          MvPolynomial.IsHomogeneous.sum _ _ _ (fun t _ => hPthom t),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [mv_coeff_sum] at hne
            obtain ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            exact hPtlt t e' (MvPolynomial.mem_support_iff.mpr htne),
          hinW_sum Finset.univ _ _ (fun t _ => hPtW t), ?_⟩
        have hdecomp : -(MvPolynomial.monomial m' 1 * Qrem) =
            ∑ t : Qrem.support, MvPolynomial.monomial (m' + t.1) (-Qrem.coeff t.1) := by
          conv_lhs => rw [Qrem.as_sum]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort Qrem.support]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [MvPolynomial.monomial_mul_monomial, one_mul, ← map_neg (MvPolynomial.monomial (m' + t.1))]
        have hdiff : MvPolynomial.monomial m (1 : LGamma) - ∑ t : Qrem.support, Pt t =
            MvPolynomial.monomial m' 1 * Q2_monic +
              ∑ t : Qrem.support, (MvPolynomial.monomial (m' + t.1) (-Qrem.coeff t.1) - Pt t) := by
          rw [← hsub, hdecomp, Finset.sum_sub_distrib]; ring
        rw [hdiff]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hQ2m_I) (Ideal.sum_mem _ fun t _ => hPtI t)
  -- Step 2: Reduce `c`-degree of a degree-`D` monomial (with `a`-deg `< 2`) down to `< 6` mod `R_monic`.
  have hredC : ∀ (D cDeg : ℕ) (m : Exp),
      m 0 + m 1 + m 2 + m 3 = D → m 0 < 2 → m 2 ≤ cDeg →
      ∃ P : MvPolynomial (Fin 4) LGamma,
        P.IsHomogeneous D ∧ (∀ e' ∈ P.support, e' 0 < 2 ∧ e' 2 < 6) ∧
        inWPoly (2 * cDeg + 1) P ∧
        MvPolynomial.monomial m (1 : LGamma) - P ∈ I_sh := by
    intro D cDeg
    induction cDeg with
    | zero =>
      intro m hdeg hm0 hm2
      refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
        fun e' he' => by
          have hne := MvPolynomial.mem_support_iff.mp he'
          rw [MvPolynomial.coeff_monomial] at hne
          by_cases h : m = e'
          · subst h; exact ⟨hm0, by omega⟩
          · simp only [h, ↓reduceIte] at hne; exact (hne rfl).elim,
        fun e' => by
          rw [MvPolynomial.coeff_monomial]
          by_cases h : m = e'
          · subst h; simp [hW_one]
          · simp [h, hW_zero],
        by simp⟩
    | succ k ih =>
      intro m hdeg hm0 hm2
      by_cases hlt : m 2 < 6
      · refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_monomial] at hne
            by_cases h : m = e'
            · subst h; exact ⟨hm0, hlt⟩
            · simp only [h, ↓reduceIte] at hne; exact (hne rfl).elim,
          fun e' => by
            rw [MvPolynomial.coeff_monomial]
            by_cases h : m = e'
            · subst h; simp [hW_mono (by omega : 1 ≤ 2 * (k + 1) + 1) hW_one]
            · simp [h, hW_zero],
          by simp⟩
      · let m' : Exp := m - Finsupp.single 2 6
        have hm_eq : m' + Finsupp.single 2 6 = m := by
          ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          fin_cases i <;> (simp; try omega)
        let Rrem : MvPolynomial (Fin 4) LGamma := R_monic - MvPolynomial.monomial (Finsupp.single 2 6) 1
        have hsub : MvPolynomial.monomial m (1 : LGamma) -
            (-(MvPolynomial.monomial m' 1 * Rrem)) = MvPolynomial.monomial m' 1 * R_monic := by
          simp only [Rrem, mul_sub, MvPolynomial.monomial_mul_monomial, hm_eq, mul_one]; ring
        have ht_info : ∀ t ∈ Rrem.support,
            t 0 + t 1 + t 2 + t 3 = 6 ∧ t 0 = 0 ∧ t 2 < 6 ∧ Rrem.coeff t = R_monic.coeff t ∧ R_monic.coeff t ∈ Scoef := by
          intro t ht
          have hne := MvPolynomial.mem_support_iff.mp ht
          have hne6 : t ≠ Finsupp.single 2 6 := by
            intro h; subst h; simp [Rrem, hRm_c6] at hne
          have hceq : Rrem.coeff t = R_monic.coeff t := by simp [Rrem, MvPolynomial.coeff_monomial, hne6.symm]
          have hneR : R_monic.coeff t ≠ 0 := by rwa [← hceq]
          have hdegR := isHomogeneous_coeff_deg hRm_hom hneR
          have ht0 : t 0 = 0 := hRm_no_a t (MvPolynomial.mem_support_iff.mpr hneR)
          have ht2 : t 2 < 6 := by
            by_contra hge
            have ht6 : t 2 = 6 := by omega
            apply hne6; ext i; fin_cases i <;> simp <;> omega
          exact ⟨hdegR, ht0, ht2, hceq, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, MvPolynomial.mem_support_iff.mpr hneR, rfl⟩)⟩
        have hstep : ∀ t : Rrem.support,
            ∃ Pt : MvPolynomial (Fin 4) LGamma,
              Pt.IsHomogeneous D ∧ (∀ e' ∈ Pt.support, e' 0 < 2 ∧ e' 2 < 6) ∧
              inWPoly (2 * (k + 1) + 1) Pt ∧
              MvPolynomial.monomial (m' + t.1) (-Rrem.coeff t.1) - Pt ∈ I_sh := by
          intro ⟨t, ht⟩
          obtain ⟨htdeg, ht0, ht2, hceq, hmemS⟩ := ht_info t ht
          have hmt_deg : (m' + t) 0 + (m' + t) 1 + (m' + t) 2 + (m' + t) 3 = D := by
            have hm'deg : m' 0 + m' 1 + m' 2 + m' 3 = D - 6 := by
              have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
              have h1 := congrFun (congrArg DFunLike.coe hm_eq) 1
              have h2 := congrFun (congrArg DFunLike.coe hm_eq) 2
              have h3 := congrFun (congrArg DFunLike.coe hm_eq) 3
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
                show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
                show (2 : Fin 4) ≠ 3 by decide] at h0 h1 h2 h3
              omega
            simp only [Finsupp.add_apply]; omega
          have hmt0 : (m' + t) 0 < 2 := by
            have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
            simp only [Finsupp.add_apply, Finsupp.single_apply, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte] at h0
            simp only [Finsupp.add_apply]; omega
          have hmt2 : (m' + t) 2 ≤ k := by
            have h2 := congrFun (congrArg DFunLike.coe hm_eq) 2
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h2
            simp only [Finsupp.add_apply]; omega
          obtain ⟨P0, hP0hom, hP0lt, hP0W, hP0I⟩ := ih (m' + t) hmt_deg hmt0 hmt2
          refine ⟨(-Rrem.coeff t) • P0, ?_, ?_, ?_, ?_⟩
          · rw [MvPolynomial.smul_eq_C_mul]
            simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (-Rrem.coeff t)).mul hP0hom
          · intro e' he'
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
            exact hP0lt e' (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, mul_zero]))
          · intro e'
            rw [MvPolynomial.coeff_smul, smul_eq_mul, neg_mul, hceq]
            exact hW_neg (hW_mul_Scoef hmemS (hP0W e'))
          · have h1 : MvPolynomial.monomial (m' + t) (-Rrem.coeff t) - (-Rrem.coeff t) • P0 =
                MvPolynomial.C (-Rrem.coeff t) * (MvPolynomial.monomial (m' + t) 1 - P0) := by
              rw [mul_sub, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
                MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [h1]; exact Ideal.mul_mem_left _ _ hP0I
        choose Pt hPthom hPtlt hPtW hPtI using hstep
        refine ⟨∑ t : Rrem.support, Pt t,
          MvPolynomial.IsHomogeneous.sum _ _ _ (fun t _ => hPthom t),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [mv_coeff_sum] at hne
            obtain ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            exact hPtlt t e' (MvPolynomial.mem_support_iff.mpr htne),
          hinW_sum Finset.univ _ _ (fun t _ => hPtW t), ?_⟩
        have hdecomp : -(MvPolynomial.monomial m' 1 * Rrem) =
            ∑ t : Rrem.support, MvPolynomial.monomial (m' + t.1) (-Rrem.coeff t.1) := by
          conv_lhs => rw [Rrem.as_sum]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort Rrem.support]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [MvPolynomial.monomial_mul_monomial, one_mul, ← map_neg (MvPolynomial.monomial (m' + t.1))]
        have hdiff : MvPolynomial.monomial m (1 : LGamma) - ∑ t : Rrem.support, Pt t =
            MvPolynomial.monomial m' 1 * R_monic +
              ∑ t : Rrem.support, (MvPolynomial.monomial (m' + t.1) (-Rrem.coeff t.1) - Pt t) := by
          rw [← hsub, hdecomp, Finset.sum_sub_distrib]; ring
        rw [hdiff]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hRm_I) (Ideal.sum_mem _ fun t _ => hPtI t)
  -- Helper: `W_mem k1 x` and `W_mem k2 y` imply `W_mem (k1 + k2 + 1) (x * y)`:
  have hW_mul : ∀ {k₁ k₂ x y}, W_mem k₁ x → W_mem k₂ y → W_mem (k₁ + k₂ + 1) (x * y) := by
    rintro k₁ k₂ x y ⟨qx, hqx, hEx⟩ ⟨qy, hqy, hEy⟩
    refine ⟨fun l => ∑ i : Fin r, ∑ j : Fin r, qx i * qy j * pM ((i, j), l), fun l => ?_, ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have hijM : (pM ((i, j), l)).natDegree ≤ N0 := by
        have := Finset.le_sup (f := fun p => (pM p).natDegree) (Finset.mem_univ ((i, j), l))
        omega
      have hqxi := hqx i
      have hqyj := hqy j
      calc
        (qx i * qy j * pM ((i, j), l)).natDegree
          ≤ (qx i * qy j).natDegree + (pM ((i, j), l)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (qx i).natDegree + (qy j).natDegree + (pM ((i, j), l)).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ k₁ * N0 + k₂ * N0 + N0 := by omega
        _ = (k₁ + k₂ + 1) * N0 := by ring
    · have heij : ∀ i j : Fin r, polyKToLGamma g0 * (e i * e j) =
          ∑ l : Fin r, polyKToLGamma (pM ((i, j), l)) * e l := by
        intro i j
        conv_lhs => arg 2; rw [huMul (i, j)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, hpM ((i, j), l)]
      calc
        polyKToLGamma g0 ^ (k₁ + k₂ + 1) * (x * y)
          = polyKToLGamma g0 * ((polyKToLGamma g0 ^ k₁ * x) * (polyKToLGamma g0 ^ k₂ * y)) := by
              rw [pow_add, pow_add, pow_one]; ring
        _ = polyKToLGamma g0 * ((∑ i, polyKToLGamma (qx i) * e i) * (∑ j, polyKToLGamma (qy j) * e j)) := by
              rw [hEx, hEy]
        _ = ∑ i, ∑ j, polyKToLGamma (qx i) * polyKToLGamma (qy j) * (polyKToLGamma g0 * (e i * e j)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ l, (polyKToLGamma (qx i) * polyKToLGamma (qy j) * polyKToLGamma (pM ((i, j), l))) * e l := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [heij i j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l, polyKToLGamma (∑ i, ∑ j, qx i * qy j * pM ((i, j), l)) * e l := by
              simp only [map_sum, map_mul, Finset.sum_mul]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
  -- Combine Steps 1 and 2 for any degree-`D` monomial:
  have hredAC : ∀ (D : ℕ) (m : Exp), m 0 + m 1 + m 2 + m 3 = D →
      ∃ P : MvPolynomial (Fin 4) LGamma,
        P.IsHomogeneous D ∧ (∀ e' ∈ P.support, e' 0 < 2 ∧ e' 2 < 6) ∧
        inWPoly (4 * D + 3) P ∧
        MvPolynomial.monomial m (1 : LGamma) - P ∈ I_sh := by
    intro D m hdeg
    obtain ⟨PA, hPAhom, hPAlt, hPAW, hPAI⟩ := hredA D D m hdeg (by omega)
    have hstepC : ∀ t : PA.support,
        ∃ Pt : MvPolynomial (Fin 4) LGamma,
          Pt.IsHomogeneous D ∧ (∀ e' ∈ Pt.support, e' 0 < 2 ∧ e' 2 < 6) ∧
          inWPoly (4 * D + 3) Pt ∧
          MvPolynomial.monomial t.1 (PA.coeff t.1) - Pt ∈ I_sh := by
      intro ⟨t, ht⟩
      have htdeg := isHomogeneous_coeff_deg hPAhom (MvPolynomial.mem_support_iff.mp ht)
      obtain ⟨PC, hPChom, hPClt, hPCW, hPCI⟩ := hredC D D t htdeg (hPAlt t ht) (by omega)
      refine ⟨PA.coeff t • PC, ?_, ?_, ?_, ?_⟩
      · rw [MvPolynomial.smul_eq_C_mul]
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (PA.coeff t)).mul hPChom
      · intro e' he'
        have hne := MvPolynomial.mem_support_iff.mp he'
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
        exact hPClt e' (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, mul_zero]))
      · intro e'
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        have h1 := hW_mul (hPAW t) (hPCW e')
        rwa [show (2 * D + 1) + (2 * D + 1) + 1 = 4 * D + 3 by omega] at h1
      · have h1 : MvPolynomial.monomial t (PA.coeff t) - PA.coeff t • PC =
            MvPolynomial.C (PA.coeff t) * (MvPolynomial.monomial t 1 - PC) := by
          rw [mul_sub, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [h1]; exact Ideal.mul_mem_left _ _ hPCI
    choose Pt hPthom hPtlt hPtW hPtI using hstepC
    refine ⟨∑ t : PA.support, Pt t,
      MvPolynomial.IsHomogeneous.sum _ _ _ (fun t _ => hPthom t),
      fun e' he' => by
        have hne := MvPolynomial.mem_support_iff.mp he'
        rw [mv_coeff_sum] at hne
        obtain ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact hPtlt t e' (MvPolynomial.mem_support_iff.mpr htne),
      hinW_sum Finset.univ _ _ (fun t _ => hPtW t), ?_⟩
    have hdiff : MvPolynomial.monomial m 1 - ∑ t : PA.support, Pt t =
        (MvPolynomial.monomial m 1 - PA) +
          ∑ t : PA.support, (MvPolynomial.monomial t.1 (PA.coeff t.1) - Pt t) := by
      have hPA : ∑ t : PA.support, MvPolynomial.monomial t.1 (PA.coeff t.1) = PA :=
        (Finset.sum_coe_sort PA.support (fun t => MvPolynomial.monomial t (PA.coeff t))).trans PA.as_sum.symm
      rw [Finset.sum_sub_distrib, hPA]; ring
    rw [hdiff]
    exact Ideal.add_mem _ hPAI (Ideal.sum_mem _ fun t _ => hPtI t)
  -- Step 4: Pigeonhole on `D = 3 * m` with `Src = Fin m × Fin m × Fin m` (`m^3`) vs
  -- `Targ = (Fin 2 × Fin 6 × Fin (D + 1)) × Fin r × Fin ((4*D + 3)*N0 + 1)` (`O(m^2)`)!
  let m : ℕ := 12 * 4 * (r + 1) * (13 * N0 + 1) + 100
  let D : ℕ := 3 * m
  let Src := Fin m × Fin m × Fin m
  let Kdeg : ℕ := (4 * D + 3) * N0 + 1
  let Targ := (Fin 2 × Fin 6 × Fin (D + 1)) × Fin r × Fin Kdeg
  have hcard_lt : Fintype.card Targ < Fintype.card Src := by
    simp only [Targ, Src, Fintype.card_prod, Fintype.card_fin]
    have haux : ∀ (a b c : ℕ), 12 * 4 * (b + 1) * (13 * c + 1) < a → 3 ≤ a →
        2 * (6 * (3 * a + 1)) * (b * ((4 * (3 * a) + 3) * c + 1)) < a * (a * a) := by
      intro a b c hcoef ha3
      have hD1 : 3 * a + 1 ≤ 4 * a := by omega
      have hK : (4 * (3 * a) + 3) * c + 1 ≤ (13 * c + 1) * a := by
        have h1 : 3 * c ≤ a * c := Nat.mul_le_mul_right c ha3
        have h2 : 1 ≤ a := by omega
        linarith
      have hstep1 : 2 * (6 * (3 * a + 1)) * (b * ((4 * (3 * a) + 3) * c + 1)) ≤
          12 * (4 * a) * ((b + 1) * ((13 * c + 1) * a)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.le_succ b) hK)
      have hstep2 : 12 * (4 * a) * ((b + 1) * ((13 * c + 1) * a)) < a * (a * a) := by
        have hapos : 0 < a * a := by positivity
        calc
          12 * (4 * a) * ((b + 1) * ((13 * c + 1) * a))
            = (12 * 4 * (b + 1) * (13 * c + 1)) * (a * a) := by ring
          _ < a * (a * a) := Nat.mul_lt_mul_of_pos_right hcoef hapos
      exact lt_of_le_of_lt hstep1 hstep2
    exact haux m r N0 (Nat.lt_add_of_pos_right (by decide))
      (le_trans (by decide : 3 ≤ 100) (Nat.le_add_left 100 _))
  let expOfSrc : Src → Exp := fun ⟨i, j, k⟩ => toExp ![i.1, j.1, k.1, D - i.1 - j.1 - k.1]
  have hexpOfSrc_deg : ∀ s : Src, expOfSrc s 0 + expOfSrc s 1 + expOfSrc s 2 + expOfSrc s 3 = D := by
    rintro ⟨i, j, k⟩
    simp only [expOfSrc, toExp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three]
    have hi := i.2; have hj := j.2; have hk := k.2; omega
  have hexpOfSrc_inj : Function.Injective expOfSrc := by
    rintro ⟨i1, j1, k1⟩ ⟨i2, j2, k2⟩ h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    have h2 := congrFun (congrArg DFunLike.coe h) 2
    simp only [expOfSrc, toExp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_two] at h0 h1 h2
    exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))
  choose redOf hred_hom hred_lt hred_W hred_I using fun s : Src => hredAC D (expOfSrc s) (hexpOfSrc_deg s)
  -- For each `s : Src` and each target exponent `t : Fin 2 × Fin 6 × Fin (D + 1)`, pick its `W`-coeffs:
  let expOfTarg : Fin 2 × Fin 6 × Fin (D + 1) → Exp := fun ⟨a, c, b⟩ =>
    toExp ![a.1, b.1, c.1, D - a.1 - b.1 - c.1]
  let coordOf (s : Src) (t : Fin 2 × Fin 6 × Fin (D + 1)) : Fin r → Polynomial K :=
    Classical.choose (hred_W s (expOfTarg t))
  have hcoord_deg (s : Src) (t : Fin 2 × Fin 6 × Fin (D + 1)) (i : Fin r) :
      (coordOf s t i).natDegree ≤ (4 * D + 3) * N0 :=
    (Classical.choose_spec (hred_W s (expOfTarg t))).1 i
  have hcoord_eq (s : Src) (t : Fin 2 × Fin 6 × Fin (D + 1)) :
      polyKToLGamma g0 ^ (4 * D + 3) * (redOf s).coeff (expOfTarg t) =
        ∑ i : Fin r, polyKToLGamma (coordOf s t i) * e i :=
    (Classical.choose_spec (hred_W s (expOfTarg t))).2
  -- Build the `K`-linear map `L : (Src → K) →ₗ[K] (Targ → K)`:
  let Lmap : (Src → K) →ₗ[K] (Targ → K) :=
    { toFun := fun v ⟨t, i, degIdx⟩ => ∑ s : Src, v s * (coordOf s t i).coeff degIdx.1
      map_add' := fun v w => funext fun ⟨t, i, degIdx⟩ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun ⟨t, i, degIdx⟩ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective Lmap := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv0, hvne⟩ := hnot_inj
  let Fsh : MvPolynomial (Fin 4) K := ∑ s : Src, MvPolynomial.monomial (expOfSrc s) (v s)
  have hFsh_ne : Fsh ≠ 0 := by
    obtain ⟨s0, hs0⟩ : ∃ s0 : Src, v s0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hvne (funext hall)
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (expOfSrc s0)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mv_coeff_sum, Finset.sum_eq_single s0] at hc
    · rw [MvPolynomial.coeff_monomial] at hc; simp only [↓reduceIte] at hc; exact hs0 hc
    · intro s _ hs
      have hne : expOfSrc s ≠ expOfSrc s0 := fun h => hs (hexpOfSrc_inj h)
      rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hFsh_hom : Fsh.IsHomogeneous D :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
      MvPolynomial.isHomogeneous_monomial (v s) (by rw [exp_degree_eq]; exact hexpOfSrc_deg s)
  -- Show `∑ s, kToLGamma (v s) • redOf s = 0` (so `map kToLGamma Fsh ∈ I_sh`!):
  have hsum_red_zero : ∑ s : Src, kToLGamma (v s) • redOf s = 0 := by
    ext e'
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mv_coeff_sum]
    by_cases he' : e' 0 + e' 1 + e' 2 + e' 3 = D ∧ e' 0 < 2 ∧ e' 2 < 6
    · obtain ⟨hdeg, ha, hc⟩ := he'
      let t : Fin 2 × Fin 6 × Fin (D + 1) := (⟨e' 0, ha⟩, ⟨e' 2, hc⟩, ⟨e' 1, by omega⟩)
      have he'_eq : expOfTarg t = e' := by
        ext idx; fin_cases idx <;> simp [expOfTarg, t]; omega
      rw [← he'_eq]
      apply mul_left_cancel₀ (pow_ne_zero (4 * D + 3) hg0L_ne)
      rw [mul_zero, Finset.mul_sum]
      have h1 : ∀ s : Src, polyKToLGamma g0 ^ (4 * D + 3) * (kToLGamma (v s) • redOf s).coeff (expOfTarg t) =
          ∑ i : Fin r, polyKToLGamma (Polynomial.C (v s) * coordOf s t i) * e i := by
        intro s
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_left_comm, hcoord_eq s t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, show polyKToLGamma (Polynomial.C (v s)) = kToLGamma (v s) from polyKToLGamma.commutes (v s),
          mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.sum_mul, ← map_sum]
      have hpoly0 : ∑ s : Src, Polynomial.C (v s) * coordOf s t i = 0 := by
        ext deg
        rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        by_cases hlt : deg < Kdeg
        · have h := congrFun hv0 (t, i, ⟨deg, hlt⟩)
          exact h
        · apply Finset.sum_eq_zero; intro s _
          have hdeg_le := hcoord_deg s t i
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [hpoly0, map_zero, zero_mul]
    · apply Finset.sum_eq_zero; intro s _
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hz : (redOf s).coeff e' = 0 := by
        by_contra hne
        have hmem : e' ∈ (redOf s).support := MvPolynomial.mem_support_iff.mpr hne
        exact he' ⟨isHomogeneous_coeff_deg (hred_hom s) hne, (hred_lt s e' hmem).1, (hred_lt s e' hmem).2⟩
      rw [hz, mul_zero]
  have hFsh_mem : MvPolynomial.map kToLGamma Fsh ∈ I_sh := by
    have hmap : MvPolynomial.map kToLGamma Fsh =
        ∑ s : Src, MvPolynomial.C (kToLGamma (v s)) * (MvPolynomial.monomial (expOfSrc s) 1 - redOf s) := by
      simp only [Fsh, map_sum, MvPolynomial.map_monomial, mul_sub, ← MvPolynomial.smul_eq_C_mul,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one, Finset.sum_sub_distrib, hsum_red_zero, sub_zero]
    rw [hmap]
    exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (hred_I s)
  -- Step 5: Undo `shear1`!
  let Fraw : MvPolynomial (Fin 4) K := (shear1 K).symm Fsh
  refine ⟨D, Fraw, by omega,
    fun h0 => hFsh_ne ((shear1 K).symm.injective (h0.trans (map_zero _).symm)),
    shear1_symm_isHomogeneous hFsh_hom, ?_⟩
  rw [Ideal.mem_span_pair] at hFsh_mem ⊢
  obtain ⟨A, B, hAB⟩ := hFsh_mem
  refine ⟨(shear1 LGamma).symm A, (shear1 LGamma).symm B, ?_⟩
  have h1 := congrArg (shear1 LGamma).symm hAB
  simp only [map_add, map_mul, Q2shL, hshL, AlgEquiv.symm_apply_apply] at h1
  rw [h1]
  have h2 : MvPolynomial.map kToLGamma Fraw = (shear1 LGamma).symm (MvPolynomial.map kToLGamma Fsh) := by
    apply (shear1 LGamma).injective
    rw [AlgEquiv.apply_symm_apply, shear1_map, AlgEquiv.apply_symm_apply]
  exact h2.symm

/-- Nonzero, homogeneous, `σ`-even off-graph divisor polynomial `F_Z ∈ K[a, b, c, d]` vanishing
identically on the generic norm-contact fiber `C_η = {Q2_L = h_L = 0}`. -/
def F_Z_raw_deg : ℕ := Classical.choose exists_offGraph_poly_raw
def F_Z_raw : MvPolynomial (Fin 4) K := Classical.choose (Classical.choose_spec exists_offGraph_poly_raw)

private theorem F_Z_raw_spec :
    0 < F_Z_raw_deg ∧ F_Z_raw ≠ 0 ∧ F_Z_raw.IsHomogeneous F_Z_raw_deg ∧
    MvPolynomial.map kToLGamma F_Z_raw ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) :=
  Classical.choose_spec (Classical.choose_spec exists_offGraph_poly_raw)

/-- Symmetrized `σ`-even off-graph divisor `F_Z = F_raw * σ(F_raw)` of positive degree `2 * F_Z_raw_deg`. -/
def F_Z : MvPolynomial (Fin 4) K := F_Z_raw * CyclicGradRing.sigmaPoly K F_Z_raw
def F_Z_deg : ℕ := F_Z_raw_deg + F_Z_raw_deg

theorem F_Z_deg_pos : 0 < F_Z_deg := by
  have h := F_Z_raw_spec.1; unfold F_Z_deg; omega

theorem F_Z_ne_zero : F_Z ≠ 0 :=
  mul_ne_zero F_Z_raw_spec.2.1
    (fun h0 => F_Z_raw_spec.2.1 ((CyclicGradRing.sigmaPoly K).injective (h0.trans (map_zero _).symm)))

theorem F_Z_isHomogeneous : F_Z.IsHomogeneous F_Z_deg := by
  have hsig : (CyclicGradRing.sigmaPoly K F_Z_raw).IsHomogeneous F_Z_raw_deg := by
    rw [F_Z_raw.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    rw [sigmaPoly_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    rw [exp_degree_eq]
    exact isHomogeneous_coeff_deg F_Z_raw_spec.2.2.1 (MvPolynomial.mem_support_iff.mp hm)
  exact F_Z_raw_spec.2.2.1.mul hsig

theorem F_Z_sigma_even : CyclicGradRing.sigmaPoly K F_Z = F_Z := by
  rw [F_Z, map_mul, mul_comm]
  congr 1
  exact (CyclicGradRing.sigmaPoly K).left_inv F_Z_raw

theorem F_Z_mem_ideal_L :
    MvPolynomial.map kToLGamma F_Z ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) := by
  rw [F_Z, map_mul]
  exact Ideal.mul_mem_right _ _ F_Z_raw_spec.2.2.2

/-- Clearing denominators of the membership `F_Z ∈ (Q2_L, h_L)` down to `R₁`: there exists a nonzero
`r ∈ R₁` such that `r • F_Z ∈ (Q2_R1, h_R1)` inside `R₁[a, b, c, d]`. -/
theorem exists_r_FZ_mem_ideal_R1 :
    ∃ (r : R1) (A B : MvPolynomial (Fin 4) R1),
      r ≠ 0 ∧
      MvPolynomial.C r * MvPolynomial.map (algebraMap K R1) F_Z = A * Q2_R1 + B * h_R1 := by
  classical
  have hmem := F_Z_mem_ideal_L
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨AL, BL, hAB⟩ := hmem
  -- Express each coefficient of `AL` and `BL` in `Frac(O0Ring) = LGamma` and clear denominators in `O0Ring`:
  have hfrac : ∀ x : LGamma, ∃ (n d : O0Ring), d ≠ 0 ∧
      algebraMap O0Ring LGamma d * x = algebraMap O0Ring LGamma n := by
    intro x
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O0Ring) x
    exact ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, IsLocalization.mk'_spec' LGamma n d⟩
  let S := AL.support ∪ BL.support
  choose nA dA hdA hEqA using fun m : S => hfrac (AL.coeff m.1)
  choose nB dB hdB hEqB using fun m : S => hfrac (BL.coeff m.1)
  let dAll : O0Ring := (∏ m : S, dA m) * (∏ m : S, dB m)
  have hdAll_ne : dAll ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => hdA m)
      (Finset.prod_ne_zero_iff.mpr fun m _ => hdB m)
  let r : R1 := algebraMap O0Ring R1 dAll
  have hr_ne : r ≠ 0 := fun h0 => hdAll_ne (by
    have hL : algebraMap O0Ring LGamma dAll = 0 := by
      rw [← r1ToLGamma_algebraMap dAll, show algebraMap O0Ring R1 dAll = 0 from h0, map_zero]
    exact o0_algebraMap_injective (hL.trans (map_zero _).symm))
  let AR1 : MvPolynomial (Fin 4) R1 :=
    ∑ m : S, MvPolynomial.monomial m.1
      (algebraMap O0Ring R1 ((∏ j ∈ Finset.univ.erase m, dA j) * (∏ j : S, dB j) * nA m))
  let BR1 : MvPolynomial (Fin 4) R1 :=
    ∑ m : S, MvPolynomial.monomial m.1
      (algebraMap O0Ring R1 ((∏ j : S, dA j) * (∏ j ∈ Finset.univ.erase m, dB j) * nB m))
  refine ⟨r, AR1, BR1, hr_ne, ?_⟩
  have hmap_inj : Function.Injective (MvPolynomial.map (σ := Fin 4) r1ToLGamma) :=
    MvPolynomial.map_injective r1ToLGamma r1ToLGamma_injective
  apply hmap_inj
  have hA_eq : MvPolynomial.map r1ToLGamma AR1 = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * AL := by
    ext e
    rw [MvPolynomial.coeff_map, mv_coeff_sum, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ S
    · let e' : S := ⟨e, he⟩
      rw [Finset.sum_eq_single e']
      · rw [MvPolynomial.coeff_monomial]; simp only [e', ↓reduceIte, r1ToLGamma_algebraMap]
        have hsplit : ∏ j : S, dA j = dA e' * ∏ j ∈ Finset.univ.erase e', dA j :=
          (Finset.mul_prod_erase Finset.univ dA (Finset.mem_univ e')).symm
        simp only [dAll, hsplit, map_mul]
        calc
          algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dA j) *
              algebraMap O0Ring LGamma (∏ j : S, dB j) * algebraMap O0Ring LGamma (nA e')
            = algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dA j) *
                algebraMap O0Ring LGamma (∏ j : S, dB j) *
                (algebraMap O0Ring LGamma (dA e') * AL.coeff e) := by rw [← hEqA e']
          _ = _ := by ring
      · intro m _ hme
        have hne : m.1 ≠ e := fun h => hme (Subtype.ext h)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero (fun m _ => by
        have hne : m.1 ≠ e := fun h => he (h ▸ m.2)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]), map_zero]
      have hz : AL.coeff e = 0 := MvPolynomial.notMem_support_iff.mp (fun h => he (Finset.mem_union_left _ h))
      rw [hz, mul_zero]
  have hB_eq : MvPolynomial.map r1ToLGamma BR1 = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * BL := by
    ext e
    rw [MvPolynomial.coeff_map, mv_coeff_sum, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ S
    · let e' : S := ⟨e, he⟩
      rw [Finset.sum_eq_single e']
      · rw [MvPolynomial.coeff_monomial]; simp only [e', ↓reduceIte, r1ToLGamma_algebraMap]
        have hsplit : ∏ j : S, dB j = dB e' * ∏ j ∈ Finset.univ.erase e', dB j :=
          (Finset.mul_prod_erase Finset.univ dB (Finset.mem_univ e')).symm
        simp only [dAll, hsplit, map_mul]
        calc
          algebraMap O0Ring LGamma (∏ j : S, dA j) *
              algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dB j) * algebraMap O0Ring LGamma (nB e')
            = algebraMap O0Ring LGamma (∏ j : S, dA j) *
                algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dB j) *
                (algebraMap O0Ring LGamma (dB e') * BL.coeff e) := by rw [← hEqB e']
          _ = _ := by ring
      · intro m _ hme
        have hne : m.1 ≠ e := fun h => hme (Subtype.ext h)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero (fun m _ => by
        have hne : m.1 ≠ e := fun h => he (h ▸ m.2)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]), map_zero]
      have hz : BL.coeff e = 0 := MvPolynomial.notMem_support_iff.mp (fun h => he (Finset.mem_union_right _ h))
      rw [hz, mul_zero]
  have hQ2_map : MvPolynomial.map r1ToLGamma Q2_R1 = Q2_L := by
    rw [Q2_R1, map_polyQ2, Q2_L]
    congr 1; funext j; exact r1ToLGamma_zVarsR1 j
  have hh_map : MvPolynomial.map r1ToLGamma h_R1 = h_L := by
    rw [h_R1, map_polyCurveH, h_L]
    congr 1; funext j; exact r1ToLGamma_zVarsR1 j
  have hF_map : MvPolynomial.map r1ToLGamma (MvPolynomial.map (algebraMap K R1) F_Z) =
      MvPolynomial.map kToLGamma F_Z := by
    rw [MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ F_Z) (RingHom.ext r1ToLGamma_algebraMap_K)
  have hr_map : r1ToLGamma r = algebraMap O0Ring LGamma dAll := r1ToLGamma_algebraMap dAll
  calc
    MvPolynomial.map r1ToLGamma (MvPolynomial.C r * MvPolynomial.map (algebraMap K R1) F_Z)
      = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * MvPolynomial.map kToLGamma F_Z := by
          rw [map_mul, MvPolynomial.map_C, hr_map, hF_map]
    _ = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * (AL * Q2_L + BL * h_L) := by rw [hAB]
    _ = (MvPolynomial.C (algebraMap O0Ring LGamma dAll) * AL) * Q2_L +
        (MvPolynomial.C (algebraMap O0Ring LGamma dAll) * BL) * h_L := by ring
    _ = MvPolynomial.map r1ToLGamma (AR1 * Q2_R1 + BR1 * h_R1) := by
          rw [← hA_eq, ← hB_eq, ← hQ2_map, ← hh_map, map_add, map_mul, map_mul]

/-- The `G₆`-invariant off-graph affine open `A₀ = D_+(H_t · F_Z) ⊂ π⁻¹(U_H) ⊂ T_K`. -/
def A_0 : T_K.Opens :=
  Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (FptSymbols.genericH * F_Z))

theorem genericH_mul_F_Z_mem_TKGrad :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) (FptSymbols.genericH * F_Z) ∈ TKGrad (6 + F_Z_deg) := by
  refine ⟨genericH_isHomogeneous.mul F_Z_isHomogeneous, ?_, ?_⟩
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]

theorem isAffineOpen_A_0 : IsAffineOpen A_0 :=
  Proj.isAffineOpen_basicOpen TKGrad _ genericH_mul_F_Z_mem_TKGrad (by omega)

theorem A_0_le_basicOpen_H :
    A_0 ≤ Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH) := by
  rw [A_0, map_mul, Proj.basicOpen_mul]
  exact inf_le_left

theorem omegaTK_preimage_A_0 : omegaTK ⁻¹ᵁ A_0 = A_0 := by
  rw [omegaTK, A_0, Proj.map_preimage_basicOpen]
  congr 1
  apply CyclicGradRing.ext
  · rfl
  · exact smul_zero zeta3K
  · exact smul_zero (zeta3K ^ 2)

theorem sigmaTK_preimage_A_0 : sigmaTK ⁻¹ᵁ A_0 = A_0 := by
  rw [sigmaTK, A_0, Proj.map_preimage_basicOpen]
  congr 1
  apply CyclicGradRing.ext
  · change CyclicGradRing.sigmaPoly K (FptSymbols.genericH * F_Z) = FptSymbols.genericH * F_Z
    rw [map_mul, genericH_sigma_even, F_Z_sigma_even]
  · exact map_zero (CyclicGradRing.sigmaPoly K)
  · exact map_zero (CyclicGradRing.sigmaPoly K)

theorem genericH_ne_zero : FptSymbols.genericH ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (toExp (E44 0))) h0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have h1 : FptSymbols.genericH.coeff (toExp (E44 0)) =
      algebraMap FptSymbols.ParamPoly K (MvPolynomial.X (0 : Fin 44)) := by
    change (MvPolynomial.map (algebraMap FptSymbols.ParamPoly K) (FptMonomials.universalH ℂ)).coeff (toExp (E44 0)) = _
    rw [MvPolynomial.coeff_map, FptMonomials.universalH, mv_coeff_sum, Finset.sum_eq_single 0]
    · simp
    · intro idx _ hne
      have hne' : toExp (E44 idx) ≠ toExp (E44 0) := fun h => hne (FptMonomials.E44_injective (toExp_injective h))
      rw [MvPolynomial.coeff_monomial]; simp only [hne', ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [h1] at hc
  have hX0 : (MvPolynomial.X (0 : Fin 44) : FptSymbols.ParamPoly) = 0 :=
    IsFractionRing.injective FptSymbols.ParamPoly K (hc.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero (0 : Fin 44) hX0

theorem nonempty_A_0 : Nonempty A_0 := by
  let fBase := CyclicGradRing.ofBase (H := FptSymbols.genericH) (FptSymbols.genericH * F_Z)
  have hnt : Nontrivial (HomogeneousLocalization.Away TKGrad fBase) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have hval := congrArg HomogeneousLocalization.val h10
    rw [HomogeneousLocalization.val_one, HomogeneousLocalization.val_zero] at hval
    have hmk : algebraMap (CyclicGradRing K FptSymbols.genericH) (Localization.Away fBase) 1 =
        algebraMap (CyclicGradRing K FptSymbols.genericH) (Localization.Away fBase) 0 := by
      simpa only [map_one, map_zero] using hval
    obtain ⟨⟨c, k, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers fBase) hmk
    simp only [mul_one, mul_zero] at hc
    have hp0 := congrArg CyclicGradRing.p0 hc
    rw [← map_pow] at hp0
    change (FptSymbols.genericH * F_Z) ^ k = 0 at hp0
    exact pow_ne_zero k (mul_ne_zero genericH_ne_zero F_Z_ne_zero) hp0
  let p : (Spec (CommRingCat.of (HomogeneousLocalization.Away TKGrad fBase))) :=
    (PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt).some
  let f := Proj.awayι TKGrad fBase genericH_mul_F_Z_mem_TKGrad (by omega)
  have hmem : f p ∈ A_0 := by
    rw [A_0, ← Proj.opensRange_awayι TKGrad fBase genericH_mul_F_Z_mem_TKGrad (by omega)]
    exact ⟨p, rfl⟩
  exact ⟨⟨f p, hmem⟩⟩

end SchemesOverK

end FptNormContactMap
