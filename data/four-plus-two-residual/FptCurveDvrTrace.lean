import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# FptCurveDvrTrace: Char-0 DVR Trace Regularity, Laurent Residues & 2-Open Affine Bridge

Over an arbitrary characteristic-0 base
field `K`, establishing:
1. **Canonical field-trace pushforward on Kähler `p`-forms** `deRhamTrace K F M p` for finite
   separable extensions `M / F`, and **Char-0 DVR Trace Regularity** (`dvr_trace_deRham_regular`):
   for any char-0 DVR `R` over `K` with free `Ω^1_{R/K}` and `B` an integral closure of `R` in `M`,
   `deRhamTrace K F M p (map θ)` lies in `range (deRhamMap (R → F) p)` for every `θ ∈ Ω^p_{B/K}`.
2. **Height-1 prime intersection for UFDs & Laurent rings** (`ufd_away_trace_deRham_regular`,
   `trace_twoForm_regular_laurent`, `laurentRes`): for a char-0 DVR `O_v` over `K` with rank-1
   Kähler module `Ω^1_{O_v/K} = O_v · ds` and `A = O_v[z, z⁻¹]`, every `θ ∈ Ω^2_{B/K}` (with `B`
   integral over `A` in a finite extension `M / Frac(A)`) has regular trace in `Ω^2_{A/K}`, and
   extracting `-coeff_{-1}(Tr(θ)) · ds` yields a regular 1-form in `Ω^1_{O_v/K}` vanishing on
   forms from `O_v[z]` and `O_v[z⁻¹]`.
3. **2-Open Affine Acyclicity Bridge & Infinite-Field Linear Projection**
   (`regular_residue_of_finite_P1_cover`, `exists_disjoint_line_P3`): refining any finite-cover
   Čech 1-cocycle `ω ∈ Z¹(W, Ω²)` across a 2-open affine cover `U₀, U∞` via
   `FptCechLocal.cechAugExact_of_affine` to a unique-up-to-coboundaries overlap 2-form `θ₀∞` whose
   regular Laurent trace residue in `Ω^1_{O_v/K}` is independent of choices and agrees with the
   generic-fiber residue over `L = Frac(O_v)`; plus existence of a `K`-rational line in `ℙ³`
   disjoint from any dim `≤ 1` closed subset over `κ ⊇ K`.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u

/-! ## Part 1: Canonical Field-Trace Pushforward & Char-0 DVR Trace Regularity -/

section DeRhamTrace

variable (K F M : Type u) [CommRing K] [Field F] [Field M]
variable [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [FiniteDimensional F M] [Algebra.IsSeparable F M]

/-- Canonical `F`-linear field-trace pushforward `Tr_{M/F} : Ω^p_{M/K} →ₗ[F] Ω^p_{F/K}` for a
finite separable field extension `M / F` over `K`. -/
def deRhamTrace (p : ℕ) : deRhamModule K M p →ₗ[F] deRhamModule K F p := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  let e : M ⊗[F] deRhamModule K F p ≃ₗ[F] deRhamModule K M p :=
    (deRhamModuleBaseChange K F M p).restrictScalars F
  let trTen : M ⊗[F] deRhamModule K F p →ₗ[F] F ⊗[F] deRhamModule K F p :=
    TensorProduct.map (Algebra.trace F M) LinearMap.id
  exact (TensorProduct.lid F (deRhamModule K F p)).toLinearMap.comp
    (trTen.comp e.symm.toLinearMap)

omit [FiniteDimensional F M] in
lemma deRhamTrace_smul_map (p : ℕ) (m : M) (ω : deRhamModule K F p) :
    deRhamTrace K F M p (m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      Algebra.trace F M m • ω := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  have hbc : deRhamModuleBaseChange K F M p (m ⊗ₜ[F] ω) =
      m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω := rfl
  rw [← hbc]
  simp only [deRhamTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

lemma deRhamTrace_map (p : ℕ) (ω : deRhamModule K F p) :
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      (Module.finrank F M : F) • ω := by
  have h1 := deRhamTrace_smul_map K F M p 1 ω
  have htr : Algebra.trace F M 1 = (Module.finrank F M : F) := by
    have h := Algebra.trace_algebraMap (R := F) (S := M) (1 : F)
    simpa [map_one, nsmul_eq_mul, mul_one] using h
  rw [one_smul, htr] at h1
  exact h1

/-- Coordinate functional `Ω^p_{M/K} →ₗ[M] M` induced by a coordinate of an `F`-basis of
`Ω^p_{F/K}` via the étale base change `M ⊗[F] Ω^p_{F/K} ≃ₗ[M] Ω^p_{M/K}`. -/
def deRhamCoordBaseChange {ι : Type*} (p : ℕ) (bF : Module.Basis ι F (deRhamModule K F p))
    (i : ι) : deRhamModule K M p →ₗ[M] M := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  let e := deRhamModuleBaseChange K F M p
  exact ((Algebra.linearMap F M).liftBaseChange M).comp
    (((bF.coord i).baseChange M).comp e.symm.toLinearMap)

omit [FiniteDimensional F M] in
lemma deRhamCoordBaseChange_smul_map {ι : Type*} (p : ℕ)
    (bF : Module.Basis ι F (deRhamModule K F p)) (i : ι) (m : M) (ω : deRhamModule K F p) :
    deRhamCoordBaseChange K F M p bF i (m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      m * algebraMap F M (bF.coord i ω) := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  have hbc : deRhamModuleBaseChange K F M p (m ⊗ₜ[F] ω) =
      m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω := rfl
  rw [← hbc]
  simp only [deRhamCoordBaseChange, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
    Algebra.linearMap_apply, smul_eq_mul]

omit [FiniteDimensional F M] in
lemma coord_deRhamTrace_eq_trace_coord {ι : Type*} (p : ℕ)
    (bF : Module.Basis ι F (deRhamModule K F p)) (i : ι) (ω : deRhamModule K M p) :
    bF.coord i (deRhamTrace K F M p ω) =
      Algebra.trace F M (deRhamCoordBaseChange K F M p bF i ω) := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F M p).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul m η =>
    change bF.coord i (deRhamTrace K F M p (m • deRhamMap (IsScalarTower.toAlgHom K F M) p η)) =
      Algebra.trace F M (deRhamCoordBaseChange K F M p bF i
        (m • deRhamMap (IsScalarTower.toAlgHom K F M) p η))
    rw [deRhamTrace_smul_map, deRhamCoordBaseChange_smul_map, map_smul, smul_eq_mul,
      mul_comm m, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end DeRhamTrace

section DvrRegularityHelpers

/-- Helper: every element of `p • span T (range g)` is a `T`-linear combination of `g` with
coefficients in `p`. -/
private lemma mem_ideal_smul_span_range {T Q : Type*} [CommRing T] [AddCommGroup Q] [Module T Q]
    {m : ℕ} (g : Fin m → Q) (p : Ideal T) {y : Q}
    (hy : y ∈ p • Submodule.span T (Set.range g)) :
    ∃ r : Fin m → T, (∀ j, r j ∈ p) ∧ y = ∑ j : Fin m, r j • g j := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro a ha x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun j => a * c j, fun j => p.mul_mem_right (c j) ha, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => (mul_smul a (c j) (g j)).symm
  · intro x₁ x₂ ⟨r₁, hr₁, hx₁⟩ ⟨r₂, hr₂, hx₂⟩
    refine ⟨fun j => r₁ j + r₂ j, fun j => p.add_mem (hr₁ j) (hr₂ j), ?_⟩
    simp only [hx₁, hx₂, add_smul, Finset.sum_add_distrib]

/-- Determinant / Cramer trick (Nakayama without localizing): if `Q` is a finitely generated
`T`-module, `p` is a prime ideal of `T`, and `u ∉ p` satisfies `u • Q ⊆ p • Q`, then there exists
`w ∉ p` annihilating `Q`. -/
private lemma exists_annihilator_notMem_of_smul_le {T Q : Type*} [CommRing T]
    [AddCommGroup Q] [Module T Q] [Module.Finite T Q]
    (p : Ideal T) [p.IsPrime] {u : T} (hu : u ∉ p)
    (hsub : ∀ q : Q, u • q ∈ p • (⊤ : Submodule T Q)) :
    ∃ w : T, w ∉ p ∧ ∀ q : Q, w • q = 0 := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite T Q›.fg_top
  let m : ℕ := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  let g : Fin m → Q := fun i => (e i).1
  have hspan : Submodule.span T (Set.range g) = ⊤ := by
    rw [← hs]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hrow : ∀ i : Fin m, ∃ r : Fin m → T,
      (∀ j, r j ∈ p) ∧ u • g i = ∑ j : Fin m, r j • g j := fun i =>
    mem_ideal_smul_span_range g p (by rw [hspan]; exact hsub (g i))
  choose Rmat hRmem hReq using hrow
  let A : Matrix (Fin m) (Fin m) T := Matrix.scalar (Fin m) u - Matrix.of Rmat
  refine ⟨A.det, ?_, ?_⟩
  · -- Show `A.det ∉ p` by reducing modulo `p`
    intro hdet
    have hmk : Ideal.Quotient.mk p A.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdet
    rw [RingHom.map_det] at hmk
    change (A.map (Ideal.Quotient.mk p)).det = 0 at hmk
    have hmapA : A.map (Ideal.Quotient.mk p) =
        Matrix.scalar (Fin m) (Ideal.Quotient.mk p u) := by
      ext i j
      simp only [Matrix.map_apply, A, Matrix.sub_apply, Matrix.of_apply, map_sub,
        Matrix.scalar_apply, Matrix.diagonal_apply]
      have h0 : Ideal.Quotient.mk p (Rmat i j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hRmem i j)
      rw [h0, sub_zero]
      split_ifs <;> simp
    rw [hmapA, Matrix.scalar_apply, Matrix.det_diagonal] at hmk
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmk
    have hu0 : Ideal.Quotient.mk p u ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_ne_zero m hu0 hmk
  · -- Show `A.det • q = 0` for all `q : Q` via `adjugate_mul`
    have hAg : ∀ i : Fin m, ∑ j : Fin m, A i j • g j = 0 := by
      intro i
      simp only [A, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply,
        sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact sub_eq_zero.mpr (hReq i)
    have hdetg : ∀ k : Fin m, A.det • g k = 0 := by
      intro k
      have hsum : ∑ i : Fin m, A.adjugate k i • (∑ j : Fin m, A i j • g j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hAg i, smul_zero]
      have hswap :
          ∑ i : Fin m, A.adjugate k i • (∑ j : Fin m, A i j • g j) =
          ∑ j : Fin m, (A.adjugate * A) k j • g j := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Finset.sum_smul]
      rw [hswap, Matrix.adjugate_mul] at hsum
      simpa [Matrix.smul_apply, Matrix.one_apply, ite_smul] using hsum
    intro q
    have hq : q ∈ Submodule.span T (Set.range g) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hq
    obtain ⟨c, rfl⟩ := hq
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, hdetg k, smul_zero]

/-- First-order Taylor expansion for polynomials modulo the square of an ideal:
`P(a + t) - (P(a) + t * P'(a)) ∈ q ^ 2` whenever `t ∈ q`. -/
private lemma aeval_add_sub_mem_sq {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (q : Ideal B) (P : R[X]) (a : B) {t : B} (ht : t ∈ q) :
    Polynomial.aeval (a + t) P -
      (Polynomial.aeval a P + t * Polynomial.aeval a (Polynomial.derivative P)) ∈ q ^ 2 := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    have heq :
        Polynomial.aeval (a + t) (P₁ + P₂) -
          (Polynomial.aeval a (P₁ + P₂) + t * Polynomial.aeval a (Polynomial.derivative (P₁ + P₂))) =
        (Polynomial.aeval (a + t) P₁ -
          (Polynomial.aeval a P₁ + t * Polynomial.aeval a (Polynomial.derivative P₁))) +
        (Polynomial.aeval (a + t) P₂ -
          (Polynomial.aeval a P₂ + t * Polynomial.aeval a (Polynomial.derivative P₂))) := by
      simp only [map_add, mul_add]
      ring
    rw [heq]
    exact (q ^ 2).add_mem h₁ h₂
  | monomial n r =>
    have hpow : ∀ k : ℕ, (a + t) ^ k - (a ^ k + (k : B) * a ^ (k - 1) * t) ∈ q ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have h1 : (a + t) ^ (m + 1 + 1) -
              (a ^ (m + 1 + 1) + ((m + 1 + 1 : ℕ) : B) * a ^ (m + 1 + 1 - 1) * t) =
              (a + t) * ((a + t) ^ (m + 1) - (a ^ (m + 1) + ((m + 1 : ℕ) : B) * a ^ (m + 1 - 1) * t)) +
              (((m + 1 : ℕ) : B) * a ^ m) * (t * t) := by
            simp only [Nat.add_sub_cancel]
            push_cast
            ring
          rw [h1]
          refine (q ^ 2).add_mem ((q ^ 2).mul_mem_left _ ih) ?_
          rw [pow_two]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ht ht)
    have hmon :
        Polynomial.aeval (a + t) (Polynomial.monomial n r) -
          (Polynomial.aeval a (Polynomial.monomial n r) +
            t * Polynomial.aeval a (Polynomial.derivative (Polynomial.monomial n r))) =
        algebraMap R B r * ((a + t) ^ n - (a ^ n + (n : B) * a ^ (n - 1) * t)) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
          Nat.add_sub_cancel, map_mul, map_natCast]
        ring
    rw [hmon]
    exact (q ^ 2).mul_mem_left _ (hpow n)

/-- Ideal equality from `Associated` (since `⊤` is the unique unit in `Ideal B`). -/
private lemma ideal_eq_of_associated {B : Type*} [CommRing B] {I J : Ideal B}
    (h : Associated I J) : I = J := by
  obtain ⟨u, rfl⟩ := h
  rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top]

/-- Lift a monic polynomial along a surjective ring hom to a monic polynomial. -/
private lemma exists_monic_lift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (p : S[X]) (hp : p.Monic) :
    ∃ P : R[X], P.Monic ∧ P.map f = p := by
  classical
  have hpre : ∀ k : ℕ, ∃ r : R, f r = p.coeff k := fun k => hf (p.coeff k)
  choose c hc using hpre
  let P : R[X] := Polynomial.X ^ p.natDegree +
    ∑ k ∈ Finset.range p.natDegree, Polynomial.monomial k (c k)
  have hcoeff_sum : ∀ m : ℕ,
      (∑ k ∈ Finset.range p.natDegree, Polynomial.monomial k (c k)).coeff m =
        if m < p.natDegree then c m else 0 := by
    intro m
    change Polynomial.lcoeff R m (∑ k ∈ Finset.range p.natDegree, Polynomial.monomial k (c k)) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hm : m < p.natDegree
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm.symm]
      · intro h; exact (h (Finset.mem_range.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ m := fun h => hm (h ▸ Finset.mem_range.mp hb)
      simp [hne]
  have hcoeff_top : P.coeff p.natDegree = 1 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum]
    simp
  have hcoeff_gt : ∀ k : ℕ, p.natDegree < k → P.coeff k = 0 := by
    intro k hk
    have h1 : k ≠ p.natDegree := ne_of_gt hk
    have h2 : ¬ k < p.natDegree := not_lt.mpr (le_of_lt hk)
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum, h1, h2]
    simp
  have hnatDeg : P.natDegree = p.natDegree := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hcoeff_gt
    · by_cases htriv : Subsingleton R
      · have htrivS : Subsingleton S := hf.subsingleton
        have hp0 : p = 0 := Subsingleton.elim p 0
        rw [hp0, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp htriv
        exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero)
  refine ⟨P, ?_, ?_⟩
  · rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hnatDeg, hcoeff_top]
  · ext k
    simp only [P, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum,
      map_add]
    by_cases hlt : k < p.natDegree
    · have hne : k ≠ p.natDegree := ne_of_lt hlt
      simp [hne, hlt, hc k]
    · by_cases heq : k = p.natDegree
      · subst heq; simp [hp.coeff_natDegree]
      · have hgt : p.natDegree < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        simp [hlt, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- **Local Monogenicity over a Char-0 DVR:** For a char-0 DVR `R` over `K`, finite extension
`M / F` (`F = Frac R`), integral closure `B` of `R` in `M`, and any maximal ideal `q` of `B`,
there exists `a ∈ B` such that `F[a] = M` and `conductor R a ⊄ q`. -/
private lemma exists_conductor_notMem
    {K R F M B : Type u} [Field K] [CharZero K]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Field M] [CommRing B]
    [Algebra K R] [Algebra K F] [Algebra K M] [Algebra K B]
    [Algebra R F] [Algebra F M] [Algebra R M] [Algebra R B] [Algebra B M]
    [IsScalarTower K R F] [IsScalarTower K F M] [IsScalarTower K R M] [IsScalarTower R F M]
    [IsScalarTower K R B] [IsScalarTower K B M] [IsScalarTower R B M]
    [IsFractionRing R F] [FiniteDimensional F M] [IsIntegralClosure B R M]
    (q : Ideal B) [q.IsMaximal] :
    ∃ (a s : B), s ∈ conductor R a ∧ s ∉ q ∧
      Algebra.adjoin F ({algebraMap B M a} : Set M) = ⊤ := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : IsDomain B :=
    (IsIntegralClosure.equiv R B M (integralClosure R M)).toMulEquiv.isDomain (integralClosure R M)
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R F M B
  have : IsFractionRing B M := IsIntegralClosure.isFractionRing_of_finite_extension R F M B
  have : Module.Finite R B := IsIntegralClosure.finite R F M B
  have : Algebra.IsIntegral R B := IsIntegralClosure.isIntegral_algebra R M
  have : Module.IsTorsionFree R M := Module.IsTorsionFree.trans_faithfulSMul R F M
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R M
  -- Every maximal ideal of `B` is nonzero and lies over `m = maximalIdeal R`.
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hm_eq : ∀ (q' : Ideal B), q'.IsMaximal → q'.under R = m := by
    intro q' hq'
    have hmax : (q'.under R).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R B)
        (Algebra.isIntegral_def.mp inferInstance) q'
    exact IsLocalRing.eq_maximalIdeal hmax
  have hq_under : q.under R = m := hm_eq q inferInstance
  have : q.LiesOver m := ⟨hq_under.symm⟩
  -- Residue fields `R ⧸ m → B ⧸ q` form a finite separable extension in char 0.
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : Field (B ⧸ q) := Ideal.Quotient.field q
  let : Algebra (R ⧸ m) (B ⧸ q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hq_under.symm)
  have : IsScalarTower R (R ⧸ m) (B ⧸ q) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra K (R ⧸ m) := ((Ideal.Quotient.mk m).comp (algebraMap K R)).toAlgebra
  have : CharZero (R ⧸ m) :=
    charZero_of_injective_algebraMap (algebraMap K (R ⧸ m)).injective
  have : Module.Finite (R ⧸ m) (B ⧸ q) := Module.Finite.of_restrictScalars_finite R (R ⧸ m) (B ⧸ q)
  have : Algebra.IsSeparable (R ⧸ m) (B ⧸ q) := inferInstance
  -- Pick a primitive element `ā₀` of `(B ⧸ q) / (R ⧸ m)` and lift its minimal polynomial to `P ∈ R[X]`.
  let pb := Field.powerBasisOfFiniteOfSeparable (R ⧸ m) (B ⧸ q)
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective pb.gen
  let Pbar : (R ⧸ m)[X] := minpoly (R ⧸ m) pb.gen
  obtain ⟨P, hPmonic, hPmap⟩ := exists_monic_lift (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
    Pbar (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen))
  -- Check `aeval a₀ P ∈ q` and `aeval a₀ P' ∉ q`.
  have hmk_aeval : ∀ (b : B) (Q : R[X]),
      Ideal.Quotient.mk q (Polynomial.aeval b Q) =
        Polynomial.aeval (Ideal.Quotient.mk q b) (Q.map (Ideal.Quotient.mk m)) := by
    intro b Q
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
  have hPa₀_mem : Polynomial.aeval a₀ P ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_aeval, ha₀, hPmap]
    exact minpoly.aeval (R ⧸ m) pb.gen
  have hP'a₀_notMem : Polynomial.aeval a₀ (Polynomial.derivative P) ∉ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_aeval, ha₀, ← Polynomial.derivative_map, hPmap]
    exact (Algebra.IsSeparable.isSeparable (R ⧸ m) pb.gen).aeval_derivative_ne_zero
      (minpoly.aeval (R ⧸ m) pb.gen)
  -- Check `q ≠ ⊥` (since `R` is a DVR, its uniformizer maps to a nonzero element of `q`).
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ_mem_m : ϖ ∈ m := (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hϖ_ne : algebraMap R B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr hϖ.ne_zero
  have hq_ne_bot : q ≠ ⊥ := by
    intro hbot
    have hmem : algebraMap R B ϖ ∈ q := by
      have : ϖ ∈ q.under R := by rw [hq_under]; exact hϖ_mem_m
      exact this
    rw [hbot, Ideal.mem_bot] at hmem
    exact hϖ_ne hmem
  -- Adjust `a₀` to `a₁` with `a₁ ≡ a₀ (mod q)` and `aeval a₁ P ∈ q \ q^2`.
  have ha₁_ex : ∃ a₁ : B, Ideal.Quotient.mk q a₁ = pb.gen ∧
      Polynomial.aeval a₁ P ∈ q ∧ Polynomial.aeval a₁ P ∉ q ^ 2 := by
    by_cases hsq : Polynomial.aeval a₀ P ∈ q ^ 2
    · -- Pick `t ∈ q \ q^2` (exists since `q ^ 2 < q` in a Dedekind domain).
      have hlt : q ^ 2 < q := by
        refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq => ?_
        have h1 : q * q = q * ⊤ := by rw [← pow_two, heq, Ideal.mul_top]
        have hqtop : q = ⊤ := mul_left_cancel₀ hq_ne_bot h1
        exact Ideal.IsMaximal.ne_top inferInstance hqtop
      obtain ⟨t, htq, htnsq⟩ := IsConcreteLE.exists_of_lt hlt
      refine ⟨a₀ + t, ?_, ?_, ?_⟩
      · rw [map_add, ha₀, Ideal.Quotient.eq_zero_iff_mem.mpr htq, add_zero]
      · have hdiff := aeval_add_sub_mem_sq q P a₀ htq
        have h1 := Ideal.pow_le_self (show 2 ≠ 0 by norm_num) hdiff
        have h2 := q.add_mem h1 (q.add_mem hPa₀_mem
          (q.mul_mem_right (Polynomial.aeval a₀ (Polynomial.derivative P)) htq))
        simpa [sub_add_cancel] using h2
      · intro hmem
        have hdiff := aeval_add_sub_mem_sq q P a₀ htq
        have hprod : t * Polynomial.aeval a₀ (Polynomial.derivative P) ∈ q ^ 2 := by
          have h1 := (q ^ 2).sub_mem ((q ^ 2).sub_mem hmem hdiff) hsq
          simpa using h1
        -- `q^2 ∣ span {t} * span {P'(a₀)}` and `q` is coprime to `span {P'(a₀)}`
        have hcop : IsCoprime q (Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)}) := by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_contra hne
          have hqeq : q = q ⊔ Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)} :=
            (inferInstance : q.IsMaximal).eq_of_le hne le_sup_left
          exact hP'a₀_notMem (hqeq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
        have hcop2 : IsCoprime (q ^ 2) (Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)}) :=
          hcop.pow_left
        have hdvd : q ^ 2 ∣ Ideal.span {t} * Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)} := by
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
          exact hprod
        have hdvd_t : q ^ 2 ∣ Ideal.span {t} := hcop2.dvd_of_dvd_mul_right hdvd
        exact htnsq ((Ideal.span_singleton_le_iff_mem (q ^ 2)).mp (Ideal.dvd_iff_le.mp hdvd_t))
    · exact ⟨a₀, ha₀, hPa₀_mem, hsq⟩
  obtain ⟨a₁, ha₁_mk, hPa₁_q, hPa₁_nsq⟩ := ha₁_ex
  -- Collect all other maximal ideals of `B`: they are prime factors of `I_ϖ := span {algebraMap R B ϖ}`.
  let Iϖ : Ideal B := Ideal.span {algebraMap R B ϖ}
  have hIϖ_ne : Iϖ ≠ ⊥ := by
    intro hbot
    exact hϖ_ne ((Ideal.span_singleton_eq_bot).mp hbot)
  let Smax : Finset (Ideal B) := (UniqueFactorizationMonoid.normalizedFactors Iϖ).toFinset
  have hmem_Smax : ∀ (q' : Ideal B), q'.IsMaximal → q' ∈ Smax := by
    intro q' hq'
    have hle : Iϖ ≤ q' := by
      rw [Ideal.span_singleton_le_iff_mem]
      have : ϖ ∈ q'.under R := by rw [hm_eq q' hq']; exact hϖ_mem_m
      exact this
    have hdvd : q' ∣ Iϖ := Ideal.dvd_iff_le.mpr hle
    have hq'_ne : q' ≠ ⊥ := by
      intro hbot
      have : Iϖ ≤ ⊥ := hbot ▸ hle
      exact hIϖ_ne (le_bot_iff.mp this)
    have hq'_prime : Prime q' := (Ideal.prime_iff_isPrime hq'_ne).mpr hq'.isPrime
    obtain ⟨p', hp'mem, hp'assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hIϖ_ne hq'_prime.irreducible hdvd
    have heq : p' = q' := (ideal_eq_of_associated hp'assoc).symm
    subst heq
    exact Multiset.mem_toFinset.mpr hp'mem
  -- Every element of `S' := Smax.erase q` is a prime (hence maximal) ideal `≠ q`.
  let S' : Finset (Ideal B) := Smax.erase q
  let J : Ideal B := ∏ q' ∈ S', q'
  have hJ_cop : IsCoprime (q ^ 2) J := by
    refine IsCoprime.pow_left (IsCoprime.prod_right fun q' hq' => ?_)
    have hq'_ne_q : q' ≠ q := (Finset.mem_erase.mp hq').1
    have hq'_fac : q' ∈ UniqueFactorizationMonoid.normalizedFactors Iϖ :=
      Multiset.mem_toFinset.mp (Finset.mem_erase.mp hq').2
    have hq'_prime : Prime q' :=
      UniqueFactorizationMonoid.prime_of_normalized_factor q' hq'_fac
    have hq'_max : q'.IsMaximal :=
      ((Ideal.prime_iff_isPrime hq'_prime.ne_zero).mp hq'_prime).isMaximal hq'_prime.ne_zero
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne inferInstance hq'_max hq'_ne_q.symm
  -- Pick `c ∈ {0, 1} ⊆ R` with `mk q a₁ ≠ mk q (algebraMap R B c)`.
  let c : R := if Ideal.Quotient.mk q a₁ = 0 then 1 else 0
  have hc_ne : a₁ - algebraMap R B c ∉ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← ne_eq, sub_ne_zero]
    dsimp only [c]
    split_ifs with h0
    · rw [h0, map_one, map_one]; exact zero_ne_one
    · rw [map_zero, map_zero]; exact h0
  -- CRT using `x + y = 1` with `x ∈ q^2`, `y ∈ J`: set `a = y * a₁ + x * c`.
  rw [Ideal.isCoprime_iff_exists] at hJ_cop
  obtain ⟨x, hx, y, hy, hxy⟩ := hJ_cop
  let a : B := y * a₁ + x * algebraMap R B c
  have ha_sub_a₁ : a - a₁ ∈ q ^ 2 := by
    have heq : a - a₁ = x * (algebraMap R B c - a₁) := by
      calc a - a₁ = y * a₁ + x * algebraMap R B c - (x + y) * a₁ := by rw [hxy, one_mul]
        _ = x * (algebraMap R B c - a₁) := by ring
    rw [heq]
    exact (q ^ 2).mul_mem_right _ hx
  have ha_sub_c : a - algebraMap R B c ∈ J := by
    have heq : a - algebraMap R B c = y * (a₁ - algebraMap R B c) := by
      calc a - algebraMap R B c = y * a₁ + x * algebraMap R B c - (x + y) * algebraMap R B c := by
            rw [hxy, one_mul]
        _ = y * (a₁ - algebraMap R B c) := by ring
    rw [heq]
    exact J.mul_mem_right _ hy
  have ha_mk : Ideal.Quotient.mk q a = pb.gen := by
    have hq_sub : a - a₁ ∈ q := Ideal.pow_le_self (show 2 ≠ 0 by norm_num) ha_sub_a₁
    rw [← ha₁_mk]
    exact sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hq_sub)
  have hPa_sub : Polynomial.aeval a P - Polynomial.aeval a₁ P ∈ q ^ 2 := by
    have h1 := aeval_add_sub_mem_sq q P a₁ (Ideal.pow_le_self (show 2 ≠ 0 by norm_num) ha_sub_a₁)
    rw [add_sub_cancel] at h1
    have h2 : (a - a₁) * Polynomial.aeval a₁ (Polynomial.derivative P) ∈ q ^ 2 :=
      (q ^ 2).mul_mem_right _ ha_sub_a₁
    have h3 := (q ^ 2).add_mem h1 h2
    simpa [sub_add_eq_sub_sub, add_sub_cancel_right] using h3
  have hPa_q : Polynomial.aeval a P ∈ q := by
    have h1 := q.add_mem (Ideal.pow_le_self (show 2 ≠ 0 by norm_num) hPa_sub) hPa₁_q
    simpa [sub_add_cancel] using h1
  have hPa_nsq : Polynomial.aeval a P ∉ q ^ 2 := fun hmem =>
    hPa₁_nsq (by simpa using (q ^ 2).sub_mem hmem hPa_sub)
  have hPa_ne : Polynomial.aeval a P ≠ 0 := fun h0 =>
    hPa_nsq (by rw [h0]; exact (q ^ 2).zero_mem)
  -- `v := a - c` lies outside `q` and inside every other maximal ideal `q' ≠ q`.
  let v : B := a - algebraMap R B c
  have hv_notMem_q : v ∉ q := fun hvq =>
    hc_ne (by
      have h1 := q.sub_mem hvq (Ideal.pow_le_self (show 2 ≠ 0 by norm_num) ha_sub_a₁)
      simpa [v] using h1)
  have hv_mem_other : ∀ (q' : Ideal B), q'.IsMaximal → q' ≠ q → v ∈ q' := by
    intro q' hq' hne
    have hmemS' : q' ∈ S' := Finset.mem_erase.mpr ⟨hne, hmem_Smax q' hq'⟩
    have hJle : J ≤ q' := Ideal.prod_le_inf.trans (Finset.inf_le hmemS')
    exact hJle ha_sub_c
  -- Factor `Ideal.span {aeval a P} = q * K_id` with `¬ q ∣ K_id`, so `v ^ N ∈ K_id`.
  let IP : Ideal B := Ideal.span {Polynomial.aeval a P}
  have hIP_ne : IP ≠ ⊥ := fun hbot => hPa_ne (Ideal.span_singleton_eq_bot.mp hbot)
  have hq_dvd_IP : q ∣ IP := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem q |>.mpr hPa_q)
  obtain ⟨Kid, hKid⟩ := hq_dvd_IP
  have hKid_ne : Kid ≠ ⊥ := fun h0 => hIP_ne (by rw [hKid, h0, Ideal.mul_bot])
  have hq_not_dvd_Kid : ¬ (q ∣ Kid) := by
    intro hqK
    have hq2 : q ^ 2 ∣ IP := by
      rw [hKid, pow_two]
      exact mul_dvd_mul_left q hqK
    exact hPa_nsq ((Ideal.span_singleton_le_iff_mem (q ^ 2)).mp (Ideal.dvd_iff_le.mp hq2))
  let facK : Multiset (Ideal B) := UniqueFactorizationMonoid.normalizedFactors Kid
  have hfacK_prod : facK.prod = Kid :=
    ideal_eq_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hKid_ne)
  have hv_pow_Kid : v ^ facK.card ∈ Kid := by
    rw [← hfacK_prod]
    have hprod_mem : ∀ (M : Multiset (Ideal B)), (∀ q' ∈ M, v ∈ q') → v ^ M.card ∈ M.prod := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons q' M' ih =>
        rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
        exact Ideal.mul_mem_mul (hM q' (Multiset.mem_cons_self _ _))
          (ih fun r hr => hM r (Multiset.mem_cons_of_mem hr))
    refine hprod_mem facK fun q' hq' => ?_
    have hq'_prime : Prime q' := UniqueFactorizationMonoid.prime_of_normalized_factor q' hq'
    have hq'_max : q'.IsMaximal :=
      ((Ideal.prime_iff_isPrime hq'_prime.ne_zero).mp hq'_prime).isMaximal hq'_prime.ne_zero
    have hq'_ne : q' ≠ q := by
      intro heq
      subst heq
      exact hq_not_dvd_Kid (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq')
    exact hv_mem_other q' hq'_max hq'_ne
  -- Now apply the Cramer trick to `Q := B ⧸ T.toSubmodule` over `T := Algebra.adjoin R {a}`!
  let T : Subalgebra R B := Algebra.adjoin R ({a} : Set B)
  let pT : Ideal T := q.comap T.val.toRingHom
  have hpT_prime : pT.IsPrime := Ideal.IsPrime.comap T.val.toRingHom
  let vT : T := ⟨v, T.sub_mem (Algebra.subset_adjoin (Set.mem_singleton a)) (T.algebraMap_mem c)⟩
  let uT : T := vT ^ facK.card
  have huT_notMem : uT ∉ pT := by
    have hvT_notMem : vT ∉ pT := hv_notMem_q
    exact fun hu => hvT_notMem (hpT_prime.mem_of_pow_mem facK.card hu)
  have hPa_mem_T : Polynomial.aeval a P ∈ T := by
    rw [Polynomial.aeval_eq_sum_range]
    refine T.sum_mem fun k _ => ?_
    rw [Algebra.smul_def]
    exact T.mul_mem (T.algebraMap_mem _) (T.pow_mem (Algebra.subset_adjoin (Set.mem_singleton a)) k)
  let PaT : T := ⟨Polynomial.aeval a P, hPa_mem_T⟩
  have hPaT_mem : PaT ∈ pT := hPa_q
  -- View `B` as a finite `T`-module and let `Q := B ⧸ T.toSubmodule`.
  let Tsub : Submodule T B :=
    { carrier := (T : Set B)
      add_mem' := T.add_mem
      zero_mem' := T.zero_mem
      smul_mem' := fun t _ hx => T.mul_mem t.2 hx }
  let Q := B ⧸ Tsub
  have : Module.Finite T B := Module.Finite.of_restrictScalars_finite R T B
  have : Module.Finite T Q := Module.Finite.of_surjective (Submodule.mkQ Tsub)
    (Submodule.mkQ_surjective Tsub)
  -- Show `∀ x : Q, uT • x ∈ pT • ⊤`.
  have hsmul_le : ∀ x : Q, uT • x ∈ pT • (⊤ : Submodule T Q) := by
    intro x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective Tsub x
    -- Since `B / q = (R / m)[ā]`, find `t ∈ T` with `b - t ∈ q`.
    have hsurj : Ideal.Quotient.mk q b ∈ Algebra.adjoin (R ⧸ m) ({pb.gen} : Set (B ⧸ q)) := by
      rw [pb.adjoin_gen_eq_top]; trivial
    have hex_t : ∃ t : T, b - (t : B) ∈ q := by
      refine Algebra.adjoin_induction (p := fun y _ => ∃ t : T, Ideal.Quotient.mk q (t : B) = y)
        ?_ ?_ ?_ ?_ hsurj |> fun ⟨t, ht⟩ => ⟨t, ?_⟩
      · rintro _ rfl
        exact ⟨⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩, ha_mk⟩
      · intro rbar
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        exact ⟨⟨algebraMap R B r, T.algebraMap_mem r⟩, rfl⟩
      · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact ⟨t₁ + t₂, by simp [ht₁, ht₂]⟩
      · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact ⟨t₁ * t₂, by simp [ht₁, ht₂]⟩
      · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ht, sub_self]
    obtain ⟨t, hbt⟩ := hex_t
    -- `uT * (b - t) ∈ v^N * q ⊆ Kid * q = IP = span {PaT}`!
    have hprod : (uT : B) * (b - (t : B)) ∈ IP := by
      rw [hKid, mul_comm]
      exact Ideal.mul_mem_mul hv_pow_Kid hbt
    rw [Ideal.mem_span_singleton] at hprod
    obtain ⟨z, hz⟩ := hprod
    have hmk_eq : uT • Submodule.mkQ Tsub b = PaT • Submodule.mkQ Tsub z := by
      have h1 : uT • Submodule.mkQ Tsub b = Submodule.mkQ Tsub ((uT : B) * (b - (t : B))) := by
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change (uT : B) * b - (uT : B) * (b - (t : B)) ∈ (T : Set B)
        have : (uT : B) * b - (uT : B) * (b - (t : B)) = (uT : B) * (t : B) := by ring
        rw [this]
        exact T.mul_mem uT.2 t.2
      rw [h1, hz, ← map_smul]
      rfl
    rw [hmk_eq]
    exact Submodule.smul_mem_smul hPaT_mem Submodule.mem_top
  obtain ⟨wT, hwT_notMem, hwT_ann⟩ := exists_annihilator_notMem_of_smul_le pT huT_notMem hsmul_le
  refine ⟨a, (wT : B), ?_, hwT_notMem, ?_⟩
  · rw [mem_conductor_iff]
    intro b
    have h0 := hwT_ann (Submodule.mkQ Tsub b)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  · -- From `s ∈ conductor R a` and `s ≠ 0`, prove `Algebra.adjoin F {algebraMap B M a} = ⊤`!
    have hw_ne : (wT : B) ≠ 0 := fun h0 => hwT_notMem (by change (wT : B) ∈ q; rw [h0]; exact q.zero_mem)
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨b₁, b₂⟩, hb₂⟩ := IsLocalization.surj B⁰ z
    have hb₂_ne : (b₂ : B) ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    have hwb₁ : (wT : B) * b₁ ∈ Algebra.adjoin R ({a} : Set B) := by
      have h0 := hwT_ann (Submodule.mkQ Tsub b₁)
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    have hwb₂ : (wT : B) * (b₂ : B) ∈ Algebra.adjoin R ({a} : Set B) := by
      have h0 := hwT_ann (Submodule.mkQ Tsub (b₂ : B))
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    let A_F : Subalgebra F M := Algebra.adjoin F ({algebraMap B M a} : Set M)
    have hmem_F : ∀ b : B, b ∈ Algebra.adjoin R ({a} : Set B) → algebraMap B M b ∈ A_F := by
      intro b hb
      refine Algebra.adjoin_induction (p := fun y _ => algebraMap B M y ∈ A_F) ?_ ?_ ?_ ?_ hb
      · rintro _ rfl; exact Algebra.subset_adjoin (Set.mem_singleton _)
      · intro r
        rw [← IsScalarTower.algebraMap_apply R B M, IsScalarTower.algebraMap_apply R F M]
        exact A_F.algebraMap_mem _
      · intro u₁ u₂ _ _ h1 h2
        have hadd : algebraMap B M (u₁ + u₂) = algebraMap B M u₁ + algebraMap B M u₂ := map_add _ _ _
        rw [hadd]; exact A_F.add_mem h1 h2
      · intro u₁ u₂ _ _ h1 h2
        have hmul : algebraMap B M (u₁ * u₂) = algebraMap B M u₁ * algebraMap B M u₂ := map_mul _ _ _
        rw [hmul]; exact A_F.mul_mem h1 h2
    have hnum : algebraMap B M ((wT : B) * b₁) ∈ A_F := hmem_F _ hwb₁
    have hden : algebraMap B M ((wT : B) * (b₂ : B)) ∈ A_F := hmem_F _ hwb₂
    have hden_ne : algebraMap B M ((wT : B) * (b₂ : B)) ≠ 0 :=
      (map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective B R M)).mpr
        (mul_ne_zero hw_ne hb₂_ne)
    -- `A_F` is finite-dimensional over `F`, hence closed under inverses!
    have : FiniteDimensional F A_F := inferInstance
    have hfield : IsField A_F :=
      (Algebra.IsIntegral.isField_iff_isField (R := F) (S := A_F)
        (algebraMap F A_F).injective).mp (Field.toIsField F)
    obtain ⟨inv_den, hinv_den⟩ := hfield.mul_inv_cancel (show (⟨algebraMap B M ((wT : B) * (b₂ : B)), hden⟩ : A_F) ≠ 0 by
      intro h0; exact hden_ne (congrArg Subtype.val h0))
    have hinv_val : (inv_den : M) = (algebraMap B M ((wT : B) * (b₂ : B)))⁻¹ := by
      have h1 : algebraMap B M ((wT : B) * (b₂ : B)) * (inv_den : M) = 1 :=
        congrArg Subtype.val hinv_den
      exact eq_inv_of_mul_eq_one_right h1
    have hz_eq : z = algebraMap B M ((wT : B) * b₁) * (inv_den : M) := by
      rw [hinv_val]
      have h1 : z * algebraMap B M ((wT : B) * (b₂ : B)) = algebraMap B M ((wT : B) * b₁) := by
        rw [map_mul, map_mul, mul_left_comm, mul_comm (algebraMap B M (wT : B))]
        have hb₂' : z * algebraMap B M (b₂ : B) = algebraMap B M b₁ := hb₂
        rw [hb₂', mul_comm]
      exact (eq_mul_inv_iff_mul_eq₀ hden_ne).mpr h1
    rw [hz_eq]
    exact Subalgebra.mul_mem _ hnum inv_den.2

/-- Polynomial chain rule in `Ω[B⁄K]`: for any `g : R[X]` and `a : B`,
`D(aeval a g) - aeval a g' • D(a)` lies in the `B`-span of `range (map K K R B)`. -/
private lemma kaehler_D_aeval_sub_mem_span
    {K R B : Type u} [CommRing K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B]
    (a : B) (g : R[X]) :
    KaehlerDifferential.D K B (Polynomial.aeval a g) -
      Polynomial.aeval a (Polynomial.derivative g) • KaehlerDifferential.D K B a ∈
        Submodule.span B (Set.range (KaehlerDifferential.map K K R B)) := by
  let MR : Submodule B (KaehlerDifferential K B) :=
    Submodule.span B (Set.range (KaehlerDifferential.map K K R B))
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    have heq :
        KaehlerDifferential.D K B (Polynomial.aeval a (g₁ + g₂)) -
          Polynomial.aeval a (Polynomial.derivative (g₁ + g₂)) • KaehlerDifferential.D K B a =
        (KaehlerDifferential.D K B (Polynomial.aeval a g₁) -
          Polynomial.aeval a (Polynomial.derivative g₁) • KaehlerDifferential.D K B a) +
        (KaehlerDifferential.D K B (Polynomial.aeval a g₂) -
          Polynomial.aeval a (Polynomial.derivative g₂) • KaehlerDifferential.D K B a) := by
      simp only [map_add, add_smul]
      abel
    rw [heq]
    exact MR.add_mem h₁ h₂
  | monomial n r =>
    cases n with
    | zero =>
      simp only [Polynomial.aeval_monomial, pow_zero, mul_one, Polynomial.derivative_monomial,
        Nat.cast_zero, mul_zero, map_zero, zero_smul, sub_zero]
      exact Submodule.subset_span ⟨KaehlerDifferential.D K R r, KaehlerDifferential.map_D K K R B r⟩
    | succ k =>
      have h1 :
          KaehlerDifferential.D K B (Polynomial.aeval a (Polynomial.monomial (k + 1) r)) -
            Polynomial.aeval a (Polynomial.derivative (Polynomial.monomial (k + 1) r)) •
              KaehlerDifferential.D K B a =
          a ^ (k + 1) • KaehlerDifferential.map K K R B (KaehlerDifferential.D K R r) := by
        simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
          Nat.add_sub_cancel, map_mul, map_natCast, Derivation.leibniz, KaehlerDifferential.map_D]
        rw [Derivation.leibniz_pow, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul B (k + 1),
          smul_smul, smul_smul, add_sub_cancel_left]
      rw [h1]
      exact MR.smul_mem _ (Submodule.subset_span ⟨KaehlerDifferential.D K R r, rfl⟩)

/-- Multiplying any `p`-form `θ ∈ Ω^p_{B/K}` by `s ^ p * f'(a)` (where `s ∈ conductor R a` and
`f = minpoly R a`) lands in the `B`-span of `range (deRhamMap (R → B) p)`. -/
private lemma deRham_conductor_derivative_mem_span
    {K R B : Type u} [CommRing K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B]
    (a s : B) (hs : s ∈ conductor R a) (ha : IsIntegral R a) (p : ℕ)
    (θ : deRhamModule K B p) :
    (s ^ p * Polynomial.aeval a (Polynomial.derivative (minpoly R a))) • θ ∈
      Submodule.span B (Set.range (deRhamMap (IsScalarTower.toAlgHom K R B) p)) := by
  let MR : Submodule B (KaehlerDifferential K B) :=
    Submodule.span B (Set.range (KaehlerDifferential.map K K R B))
  let M0 : Submodule B (KaehlerDifferential K B) :=
    MR ⊔ Submodule.span B {KaehlerDifferential.D K B a}
  -- Step 1: `D(x) ∈ M0` for all `x ∈ R[a]`.
  have hD_adjoin : ∀ x ∈ Algebra.adjoin R ({a} : Set B), KaehlerDifferential.D K B x ∈ M0 := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ rfl
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · intro r
      exact Submodule.mem_sup_left
        (Submodule.subset_span ⟨KaehlerDifferential.D K R r, KaehlerDifferential.map_D K K R B r⟩)
    · intro _ _ _ _ h1 h2
      rw [map_add]; exact M0.add_mem h1 h2
    · intro x y _ _ h1 h2
      rw [Derivation.leibniz]
      exact M0.add_mem (M0.smul_mem _ h2) (M0.smul_mem _ h1)
  -- Step 2: `s • ω ∈ M0` for all `ω ∈ Ω[B⁄K]`.
  have hs_mul : ∀ ω : KaehlerDifferential K B, s • ω ∈ M0 := by
    intro ω
    have hmem : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨b, rfl⟩
      have hsb : s * b ∈ Algebra.adjoin R ({a} : Set B) := hs b
      have hs1 : s ∈ Algebra.adjoin R ({a} : Set B) := conductor_subset_adjoin hs
      have heq : s • KaehlerDifferential.D K B b =
          KaehlerDifferential.D K B (s * b) - b • KaehlerDifferential.D K B s := by
        rw [Derivation.leibniz, add_sub_cancel_right]
      rw [heq]
      exact M0.sub_mem (hD_adjoin _ hsb) (M0.smul_mem _ (hD_adjoin _ hs1))
    · simp
    · intro u v _ _ hu hv; rw [smul_add]; exact M0.add_mem hu hv
    · intro b u _ hu; rw [smul_comm]; exact M0.smul_mem _ hu
  -- Step 3: `f'(a) • D(a) ∈ MR`.
  let f' : B := Polynomial.aeval a (Polynomial.derivative (minpoly R a))
  have hf'_D : f' • KaehlerDifferential.D K B a ∈ MR := by
    have h0 := kaehler_D_aeval_sub_mem_span (K := K) a (minpoly R a)
    rw [minpoly.aeval R a, map_zero, zero_sub] at h0
    simpa [f'] using MR.neg_mem h0
  -- Step 4: Define `E k := Submodule.span B (range (deRhamMap (R → B) k))` viewed inside `DeRhamAlg K B`.
  let E : ℕ → Submodule B (DeRhamAlg K B) := fun k =>
    (Submodule.span B (Set.range (deRhamMap (IsScalarTower.toAlgHom K R B) k))).map
      (⋀[B]^k (KaehlerDifferential K B)).subtype
  have hE_mul : ∀ {k : ℕ} {ω : KaehlerDifferential K B} {x : DeRhamAlg K B},
      ω ∈ MR → x ∈ E k → ExteriorAlgebra.ι B ω * x ∈ E (k + 1) := by
    intro k ω x hω hx
    refine Submodule.span_induction (p := fun ω _ => ExteriorAlgebra.ι B ω * x ∈ E (k + 1))
      ?_ ?_ ?_ ?_ hω
    · rintro _ ⟨η, rfl⟩
      have hmemE : x ∈ Submodule.span B
          ((⋀[B]^k (KaehlerDifferential K B)).subtype ''
            Set.range (deRhamMap (IsScalarTower.toAlgHom K R B) k)) := by
        simpa [E, Submodule.map_span] using hx
      refine Submodule.span_induction
        (p := fun y _ => ExteriorAlgebra.ι B (KaehlerDifferential.map K K R B η) * y ∈ E (k + 1))
        ?_ ?_ ?_ ?_ hmemE
      · rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩
        have h1 : ExteriorAlgebra.ι R η ∈ ⋀[R]^1 (KaehlerDifferential K R) := by simp
        have hmul_R : ExteriorAlgebra.ι R η * ξ.1 ∈ ⋀[R]^(k + 1) (KaehlerDifferential K R) := by
          have hm := SetLike.GradedMul.mul_mem h1 ξ.2
          rwa [show 1 + k = k + 1 by omega] at hm
        have hkaeh : kaehlerMap (IsScalarTower.toAlgHom K R B) η =
            KaehlerDifferential.map K K R B η := by
          have hmem' : η ∈ Submodule.span R (Set.range (KaehlerDifferential.D K R)) := by
            rw [KaehlerDifferential.span_range_derivation]; trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem'
          · rintro _ ⟨r, rfl⟩; rw [kaehlerMap_D, KaehlerDifferential.map_D]; rfl
          · simp
          · intro u v _ _ hu hv; simp [map_add, hu, hv]
          · intro r u _ hu; rw [kaehlerMap_smul, map_smul, hu, ← algebraMap_smul B r]; rfl
        have hprod : ExteriorAlgebra.ι B (KaehlerDifferential.map K K R B η) *
            ((⋀[B]^k (KaehlerDifferential K B)).subtype (deRhamMap (IsScalarTower.toAlgHom K R B) k ξ)) =
            (deRhamMap (IsScalarTower.toAlgHom K R B) (k + 1) ⟨ExteriorAlgebra.ι R η * ξ.1, hmul_R⟩).1 := by
          simp [deRhamMap_coe, map_mul, deRhamAlgMap_ι, hkaeh]
        rw [hprod]
        exact ⟨_, Submodule.subset_span ⟨⟨ExteriorAlgebra.ι R η * ξ.1, hmul_R⟩, rfl⟩, rfl⟩
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact (E (k + 1)).add_mem hu hv
      · intro b u _ hu; rw [mul_smul_comm]; exact (E (k + 1)).smul_mem b hu
    · simp
    · intro u v _ _ hu hv; rw [map_add, add_mul]; exact (E (k + 1)).add_mem hu hv
    · intro b u _ hu; rw [map_smul, smul_mul_assoc]; exact (E (k + 1)).smul_mem b hu
  -- Step 5: Every `k`-fold wedge of elements in `M0` lies in `E k` (if `k = 0`) or
  -- `E k + ι(Da) * E (k - 1)` (if `k ≥ 1`), so multiplying by `f'` lands in `E k`!
  have hwedge_M0 : ∀ (k : ℕ) (v : Fin k → KaehlerDifferential K B),
      (∀ i, v i ∈ M0) →
      match k with
      | 0 => ExteriorAlgebra.ιMulti B 0 v ∈ E 0
      | m + 1 => ∃ e₁ ∈ E (m + 1), ∃ e₂ ∈ E m,
          ExteriorAlgebra.ιMulti B (m + 1) v = e₁ + ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) * e₂ := by
    intro k
    induction k with
    | zero =>
      intro v _
      dsimp only
      have h1 : ExteriorAlgebra.ιMulti B 0 v = 1 := by simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1]
      have h1R : (1 : DeRhamAlg K R) ∈ ⋀[R]^0 (KaehlerDifferential K R) := by
        have : (1 : DeRhamAlg K R) = ExteriorAlgebra.ιMulti R 0 Fin.elim0 := by
          simp [ExteriorAlgebra.ιMulti_apply]
        rw [this]; exact ExteriorAlgebra.ιMulti_range R 0 (Set.mem_range_self _)
      refine ⟨deRhamMap (IsScalarTower.toAlgHom K R B) 0 ⟨1, h1R⟩,
        Submodule.subset_span ⟨⟨1, h1R⟩, rfl⟩, by simp [deRhamMap_coe]⟩
    | succ m ih =>
      intro v hv
      dsimp only
      have hv0 : v 0 ∈ MR ⊔ Submodule.span B {KaehlerDifferential.D K B a} := hv 0
      rw [Submodule.mem_sup] at hv0
      obtain ⟨r₀, hr₀, d₀, hd₀, hsum0⟩ := hv0
      rw [Submodule.mem_span_singleton] at hd₀
      obtain ⟨c₀, rfl⟩ := hd₀
      have hsplit : ExteriorAlgebra.ιMulti B (m + 1) v =
          ExteriorAlgebra.ι B (v 0) * ExteriorAlgebra.ιMulti B m (Fin.tail v) := by
        simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
      rw [hsplit, ← hsum0, map_add, map_smul, add_mul, smul_mul_assoc]
      cases m with
      | zero =>
        have htail : ExteriorAlgebra.ιMulti B 0 (Fin.tail v) ∈ E 0 :=
          ih (Fin.tail v) fun i => hv i.succ
        refine ⟨ExteriorAlgebra.ι B r₀ * ExteriorAlgebra.ιMulti B 0 (Fin.tail v),
          hE_mul hr₀ htail, c₀ • ExteriorAlgebra.ιMulti B 0 (Fin.tail v),
          (E 0).smul_mem c₀ htail, ?_⟩
        rw [mul_smul_comm]
      | succ k =>
        obtain ⟨e₁, he₁, e₂, he₂, htail⟩ := ih (Fin.tail v) fun i => hv i.succ
        rw [htail, mul_add, mul_add, smul_add, ← mul_assoc, ← mul_assoc]
        have hcomm : ExteriorAlgebra.ι B r₀ * ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) =
            -(ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) * ExteriorAlgebra.ι B r₀) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap r₀ _)
        have hsq : ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) *
            ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) = 0 :=
          ExteriorAlgebra.ι_sq_zero _
        rw [hcomm, hsq, zero_mul, smul_zero, add_zero, neg_mul, mul_assoc]
        refine ⟨ExteriorAlgebra.ι B r₀ * e₁, hE_mul hr₀ he₁,
          -(ExteriorAlgebra.ι B r₀ * e₂) + c₀ • e₁,
          (E (k + 1)).add_mem ((E (k + 1)).neg_mem (hE_mul hr₀ he₂)) ((E (k + 1)).smul_mem c₀ he₁),
          ?_⟩
        rw [mul_add, mul_neg, mul_smul_comm]
        abel
  -- Step 6: Conclude `(s^p * f') • θ.1 ∈ E p` by span induction on `θ.2`, then pull back to `Submodule`.
  have hmem_E : ((s ^ p * f') • θ).1 ∈ E p := by
    have hstep : ∀ z : DeRhamAlg K B, z ∈ ⋀[B]^p (KaehlerDifferential K B) →
        (s ^ p * f') • z ∈ E p := by
      intro z hz
      rw [← ExteriorAlgebra.ιMulti_span_fixedDegree B p] at hz
      refine Submodule.span_induction (p := fun x _ => (s ^ p * f') • x ∈ E p) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨v, rfl⟩
        have hsp : s ^ p • ExteriorAlgebra.ιMulti B p v =
            ExteriorAlgebra.ιMulti B p (fun i => s • v i) := by
          have haux : ∀ (k : ℕ) (w : Fin k → KaehlerDifferential K B),
              s ^ k • ExteriorAlgebra.ιMulti B k w =
                ExteriorAlgebra.ιMulti B k (fun i => s • w i) := by
            intro k
            induction k with
            | zero => intro w; simp [ExteriorAlgebra.ιMulti_apply]
            | succ k ihk =>
              intro w
              have h1 : ExteriorAlgebra.ιMulti B (k + 1) w =
                  ExteriorAlgebra.ι B (w 0) * ExteriorAlgebra.ιMulti B k (Fin.tail w) := by
                simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
              have h2 : ExteriorAlgebra.ιMulti B (k + 1) (fun i => s • w i) =
                  ExteriorAlgebra.ι B (s • w 0) * ExteriorAlgebra.ιMulti B k (fun i => s • Fin.tail w i) := by
                simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
              rw [h1, h2, pow_succ', mul_smul, ← mul_smul_comm, ihk (Fin.tail w),
                ← smul_mul_assoc, map_smul]
          exact haux p v
        rw [mul_comm (s ^ p) f', mul_smul, hsp]
        have hM0 := hwedge_M0 p (fun i => s • v i) fun i => hs_mul (v i)
        cases p with
        | zero => exact (E 0).smul_mem f' hM0
        | succ m =>
          obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := hM0
          rw [hEq, smul_add, ← smul_mul_assoc, ← map_smul]
          exact (E (m + 1)).add_mem ((E (m + 1)).smul_mem f' he₁) (hE_mul hf'_D he₂)
      · simp
      · intro u v _ _ hu hv; rw [smul_add]; exact (E p).add_mem hu hv
      · intro b u _ hu; rw [smul_comm]; exact (E p).smul_mem b hu
    exact hstep θ.1 θ.2
  rcases hmem_E with ⟨y, hy, hyEq⟩
  have hEq : y = (s ^ p * f') • θ := Subtype.ext hyEq
  rwa [← hEq]

/-- Base-changed `F`-basis of `Ω^p_{F/K}` from an `R`-basis of `Ω^p_{R/K}` when `F = Frac(R)`. -/
def deRhamBasisFraction {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p)) :
    Module.Basis ι F (deRhamModule K F p) := by
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) R⁰
  exact (bR.baseChange F).map (deRhamModuleBaseChange K R F p)

lemma deRhamBasisFraction_apply {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p)) (i : ι) :
    deRhamBasisFraction p bR i = deRhamMap (IsScalarTower.toAlgHom K R F) p (bR i) := by
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) R⁰
  dsimp only [deRhamBasisFraction]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change (1 : F) • deRhamMap (IsScalarTower.toAlgHom K R F) p (bR i) = _
  rw [one_smul]

lemma deRhamBasisFraction_coord_map {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p)) (i : ι)
    (ω : deRhamModule K R p) :
    (deRhamBasisFraction (F := F) p bR).coord i (deRhamMap (IsScalarTower.toAlgHom K R F) p ω) =
      algebraMap R F (bR.coord i ω) := by
  have hω : ω = ∑ j ∈ (bR.repr ω).support, (bR.repr ω j) • bR j := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bR.linearCombination_repr ω).symm
  conv_lhs => rw [hω]
  rw [map_sum]
  simp_rw [deRhamMap_smul, ← deRhamBasisFraction_apply (F := F) p bR]
  rw [map_sum]
  classical
  have hterm : ∀ j, (deRhamBasisFraction (F := F) p bR).coord i
      ((IsScalarTower.toAlgHom K R F) (bR.repr ω j) • deRhamBasisFraction (F := F) p bR j) =
      if j = i then algebraMap R F (bR.repr ω j) else 0 := by
    intro j
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    change algebraMap R F (bR.repr ω j) * (if j = i then 1 else 0) = _
    by_cases h : j = i
    · simp only [h, ↓reduceIte, mul_one]
    · simp only [h, ↓reduceIte, mul_zero]
  refine (Finset.sum_congr rfl fun j _ => hterm j).trans ?_
  rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ (bR.repr ω).support
  · simp only [hi, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceIte]
    change (0 : F) = algebraMap R F (bR.repr ω i)
    rw [Finsupp.notMem_support_iff.mp hi, map_zero]

lemma mem_range_deRhamMap_iff_coord_mem {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R]
    [Field F] [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p))
    (ω : deRhamModule K F p) :
    ω ∈ LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K R F) p) ↔
      ∀ i : ι, (deRhamBasisFraction (F := F) p bR).coord i ω ∈ Set.range (algebraMap R F) := by
  constructor
  · rintro ⟨η, rfl⟩ i
    exact ⟨bR.coord i η, (deRhamBasisFraction_coord_map (F := F) p bR i η).symm⟩
  · intro h
    choose r hr using h
    let bF := deRhamBasisFraction (F := F) p bR
    refine ⟨∑ i ∈ (bF.repr ω).support, r i • bR i, ?_⟩
    rw [map_sum]
    calc ∑ i ∈ (bF.repr ω).support, deRhamMap (IsScalarTower.toAlgHom K R F) p (r i • bR i)
        = ∑ i ∈ (bF.repr ω).support, (bF.repr ω i) • bF i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [deRhamMap_smul, ← deRhamBasisFraction_apply (F := F) p bR]
          change algebraMap R F (r i) • bF i = bF.coord i ω • bF i
          rw [hr i]
      _ = ω := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using bF.linearCombination_repr ω

end DvrRegularityHelpers

/-- **Char-0 DVR Trace Regularity for Kähler `p`-Forms:**
For a characteristic-0 field `K`, a DVR `R` over `K` with free Kähler module `Ω^1_{R/K}` and
fraction field `F`, a finite field extension `M / F`, and an integral closure `B` of `R` in `M`,
every `θ ∈ Ω^p_{B/K}` satisfies `Tr_{M/F}(map θ) ∈ range (Ω^p_{R/K} → Ω^p_{F/K})`. -/
theorem dvr_trace_deRham_regular
    {K R F M : Type u} [Field K] [CharZero K]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Field M]
    [Algebra K R] [Algebra K F] [Algebra K M]
    [Algebra R F] [Algebra F M] [Algebra R M]
    [IsScalarTower K R F] [IsScalarTower K F M] [IsScalarTower K R M] [IsScalarTower R F M]
    [IsFractionRing R F] [FiniteDimensional F M]
    [Module.Free R (KaehlerDifferential K R)]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra R B] [Algebra B M]
    [IsScalarTower K R B] [IsScalarTower K B M] [IsScalarTower R B M]
    [IsIntegralClosure B R M]
    (p : ℕ) (θ : deRhamModule K B p) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K R F) p) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : IsDomain B :=
    (IsIntegralClosure.equiv R B M (integralClosure R M)).toMulEquiv.isDomain (integralClosure R M)
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R F M B
  have : IsFractionRing B M := IsIntegralClosure.isFractionRing_of_finite_extension R F M B
  have : Module.IsTorsionFree R M := Module.IsTorsionFree.trans_faithfulSMul R F M
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R M
  have : Module.Free R (deRhamModule K R p) := inferInstance
  -- Choose an `R`-basis of `Ω^p_{R/K}` and base-change to `F`.
  let bR := Module.Free.chooseBasis R (deRhamModule K R p)
  let bF := deRhamBasisFraction (F := F) p bR
  rw [mem_range_deRhamMap_iff_coord_mem (F := F) p bR]
  intro i
  rw [coord_deRhamTrace_eq_trace_coord K F M p bF i]
  let c : M := deRhamCoordBaseChange K F M p bF i (deRhamMap (IsScalarTower.toAlgHom K B M) p θ)
  -- Show `c ∈ FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M)` via `differentIdeal R B`!
  have hdiff_mul : ∀ d ∈ differentIdeal R B,
      algebraMap B M d * c ∈ Set.range (algebraMap B M) := by
    intro d hd
    -- Consider the denominator ideal `I := {b : B | b * (d * c) ∈ range (algebraMap B M)}`.
    let I : Ideal B :=
      { carrier := {b : B | algebraMap B M b * (algebraMap B M d * c) ∈ Set.range (algebraMap B M)}
        add_mem' := fun {b₁ b₂} ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ =>
          ⟨x₁ + x₂, by rw [map_add, map_add, add_mul, hx₁, hx₂]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun r {b} ⟨x, hx⟩ =>
          ⟨r * x, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hx]⟩ }
    suffices htop : I = ⊤ by
      have h1 : (1 : B) ∈ I := by rw [htop]; trivial
      simpa [I] using h1
    by_contra hne
    obtain ⟨q, hqmax, hIq⟩ := Ideal.exists_le_maximal I hne
    have : q.IsMaximal := hqmax
    obtain ⟨a, s, hs_cond, hs_notMem, ha_top⟩ := exists_conductor_notMem (K := K) (R := R) (F := F) (M := M) (B := B) q
    have ha_int : IsIntegral R a := IsIntegralClosure.isIntegral R M a
    -- Step A: `(s^p * f'(a)) • θ ∈ span B (range (deRhamMap (R → B) p))`.
    let f' : B := Polynomial.aeval a (Polynomial.derivative (minpoly R a))
    have hspan := deRham_conductor_derivative_mem_span (K := K) (R := R) (B := B) a s hs_cond ha_int p θ
    -- Push forward to `Ω^p_{M/K}` and apply `deRhamCoordBaseChange K F M p bF i`.
    have hcoord_mem : algebraMap B M (s ^ p * f') * c ∈ Set.range (algebraMap B M) := by
      have h1 : algebraMap B M (s ^ p * f') * c =
          deRhamCoordBaseChange K F M p bF i
            (deRhamMap (IsScalarTower.toAlgHom K B M) p ((s ^ p * f') • θ)) := by
        rw [deRhamMap_smul, map_smul, smul_eq_mul]
        rfl
      rw [h1]
      refine Submodule.span_induction
        (p := fun η _ => deRhamCoordBaseChange K F M p bF i
          (deRhamMap (IsScalarTower.toAlgHom K B M) p η) ∈ Set.range (algebraMap B M))
        ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨ηR, rfl⟩
        have hcomp : deRhamMap (IsScalarTower.toAlgHom K B M) p
            (deRhamMap (IsScalarTower.toAlgHom K R B) p ηR) =
            (1 : M) • deRhamMap (IsScalarTower.toAlgHom K F M) p
              (deRhamMap (IsScalarTower.toAlgHom K R F) p ηR) := by
          rw [one_smul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← deRhamMap_comp, ← deRhamMap_comp]
          have halg : (IsScalarTower.toAlgHom K B M).comp (IsScalarTower.toAlgHom K R B) =
              (IsScalarTower.toAlgHom K F M).comp (IsScalarTower.toAlgHom K R F) := by
            ext r
            change algebraMap B M (algebraMap R B r) = algebraMap F M (algebraMap R F r)
            rw [← IsScalarTower.algebraMap_apply R B M, ← IsScalarTower.algebraMap_apply R F M]
          rw [halg]
        rw [hcomp, deRhamCoordBaseChange_smul_map, one_mul, deRhamBasisFraction_coord_map]
        rw [← IsScalarTower.algebraMap_apply R F M, IsScalarTower.algebraMap_apply R B M]
        exact ⟨algebraMap R B (bR.coord i ηR), rfl⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        exact ⟨x₁ + x₂, by rw [map_add, map_add, map_add, hx₁, hx₂]⟩
      · rintro b _ _ ⟨x, hx⟩
        exact ⟨b * x, by
          rw [deRhamMap_smul, map_smul, smul_eq_mul, map_mul, hx]
          rfl⟩
    -- Step B: `s * d ∈ conductor R a * differentIdeal R B = Ideal.span {f'}`.
    have hsd : s * d ∈ Ideal.span {f'} := by
      rw [← conductor_mul_differentIdeal R F M a ha_top]
      exact Ideal.mul_mem_mul hs_cond hd
    rw [Ideal.mem_span_singleton] at hsd
    obtain ⟨b₀, hb₀⟩ := hsd
    -- Step C: `s ^ (p + 1) ∈ I` because `s^(p+1) * (d * c) = b₀ * (s^p * f' * c) ∈ range (algebraMap B M)`!
    have hsp1_mem : s ^ (p + 1) ∈ I := by
      obtain ⟨x, hx⟩ := hcoord_mem
      refine ⟨b₀ * x, ?_⟩
      calc algebraMap B M (b₀ * x)
          = algebraMap B M b₀ * (algebraMap B M (s ^ p * f') * c) := by rw [map_mul, hx]
        _ = algebraMap B M (s ^ p * (f' * b₀)) * c := by simp only [map_mul]; ring
        _ = algebraMap B M (s ^ p * (s * d)) * c := by rw [← hb₀]
        _ = algebraMap B M (s ^ (p + 1)) * (algebraMap B M d * c) := by
          simp only [pow_succ, map_mul]; ring
    have hs_q : s ∈ q := hqmax.isPrime.mem_of_pow_mem (p + 1) (hIq hsp1_mem)
    exact hs_notMem hs_q
  -- Deduce `c ∈ FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M)`!
  have hc_dual : c ∈ FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M) := by
    have hD_ne : (differentIdeal R B : FractionalIdeal B⁰ M) ≠ 0 := by
      rw [coeIdeal_differentIdeal R F M B]
      exact inv_ne_zero (FractionalIdeal.dual_ne_zero R F one_ne_zero)
    have hinv : (differentIdeal R B : FractionalIdeal B⁰ M)⁻¹ =
        FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M) := by
      rw [coeIdeal_differentIdeal R F M B, inv_inv]
    rw [← hinv, FractionalIdeal.mem_inv_iff hD_ne]
    intro y hy
    rw [FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    rw [FractionalIdeal.mem_one_iff]
    rw [mul_comm]
    exact hdiff_mul d hd
  have htr := (FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal B⁰ M) ≠ 0)).mp hc_dual
    1 (FractionalIdeal.one_mem_one B⁰)
  simpa [Algebra.traceForm_apply, mul_one] using htr

/-! ## Part 2: Height-1 Prime Intersection for UFDs & Laurent 2-Form Trace Regularity -/

section UfdHeightOne

/-- In a UFD, every nonzero element factors as `ϖ ^ n * b` with `¬ (ϖ ∣ b)` for any prime `ϖ`. -/
private lemma ufd_exists_prime_pow_mul_not_dvd {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {ϖ : A} (hϖ : Prime ϖ) (a : A) (ha : a ≠ 0) :
    ∃ (n : ℕ) (b : A), ¬ (ϖ ∣ b) ∧ a = ϖ ^ n * b := by
  classical
  let : NormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  have haux : ∀ k : ℕ, ∀ x : A, x ≠ 0 →
      (UniqueFactorizationMonoid.normalizedFactors x).card ≤ k →
      ∃ (n : ℕ) (b : A), ¬ (ϖ ∣ b) ∧ x = ϖ ^ n * b := by
    intro k
    induction k with
    | zero =>
      intro x hx hcard
      refine ⟨0, x, fun hdvd => ?_, by simp⟩
      obtain ⟨y, rfl⟩ := hdvd
      have hy : y ≠ 0 := right_ne_zero_of_mul hx
      have hmul := UniqueFactorizationMonoid.normalizedFactors_mul hϖ.ne_zero hy
      have h1 : (UniqueFactorizationMonoid.normalizedFactors (ϖ * y)).card =
          (UniqueFactorizationMonoid.normalizedFactors ϖ).card +
          (UniqueFactorizationMonoid.normalizedFactors y).card := by
        rw [hmul, Multiset.card_add]
      have hϖc : (UniqueFactorizationMonoid.normalizedFactors ϖ).card = 1 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hϖ.irreducible,
          Multiset.card_singleton]
      omega
    | succ k ih =>
      intro x hx hcard
      by_cases hdvd : ϖ ∣ x
      · obtain ⟨y, rfl⟩ := hdvd
        have hy : y ≠ 0 := right_ne_zero_of_mul hx
        have hmul := UniqueFactorizationMonoid.normalizedFactors_mul hϖ.ne_zero hy
        have hϖc : (UniqueFactorizationMonoid.normalizedFactors ϖ).card = 1 := by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hϖ.irreducible,
            Multiset.card_singleton]
        have hycard : (UniqueFactorizationMonoid.normalizedFactors y).card ≤ k := by
          have h1 : (UniqueFactorizationMonoid.normalizedFactors (ϖ * y)).card =
              1 + (UniqueFactorizationMonoid.normalizedFactors y).card := by
            rw [hmul, Multiset.card_add, hϖc]
          omega
        obtain ⟨n, b, hnb, hyEq⟩ := ih y hy hycard
        exact ⟨n + 1, b, hnb, by rw [hyEq, pow_succ', mul_assoc]⟩
      · exact ⟨0, x, hdvd, by simp⟩
  exact haux (UniqueFactorizationMonoid.normalizedFactors a).card a ha le_rfl

/-- Localization of a UFD at the principal prime ideal `(ϖ)` of any prime element `ϖ` is a DVR. -/
theorem ufd_atPrime_isDiscreteValuationRing {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {ϖ : A} (hϖ : Prime ϖ) :
    have : (Ideal.span ({ϖ} : Set A)).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({ϖ} : Set A))) := by
  have hp : (Ideal.span ({ϖ} : Set A)).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
  let p : Ideal A := Ideal.span ({ϖ} : Set A)
  let R := Localization.AtPrime p
  have hinj : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  have : IsDomain R := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  let ϖR : R := algebraMap A R ϖ
  have hϖR_ne : ϖR ≠ 0 := (map_ne_zero_iff _ hinj).mpr hϖ.ne_zero
  have hϖR_notUnit : ¬ IsUnit ϖR := by
    have hmem : ϖR ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R p ϖ).mpr (Ideal.subset_span rfl)
    exact (IsLocalRing.mem_maximalIdeal ϖR).mp hmem
  have hfac : ∀ {x : R}, x ≠ 0 → ∃ (n : ℕ) (u : Rˣ), x = u * ϖR ^ n := by
    intro x hx
    obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj p.primeCompl x
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hsx
      have hs_ne : algebraMap A R (s : A) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s.2))
      exact mul_ne_zero hx hs_ne hsx
    obtain ⟨n, b, hnb, rfl⟩ := ufd_exists_prime_pow_mul_not_dvd hϖ a ha_ne
    have hb_mem : b ∈ p.primeCompl := by
      change b ∉ Ideal.span ({ϖ} : Set A)
      rwa [Ideal.mem_span_singleton]
    have hb_unit : IsUnit (algebraMap A R b) := IsLocalization.map_units R ⟨b, hb_mem⟩
    have hs_unit : IsUnit (algebraMap A R (s : A)) := IsLocalization.map_units R s
    let u : Rˣ := hb_unit.unit * hs_unit.unit⁻¹
    refine ⟨n, u, ?_⟩
    have hxEq : x = algebraMap A R (ϖ ^ n * b) * ((hs_unit.unit⁻¹ : Rˣ) : R) := by
      have hs_inv : algebraMap A R (s : A) * ((hs_unit.unit⁻¹ : Rˣ) : R) = 1 :=
        hs_unit.unit.mul_inv
      calc x = x * (algebraMap A R (s : A) * ((hs_unit.unit⁻¹ : Rˣ) : R)) := by
              rw [hs_inv, mul_one]
        _ = (x * algebraMap A R (s : A)) * ((hs_unit.unit⁻¹ : Rˣ) : R) := by rw [mul_assoc]
        _ = algebraMap A R (ϖ ^ n * b) * ((hs_unit.unit⁻¹ : Rˣ) : R) := by rw [hsx]
    rw [hxEq, map_mul, map_pow]
    change ϖR ^ n * (hb_unit.unit : R) * ((hs_unit.unit⁻¹ : Rˣ) : R) =
      ((hb_unit.unit : R) * ((hs_unit.unit⁻¹ : Rˣ) : R)) * ϖR ^ n
    ring
  have hϖR_irr : Irreducible ϖR := by
    refine ⟨hϖR_notUnit, fun x y hxy => ?_⟩
    have hx : x ≠ 0 := left_ne_zero_of_mul (hxy ▸ hϖR_ne)
    have hy : y ≠ 0 := right_ne_zero_of_mul (hxy ▸ hϖR_ne)
    obtain ⟨m, u, rfl⟩ := hfac hx
    obtain ⟨k, v, rfl⟩ := hfac hy
    have hEq : ϖR = ((u * v : Rˣ) : R) * ϖR ^ (m + k) := by
      calc ϖR = (u : R) * ϖR ^ m * ((v : R) * ϖR ^ k) := hxy
        _ = ((u : R) * (v : R)) * (ϖR ^ m * ϖR ^ k) := by ring
        _ = ((u * v : Rˣ) : R) * ϖR ^ (m + k) := by rw [Units.val_mul, pow_add]
    have hmk1 : m + k = 1 := by
      by_contra hne
      rcases Nat.eq_zero_or_pos (m + k) with h0 | hpos
      · rw [h0, pow_zero, mul_one] at hEq
        exact hϖR_notUnit (hEq ▸ (u * v).isUnit)
      · have hge2 : 2 ≤ m + k := by omega
        have h1 : ϖR * 1 = ϖR * (((u * v : Rˣ) : R) * ϖR ^ (m + k - 1)) := by
          rw [mul_one, ← mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m + k)]
          exact hEq
        have h1' : (1 : R) = ((u * v : Rˣ) : R) * ϖR ^ (m + k - 1) :=
          mul_left_cancel₀ hϖR_ne h1
        have hpow_unit : IsUnit (ϖR ^ (m + k - 1)) :=
          isUnit_of_mul_isUnit_right (h1'.symm ▸ isUnit_one)
        exact hϖR_notUnit ((isUnit_pow_iff (by omega : m + k - 1 ≠ 0)).mp hpow_unit)
    rcases (by omega : m = 0 ∨ k = 0) with rfl | rfl
    · left; simp [u.isUnit]
    · right; simp [v.isUnit]
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖR, hϖR_irr, fun {x} hx => by
      obtain ⟨n, u, hu⟩ := hfac hx
      exact ⟨n, u, by rw [hu, mul_comm]⟩⟩

/-- **UFD Height-1 Intersection Away from `g`:** In a UFD `A₀` with fraction field `F`, an element
`x ∈ F` that is integral at every height-1 prime `(ϖ)` not dividing `g ≠ 0` lies in `A₀[g⁻¹]`. -/
lemma ufd_mem_away_of_mem_atPrime {A₀ F : Type*} [CommRing A₀] [IsDomain A₀]
    [UniqueFactorizationMonoid A₀] [Field F] [Algebra A₀ F] [IsFractionRing A₀ F]
    {g : A₀} (_hg : g ≠ 0) {x : F}
    (hloc : ∀ (ϖ : A₀), Prime ϖ → ¬ (ϖ ∣ g) →
      ∃ (a s : A₀), ¬ (ϖ ∣ s) ∧ algebraMap A₀ F s * x = algebraMap A₀ F a) :
    ∃ (N : ℕ) (r : A₀), (algebraMap A₀ F g) ^ N * x = algebraMap A₀ F r := by
  classical
  let : NormalizationMonoid A₀ := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  have hinj : Function.Injective (algebraMap A₀ F) := IsFractionRing.injective A₀ F
  have haux : ∀ k : ℕ, ∀ (y : F) (a d : A₀), d ≠ 0 →
      algebraMap A₀ F d * y = algebraMap A₀ F a →
      (UniqueFactorizationMonoid.normalizedFactors d).card ≤ k →
      (∀ (ϖ : A₀), Prime ϖ → ¬ (ϖ ∣ g) →
        ∃ (a' s' : A₀), ¬ (ϖ ∣ s') ∧ algebraMap A₀ F s' * y = algebraMap A₀ F a') →
      ∃ (N : ℕ) (r : A₀), (algebraMap A₀ F g) ^ N * y = algebraMap A₀ F r := by
    intro k
    induction k with
    | zero =>
      intro y a d hd hdy hcard _
      have hd_unit : IsUnit d := by
        by_contra hnu
        have hne : UniqueFactorizationMonoid.normalizedFactors d ≠ 0 := by
          intro h0
          have hass := UniqueFactorizationMonoid.prod_normalizedFactors hd
          rw [h0, Multiset.prod_zero] at hass
          exact hnu (associated_one_iff_isUnit.mp hass.symm)
        have hpos : 0 < (UniqueFactorizationMonoid.normalizedFactors d).card :=
          Multiset.card_pos.mpr hne
        omega
      obtain ⟨u, rfl⟩ := hd_unit
      refine ⟨0, ((u⁻¹ : A₀ˣ) : A₀) * a, ?_⟩
      rw [pow_zero, one_mul, map_mul]
      calc y = (algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F (u : A₀)) * y := by
              rw [← map_mul, Units.inv_mul, map_one, one_mul]
        _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * (algebraMap A₀ F (u : A₀) * y) := by rw [mul_assoc]
        _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F a := by rw [hdy]
    | succ k ih =>
      intro y a d hd hdy hcard hyloc
      by_cases hd_unit : IsUnit d
      · obtain ⟨u, rfl⟩ := hd_unit
        refine ⟨0, ((u⁻¹ : A₀ˣ) : A₀) * a, ?_⟩
        rw [pow_zero, one_mul, map_mul]
        calc y = (algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F (u : A₀)) * y := by
                rw [← map_mul, Units.inv_mul, map_one, one_mul]
          _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * (algebraMap A₀ F (u : A₀) * y) := by rw [mul_assoc]
          _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F a := by rw [hdy]
      · -- Pick a prime factor `ϖ` of `d`.
        have hne_fac : UniqueFactorizationMonoid.normalizedFactors d ≠ 0 := by
          intro h0
          have hass := UniqueFactorizationMonoid.prod_normalizedFactors hd
          rw [h0, Multiset.prod_zero] at hass
          exact hd_unit (associated_one_iff_isUnit.mp hass.symm)
        obtain ⟨ϖ, hϖmem⟩ := Multiset.exists_mem_of_ne_zero hne_fac
        have hϖ : Prime ϖ := UniqueFactorizationMonoid.prime_of_normalized_factor ϖ hϖmem
        have hϖd : ϖ ∣ d := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hϖmem
        obtain ⟨d', rfl⟩ := hϖd
        have hd' : d' ≠ 0 := right_ne_zero_of_mul hd
        have hcard' : (UniqueFactorizationMonoid.normalizedFactors d').card ≤ k := by
          have hmul := UniqueFactorizationMonoid.normalizedFactors_mul hϖ.ne_zero hd'
          have hϖc : (UniqueFactorizationMonoid.normalizedFactors ϖ).card = 1 := by
            rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hϖ.irreducible,
              Multiset.card_singleton]
          have h1 : (UniqueFactorizationMonoid.normalizedFactors (ϖ * d')).card =
              1 + (UniqueFactorizationMonoid.normalizedFactors d').card := by
            rw [hmul, Multiset.card_add, hϖc]
          omega
        by_cases hϖg : ϖ ∣ g
        · -- Case 1: `ϖ ∣ g`, so `g * y` cancels `ϖ` from the denominator!
          obtain ⟨h, hh⟩ := hϖg
          have hgdy : algebraMap A₀ F d' * (algebraMap A₀ F g * y) = algebraMap A₀ F (a * h) := by
            have h1 : algebraMap A₀ F ϖ * (algebraMap A₀ F d' * (algebraMap A₀ F g * y)) =
                algebraMap A₀ F ϖ * algebraMap A₀ F (a * h) := by
              calc algebraMap A₀ F ϖ * (algebraMap A₀ F d' * (algebraMap A₀ F g * y))
                  = algebraMap A₀ F g * (algebraMap A₀ F (ϖ * d') * y) := by
                      simp only [map_mul]; ring
                _ = algebraMap A₀ F g * algebraMap A₀ F a := by rw [hdy]
                _ = algebraMap A₀ F ϖ * algebraMap A₀ F (a * h) := by
                      rw [hh]; simp only [map_mul]; ring
            exact mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hϖ.ne_zero) h1
          have hgloc : ∀ (q : A₀), Prime q → ¬ (q ∣ g) →
              ∃ (a' s' : A₀), ¬ (q ∣ s') ∧
                algebraMap A₀ F s' * (algebraMap A₀ F g * y) = algebraMap A₀ F a' := by
            intro q hq hqg
            obtain ⟨a', s', hqs', hsy⟩ := hyloc q hq hqg
            exact ⟨g * a', s', hqs', by rw [mul_left_comm, hsy, map_mul]⟩
          obtain ⟨N, r, hNr⟩ := ih (algebraMap A₀ F g * y) (a * h) d' hd' hgdy hcard' hgloc
          refine ⟨N + 1, r, ?_⟩
          rw [pow_succ, mul_assoc]
          exact hNr
        · -- Case 2: `¬ (ϖ ∣ g)`, so `y` is integral at `(ϖ)` and `ϖ ∣ a`!
          obtain ⟨r₀, s₀, hϖs₀, hs₀y⟩ := hyloc ϖ hϖ hϖg
          have hmul_eq : a * s₀ = r₀ * (ϖ * d') := by
            apply hinj
            have h1 : algebraMap A₀ F (a * s₀) = algebraMap A₀ F (r₀ * (ϖ * d')) := by
              calc algebraMap A₀ F (a * s₀)
                  = algebraMap A₀ F s₀ * (algebraMap A₀ F (ϖ * d') * y) := by
                      rw [hdy, map_mul, mul_comm]
                _ = algebraMap A₀ F (ϖ * d') * (algebraMap A₀ F s₀ * y) := by ring
                _ = algebraMap A₀ F (ϖ * d') * algebraMap A₀ F r₀ := by rw [hs₀y]
                _ = algebraMap A₀ F (r₀ * (ϖ * d')) := by rw [← map_mul, mul_comm]
            exact h1
          have hϖ_as : ϖ ∣ a * s₀ := ⟨r₀ * d', by rw [hmul_eq]; ring⟩
          have hϖa : ϖ ∣ a := (hϖ.dvd_or_dvd hϖ_as).resolve_right hϖs₀
          obtain ⟨a', rfl⟩ := hϖa
          have hdy' : algebraMap A₀ F d' * y = algebraMap A₀ F a' := by
            apply mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hϖ.ne_zero)
            simpa [map_mul, mul_assoc] using hdy
          exact ih y a' d' hd' hdy' hcard' hyloc
  obtain ⟨⟨a, d⟩, hdx⟩ := IsLocalization.surj A₀⁰ x
  have hdx' : algebraMap A₀ F (d : A₀) * x = algebraMap A₀ F a := by
    rw [mul_comm]; exact hdx
  exact haux (UniqueFactorizationMonoid.normalizedFactors (d : A₀)).card x a d
    (nonZeroDivisors.ne_zero d.2) hdx' le_rfl hloc

/-- **UFD-Away Trace Regularity:** For a char-0 field `K`, a UFD `A₀` over `K` with free
`Ω^1_{A₀/K}`, `g ≠ 0` in `A₀`, localization `A = A₀[g⁻¹]`, fraction field `F = Frac(A₀) = Frac(A)`,
finite field extension `M / F`, and ANY integral `A`-algebra `B` mapping into `M`, every
`θ ∈ Ω^p_{B/K}` has `Tr_{M/F}(map θ) ∈ range (Ω^p_{A/K} → Ω^p_{F/K})`. -/
theorem ufd_away_trace_deRham_regular
    {K A₀ A F M : Type u} [Field K] [CharZero K]
    [CommRing A₀] [IsDomain A₀] [UniqueFactorizationMonoid A₀]
    [CommRing A] [IsDomain A] [Field F] [Field M]
    [Algebra K A₀] [Algebra K A] [Algebra K F] [Algebra K M]
    [Algebra A₀ A] [Algebra A₀ F] [Algebra A F] [Algebra F M] [Algebra A₀ M] [Algebra A M]
    [IsScalarTower K A₀ A] [IsScalarTower K A₀ F] [IsScalarTower K A F]
    [IsScalarTower K F M] [IsScalarTower K A₀ M] [IsScalarTower K A M]
    [IsScalarTower A₀ A F] [IsScalarTower A₀ F M] [IsScalarTower A F M] [IsScalarTower A₀ A M]
    {g : A₀} (hg : g ≠ 0) [IsLocalization.Away g A]
    [IsFractionRing A₀ F] [IsFractionRing A F]
    [FiniteDimensional F M]
    [Module.Free A₀ (KaehlerDifferential K A₀)]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [Algebra B M]
    [IsScalarTower K A B] [IsScalarTower K B M] [IsScalarTower A B M]
    [Algebra.IsIntegral A B]
    (p : ℕ) (θ : deRhamModule K B p) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K A F) p) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Algebra.FormallyEtale A₀ A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  have : Module.Free A₀ (deRhamModule K A₀ p) := inferInstance
  let bA₀ := Module.Free.chooseBasis A₀ (deRhamModule K A₀ p)
  let bA := (bA₀.baseChange A).map (deRhamModuleBaseChange K A₀ A p)
  let bF := deRhamBasisFraction (F := F) p bA₀
  have hbA_apply : ∀ i, bA i = deRhamMap (IsScalarTower.toAlgHom K A₀ A) p (bA₀ i) := by
    intro i
    dsimp only [bA]
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change (1 : A) • deRhamMap (IsScalarTower.toAlgHom K A₀ A) p (bA₀ i) = _
    rw [one_smul]
  have hbF_eq : deRhamBasisFraction (F := F) p bA = bF := by
    ext i
    rw [deRhamBasisFraction_apply, deRhamBasisFraction_apply, hbA_apply, ← LinearMap.comp_apply,
      ← deRhamMap_comp]
    have halg : (IsScalarTower.toAlgHom K A F).comp (IsScalarTower.toAlgHom K A₀ A) =
        IsScalarTower.toAlgHom K A₀ F := by
      ext x
      change algebraMap A F (algebraMap A₀ A x) = algebraMap A₀ F x
      rw [← IsScalarTower.algebraMap_apply A₀ A F]
    rw [halg]
  rw [mem_range_deRhamMap_iff_coord_mem (F := F) p bA]
  intro i
  rw [hbF_eq]
  -- Apply `ufd_mem_away_of_mem_atPrime` to `x := bF.coord i (deRhamTrace ... θ)`!
  let x : F := bF.coord i (deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ))
  have hloc : ∀ (ϖ : A₀), Prime ϖ → ¬ (ϖ ∣ g) →
      ∃ (a s : A₀), ¬ (ϖ ∣ s) ∧ algebraMap A₀ F s * x = algebraMap A₀ F a := by
    intro ϖ hϖ hϖg
    have hp : (Ideal.span ({ϖ} : Set A₀)).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
    let pI : Ideal A₀ := Ideal.span ({ϖ} : Set A₀)
    let R := Localization.AtPrime pI
    have : IsDomain R := IsLocalization.isDomain_localization pI.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing R := ufd_atPrime_isDiscreteValuationRing hϖ
    -- Equip `R` with compatible `A`, `F`, `M` algebras (`Algebra K R` and `IsScalarTower K A₀ R` come from `Localization`).
    have hunit_F : ∀ s : pI.primeCompl, IsUnit (algebraMap A₀ F (s : A₀)) := by
      intro s
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A₀ F)).mpr
        (nonZeroDivisors.ne_zero (pI.primeCompl_le_nonZeroDivisors s.2)))
    let fRF : R →+* F := IsLocalization.lift hunit_F
    let algRF : Algebra R F := fRF.toAlgebra
    have hA₀RF : IsScalarTower A₀ R F :=
      IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq hunit_F a).symm
    have hKRF : IsScalarTower K R F :=
      IsScalarTower.of_algebraMap_eq fun k => by
        change algebraMap K F k = fRF (algebraMap K R k)
        rw [IsScalarTower.algebraMap_apply K A₀ R, IsLocalization.lift_eq,
          ← IsScalarTower.algebraMap_apply K A₀ F]
    let algRM : Algebra R M := ((algebraMap F M).comp fRF).toAlgebra
    have hRFM : IsScalarTower R F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hKRM : IsScalarTower K R M :=
      IsScalarTower.of_algebraMap_eq fun k => by
        change algebraMap K M k = algebraMap F M (fRF (algebraMap K R k))
        rw [IsScalarTower.algebraMap_apply K A₀ R, IsLocalization.lift_eq,
          ← IsScalarTower.algebraMap_apply K A₀ F,
          ← IsScalarTower.algebraMap_apply K F M]
    have hA₀RM : IsScalarTower A₀ R M :=
      IsScalarTower.of_algebraMap_eq fun a => by
        change algebraMap A₀ M a = algebraMap F M (fRF (algebraMap A₀ R a))
        rw [IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply A₀ F M]
    have hFracR : IsFractionRing R F :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization pI.primeCompl R F
    -- `A → R` exists because `g ∉ pI` so `algebraMap A₀ R g` is a unit in `R`!
    have hg_mem : g ∈ pI.primeCompl := by
      change g ∉ Ideal.span ({ϖ} : Set A₀)
      rwa [Ideal.mem_span_singleton]
    have hg_unit : IsUnit (algebraMap A₀ R g) := IsLocalization.map_units R ⟨g, hg_mem⟩
    let fAR : A →+* R := IsLocalization.Away.lift g hg_unit
    let algAR : Algebra A R := fAR.toAlgebra
    have hA₀AR : IsScalarTower A₀ A R :=
      IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq g hg_unit a).symm
    have hARF : IsScalarTower A R F :=
      IsScalarTower.of_algebraMap_eq fun a => by
        have hcomp : fRF.comp fAR = algebraMap A F := by
          apply IsLocalization.ringHom_ext (Submonoid.powers g)
          ext y
          simp only [RingHom.comp_apply, fAR, fRF, IsLocalization.Away.lift_eq,
            IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply A₀ A F]
        exact (RingHom.congr_fun hcomp a).symm
    have hARM : IsScalarTower A R M :=
      IsScalarTower.of_algebraMap_eq fun a => by
        change algebraMap A M a = algebraMap F M (algebraMap R F (algebraMap A R a))
        rw [← IsScalarTower.algebraMap_apply A R F, ← IsScalarTower.algebraMap_apply A F M]
    -- `Ω^1_{R/K}` is free over `R` since `R` is a localization of `A₀`!
    have : Algebra.FormallyEtale A₀ R :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := R) pI.primeCompl
    have : Module.Free R (KaehlerDifferential K R) :=
      Module.Free.of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A₀ R)
    -- Every element of `B` maps into `B_ϖ := integralClosure R M`!
    let Bϖ := integralClosure R M
    let φB : B →ₐ[K] Bϖ :=
      { toFun := fun b => ⟨algebraMap B M b, by
          have hintA : IsIntegral A (algebraMap B M b) :=
            IsIntegral.map (IsScalarTower.toAlgHom A B M) (Algebra.IsIntegral.isIntegral b)
          exact IsIntegral.tower_top (R := A) hintA⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        commutes' := fun k => Subtype.ext (by
          change algebraMap B M (algebraMap K B k) = algebraMap K M k
          rw [← IsScalarTower.algebraMap_apply K B M]) }
    have hφB_comp : (IsScalarTower.toAlgHom K Bϖ M).comp φB = IsScalarTower.toAlgHom K B M := by
      ext b; rfl
    have hreg := dvr_trace_deRham_regular (K := K) (R := R) (F := F) (M := M) Bϖ p (deRhamMap φB p θ)
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hφB_comp] at hreg
    -- Identify the `R`-basis of `Ω^p_{R/K}` with `bF` over `F`!
    let bR := (bA₀.baseChange R).map (deRhamModuleBaseChange K A₀ R p)
    have hbR_eq : deRhamBasisFraction (F := F) p bR = bF := by
      ext j
      rw [deRhamBasisFraction_apply, deRhamBasisFraction_apply]
      have hbRj : bR j = deRhamMap (IsScalarTower.toAlgHom K A₀ R) p (bA₀ j) := by
        dsimp only [bR]
        rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
        change (1 : R) • deRhamMap (IsScalarTower.toAlgHom K A₀ R) p (bA₀ j) = _
        rw [one_smul]
      rw [hbRj, ← LinearMap.comp_apply, ← deRhamMap_comp]
      have halg : (IsScalarTower.toAlgHom K R F).comp (IsScalarTower.toAlgHom K A₀ R) =
          IsScalarTower.toAlgHom K A₀ F := by
        ext y
        change fRF (algebraMap A₀ R y) = algebraMap A₀ F y
        exact IsLocalization.lift_eq hunit_F y
      rw [halg]
    have hx_mem : x ∈ Set.range (algebraMap R F) := by
      have hcoord := (mem_range_deRhamMap_iff_coord_mem (F := F) p bR _).mp hreg i
      rwa [hbR_eq] at hcoord
    obtain ⟨rR, hrR⟩ := hx_mem
    obtain ⟨⟨a, s⟩, hsr⟩ := IsLocalization.surj pI.primeCompl rR
    have hs_not_dvd : ¬ (ϖ ∣ (s : A₀)) := by
      have hmem : (s : A₀) ∉ pI := s.2
      rwa [Ideal.mem_span_singleton] at hmem
    refine ⟨a, s, hs_not_dvd, ?_⟩
    have hrR' : fRF rR = x := hrR
    calc algebraMap A₀ F (s : A₀) * x
        = fRF (algebraMap A₀ R (s : A₀)) * fRF rR := by
            rw [IsLocalization.lift_eq, hrR']
      _ = fRF (rR * algebraMap A₀ R (s : A₀)) := by rw [← map_mul, mul_comm]
      _ = fRF (algebraMap A₀ R a) := by rw [hsr]
      _ = algebraMap A₀ F a := IsLocalization.lift_eq hunit_F a
  obtain ⟨N, r, hNr⟩ := ufd_mem_away_of_mem_atPrime (F := F) hg hloc
  -- Since `IsLocalization.Away g A`, `g ^ N` is a unit in `A`, so `x ∈ range (algebraMap A F)`!
  have hgA : IsUnit (algebraMap A₀ A g) := IsLocalization.Away.algebraMap_isUnit g
  refine ⟨algebraMap A₀ A r * ((hgA.unit⁻¹ : Aˣ) : A) ^ N, ?_⟩
  have h1 : (algebraMap A₀ F g) ^ N * algebraMap A F (algebraMap A₀ A r * ((hgA.unit⁻¹ : Aˣ) : A) ^ N) =
      algebraMap A₀ F r := by
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply A₀ A F, mul_left_comm, ← mul_pow,
      IsScalarTower.algebraMap_apply A₀ A F g, ← map_mul]
    have hu : algebraMap A₀ A g * ((hgA.unit⁻¹ : Aˣ) : A) = 1 := hgA.unit.mul_inv
    rw [hu, map_one, one_pow, mul_one]
  have hgF_ne : (algebraMap A₀ F g) ^ N ≠ 0 :=
    pow_ne_zero N ((map_ne_zero_iff _ (IsFractionRing.injective A₀ F)).mpr hg)
  exact mul_left_cancel₀ hgF_ne (h1.trans hNr.symm)

end UfdHeightOne

section LaurentTwoForms

variable {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]

private lemma isScalarTower_poly_laurent : IsScalarTower K D[X] D[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun k => by
    change algebraMap K D[T;T⁻¹] k = Polynomial.toLaurent (Polynomial.C (algebraMap K D k))
    rw [Polynomial.toLaurent_C, LaurentPolynomial.algebraMap_apply]

private def polyCoeffDerivFun (dS : Derivation K D D) (P : D[X]) : D[X] :=
  P.sum fun n d => Polynomial.monomial n (dS d)

private lemma polyCoeffDerivFun_coeff (dS : Derivation K D D) (P : D[X]) (m : ℕ) :
    (polyCoeffDerivFun dS P).coeff m = dS (P.coeff m) := by
  unfold polyCoeffDerivFun
  rw [Polynomial.sum_def]
  have hsum : ∀ s : Finset ℕ,
      (∑ n ∈ s, Polynomial.monomial n (dS (P.coeff n))).coeff m =
        if m ∈ s then dS (P.coeff m) else 0 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_monomial]
      by_cases hma : m = a
      · subst hma; simp [ha]
      · simp [hma]
  rw [hsum]
  split_ifs with hm
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hm, map_zero]

/-- Coefficient-wise extension of a `K`-derivation `dS : D → D` to `D[X] → D[X]`. -/
def polyCoeffDeriv (dS : Derivation K D D) : Derivation K D[X] D[X] where
  toFun := polyCoeffDerivFun dS
  map_add' P Q := by
    ext n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_add, Polynomial.coeff_add,
      polyCoeffDerivFun_coeff, polyCoeffDerivFun_coeff, map_add]
  map_smul' k P := by
    ext n
    rw [RingHom.id_apply, polyCoeffDerivFun_coeff, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, polyCoeffDerivFun_coeff, dS.map_smul]
  map_one_eq_zero' := by
    ext n
    change (polyCoeffDerivFun dS 1).coeff n = (0 : D[X]).coeff n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp
  leibniz' P Q := by
    ext n
    change (polyCoeffDerivFun dS (P * Q)).coeff n =
      (P * polyCoeffDerivFun dS Q + Q * polyCoeffDerivFun dS P).coeff n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_add, mul_comm Q (polyCoeffDerivFun dS P),
      Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [polyCoeffDerivFun_coeff, polyCoeffDerivFun_coeff, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, mul_comm (Q.coeff ij.2)]

lemma polyCoeffDeriv_coeff (dS : Derivation K D D) (P : D[X]) (n : ℕ) :
    (polyCoeffDeriv dS P).coeff n = dS (P.coeff n) :=
  polyCoeffDerivFun_coeff dS P n

lemma polyCoeffDeriv_C (dS : Derivation K D D) (d : D) :
    polyCoeffDeriv dS (Polynomial.C d) = Polynomial.C (dS d) := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma polyCoeffDeriv_X (dS : Derivation K D D) :
    polyCoeffDeriv dS (Polynomial.X : D[X]) = 0 := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

/-- `z`-derivative `d/dX` on `D[X]` as a `K`-derivation. -/
def polyZDeriv : Derivation K D[X] D[X] where
  toFun := Polynomial.derivative
  map_add' P Q := Polynomial.derivative_add
  map_smul' k P := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    have hC : algebraMap K D[X] k = Polynomial.C (algebraMap K D k) := rfl
    rw [hC, Polynomial.derivative_C_mul]
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' P Q := by
    change Polynomial.derivative (P * Q) = P • Polynomial.derivative Q + Q • Polynomial.derivative P
    simp only [Polynomial.derivative_mul, smul_eq_mul]
    ring

/-- Explicit 2-element `D[X]`-basis `{ds, dX}` of `Ω^1_{D[X]/K}` from a rank-1 `D`-basis `bD` of
`Ω^1_{D/K}`. -/
def polyKaehlerEquiv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    KaehlerDifferential K D[X] ≃ₗ[D[X]] (Fin 2 → D[X]) := by
  let derS : Derivation K D D := (bD.coord 0).compDer (KaehlerDifferential.D K D)
  let derPair : Derivation K D[X] (Fin 2 → D[X]) :=
    { toFun := fun P i => if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P
      map_add' := fun P Q => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (P + Q) else polyZDeriv (K := K) (D := D) (P + Q)) =
          (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P) +
          (if i = 0 then polyCoeffDeriv derS Q else polyZDeriv (K := K) (D := D) Q)
        split_ifs
        · exact map_add (polyCoeffDeriv derS) P Q
        · exact map_add (polyZDeriv (K := K) (D := D)) P Q
      map_smul' := fun k P => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (k • P) else polyZDeriv (K := K) (D := D) (k • P)) =
          k • (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P)
        split_ifs
        · exact (polyCoeffDeriv derS).map_smul k P
        · exact (polyZDeriv (K := K) (D := D)).map_smul k P
      map_one_eq_zero' := by
        funext i
        change (if i = 0 then polyCoeffDeriv derS 1 else polyZDeriv (K := K) (D := D) 1) = 0
        split_ifs
        · exact Derivation.map_one_eq_zero (polyCoeffDeriv derS)
        · exact Derivation.map_one_eq_zero (polyZDeriv (K := K) (D := D))
      leibniz' := fun P Q => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (P * Q) else polyZDeriv (K := K) (D := D) (P * Q)) =
          P • (if i = 0 then polyCoeffDeriv derS Q else polyZDeriv (K := K) (D := D) Q) +
          Q • (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P)
        split_ifs
        · exact Derivation.leibniz (polyCoeffDeriv derS) P Q
        · exact Derivation.leibniz (polyZDeriv (K := K) (D := D)) P Q }
  let fwd : KaehlerDifferential K D[X] →ₗ[D[X]] (Fin 2 → D[X]) := derPair.liftKaehlerDifferential
  let ds : KaehlerDifferential K D[X] := KaehlerDifferential.map K K D D[X] (bD 0)
  let dz : KaehlerDifferential K D[X] := KaehlerDifferential.D K D[X] Polynomial.X
  let bwd : (Fin 2 → D[X]) →ₗ[D[X]] KaehlerDifferential K D[X] :=
    { toFun := fun v => v 0 • ds + v 1 • dz
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun P v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add] }
  have hD_C : ∀ d : D, KaehlerDifferential.D K D[X] (Polynomial.C d) =
      Polynomial.C (derS d) • ds := by
    intro d
    have hd : KaehlerDifferential.D K D d = derS d • bD 0 := by
      have hrep := bD.sum_repr (KaehlerDifferential.D K D d)
      rw [Fin.sum_univ_one] at hrep
      exact hrep.symm
    have h1 : KaehlerDifferential.D K D[X] (Polynomial.C d) =
        KaehlerDifferential.map K K D D[X] (KaehlerDifferential.D K D d) :=
      (KaehlerDifferential.map_D K K D D[X] d).symm
    rw [h1, hd, map_smul, ← algebraMap_smul D[X] (derS d)]
    rfl
  have hleft : ∀ ω : KaehlerDifferential K D[X], bwd (fwd ω) = ω := by
    intro ω
    have hmem : ω ∈ Submodule.span D[X] (Set.range (KaehlerDifferential.D K D[X])) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨P, rfl⟩
      dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change polyCoeffDeriv derS P • ds + Polynomial.derivative P • dz = KaehlerDifferential.D K D[X] P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ =>
        simp only [map_add, add_smul, ← h₁, ← h₂]
        abel
      | monomial n d =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz (KaehlerDifferential.D K D[X]),
          hD_C d, Derivation.leibniz_pow]
        have hpc : polyCoeffDeriv derS (Polynomial.C d * Polynomial.X ^ n) =
            Polynomial.C (derS d) * Polynomial.X ^ n := by
          ext m
          rw [polyCoeffDeriv_coeff, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.C_mul_X_pow_eq_monomial]
          by_cases hnm : n = m <;> simp [hnm, Polynomial.coeff_monomial]
        rw [hpc]
        cases n with
        | zero =>
          simp only [pow_zero, mul_one, zero_smul, smul_zero, one_smul, Polynomial.derivative_C,
            add_zero, zero_add]
        | succ k =>
          have hder : Polynomial.derivative (Polynomial.C d * Polynomial.X ^ (k + 1)) =
              Polynomial.C d * ((k + 1 : ℕ) • Polynomial.X ^ k) := by
            rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, nsmul_eq_mul]
            simp
          rw [hder, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul D[X] (k + 1),
            ← Nat.cast_smul_eq_nsmul D[X] (k + 1)]
          change (Polynomial.C (derS d) * Polynomial.X ^ (k + 1)) • ds +
              (Polynomial.C d * (((k + 1 : ℕ) : D[X]) • Polynomial.X ^ k)) • dz =
            Polynomial.C d • ((k + 1 : ℕ) : D[X]) • Polynomial.X ^ k • dz +
              Polynomial.X ^ (k + 1) • Polynomial.C (derS d) • ds
          rw [smul_eq_mul, smul_smul, smul_smul, smul_smul, mul_comm (Polynomial.C (derS d)), add_comm]
          congr 2
          ring
    · simp
    · intro u v _ _ hu hv; simp [map_add, hu, hv]
    · intro P u _ hu; simp [map_smul, hu]
  have hright : ∀ v : Fin 2 → D[X], fwd (bwd v) = v := by
    intro v
    have hds : fwd ds = fun i => if i = 0 then 1 else 0 := by
      have hmap : ∀ η : KaehlerDifferential K D,
          fwd (KaehlerDifferential.map K K D D[X] η) =
            fun i => if i = 0 then Polynomial.C (bD.coord 0 η) else 0 := by
        intro η
        have hη : η ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
        · rintro _ ⟨d, rfl⟩
          rw [KaehlerDifferential.map_D]
          dsimp only [fwd]
          rw [Derivation.liftKaehlerDifferential_comp_D]
          funext i
          change (if i = 0 then polyCoeffDeriv derS (Polynomial.C d)
            else polyZDeriv (K := K) (D := D) (Polynomial.C d)) =
            if i = 0 then Polynomial.C (bD.coord 0 (KaehlerDifferential.D K D d)) else 0
          split_ifs
          · exact polyCoeffDeriv_C derS d
          · exact Polynomial.derivative_C
        · funext i; simp
        · intro u₁ u₂ _ _ h₁ h₂
          rw [map_add, map_add, h₁, h₂, map_add, map_add]
          funext i; dsimp only [Pi.add_apply]; split_ifs <;> simp
        · intro d u _ hu
          rw [map_smul, ← algebraMap_smul D[X] d, map_smul, hu, map_smul]
          funext i
          dsimp only [Pi.smul_apply, smul_eq_mul]
          split_ifs
          · simp
          · simp
      rw [hmap (bD 0)]
      funext i
      split_ifs
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      · rfl
    have hdz : fwd dz = fun i => if i = 0 then 0 else 1 := by
      dsimp only [fwd, dz]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      funext i
      change (if i = 0 then polyCoeffDeriv derS Polynomial.X
        else polyZDeriv (K := K) (D := D) Polynomial.X) = if i = 0 then 0 else 1
      split_ifs
      · exact polyCoeffDeriv_X derS
      · exact Polynomial.derivative_X
    change fwd (v 0 • ds + v 1 • dz) = v
    rw [map_add, map_smul, map_smul, hds, hdz]
    funext i
    fin_cases i <;> simp
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

/-- The 2-element `D[X]`-basis `{ds, dX}` of `Ω^1_{D[X]/K}`. -/
def polyKaehlerBasis (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 2) D[X] (KaehlerDifferential K D[X]) :=
  Module.Basis.ofEquivFun (polyKaehlerEquiv bD)

lemma polyKaehlerBasis_zero (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    polyKaehlerBasis bD 0 = KaehlerDifferential.map K K D D[X] (bD 0) := by
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (polyKaehlerEquiv bD)) 0
  change polyKaehlerBasis bD 0 = (polyKaehlerEquiv bD).symm (Pi.single 0 1) at hcoe
  rw [hcoe]
  change (Pi.single (M := fun _ : Fin 2 => D[X]) 0 1 0) • KaehlerDifferential.map K K D D[X] (bD 0) +
    (Pi.single (M := fun _ : Fin 2 => D[X]) 0 1 1) • KaehlerDifferential.D K D[X] Polynomial.X = _
  simp

lemma polyKaehlerBasis_one (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    polyKaehlerBasis bD 1 = KaehlerDifferential.D K D[X] Polynomial.X := by
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (polyKaehlerEquiv bD)) 1
  change polyKaehlerBasis bD 1 = (polyKaehlerEquiv bD).symm (Pi.single 1 1) at hcoe
  rw [hcoe]
  change (Pi.single (M := fun _ : Fin 2 => D[X]) 1 1 0) • KaehlerDifferential.map K K D D[X] (bD 0) +
    (Pi.single (M := fun _ : Fin 2 => D[X]) 1 1 1) • KaehlerDifferential.D K D[X] Polynomial.X = _
  simp

/-- Canonical `K`-algebra embedding `D[X] →ₐ[K] D[T;T⁻¹]` sending `X ↦ T 1`. -/
def toLaurentAlgHom (K D : Type u) [CommRing K] [CommRing D] [Algebra K D] :
    D[X] →ₐ[K] D[T;T⁻¹] :=
  letI : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  IsScalarTower.toAlgHom K D[X] D[T;T⁻¹]

/-- Canonical `K`-algebra embedding `D[X] →ₐ[K] D[T;T⁻¹]` sending `X ↦ T (-1)` (the chart at `∞`!). -/
def toLaurentInvAlgHom (K D : Type u) [CommRing K] [CommRing D] [Algebra K D] :
    D[X] →ₐ[K] D[T;T⁻¹] :=
  (Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹])).restrictScalars K

lemma toLaurentInvAlgHom_C (d : D) :
    toLaurentInvAlgHom K D (Polynomial.C d) = LaurentPolynomial.C d := by
  change Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹]) (Polynomial.C d) = _
  rw [Polynomial.aeval_C, LaurentPolynomial.C_eq_algebraMap]

lemma toLaurentInvAlgHom_X :
    toLaurentInvAlgHom K D Polynomial.X = LaurentPolynomial.T (-1) := by
  simp [toLaurentInvAlgHom]

/-- The 2-element `D[T;T⁻¹]`-basis `{ds, dz}` of `Ω^1_{D[T;T⁻¹]/K}`. -/
def laurentKaehlerBasis (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 2) D[T;T⁻¹] (KaehlerDifferential K D[T;T⁻¹]) := by
  haveI : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  exact ((polyKaehlerBasis bD).baseChange D[T;T⁻¹]).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K D[X] D[T;T⁻¹])

lemma laurentKaehlerBasis_zero (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    laurentKaehlerBasis bD 0 = KaehlerDifferential.map K K D D[T;T⁻¹] (bD 0) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  dsimp only [laurentKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, polyKaehlerBasis_zero]
  have hmap : ∀ η : KaehlerDifferential K D,
      KaehlerDifferential.map K K D[X] D[T;T⁻¹] (KaehlerDifferential.map K K D D[X] η) =
        KaehlerDifferential.map K K D D[T;T⁻¹] η := by
    intro η
    have hmem : η ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨d, rfl⟩
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
      change KaehlerDifferential.D K D[T;T⁻¹] (Polynomial.toLaurent (Polynomial.C d)) =
        KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.C d)
      rw [Polynomial.toLaurent_C]
    · simp
    · intro u v _ _ hu hv; simp [map_add, hu, hv]
    · intro d u _ hu
      rw [map_smul, ← algebraMap_smul D[X] d, map_smul, hu]
      have hC : algebraMap D[X] D[T;T⁻¹] (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d := by
        change Polynomial.toLaurent (Polynomial.C d) = LaurentPolynomial.C d
        exact Polynomial.toLaurent_C d
      rw [map_smul, ← algebraMap_smul D[T;T⁻¹] (algebraMap D D[X] d), hC, algebraMap_smul]
  exact hmap (bD 0)

lemma laurentKaehlerBasis_one (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    laurentKaehlerBasis bD 1 = KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T 1) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  dsimp only [laurentKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, polyKaehlerBasis_one,
    KaehlerDifferential.map_D]
  exact congrArg (KaehlerDifferential.D K D[T;T⁻¹]) Polynomial.toLaurent_X

/-- Unique 2-element subset `{0, 1}` of `Fin 2`. -/
private def fin2Top : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Fintype.card_fin 2⟩

private lemma powersetCard_fin2_eq (s : Set.powersetCard (Fin 2) 2) : s = fin2Top := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (by simp)

private lemma fin2_ofFinEmb_symm_eq (i : Fin 2) :
    Set.powersetCard.ofFinEmbEquiv.symm fin2Top i = i := by
  have h : ∀ g : Fin 2 ↪o Fin 2, ∀ j : Fin 2, g j = j := by
    intro g j
    have h01 : (g 0).val < (g 1).val := g.strictMono (by decide : (0 : Fin 2) < 1)
    have h0lt : (g 0).val < 2 := (g 0).isLt
    have h1lt : (g 1).val < 2 := (g 1).isLt
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · left; rfl
      · right; rfl
    rcases hj with rfl | rfl
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  exact h _ i

/-- The canonical 2-form generator `ds ∧ dz ∈ Ω^2_{D[T;T⁻¹]/K}`. -/
def laurentVolumeForm (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 :=
  (laurentKaehlerBasis bD).exteriorPower 2 fin2Top

lemma laurentVolumeForm_coe (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    (laurentVolumeForm bD).1 =
      ExteriorAlgebra.ι D[T;T⁻¹] (laurentKaehlerBasis bD 0) *
      ExteriorAlgebra.ι D[T;T⁻¹] (laurentKaehlerBasis bD 1) := by
  unfold laurentVolumeForm
  rw [exteriorPower.basis_apply]
  change ExteriorAlgebra.ιMulti D[T;T⁻¹] 2
    (fun i => laurentKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
  simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- Canonical `D[T;T⁻¹]`-linear isomorphism `Ω^2_{D[T;T⁻¹]/K} ≃ₗ[D[T;T⁻¹]] D[T;T⁻¹]` identifying
`P · (ds ∧ dz) ↔ P`. -/
def laurentTwoFormEquiv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 ≃ₗ[D[T;T⁻¹]] D[T;T⁻¹] :=
  let b2 := (laurentKaehlerBasis bD).exteriorPower 2
  { toFun := b2.coord fin2Top
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := fun P => P • laurentVolumeForm bD
    left_inv := fun ω => by
      have hrep := b2.sum_repr ω
      have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
        ext s; simp [powersetCard_fin2_eq s]
      rw [huniv, Finset.sum_singleton] at hrep
      exact hrep
    right_inv := fun P => by
      change b2.coord fin2Top (P • b2 fin2Top) = P
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] }

@[simp]
lemma laurentTwoFormEquiv_symm_apply (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (P : D[T;T⁻¹]) :
    (laurentTwoFormEquiv bD).symm P = P • laurentVolumeForm bD := rfl

private lemma laurent_coeff_C_mul (d : D) (P : D[T;T⁻¹]) (n : ℤ) :
    (LaurentPolynomial.C d * P).coeff n = d * P.coeff n := by
  have h : LaurentPolynomial.C d * P = d • P := by
    rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
  rw [h, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The `D`-linear Laurent `z⁻¹`-residue map `Ω^2_{D[T;T⁻¹]/K} →ₗ[D] Ω^1_{D/K}`,
sending `P · (ds ∧ dz) ↦ -(coeff_{-1} P) · ds`. -/
def laurentRes (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 →ₗ[D] deRhamModule K D 1 where
  toFun ω :=
    -(((laurentTwoFormEquiv bD ω).coeff (-1)) •
      (⟨ExteriorAlgebra.ι D (bD 0), by simp⟩ : deRhamModule K D 1))
  map_add' ω₁ ω₂ := by
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, neg_add]
  map_smul' d ω := by
    have hsm : laurentTwoFormEquiv bD (d • ω) = LaurentPolynomial.C d * laurentTwoFormEquiv bD ω := by
      have h1 : d • ω = LaurentPolynomial.C d • ω := by
        rw [LaurentPolynomial.C_eq_algebraMap, algebraMap_smul]
      rw [h1, map_smul, smul_eq_mul]
    simp only [RingHom.id_apply]
    rw [hsm, laurent_coeff_C_mul, mul_smul, smul_neg]

lemma laurentRes_apply (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (P : D[T;T⁻¹]) :
    laurentRes bD (P • laurentVolumeForm bD) =
      -(P.coeff (-1) • (⟨ExteriorAlgebra.ι D (bD 0), by simp⟩ : deRhamModule K D 1)) := by
  have h1 : laurentTwoFormEquiv bD (P • laurentVolumeForm bD) = P :=
    (laurentTwoFormEquiv bD).apply_symm_apply P
  simp only [laurentRes, LinearMap.coe_mk, AddHom.coe_mk, h1]

/-- Any 2-form regular on `D[z]` (`Polynomial D`) has zero Laurent `z⁻¹`-residue. -/
theorem laurentRes_map_poly (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[X] 2) :
    laurentRes bD (deRhamMap (toLaurentAlgHom K D) 2 ω) = 0 := by
  let b2P := (polyKaehlerBasis bD).exteriorPower 2
  have hrep := b2P.sum_repr ω
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
    ext s; simp [powersetCard_fin2_eq s]
  rw [huniv, Finset.sum_singleton] at hrep
  rw [← hrep, deRhamMap_smul]
  have hvol : deRhamMap (toLaurentAlgHom K D) 2 (b2P fin2Top) = laurentVolumeForm bD := by
    apply Subtype.ext
    rw [laurentVolumeForm_coe]
    have hb2P_coe : (b2P fin2Top).1 =
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 0) *
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 1) := by
      dsimp only [b2P]
      rw [exteriorPower.basis_apply]
      change ExteriorAlgebra.ιMulti D[X] 2
        (fun i => polyKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
      simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rfl
    change deRhamAlgMap (toLaurentAlgHom K D) (b2P fin2Top).1 = _
    rw [hb2P_coe, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 2
    · rw [polyKaehlerBasis_zero, laurentKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D]
        change KaehlerDifferential.D K D[T;T⁻¹] (Polynomial.toLaurent (Polynomial.C d)) =
          KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.C d)
        rw [Polynomial.toLaurent_C]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        rw [map_smul, ← algebraMap_smul D[X] d, kaehlerMap_smul, hu, map_smul,
          ← algebraMap_smul D[T;T⁻¹] d]
        have hC : toLaurentAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d := by
          change Polynomial.toLaurent (Polynomial.C d) = LaurentPolynomial.C d
          exact Polynomial.toLaurent_C d
        rw [hC]
    · rw [polyKaehlerBasis_one, laurentKaehlerBasis_one, kaehlerMap_D]
      exact congrArg (KaehlerDifferential.D K D[T;T⁻¹]) Polynomial.toLaurent_X
  rw [hvol, laurentRes_apply]
  have hc0 : (toLaurentAlgHom K D (b2P.repr ω fin2Top)).coeff (-1) = 0 := by
    change (Polynomial.toLaurent (b2P.repr ω fin2Top)).coeff (-1) = 0
    rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    change (n : ℤ) = -1 at hn
    omega
  rw [hc0, zero_smul, neg_zero]

/-- Any 2-form regular on `D[z⁻¹]` (via `toLaurentInvAlgHom : X ↦ T (-1)`) has zero Laurent
`z⁻¹`-residue, because `d(z⁻¹) = -z⁻² dz` shifts all powers to `≤ -2`. -/
theorem laurentRes_map_polyInv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[X] 2) :
    laurentRes bD (deRhamMap (toLaurentInvAlgHom K D) 2 ω) = 0 := by
  let b2P := (polyKaehlerBasis bD).exteriorPower 2
  have hrep := b2P.sum_repr ω
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
    ext s; simp [powersetCard_fin2_eq s]
  rw [huniv, Finset.sum_singleton] at hrep
  rw [← hrep, deRhamMap_smul]
  -- Compute `D(T (-1)) = -(T (-2)) • D(T 1)` in `Ω^1_{D[T;T⁻¹]/K}`!
  have hDTneg : KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T (-1)) =
      -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T 1) := by
    have hmul : (LaurentPolynomial.T (1 : ℤ) : D[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have h0 := congrArg (KaehlerDifferential.D K D[T;T⁻¹]) hmul
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    have h1 := congrArg (fun x => (LaurentPolynomial.T (-1) : D[T;T⁻¹]) • x) h0
    rw [smul_zero, smul_add, smul_smul, smul_smul, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add] at h1
    have h10 : (-1 : ℤ) + 1 = 0 := by omega
    have h11 : (-1 : ℤ) + -1 = -2 := by omega
    rw [h10, h11, LaurentPolynomial.T_zero, one_smul] at h1
    exact (eq_neg_of_add_eq_zero_left h1).trans (by rw [neg_smul])
  have hvol : deRhamMap (toLaurentInvAlgHom K D) 2 (b2P fin2Top) =
      -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • laurentVolumeForm bD := by
    apply Subtype.ext
    rw [SetLike.val_smul, laurentVolumeForm_coe]
    have hb2P_coe : (b2P fin2Top).1 =
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 0) *
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 1) := by
      dsimp only [b2P]
      rw [exteriorPower.basis_apply]
      change ExteriorAlgebra.ιMulti D[X] 2
        (fun i => polyKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
      simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rfl
    change deRhamAlgMap (toLaurentInvAlgHom K D) (b2P fin2Top).1 = _
    rw [hb2P_coe, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    have h0 : kaehlerMap (toLaurentInvAlgHom K D) (polyKaehlerBasis bD 0) =
        laurentKaehlerBasis bD 0 := by
      rw [polyKaehlerBasis_zero, laurentKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D]
        have hC : toLaurentInvAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d :=
          toLaurentInvAlgHom_C d
        rw [hC]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        have hC : toLaurentInvAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d :=
          toLaurentInvAlgHom_C d
        rw [map_smul, ← algebraMap_smul D[X] d, kaehlerMap_smul, hC, hu, map_smul,
          ← algebraMap_smul D[T;T⁻¹] d]
    have h1 : kaehlerMap (toLaurentInvAlgHom K D) (polyKaehlerBasis bD 1) =
        -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • laurentKaehlerBasis bD 1 := by
      rw [polyKaehlerBasis_one, laurentKaehlerBasis_one, kaehlerMap_D, toLaurentInvAlgHom_X, hDTneg]
    rw [h0, h1, map_smul, mul_smul_comm]
  rw [hvol, smul_smul, laurentRes_apply]
  -- Show `(toLaurentInvAlgHom K D P * -(T (-2))).coeff (-1) = 0` for every `P : D[X]`!
  have hc0 : ∀ P : D[X],
      (toLaurentInvAlgHom K D P * -(LaurentPolynomial.T (-2) : D[T;T⁻¹])).coeff (-1) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
    | monomial n d =>
      have hmon : toLaurentInvAlgHom K D (Polynomial.monomial n d) =
          LaurentPolynomial.C d * LaurentPolynomial.T (-(n : ℤ)) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurentInvAlgHom_C,
          toLaurentInvAlgHom_X, LaurentPolynomial.T_pow]
        simp
      rw [hmon, mul_neg, mul_assoc, ← LaurentPolynomial.T_add, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, laurent_coeff_C_mul, LaurentPolynomial.T_apply]
      have hne : -(n : ℤ) + -2 ≠ -1 := by omega
      simp [hne]
  rw [hc0, zero_smul, neg_zero]

end LaurentTwoForms

section LaurentTraceRegularity

/-- **Laurent 2-Form Trace Regularity (`trace_twoForm_regular_laurent`):**
For a char-0 field `K`, any UFD `D` over `K` with rank-1 Kähler module `Ω^1_{D/K}` (in particular
any char-0 DVR `O_v` with uniformizer `s` or its fraction field `L = Frac(O_v)`), `A = D[T;T⁻¹]`,
fraction field `F = Frac(A)`, finite field extension `M / F`, and any integral `A`-algebra `B`
mapping into `M`, every `θ ∈ Ω^2_{B/K}` satisfies
`deRhamTrace K F M 2 (map θ) ∈ range (Ω^2_{A/K} → Ω^2_{F/K})`. -/
theorem trace_twoForm_regular_laurent
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  exact ufd_away_trace_deRham_regular (K := K) (A₀ := D[X]) (A := D[T;T⁻¹]) (F := F) (M := M)
    (g := Polynomial.X) Polynomial.X_ne_zero B 2 θ

/-- Injectivity of `Ω^2_{D[T;T⁻¹]/K} → Ω^2_{F/K}` when `F = Frac(D[T;T⁻¹])`. -/
lemma deRhamMap_laurent_two_injective
    {K D F : Type u} [CommRing K] [CommRing D] [IsDomain D] [Field F]
    [Algebra K D] [Algebra K F] [Algebra D[T;T⁻¹] F]
    [IsScalarTower K D[T;T⁻¹] F] [IsFractionRing D[T;T⁻¹] F]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Function.Injective (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2) := by
  let b2 := (laurentKaehlerBasis bD).exteriorPower 2
  intro ω₁ ω₂ hEq
  have hcoord : ∀ i, (deRhamBasisFraction (F := F) 2 b2).coord i
      (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 ω₁) =
      (deRhamBasisFraction (F := F) 2 b2).coord i
      (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 ω₂) := fun i => congrArg _ hEq
  apply b2.ext_elem
  intro i
  apply IsFractionRing.injective D[T;T⁻¹] F
  simpa [deRhamBasisFraction_coord_map (F := F) 2 b2] using hcoord i

/-- **Regular Laurent Trace Residue:** Extract the unique preimage of `Tr_{M/F}(map θ)` in
`Ω^2_{D[T;T⁻¹]/K}` and take its `z⁻¹`-residue `-coeff_{-1}(Tr(θ)) · ds ∈ Ω^1_{D/K}`. -/
def laurentTraceRes
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) : deRhamModule K D 1 :=
  laurentRes bD (Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
    (M := M) bD B θ))

lemma laurentTraceRes_spec
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) (η : deRhamModule K D[T;T⁻¹] 2)
    (hη : have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
          have : Algebra.IsSeparable F M := inferInstance
          deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η =
            deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ)) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ = laurentRes bD η := by
  have hch := Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
    (M := M) bD B θ)
  have heq : Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
      (M := M) bD B θ) = η :=
    deRhamMap_laurent_two_injective (K := K) (D := D) (F := F) bD (hch.trans hη.symm)
  exact congrArg (laurentRes bD) heq

lemma laurentTraceRes_add
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ₁ θ₂ : deRhamModule K B 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (θ₁ + θ₂) =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₁ +
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₂ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  let η₁ := Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₁)
  let η₂ := Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₂)
  have h₁ : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η₁ =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ₁) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₁)
  have h₂ : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η₂ =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ₂) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₂)
  have hadd : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 (η₁ + η₂) =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (θ₁ + θ₂)) := by
    rw [map_add, h₁, h₂, map_add, map_add]
  rw [laurentTraceRes_spec bD B (θ₁ + θ₂) (η₁ + η₂) hadd, map_add]
  rfl

lemma laurentTraceRes_sub
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ₁ θ₂ : deRhamModule K B 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (θ₁ - θ₂) =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₁ -
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₂ := by
  have h := laurentTraceRes_add (K := K) (D := D) (F := F) (M := M) bD B (θ₁ - θ₂) θ₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Vanishing of `laurentTraceRes` on 2-forms pulled back from an integral `D[z]`-algebra `B₀`. -/
theorem laurentTraceRes_vanish_of_poly
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B B₀ : Type u) [CommRing B] [CommRing B₀]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K B₀] [Algebra D[X] B₀] [Algebra B₀ M]
    [IsScalarTower K D[X] B₀] [IsScalarTower K B₀ M] [IsScalarTower D[X] B₀ M]
    [Algebra.IsIntegral D[X] B₀]
    (res₀ : B₀ →ₐ[K] B)
    (hres₀ : (IsScalarTower.toAlgHom K B M).comp res₀ = IsScalarTower.toAlgHom K B₀ M)
    (θ₀ : deRhamModule K B₀ 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (deRhamMap res₀ 2 θ₀) = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  have h1 : IsLocalization.Away (1 : D[X]) D[X] :=
    IsLocalization.away_of_isUnit_of_bijective D[X] isUnit_one Function.bijective_id
  have hreg := ufd_away_trace_deRham_regular (K := K) (A₀ := D[X]) (A := D[X]) (F := F) (M := M)
    (g := 1) one_ne_zero B₀ 2 θ₀
  obtain ⟨η₀, hη₀⟩ := hreg
  have hcomp_map : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2
      (deRhamMap (toLaurentAlgHom K D) 2 η₀) =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (deRhamMap res₀ 2 θ₀)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, hres₀]
    have halg : (IsScalarTower.toAlgHom K D[T;T⁻¹] F).comp (toLaurentAlgHom K D) =
        IsScalarTower.toAlgHom K D[X] F :=
      AlgHom.ext fun P => by
        change algebraMap D[T;T⁻¹] F (algebraMap D[X] D[T;T⁻¹] P) = algebraMap D[X] F P
        rw [← IsScalarTower.algebraMap_apply D[X] D[T;T⁻¹] F]
    rw [halg, hη₀]
  rw [laurentTraceRes_spec bD B _ _ hcomp_map]
  exact laurentRes_map_poly bD η₀

/-- Vanishing of `laurentTraceRes` on 2-forms pulled back from an integral `D[z⁻¹]`-algebra `Binf`
(embedded via `toLaurentInvAlgHom : X ↦ T (-1)`). -/
theorem laurentTraceRes_vanish_of_polyInv
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B Binf : Type u) [CommRing B] [CommRing Binf]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K Binf] [Algebra Binf M] [IsScalarTower K Binf M]
    (φinf : D[X] →ₐ[K] Binf)
    (hintInf : ∀ b : Binf, @IsIntegral D[X] Binf _ _ φinf.toRingHom.toAlgebra b)
    (resInf : Binf →ₐ[K] B)
    (hresInf : (IsScalarTower.toAlgHom K B M).comp resInf = IsScalarTower.toAlgHom K Binf M)
    (hcompat : (IsScalarTower.toAlgHom K Binf M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    (θinf : deRhamModule K Binf 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (deRhamMap resInf 2 θinf) = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  -- Construct the inverted `D[X]`-algebra structure inside `hreg` so local instances never shadow `Algebra D[X] F`!
  let fInvF : D[X] →ₐ[K] F := (IsScalarTower.toAlgHom K D[T;T⁻¹] F).comp (toLaurentInvAlgHom K D)
  have hreg : deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K Binf M) 2 θinf) ∈
      LinearMap.range (deRhamMap fInvF 2) := by
    let algInvF : Algebra D[X] F := fInvF.toRingHom.toAlgebra
    let algInvM : Algebra D[X] M := ((algebraMap F M).comp fInvF.toRingHom).toAlgebra
    let algInvB : Algebra D[X] Binf := φinf.toRingHom.toAlgebra
    have hKInvF : @IsScalarTower K D[X] F _ algInvF.toSMul _ := by
      let := algInvF
      exact IsScalarTower.of_algebraMap_eq fun k => (fInvF.commutes k).symm
    have hKInvM : @IsScalarTower K D[X] M _ algInvM.toSMul _ := by
      let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun k => by
        change algebraMap K M k = algebraMap F M (fInvF (algebraMap K D[X] k))
        rw [fInvF.commutes, ← IsScalarTower.algebraMap_apply K F M]
    have hInvFM : @IsScalarTower D[X] F M algInvF.toSMul _ algInvM.toSMul := by
      let := algInvF; let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hKInvB : @IsScalarTower K D[X] Binf _ algInvB.toSMul _ := by
      let := algInvB
      exact IsScalarTower.of_algebraMap_eq fun k => (φinf.commutes k).symm
    have hInvBM : @IsScalarTower D[X] Binf M algInvB.toSMul _ algInvM.toSMul := by
      let := algInvB; let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun P => by
        have h := AlgHom.congr_fun hcompat P
        change algebraMap F M (algebraMap D[T;T⁻¹] F (toLaurentInvAlgHom K D P)) =
          algebraMap Binf M (φinf P)
        have h' : algebraMap Binf M (φinf P) =
            algebraMap D[T;T⁻¹] M (toLaurentInvAlgHom K D P) := h
        rw [h', IsScalarTower.algebraMap_apply D[T;T⁻¹] F M]
    let invEquiv : D[T;T⁻¹] ≃ₐ[K] D[T;T⁻¹] := (LaurentPolynomial.invert (R := D)).restrictScalars K
    have hinv_comp : ∀ P : D[X], toLaurentInvAlgHom K D P = invEquiv (toLaurentAlgHom K D P) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial n d =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurentInvAlgHom_C, toLaurentInvAlgHom_X]
        change LaurentPolynomial.C d * LaurentPolynomial.T (-1) ^ n =
          LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C d * Polynomial.X ^ n))
        rw [Polynomial.toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C,
          LaurentPolynomial.invert_T, LaurentPolynomial.T_pow]
        simp
    have hFracInv : @IsFractionRing D[X] _ F _ algInvF := by
      let := algInvF
      have hinj : Function.Injective fInvF := by
        have h1 : ∀ P : D[X], fInvF P = algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P)) := by
          intro P; exact congrArg (algebraMap D[T;T⁻¹] F) (hinv_comp P)
        intro P₁ P₂ hEq
        have hEq' : algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P₁)) =
            algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P₂)) := by
          rwa [← h1 P₁, ← h1 P₂]
        exact Polynomial.toLaurent_injective (invEquiv.injective (IsFractionRing.injective D[T;T⁻¹] F hEq'))
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨P, hP⟩
        exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff fInvF hinj).mpr (nonZeroDivisors.ne_zero hP))
      · intro x
        obtain ⟨⟨P, Q⟩, hQx⟩ := IsLocalization.surj D[T;T⁻¹]⁰ x
        let P' := invEquiv.symm P
        let Q' := invEquiv.symm Q.1
        obtain ⟨⟨p₀, ⟨_, m₁, rfl⟩⟩, hp₀⟩ :=
          IsLocalization.surj (Submonoid.powers (Polynomial.X : D[X])) P'
        obtain ⟨⟨q₀, ⟨_, m₂, rfl⟩⟩, hq₀⟩ :=
          IsLocalization.surj (Submonoid.powers (Polynomial.X : D[X])) Q'
        have hp₀' : P' * algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁) = algebraMap D[X] D[T;T⁻¹] p₀ := hp₀
        have hq₀' : Q' * algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂) = algebraMap D[X] D[T;T⁻¹] q₀ := hq₀
        have hq₀_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hq₀'
          have hQ'_ne : Q' ≠ 0 := fun h => nonZeroDivisors.ne_zero Q.2 (by
            simpa [Q'] using congrArg invEquiv h)
          have hX_ne : algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂) ≠ 0 := by
            rw [LaurentPolynomial.algebraMap_X_pow]
            exact (LaurentPolynomial.isUnit_T _).ne_zero
          exact mul_ne_zero hQ'_ne hX_ne hq₀'
        refine ⟨⟨p₀ * Polynomial.X ^ m₂, ⟨q₀ * Polynomial.X ^ m₁,
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hq₀_ne (pow_ne_zero m₁ Polynomial.X_ne_zero))⟩⟩, ?_⟩
        have hcomp_eq : ∀ R : D[X], fInvF R = algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] R)) :=
          fun R => congrArg (algebraMap D[T;T⁻¹] F) (hinv_comp R)
        change x * fInvF (q₀ * Polynomial.X ^ m₁) = fInvF (p₀ * Polynomial.X ^ m₂)
        rw [hcomp_eq, hcomp_eq]
        simp only [map_mul, ← hq₀', ← hp₀', P', Q', AlgEquiv.apply_symm_apply]
        have hQx' : x * algebraMap D[T;T⁻¹] F Q.1 = algebraMap D[T;T⁻¹] F P := hQx
        calc x * (algebraMap D[T;T⁻¹] F Q.1 * algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))))
            = (x * algebraMap D[T;T⁻¹] F Q.1) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) := by ring
          _ = algebraMap D[T;T⁻¹] F P *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) := by rw [hQx']
      · intro x y hxy
        exact ⟨1, by simp [hinj hxy]⟩
    have h1 : IsLocalization.Away (1 : D[X]) D[X] :=
      IsLocalization.away_of_isUnit_of_bijective D[X] isUnit_one Function.bijective_id
    have hIntB : @Algebra.IsIntegral D[X] Binf _ _ algInvB := ⟨hintInf⟩
    let := algInvF
    let := algInvM
    let := algInvB
    have := hKInvF
    have := hKInvM
    have := hInvFM
    have := hKInvB
    have := hInvBM
    have := hFracInv
    have := hIntB
    exact ufd_away_trace_deRham_regular (K := K) (A₀ := D[X]) (A := D[X]) (F := F) (M := M)
      (g := 1) one_ne_zero Binf 2 θinf
  obtain ⟨ηinf, hηinf⟩ := hreg
  have hcomp_map : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2
      (deRhamMap (toLaurentInvAlgHom K D) 2 ηinf) =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (deRhamMap resInf 2 θinf)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, hresInf]
    exact hηinf
  rw [laurentTraceRes_spec bD B _ _ hcomp_map]
  exact laurentRes_map_polyInv bD ηinf

end LaurentTraceRegularity

section LaurentBaseChange

/-- Base-change of a rank-1 `D`-basis `bD` of `Ω^1_{D/K}` along a formally étale extension
`D → L` (in particular `D → Frac(D)`). -/
def baseChangeKaehlerBasis {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 1) L (KaehlerDifferential K L) :=
  (bD.baseChange L).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K D L)

lemma baseChangeKaehlerBasis_zero {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    baseChangeKaehlerBasis bD 0 = KaehlerDifferential.map K K D L (bD 0) := by
  dsimp only [baseChangeKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]

/-- Canonical `K`-algebra coefficient base-change `D[T;T⁻¹] →ₐ[K] L[T;T⁻¹]`. -/
def laurentBaseChangeAlgHom (K D L : Type u) [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] :
    D[T;T⁻¹] →ₐ[K] L[T;T⁻¹] :=
  AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L)

lemma laurentBaseChangeAlgHom_C {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] (d : D) :
    laurentBaseChangeAlgHom K D L (LaurentPolynomial.C d) =
      LaurentPolynomial.C (algebraMap D L d) := by
  change AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L) (AddMonoidAlgebra.single 0 d) =
    AddMonoidAlgebra.single 0 (algebraMap D L d)
  rw [AddMonoidAlgebra.mapAlgHom_single]
  rfl

lemma laurentBaseChangeAlgHom_T {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] (n : ℤ) :
    laurentBaseChangeAlgHom K D L (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L) (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapAlgHom_single, map_one]

/-- Compatibility of `laurentRes` with formally étale base change `D → L` (e.g. `O_v → Frac(O_v)`). -/
theorem laurentRes_baseChange {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[T;T⁻¹] 2) :
    deRhamMap (IsScalarTower.toAlgHom K D L) 1 (laurentRes bD ω) =
      laurentRes (baseChangeKaehlerBasis bD) (deRhamMap (laurentBaseChangeAlgHom K D L) 2 ω) := by
  let bL := baseChangeKaehlerBasis (L := L) bD
  let φ := laurentBaseChangeAlgHom K D L
  let P : D[T;T⁻¹] := laurentTwoFormEquiv bD ω
  have hω : ω = P • laurentVolumeForm bD := ((laurentTwoFormEquiv bD).symm_apply_apply ω).symm
  rw [hω, laurentRes_apply, deRhamMap_smul]
  have hvol : deRhamMap φ 2 (laurentVolumeForm bD) = laurentVolumeForm bL := by
    apply Subtype.ext
    rw [laurentVolumeForm_coe bL]
    change deRhamAlgMap φ (laurentVolumeForm bD).1 = _
    rw [laurentVolumeForm_coe bD, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 2
    · rw [laurentKaehlerBasis_zero bD, laurentKaehlerBasis_zero bL, baseChangeKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D,
          KaehlerDifferential.map_D]
        change KaehlerDifferential.D K L[T;T⁻¹] (φ (LaurentPolynomial.C d)) =
          KaehlerDifferential.D K L[T;T⁻¹] (LaurentPolynomial.C (algebraMap D L d))
        rw [laurentBaseChangeAlgHom_C]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        rw [map_smul, ← algebraMap_smul D[T;T⁻¹] d, kaehlerMap_smul, hu, map_smul,
          ← algebraMap_smul L d, map_smul, ← algebraMap_smul L[T;T⁻¹] (algebraMap D L d)]
        have hC : φ (algebraMap D D[T;T⁻¹] d) = algebraMap L L[T;T⁻¹] (algebraMap D L d) :=
          laurentBaseChangeAlgHom_C d
        rw [hC]
    · rw [laurentKaehlerBasis_one bD, laurentKaehlerBasis_one bL, kaehlerMap_D]
      exact congrArg (KaehlerDifferential.D K L[T;T⁻¹]) (laurentBaseChangeAlgHom_T 1)
  rw [hvol, laurentRes_apply]
  rw [map_neg, deRhamMap_smul]
  congr 1
  have hcoeff : (φ P).coeff (-1) = algebraMap D L (P.coeff (-1)) :=
    AddMonoidAlgebra.coeff_mapAlgHom (IsScalarTower.toAlgHom K D L) P (-1)
  rw [hcoeff]
  congr 1
  apply Subtype.ext
  change deRhamAlgMap (IsScalarTower.toAlgHom K D L) (ExteriorAlgebra.ι D (bD 0)) =
    ExteriorAlgebra.ι L (bL 0)
  rw [deRhamAlgMap_ι, baseChangeKaehlerBasis_zero]
  congr 1
  have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨d, rfl⟩
    rw [kaehlerMap_D, KaehlerDifferential.map_D]; rfl
  · simp
  · intro u v _ _ hu hv; simp [map_add, hu, hv]
  · intro d u _ hu
    rw [kaehlerMap_smul, map_smul, hu, ← algebraMap_smul L d]; rfl

/-- Compatibility of `laurentTraceRes` under localization to the generic fiber `D → L = Frac(D)`:
for a common rational function field `F = Frac(D[T;T⁻¹]) = Frac(L[T;T⁻¹])`, finite `M / F`, and
`j : B →ₐ[K] BL` compatible with `M`, the map `Ω^1_{D/K} → Ω^1_{L/K}` sends
`laurentTraceRes bD B θ` to `laurentTraceRes (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ)`. -/
theorem laurentTraceRes_baseChange
    {K D L F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing L[X] F] [IsFractionRing L[T;T⁻¹] F]
    [FiniteDimensional F M]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B BL : Type u) [CommRing B] [CommRing BL]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K BL] [Algebra L[T;T⁻¹] BL] [Algebra BL M]
    [IsScalarTower K L[T;T⁻¹] BL] [IsScalarTower K BL M] [IsScalarTower L[T;T⁻¹] BL M]
    [Algebra.IsIntegral L[T;T⁻¹] BL]
    (j : B →ₐ[K] BL)
    (hjM : (IsScalarTower.toAlgHom K BL M).comp j = IsScalarTower.toAlgHom K B M)
    (θ : deRhamModule K B 2) :
    haveI : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    deRhamMap (IsScalarTower.toAlgHom K D L) 1
        (laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ) =
      laurentTraceRes (K := K) (D := L) (F := F) (M := M)
        (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ) := by
  have : Algebra.FormallyEtale D L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  let η : deRhamModule K D[T;T⁻¹] 2 :=
    Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ)
  have hη : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ)
  let ηL : deRhamModule K L[T;T⁻¹] 2 := deRhamMap (laurentBaseChangeAlgHom K D L) 2 η
  have hηL : deRhamMap (IsScalarTower.toAlgHom K L[T;T⁻¹] F) 2 ηL =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K BL M) 2 (deRhamMap j 2 θ)) := by
    dsimp only [ηL]
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hLF, hη,
      ← LinearMap.comp_apply, ← deRhamMap_comp, hjM]
  rw [laurentTraceRes_spec (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ) ηL hηL]
  exact laurentRes_baseChange bD η

end LaurentBaseChange

/-! ## Part 3A: 2-Open Affine Acyclicity Bridge & Regular Residue on Finite `ℙ¹`-Covers -/

section TwoOpenAffineBridge

variable {K : Type u} [CommRing K]

private lemma opensInter_mono {X : Scheme.{u}} {m : ℕ} {V V' : Fin m → X.Opens}
    (h : ∀ i, V i ≤ V' i) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ opensInter V' α :=
  iInf_mono fun k => h (α k)

/-- Componentwise restriction of Čech cochains along `V i ≤ V' i`. -/
def cechRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} (h : ∀ i, V i ≤ V' i) (p q : ℕ) :
    cechObj sX V' p q →ₗ[K] cechObj sX V p q where
  toFun c α := deRhamSecRes sX (opensInter_mono h α) p (c α)
  map_add' _ _ := by funext α; exact (deRhamSecRes sX _ p).map_add _ _
  map_smul' _ _ := by funext α; exact (deRhamSecRes sX _ p).map_smul _ _

lemma cechRes_comp_apply {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V₁ V₂ V₃ : Fin m → X.Opens} (h₁₂ : ∀ i, V₁ i ≤ V₂ i) (h₂₃ : ∀ i, V₂ i ≤ V₃ i)
    (p q : ℕ) (c : cechObj sX V₃ p q) :
    cechRes sX h₁₂ p q (cechRes sX h₂₃ p q c) =
      cechRes sX (fun i => (h₁₂ i).trans (h₂₃ i)) p q c := by
  funext α
  exact deRhamSecRes_comp_apply sX _ _ p (c α)

lemma cechDiff_cechRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} (h : ∀ i, V i ≤ V' i) (p q : ℕ) (c : cechObj sX V' p q) :
    cechDiff sX V p q (cechRes sX h p q c) =
      cechRes sX h p (q + 1) (cechDiff sX V' p q c) := by
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face V α k) p
        (deRhamSecRes sX (opensInter_mono h (α ∘ k.succAbove)) p (c (α ∘ k.succAbove))) =
    deRhamMap (secRes sX (opensInter_mono h α)) p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V' α k) p (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

lemma cechRes_cechAug {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} {U U' : X.Opens}
    (hV : ∀ i, V i ≤ V' i) (hU : U ≤ U') (hVU : ∀ i, V i ≤ U) (hV'U' : ∀ i, V' i ≤ U')
    (p : ℕ) (ω : deRhamSec sX U' p) :
    cechRes sX hV p 0 (cechAug sX V' U' hV'U' p ω) =
      cechAug sX V U hVU p (deRhamSecRes sX hU p ω) := by
  funext α
  exact (deRhamSecRes_comp_apply sX _ _ p ω).trans (deRhamSecRes_comp_apply sX _ _ p ω).symm

lemma secRes_comp_secPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) :
    (secRes sX' hV).comp (secPullback hf h₂) = (secPullback hf h₁).comp (secRes sX hU) := by
  ext x
  change (f.appLE U₂ V₂ h₂ ≫ X'.presheaf.map (homOfLE hV).op).hom x =
    (X.presheaf.map (homOfLE hU).op ≫ f.appLE U₁ V₁ h₁).hom x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

lemma deRhamSecRes_secPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂)
    (p : ℕ) (ω : deRhamSec sX U₂ p) :
    deRhamSecRes sX' hV p (deRhamMap (secPullback hf h₂) p ω) =
      deRhamMap (secPullback hf h₁) p (deRhamSecRes sX hU p ω) := by
  rw [deRhamSecRes, deRhamSecRes, ← LinearMap.comp_apply, ← deRhamMap_comp,
    ← LinearMap.comp_apply, ← deRhamMap_comp, secRes_comp_secPullback hf hU hV h₁ h₂]

private lemma opensInter_preimage_le {X' X : Scheme.{u}} (f : X' ⟶ X)
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ f ⁻¹ᵁ opensInter W α := by
  intro x hx
  have h1 : ∀ k, f.base x ∈ W (α k) := fun k => hVW (α k) ((opensInter_le V α k) hx)
  exact (mem_opensInter W α (f.base x)).mpr h1

/-- Pullback of Čech cochains along a `K`-morphism `f : X' ⟶ X` (`f ≫ sX = sX'`) and any
componentwise inclusion `V i ≤ f ⁻¹ᵁ W i`. -/
def cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    (p q : ℕ) :
    cechObj sX W p q →ₗ[K] cechObj sX' V p q where
  toFun c α := deRhamMap (secPullback hf (opensInter_preimage_le f hVW α)) p (c α)
  map_add' _ _ := by funext α; exact (deRhamMap _ p).map_add _ _
  map_smul' _ _ := by funext α; exact (deRhamMap _ p).map_smul _ _

lemma cechDiff_cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    (p q : ℕ) (c : cechObj sX W p q) :
    cechDiff sX' V p q (cechPullback hf hVW p q c) =
      cechPullback hf hVW p (q + 1) (cechDiff sX W p q c) := by
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX' (opensInter_le_face V α k) p
        (deRhamMap (secPullback hf (opensInter_preimage_le f hVW (α ∘ k.succAbove))) p
          (c (α ∘ k.succAbove))) =
    deRhamMap (secPullback hf (opensInter_preimage_le f hVW α)) p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face W α k) p (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, deRhamSecRes_secPullback hf]

lemma cechRes_cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V₁ V₂ : Fin m → X'.Opens} {W₁ W₂ : Fin m → X.Opens}
    (hV : ∀ i, V₁ i ≤ V₂ i) (hW : ∀ i, W₁ i ≤ W₂ i)
    (h₁ : ∀ i, V₁ i ≤ f ⁻¹ᵁ W₁ i) (h₂ : ∀ i, V₂ i ≤ f ⁻¹ᵁ W₂ i)
    (p q : ℕ) (c : cechObj sX W₂ p q) :
    cechRes sX' hV p q (cechPullback hf h₂ p q c) =
      cechPullback hf h₁ p q (cechRes sX hW p q c) := by
  funext α
  exact deRhamSecRes_secPullback hf _ _ _ _ p (c α)

lemma cechPullback_cechAug {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    {U' : X'.Opens} {U : X.Opens} (hVU' : ∀ i, V i ≤ U') (hWU : ∀ i, W i ≤ U)
    (hUU : U' ≤ f ⁻¹ᵁ U) (p : ℕ) (ω : deRhamSec sX U p) :
    cechPullback hf hVW p 0 (cechAug sX W U hWU p ω) =
      cechAug sX' V U' hVU' p (deRhamMap (secPullback hf hUU) p ω) := by
  funext α
  exact (deRhamSecRes_secPullback hf _ _ _ _ p ω).symm

/-- A 2-open affine trivialization of a Čech 1-cocycle `c ∈ Z¹(W, Ω^p)` across affine opens
`U₀, Uinf`, producing a regular `p`-form `θ₀inf ∈ Ω^p(U₀ ⊓ Uinf)` whose Čech augmentation equals
`b₀|_{0∞} - binf|_{0∞}`. -/
structure TwoOpenLift {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) {m : ℕ} (W : Fin m → X.Opens) (p : ℕ)
    (c : cechObj sX W p 1) where
  b₀ : cechObj sX (fun i => W i ⊓ U₀) p 0
  binf : cechObj sX (fun i => W i ⊓ Uinf) p 0
  θ₀inf : deRhamSec sX (U₀ ⊓ Uinf) p
  hb₀ : cechDiff sX (fun i => W i ⊓ U₀) p 0 b₀ = cechRes sX (fun _ => inf_le_left) p 1 c
  hbinf : cechDiff sX (fun i => W i ⊓ Uinf) p 0 binf = cechRes sX (fun _ => inf_le_left) p 1 c
  hθ : cechAug sX (fun i => W i ⊓ (U₀ ⊓ Uinf)) (U₀ ⊓ Uinf) (fun _ => inf_le_right) p θ₀inf =
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_left) p 0 b₀ -
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_right) p 0 binf

private lemma iSup_inf_eq {X : Scheme.{u}} {m : ℕ} (W : Fin m → X.Opens) (U : X.Opens)
    (hWcov : ⨆ i : Fin m, W i = ⊤) :
    ⨆ i : Fin m, W i ⊓ U = U := by
  apply Opens.ext; ext x
  change x ∈ (⨆ i : Fin m, W i ⊓ U) ↔ x ∈ U
  simp only [Opens.mem_iSup, Opens.mem_inf]
  constructor
  · rintro ⟨_, _, hxU⟩; exact hxU
  · intro hxU
    have hxTop : x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
    exact ⟨i, hxi, hxU⟩

/-- **Existence of 2-Open Overlap Form:** On a separated `K`-scheme `X`, any Čech 1-cocycle
`c ∈ Z¹(W, Ω^p)` on any finite affine open cover `W` of `X` admits a 2-open trivialization
`(b₀, binf, θ₀inf)` across any two affine opens `U₀, Uinf`. -/
theorem exists_twoOpen_overlap_form {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤) (p : ℕ)
    (c : cechObj sX W p 1) (hc : cechDiff sX W p 1 c = 0) :
    Nonempty (TwoOpenLift sX U₀ Uinf W p c) := by
  have hEx₀ := cechAugExact_of_affine sX hU₀ (fun i => W i ⊓ U₀)
    (fun i => IsAffineOpen.inf (hWaff i) hU₀) (iSup_inf_eq W U₀ hWcov) p
  have hExInf := cechAugExact_of_affine sX hUinf (fun i => W i ⊓ Uinf)
    (fun i => IsAffineOpen.inf (hWaff i) hUinf) (iSup_inf_eq W Uinf hWcov) p
  have hEx0Inf := cechAugExact_of_affine sX (IsAffineOpen.inf hU₀ hUinf)
    (fun i => W i ⊓ (U₀ ⊓ Uinf)) (fun i => IsAffineOpen.inf (hWaff i) (IsAffineOpen.inf hU₀ hUinf))
    (iSup_inf_eq W (U₀ ⊓ Uinf) hWcov) p
  have hc₀ : cechDiff sX (fun i => W i ⊓ U₀) p 1 (cechRes sX (fun _ => inf_le_left) p 1 c) = 0 := by
    rw [cechDiff_cechRes, hc, map_zero]
  have hcInf : cechDiff sX (fun i => W i ⊓ Uinf) p 1 (cechRes sX (fun _ => inf_le_left) p 1 c) = 0 := by
    rw [cechDiff_cechRes, hc, map_zero]
  obtain ⟨b₀, hb₀⟩ := hEx₀.exactSucc 0 _ hc₀
  obtain ⟨binf, hbinf⟩ := hExInf.exactSucc 0 _ hcInf
  let d : cechObj sX (fun i => W i ⊓ (U₀ ⊓ Uinf)) p 0 :=
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_left) p 0 b₀ -
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_right) p 0 binf
  have hd : cechDiff sX (fun i => W i ⊓ (U₀ ⊓ Uinf)) p 0 d = 0 := by
    dsimp only [d]
    rw [map_sub, cechDiff_cechRes, cechDiff_cechRes, hb₀, hbinf,
      cechRes_comp_apply, cechRes_comp_apply, sub_self]
  obtain ⟨θ₀inf, hθ⟩ := hEx0Inf.exact0 d hd
  exact ⟨⟨b₀, binf, θ₀inf, hb₀, hbinf, hθ⟩⟩

/-- **Uniqueness Modulo `Ω^p(U₀) + Ω^p(Uinf)` & Coboundary Invariance:** If `c₂ - c₁ = δ e` is a
Čech 1-coboundary on `W`, then ANY two 2-open lifts `L₁` of `c₁` and `L₂` of `c₂` satisfy
`L₂.θ₀inf - L₁.θ₀inf = η₀|_{U₀ ⊓ Uinf} - ηinf|_{U₀ ⊓ Uinf}` for some `η₀ ∈ Ω^p(U₀)` and
`ηinf ∈ Ω^p(Uinf)`. -/
theorem twoOpen_overlap_form_unique_mod {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤) (p : ℕ)
    {c₁ c₂ : cechObj sX W p 1} (e : cechObj sX W p 0)
    (hdiff : c₂ - c₁ = cechDiff sX W p 0 e)
    (L₁ : TwoOpenLift sX U₀ Uinf W p c₁) (L₂ : TwoOpenLift sX U₀ Uinf W p c₂) :
    ∃ (η₀ : deRhamSec sX U₀ p) (ηinf : deRhamSec sX Uinf p),
      L₂.θ₀inf - L₁.θ₀inf =
        deRhamSecRes sX inf_le_left p η₀ - deRhamSecRes sX inf_le_right p ηinf := by
  have hEx₀ := cechAugExact_of_affine sX hU₀ (fun i => W i ⊓ U₀)
    (fun i => IsAffineOpen.inf (hWaff i) hU₀) (iSup_inf_eq W U₀ hWcov) p
  have hExInf := cechAugExact_of_affine sX hUinf (fun i => W i ⊓ Uinf)
    (fun i => IsAffineOpen.inf (hWaff i) hUinf) (iSup_inf_eq W Uinf hWcov) p
  have hEx0Inf := cechAugExact_of_affine sX (IsAffineOpen.inf hU₀ hUinf)
    (fun i => W i ⊓ (U₀ ⊓ Uinf)) (fun i => IsAffineOpen.inf (hWaff i) (IsAffineOpen.inf hU₀ hUinf))
    (iSup_inf_eq W (U₀ ⊓ Uinf) hWcov) p
  let d₀ := L₂.b₀ - L₁.b₀ - cechRes sX (fun _ => inf_le_left) p 0 e
  have hd₀ : cechDiff sX (fun i => W i ⊓ U₀) p 0 d₀ = 0 := by
    dsimp only [d₀]
    rw [map_sub, map_sub, L₂.hb₀, L₁.hb₀, cechDiff_cechRes, ← map_sub, hdiff, sub_self]
  obtain ⟨η₀, hη₀⟩ := hEx₀.exact0 d₀ hd₀
  let dInf := L₂.binf - L₁.binf - cechRes sX (fun _ => inf_le_left) p 0 e
  have hdInf : cechDiff sX (fun i => W i ⊓ Uinf) p 0 dInf = 0 := by
    dsimp only [dInf]
    rw [map_sub, map_sub, L₂.hbinf, L₁.hbinf, cechDiff_cechRes, ← map_sub, hdiff, sub_self]
  obtain ⟨ηinf, hηinf⟩ := hExInf.exact0 dInf hdInf
  refine ⟨η₀, ηinf, ?_⟩
  apply hEx0Inf.inj
  rw [map_sub, map_sub, L₂.hθ, L₁.hθ]
  rw [← cechRes_cechAug sX (fun _ => inf_le_inf_left _ inf_le_left) inf_le_left
      (fun _ => inf_le_right) (fun _ => inf_le_right) p η₀]
  rw [← cechRes_cechAug sX (fun _ => inf_le_inf_left _ inf_le_right) inf_le_right
      (fun _ => inf_le_right) (fun _ => inf_le_right) p ηinf]
  rw [hη₀, hηinf]
  dsimp only [d₀, dInf]
  rw [map_sub, map_sub, map_sub, map_sub, cechRes_comp_apply, cechRes_comp_apply]
  abel

/-- Functorial pullback of a `TwoOpenLift` along a `K`-morphism `f : X' ⟶ X` (`f ≫ sX = sX'`). -/
def TwoOpenLift.pullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₀ Uinf : X.Opens} {m : ℕ} {W : Fin m → X.Opens} {p : ℕ} {c : cechObj sX W p 1}
    (L : TwoOpenLift sX U₀ Uinf W p c) :
    TwoOpenLift sX' (f ⁻¹ᵁ U₀) (f ⁻¹ᵁ Uinf) (fun i => f ⁻¹ᵁ W i) p
      (cechPullback hf (fun i => le_refl (f ⁻¹ᵁ W i)) p 1 c) where
  b₀ := cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ U₀) (W := fun i => W i ⊓ U₀)
    (fun _ _ hx => hx) p 0 L.b₀
  binf := cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ Uinf) (W := fun i => W i ⊓ Uinf)
    (fun _ _ hx => hx) p 0 L.binf
  θ₀inf := deRhamMap (secPullback hf (fun _ hx => hx : f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf ≤ f ⁻¹ᵁ (U₀ ⊓ Uinf))) p L.θ₀inf
  hb₀ := by
    have h1 := cechDiff_cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ U₀)
      (W := fun i => W i ⊓ U₀) (fun _ _ hx => hx) p 0 L.b₀
    rw [L.hb₀, ← cechRes_cechPullback hf (fun _ => inf_le_left) (fun _ => inf_le_left)
      (fun _ _ hx => hx) (fun _ => le_refl _) p 1 c] at h1
    exact h1
  hbinf := by
    have h1 := cechDiff_cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ Uinf)
      (W := fun i => W i ⊓ Uinf) (fun _ _ hx => hx) p 0 L.binf
    rw [L.hbinf, ← cechRes_cechPullback hf (fun _ => inf_le_left) (fun _ => inf_le_left)
      (fun _ _ hx => hx) (fun _ => le_refl _) p 1 c] at h1
    exact h1
  hθ := by
    have h1 := cechPullback_cechAug hf (V := fun i => f ⁻¹ᵁ W i ⊓ (f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf))
      (W := fun i => W i ⊓ (U₀ ⊓ Uinf)) (fun _ _ hx => hx)
      (fun _ => inf_le_right) (fun _ => inf_le_right) (fun _ hx => hx) p L.θ₀inf
    rw [L.hθ, map_sub,
      ← cechRes_cechPullback hf (fun _ => inf_le_inf_left _ inf_le_left)
        (fun _ => inf_le_inf_left _ inf_le_left) (fun _ _ hx => hx) (fun _ _ hx => hx) p 0 L.b₀,
      ← cechRes_cechPullback hf (fun _ => inf_le_inf_left _ inf_le_right)
        (fun _ => inf_le_inf_left _ inf_le_right) (fun _ _ hx => hx) (fun _ _ hx => hx) p 0 L.binf] at h1
    exact h1.symm

/-- Canonical 2-open lift when the cover `W` IS the 2-open cover `![U₀, Uinf]`, with overlap form
`θ₀inf = c ![0, 1]|_{U₀ ⊓ Uinf}` (exact sign `+1`). -/
def TwoOpenLift.ofTwoCover {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0) :
    TwoOpenLift sX U₀ Uinf ![U₀, Uinf] p c := by
  let W : Fin 2 → X.Opens := ![U₀, Uinf]
  have hle01 : U₀ ⊓ Uinf ≤ opensInter W ![0, 1] :=
    le_iInf fun k => by fin_cases k <;> [exact inf_le_left; exact inf_le_right]
  have hle10 : U₀ ⊓ Uinf ≤ opensInter W ![1, 0] :=
    le_iInf fun k => by fin_cases k <;> [exact inf_le_right; exact inf_le_left]
  -- Extract cocycle relations: `c ![0, 0] = 0`, `c ![1, 1] = 0`, and `c ![1, 0]|_{U₀⊓Uinf} = -c ![0, 1]|_{U₀⊓Uinf}`!
  have hc00 : c ![0, 0] = 0 := by
    have h := congrFun hc ![0, 0, 0]
    change ∑ k : Fin 3, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face W ![0, 0, 0] k) p (c (![0, 0, 0] ∘ k.succAbove)) = 0 at h
    have hEq : opensInter W ![0, 0, 0] = opensInter W ![0, 0] := by
      apply le_antisymm
      · exact le_iInf fun k => by fin_cases k <;> exact opensInter_le W ![0, 0, 0] 0
      · exact le_iInf fun k => by fin_cases k <;> exact opensInter_le W ![0, 0] 0
    have hcongr : ∀ k : Fin 3, (![0, 0, 0] ∘ k.succAbove) = (![0, 0] : Fin 2 → Fin 2) := by
      intro k; funext j; fin_cases k <;> fin_cases j <;> rfl
    rw [Fin.sum_univ_three] at h
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow] at h
    have h0 := deRhamSecRes_cech_congr sX W c (hcongr 0)
      (opensInter_le_face W ![0, 0, 0] 0) (le_of_eq hEq)
    have h1 := deRhamSecRes_cech_congr sX W c (hcongr 1)
      (opensInter_le_face W ![0, 0, 0] 1) (le_of_eq hEq)
    have h2 := deRhamSecRes_cech_congr sX W c (hcongr 2)
      (opensInter_le_face W ![0, 0, 0] 2) (le_of_eq hEq)
    rw [h0, h1, h2, add_neg_cancel, zero_add] at h
    have hback := congrArg (deRhamSecRes sX (le_of_eq hEq.symm) p) h
    rw [deRhamSecRes_comp_apply, map_zero, deRhamSecRes_id] at hback
    exact hback
  have hc11 : c ![1, 1] = 0 := by
    have h := congrFun hc ![1, 1, 1]
    change ∑ k : Fin 3, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face W ![1, 1, 1] k) p (c (![1, 1, 1] ∘ k.succAbove)) = 0 at h
    have hEq : opensInter W ![1, 1, 1] = opensInter W ![1, 1] := by
      apply le_antisymm
      · exact le_iInf fun k => by fin_cases k <;> exact opensInter_le W ![1, 1, 1] 0
      · exact le_iInf fun k => by fin_cases k <;> exact opensInter_le W ![1, 1] 0
    have hcongr : ∀ k : Fin 3, (![1, 1, 1] ∘ k.succAbove) = (![1, 1] : Fin 2 → Fin 2) := by
      intro k; funext j; fin_cases k <;> fin_cases j <;> rfl
    rw [Fin.sum_univ_three] at h
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow] at h
    have h0 := deRhamSecRes_cech_congr sX W c (hcongr 0)
      (opensInter_le_face W ![1, 1, 1] 0) (le_of_eq hEq)
    have h1 := deRhamSecRes_cech_congr sX W c (hcongr 1)
      (opensInter_le_face W ![1, 1, 1] 1) (le_of_eq hEq)
    have h2 := deRhamSecRes_cech_congr sX W c (hcongr 2)
      (opensInter_le_face W ![1, 1, 1] 2) (le_of_eq hEq)
    rw [h0, h1, h2, add_neg_cancel, zero_add] at h
    have hback := congrArg (deRhamSecRes sX (le_of_eq hEq.symm) p) h
    rw [deRhamSecRes_comp_apply, map_zero, deRhamSecRes_id] at hback
    exact hback
  have hc10 : deRhamSecRes sX hle10 p (c ![1, 0]) = -deRhamSecRes sX hle01 p (c ![0, 1]) := by
    have h := congrFun hc ![0, 1, 0]
    change ∑ k : Fin 3, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face W ![0, 1, 0] k) p (c (![0, 1, 0] ∘ k.succAbove)) = 0 at h
    have h010 : U₀ ⊓ Uinf ≤ opensInter W ![0, 1, 0] :=
      le_iInf fun k => by fin_cases k <;> [exact inf_le_left; exact inf_le_right; exact inf_le_left]
    have hres := congrArg (deRhamSecRes sX h010 p) h
    rw [Fin.sum_univ_three, map_zero, map_add, map_add] at hres
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, map_neg, deRhamSecRes_comp_apply] at hres
    have hf0 : (![0, 1, 0] ∘ (0 : Fin 3).succAbove) = (![1, 0] : Fin 2 → Fin 2) := by
      funext j; fin_cases j <;> rfl
    have hf1 : (![0, 1, 0] ∘ (1 : Fin 3).succAbove) = (![0, 0] : Fin 2 → Fin 2) := by
      funext j; fin_cases j <;> rfl
    have hf2 : (![0, 1, 0] ∘ (2 : Fin 3).succAbove) = (![0, 1] : Fin 2 → Fin 2) := by
      funext j; fin_cases j <;> rfl
    have h0 := deRhamSecRes_cech_congr sX W c hf0 (h010.trans (opensInter_le_face W ![0, 1, 0] 0)) hle10
    have h1 := deRhamSecRes_cech_congr sX W c hf1 (h010.trans (opensInter_le_face W ![0, 1, 0] 1))
      (le_iInf fun k => by fin_cases k <;> exact inf_le_left)
    have h2 := deRhamSecRes_cech_congr sX W c hf2 (h010.trans (opensInter_le_face W ![0, 1, 0] 2)) hle01
    rw [h0, h1, h2, hc00, map_zero, neg_zero, add_zero] at hres
    exact eq_neg_of_add_eq_zero_left hres
  let θ : deRhamSec sX (U₀ ⊓ Uinf) p := deRhamSecRes sX hle01 p (c ![0, 1])
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · left; rfl
    · right; rfl
  let b₀ : cechObj sX (fun i => W i ⊓ U₀) p 0 := fun α =>
    if h : α 0 = 0 then 0
    else
      have h1 : α 0 = 1 := (hfin2 (α 0)).resolve_left h
      have hle : opensInter (fun i => W i ⊓ U₀) α ≤ U₀ ⊓ Uinf :=
        le_inf ((opensInter_le _ α 0).trans inf_le_right)
          ((opensInter_le _ α 0).trans (by rw [h1]; exact inf_le_left))
      deRhamSecRes sX hle p θ
  let binf : cechObj sX (fun i => W i ⊓ Uinf) p 0 := fun α =>
    if h : α 0 = 0 then
      have hle : opensInter (fun i => W i ⊓ Uinf) α ≤ U₀ ⊓ Uinf :=
        le_inf ((opensInter_le _ α 0).trans (by rw [h]; exact inf_le_left))
          ((opensInter_le _ α 0).trans inf_le_right)
      Neg.neg (deRhamSecRes sX hle p θ)
    else 0
  refine ⟨b₀, binf, θ, ?_, ?_, ?_⟩
  · funext β
    change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (fun i => W i ⊓ U₀) β k) p (b₀ (β ∘ k.succAbove)) =
      deRhamSecRes sX (opensInter_mono (fun _ => inf_le_left) β) p (c β)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
    rcases hfin2 (β 0) with h0 | h0 <;> rcases hfin2 (β 1) with h1 | h1
    · have hβ : β = ![0, 0] := by funext j; fin_cases j <;> assumption
      have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 0 := by simp [h0]
      have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
      dsimp only [b₀]
      rw [dite_eq_left he1, dite_eq_left he0, map_zero, map_zero, neg_zero, add_zero]
      have hres := deRhamSecRes_cech_congr sX W c hβ
        (opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
        (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
      rw [hres, hc00, map_zero]
    · have hβ : β = ![0, 1] := by funext j; fin_cases j <;> assumption
      have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 0 := by simp [h0]
      have hne1 : (β ∘ (0 : Fin 2).succAbove) 0 ≠ 0 := by simp [h1]
      dsimp only [b₀]
      rw [dite_eq_right hne1, dite_eq_left he0, map_zero, neg_zero, add_zero, deRhamSecRes_comp_apply]
      dsimp only [θ]
      rw [deRhamSecRes_comp_apply]
      exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm
    · have hβ : β = ![1, 0] := by funext j; fin_cases j <;> assumption
      have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
      have hne0 : (β ∘ (1 : Fin 2).succAbove) 0 ≠ 0 := by simp [h0]
      dsimp only [b₀]
      rw [dite_eq_left he1, dite_eq_right hne0, map_zero, zero_add (-_), deRhamSecRes_comp_apply]
      have hU : opensInter (fun i => W i ⊓ U₀) β ≤ U₀ ⊓ Uinf :=
        le_inf ((opensInter_le _ β 0).trans inf_le_right)
          ((opensInter_le _ β 0).trans (by rw [h0]; exact inf_le_left))
      have hneg : -deRhamSecRes sX hU p θ =
          deRhamSecRes sX hU p (deRhamSecRes sX hle10 p (c ![1, 0])) := by
        rw [hc10, map_neg]
      rw [hneg, deRhamSecRes_comp_apply]
      exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm
    · have hβ : β = ![1, 1] := by funext j; fin_cases j <;> assumption
      have hne0 : (β ∘ (1 : Fin 2).succAbove) 0 ≠ 0 := by simp [h0]
      have hne1 : (β ∘ (0 : Fin 2).succAbove) 0 ≠ 0 := by simp [h1]
      dsimp only [b₀]
      rw [dite_eq_right hne1, dite_eq_right hne0]
      simp only [deRhamSecRes_comp_apply, add_neg_cancel]
      have hres := deRhamSecRes_cech_congr sX W c hβ
        (opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
        (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
      rw [hres, hc11, map_zero]
  · funext β
    change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (fun i => W i ⊓ Uinf) β k) p (binf (β ∘ k.succAbove)) =
      deRhamSecRes sX (opensInter_mono (fun _ => inf_le_left) β) p (c β)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
    rcases hfin2 (β 0) with h0 | h0 <;> rcases hfin2 (β 1) with h1 | h1
    · have hβ : β = ![0, 0] := by funext j; fin_cases j <;> assumption
      have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 0 := by simp [h0]
      have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
      dsimp only [binf]
      rw [dite_eq_left he1, dite_eq_left he0]
      simp only [map_neg, neg_neg, deRhamSecRes_comp_apply, neg_add_cancel]
      have hres := deRhamSecRes_cech_congr sX W c hβ
        (opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
        (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
      rw [hres, hc00, map_zero]
    · have hβ : β = ![0, 1] := by funext j; fin_cases j <;> assumption
      have hne1 : (β ∘ (0 : Fin 2).succAbove) 0 ≠ 0 := by simp [h1]
      have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 0 := by simp [h0]
      dsimp only [binf]
      rw [dite_eq_right hne1, dite_eq_left he0, map_zero, zero_add (-_), map_neg, neg_neg, deRhamSecRes_comp_apply]
      dsimp only [θ]
      rw [deRhamSecRes_comp_apply]
      exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm
    · have hβ : β = ![1, 0] := by funext j; fin_cases j <;> assumption
      have hne0 : (β ∘ (1 : Fin 2).succAbove) 0 ≠ 0 := by simp [h0]
      have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
      dsimp only [binf]
      rw [dite_eq_left he1, dite_eq_right hne0, map_zero, neg_zero, add_zero, map_neg, deRhamSecRes_comp_apply]
      have hU : opensInter (fun i => W i ⊓ Uinf) β ≤ U₀ ⊓ Uinf :=
        le_inf ((opensInter_le _ β 1).trans (by rw [h1]; exact inf_le_left))
          ((opensInter_le _ β 1).trans inf_le_right)
      have hneg : -deRhamSecRes sX hU p θ =
          deRhamSecRes sX hU p (deRhamSecRes sX hle10 p (c ![1, 0])) := by
        rw [hc10, map_neg]
      rw [hneg, deRhamSecRes_comp_apply]
      exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm
    · have hβ : β = ![1, 1] := by funext j; fin_cases j <;> assumption
      have hne1 : (β ∘ (0 : Fin 2).succAbove) 0 ≠ 0 := by simp [h1]
      have hne0 : (β ∘ (1 : Fin 2).succAbove) 0 ≠ 0 := by simp [h0]
      dsimp only [binf]
      rw [dite_eq_right hne1, dite_eq_right hne0, map_zero, map_zero, neg_zero, add_zero]
      have hres := deRhamSecRes_cech_congr sX W c hβ
        (opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
        (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
      rw [hres, hc11, map_zero]
  · funext α
    change deRhamSecRes sX _ p θ =
      deRhamSecRes sX _ p (b₀ α) - deRhamSecRes sX _ p (binf α)
    by_cases h0 : α 0 = 0
    · dsimp only [b₀, binf]
      rw [dite_eq_left h0, dite_eq_left h0, map_zero, zero_sub]
      change deRhamSecRes sX _ p θ = -(deRhamSecRes sX _ p (-(deRhamSecRes sX _ p θ)))
      rw [map_neg, neg_neg]
      conv_rhs => rw [deRhamSecRes_comp_apply]
    · dsimp only [b₀, binf]
      rw [dite_eq_right h0, dite_eq_right h0, map_zero, sub_zero]
      conv_rhs => rw [deRhamSecRes_comp_apply]

/-- Canonical regular residue in `Ω^1_{D/K}` of ANY Čech 1-cocycle `c ∈ Z¹(W, Ω²)` on a separated
`K`-scheme `(X, sX)` equipped with a 2-open affine chart `(U₀, Uinf)` finite over `ℙ¹_D`. -/
def twoOpenCechTraceRes
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : cechObj sX W 2 1) (hc : cechDiff sX W 2 1 c = 0) :
    deRhamModule K D 1 :=
  laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf))
    (Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c hc)).θ₀inf

/-- **Well-Definedness & Coboundary Invariance of `twoOpenCechTraceRes`:**
Under integral `ℙ¹_D`-cover hypotheses on `U₀` (integral over `D[z]`) and `Uinf` (integral over
`D[z⁻¹]`), `twoOpenCechTraceRes` equals `laurentTraceRes bD (Sec sX (U₀ ⊓ Uinf)) L.θ₀inf` for
EVERY 2-open lift `L` of ANY cohomologous 1-cocycle `c'` (`c' - c = δ e`)! -/
theorem twoOpenCechTraceRes_eq_of_lift_and_coboundary
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
    [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
    [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
      IsScalarTower.toAlgHom K (Sec sX U₀) M)
    [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
    (φinf : D[X] →ₐ[K] Sec sX Uinf)
    (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
    (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
      IsScalarTower.toAlgHom K (Sec sX Uinf) M)
    (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    {c c' : cechObj sX W 2 1} (hc : cechDiff sX W 2 1 c = 0)
    (e : cechObj sX W 2 0) (hdiff : c' - c = cechDiff sX W 2 0 e)
    (L' : TwoOpenLift sX U₀ Uinf W 2 c') :
    twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L'.θ₀inf := by
  let L := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c hc)
  obtain ⟨η₀, ηinf, hθ⟩ := twoOpen_overlap_form_unique_mod sX hU₀ hUinf W hWaff hWcov 2 e hdiff L L'
  have hvan₀ := laurentTraceRes_vanish_of_poly (K := K) (D := D) (F := F) (M := M)
    bD (Sec sX (U₀ ⊓ Uinf)) (Sec sX U₀) (secRes sX inf_le_left) hres₀ η₀
  have hvanInf := laurentTraceRes_vanish_of_polyInv (K := K) (D := D) (F := F) (M := M)
    bD (Sec sX (U₀ ⊓ Uinf)) (Sec sX Uinf) φinf hintInf (secRes sX inf_le_right) hresInf hcompatInf ηinf
  have hsub : laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L'.θ₀inf -
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L.θ₀inf = 0 := by
    rw [← laurentTraceRes_sub, hθ, laurentTraceRes_sub, hvan₀, hvanInf, sub_zero]
  exact (sub_eq_zero.mp hsub).symm

/-- **Main Bridge Theorem (`regular_residue_of_finite_P1_cover`):**
Given a separated `K`-scheme `(X, sX)` with an integral 2-open affine `ℙ¹_D`-cover `(U₀, Uinf)`
(for a char-0 UFD `D`, e.g. a DVR `O_v`, with rank-1 `Ω^1_{D/K}`), its generic fiber
`j : X_L ⟶ X` over `L = Frac(D)` with affine preimage charts, and ANY finite affine cover `W` of
`X`, every Čech 1-cocycle `c ∈ Z¹(W, Ω²)` admits a canonical regular residue `η ∈ Ω^1_{D/K}`:
1. `η = laurentTraceRes bD (Sec sX (U₀ ⊓ Uinf)) L.θ₀inf` for EVERY 2-open lift `L` of `c`;
2. `η` is invariant under adding ANY Čech 1-coboundary `cechDiff sX W 2 0 e`;
3. under `Ω^1_{D/K} → Ω^1_{L/K}`, `η` maps to the generic-fiber 2-open trace residue of
   `cechPullback hj W 2 1 c` on `X_L`! -/
theorem regular_residue_of_finite_P1_cover
    {K D L F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing L[X] F] [IsFractionRing L[T;T⁻¹] F]
    [FiniteDimensional F M]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X XL : Scheme.{u}} [X.IsSeparated] [XL.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sXL : XL ⟶ Spec (CommRingCat.of K))
    {j : XL ⟶ X} (hj : j ≫ sX = sXL)
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (hU₀L : IsAffineOpen (j ⁻¹ᵁ U₀)) (hUinfL : IsAffineOpen (j ⁻¹ᵁ Uinf))
    -- Integral `ℙ¹_D`-cover structure on `X`
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
    [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
    [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
      IsScalarTower.toAlgHom K (Sec sX U₀) M)
    [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
    (φinf : D[X] →ₐ[K] Sec sX Uinf)
    (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
    (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
      IsScalarTower.toAlgHom K (Sec sX Uinf) M)
    (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    -- Integral `ℙ¹_L`-cover structure on `XL`
    [Algebra L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower K L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [Algebra (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower K L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower L[X] (Sec sXL (j ⁻¹ᵁ U₀)) M] [Algebra.IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ U₀))]
    (hres₀L : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_left) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀)) M)
    [Algebra (Sec sXL (j ⁻¹ᵁ Uinf)) M] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ Uinf)) M]
    (φinfL : L[X] →ₐ[K] Sec sXL (j ⁻¹ᵁ Uinf))
    (hintInfL : ∀ b : Sec sXL (j ⁻¹ᵁ Uinf),
      @IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ Uinf)) _ _ φinfL.toRingHom.toAlgebra b)
    (hresInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_right) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M)
    (hcompatInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M).comp φinfL =
      (IsScalarTower.toAlgHom K L[T;T⁻¹] M).comp (toLaurentInvAlgHom K L))
    -- Compatibility of `j^*` on `U₀ ⊓ Uinf` with `M`
    (hjM : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secPullback hj (U := U₀ ⊓ Uinf) (V := j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf) (fun _ hx => hx)) =
      IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M)
    -- Finite affine cover `W` of `X` whose pullback is affine on `XL`
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWaffL : ∀ i, IsAffineOpen (j ⁻¹ᵁ W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : cechObj sX W 2 1) (hc : cechDiff sX W 2 1 c = 0) :
    have : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    have hWcovL : ⨆ i : Fin m, j ⁻¹ᵁ W i = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin m, j ⁻¹ᵁ W i) ↔ True
      simp only [iff_true, Opens.mem_iSup]
      have hxTop : j.base x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxTop
      exact ⟨i, hi⟩
    have hcL : cechDiff sXL (fun i => j ⁻¹ᵁ W i) 2 1
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) = 0 := by
      rw [cechDiff_cechPullback, hc, map_zero]
    let η := twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc
    (∀ L_lift : TwoOpenLift sX U₀ Uinf W 2 c,
      η = laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L_lift.θ₀inf) ∧
    (∀ (c' : cechObj sX W 2 1) (hc' : cechDiff sX W 2 1 c' = 0) (e : cechObj sX W 2 0),
      c' - c = cechDiff sX W 2 0 e →
      twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c' hc' = η) ∧
    (deRhamMap (IsScalarTower.toAlgHom K D L) 1 η =
      twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
        (baseChangeKaehlerBasis bD) sXL hU₀L hUinfL (fun i => j ⁻¹ᵁ W i) hWaffL hWcovL
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) hcL) := by
  have : Algebra.FormallyEtale D L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
  have hWcovL : ⨆ i : Fin m, j ⁻¹ᵁ W i = ⊤ := by
    apply Opens.ext; ext x
    change x ∈ (⨆ i : Fin m, j ⁻¹ᵁ W i) ↔ True
    simp only [iff_true, Opens.mem_iSup]
    have hxTop : j.base x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxTop
    exact ⟨i, hi⟩
  have hcL : cechDiff sXL (fun i => j ⁻¹ᵁ W i) 2 1
      (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) = 0 := by
    rw [cechDiff_cechPullback, hc, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro L_lift
    exact twoOpenCechTraceRes_eq_of_lift_and_coboundary bD sX hU₀ hUinf
      hres₀ φinf hintInf hresInf hcompatInf W hWaff hWcov hc 0
      (by rw [sub_self, map_zero]) L_lift
  · intro c' hc' e hdiff
    let L_lift := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c' hc')
    exact (twoOpenCechTraceRes_eq_of_lift_and_coboundary bD sX hU₀ hUinf
      hres₀ φinf hintInf hresInf hcompatInf W hWaff hWcov hc e hdiff L_lift).symm
  · let L_lift := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c hc)
    let L_pull := L_lift.pullback hj
    have h1 := laurentTraceRes_baseChange (K := K) (D := D) (L := L) (F := F) (M := M)
      hLF bD (Sec sX (U₀ ⊓ Uinf)) (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))
      (secPullback hj (U := U₀ ⊓ Uinf) (V := j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf) (fun _ hx => hx))
      hjM L_lift.θ₀inf
    have h2 := twoOpenCechTraceRes_eq_of_lift_and_coboundary
      (K := K) (D := L) (F := F) (M := M)
      (baseChangeKaehlerBasis bD) sXL hU₀L hUinfL
      hres₀L φinfL hintInfL hresInfL hcompatInfL
      (fun i => j ⁻¹ᵁ W i) hWaffL hWcovL hcL 0
      (by rw [sub_self, map_zero]) L_pull
    exact h1.trans h2.symm

end TwoOpenAffineBridge

/-! ## Part 3B: Infinite-Field Linear Projection in `ℙ³` (`exists_disjoint_line_P3`) -/

section DisjointLineP3

/-- Over an infinite field `K` inside a field `κ`, any nonzero multivariate polynomial over `κ`
does not vanish identically on `K^σ`. -/
lemma mvPoly_exists_eval_range_ne_zero {K κ σ : Type*} [Field K] [Infinite K] [Field κ]
    [Algebra K κ] {p : MvPolynomial σ κ} (hp : p ≠ 0) :
    ∃ v : σ → K, MvPolynomial.eval (algebraMap K κ ∘ v) p ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hp
  refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap K κ))
    (fun _ => Set.infinite_range_of_injective (algebraMap K κ).injective) ?_
  intro x hx
  have hex : ∀ i : σ, ∃ a : K, algebraMap K κ a = x i := fun i => hx i trivial
  choose v hv using hex
  have hxEq : x = algebraMap K κ ∘ v := funext fun i => (hv i).symm
  rw [hxEq, map_zero]
  exact hall v

/-- Vector-space avoidance over an infinite field: a `κ`-vector space is not covered by finitely
many proper subspaces. -/
private lemma exists_notMem_finset_submodules {κ E ι : Type*} [Field κ] [Infinite κ]
    [AddCommGroup E] [Module κ E] (s : Finset ι) (V : ι → Submodule κ E)
    (hV : ∀ i ∈ s, V i ≠ ⊤) :
    ∃ x : E, ∀ i ∈ s, x ∉ V i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi => hV i (Finset.mem_insert_of_mem hi)
    by_cases hxa : x ∈ V a
    · have hne : V a ≠ ⊤ := hV a (Finset.mem_insert_self a s)
      have hex_y : ∃ y : E, y ∉ V a := by
        by_contra h
        push Not at h
        exact hne (eq_top_iff.mpr fun y _ => h y)
      obtain ⟨y, hy⟩ := hex_y
      -- For each `i ∈ s`, at most one `t : κ` can satisfy `y + t • x ∈ V i`.
      have hbad : ∀ i ∈ s, Set.Subsingleton {t : κ | y + t • x ∈ V i} := by
        intro i hi t₁ ht₁ t₂ ht₂
        by_contra hne_t
        have hsub : (t₁ - t₂) • x ∈ V i := by
          have h1 := (V i).sub_mem ht₁ ht₂
          simpa [sub_smul] using h1
        have hxi : x ∈ V i := by
          have h2 := (V i).smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_t), one_smul] at h2
        exact hx i hi hxi
      have hfin : (⋃ i ∈ s, {t : κ | y + t • x ∈ V i}).Finite :=
        s.finite_toSet.biUnion fun i hi => (hbad i hi).finite
      obtain ⟨t, ht⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff hfin)
      refine ⟨y + t • x, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have h1 := (V i).sub_mem hmem ((V i).smul_mem t hxa)
        exact hy (by simpa using h1)
      · intro hmem
        exact ht.2 (Set.mem_biUnion his hmem)
    · refine ⟨x, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hxa
      · exact hx i his

/-- `K`-linear coordinate automorphism swapping index `i₀` to `0` and shearing `(X 0, X 1, X 2, X 3)`
so that `(1, 0, 0, 0)` maps to `p` (with `p i₀ ≠ 0`). -/
private def linearShearP3 {R : Type*} [CommRing R] (p : Fin 4 → R) (_hp0 : p 0 = 1) :
    MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  let fwd : Fin 4 → MvPolynomial (Fin 4) R := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X i + MvPolynomial.C (p i) * MvPolynomial.X 0
  let bwd : Fin 4 → MvPolynomial (Fin 4) R := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X i - MvPolynomial.C (p i) * MvPolynomial.X 0
  { __ := MvPolynomial.aeval fwd
    invFun := MvPolynomial.aeval bwd
    left_inv := fun f => by
      change (MvPolynomial.aeval bwd).comp (MvPolynomial.aeval fwd) f = f
      suffices h : (MvPolynomial.aeval bwd).comp (MvPolynomial.aeval fwd) = AlgHom.id R _ by
        exact AlgHom.congr_fun h f
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwd]
      split_ifs with hi
      · simp [hi, bwd]
      · simp [hi, bwd]
    right_inv := fun f => by
      change (MvPolynomial.aeval fwd).comp (MvPolynomial.aeval bwd) f = f
      suffices h : (MvPolynomial.aeval fwd).comp (MvPolynomial.aeval bwd) = AlgHom.id R _ by
        exact AlgHom.congr_fun h f
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, bwd]
      split_ifs with hi
      · simp [hi, fwd]
      · simp [hi, fwd] }

private lemma linearShearP3_X {R : Type*} [CommRing R] (p : Fin 4 → R) (hp0 : p 0 = 1) (i : Fin 4) :
    linearShearP3 p hp0 (MvPolynomial.X i) =
      if i = 0 then MvPolynomial.X 0 else MvPolynomial.X i + MvPolynomial.C (p i) * MvPolynomial.X 0 := by
  change MvPolynomial.aeval _ (MvPolynomial.X i) = _
  rw [MvPolynomial.aeval_X]

private lemma linearShearP3_symm_X {R : Type*} [CommRing R] (p : Fin 4 → R) (hp0 : p 0 = 1) (i : Fin 4) :
    (linearShearP3 p hp0).symm (MvPolynomial.X i) =
      if i = 0 then MvPolynomial.X 0 else MvPolynomial.X i - MvPolynomial.C (p i) * MvPolynomial.X 0 := by
  change MvPolynomial.aeval _ (MvPolynomial.X i) = _
  rw [MvPolynomial.aeval_X]

private lemma linearShearP3_isHomogeneous {R : Type*} [CommRing R] (p : Fin 4 → R) (hp0 : p 0 = 1)
    {d : ℕ} {f : MvPolynomial (Fin 4) R} (hf : f.IsHomogeneous d) :
    (linearShearP3 p hp0 f).IsHomogeneous d := by
  have hgen : ∀ i : Fin 4, (linearShearP3 p hp0 (MvPolynomial.X i)).IsHomogeneous 1 := by
    intro i
    rw [linearShearP3_X]
    split_ifs
    · exact MvPolynomial.isHomogeneous_X R 0
    · refine (MvPolynomial.isHomogeneous_X R i).add ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (p i)).mul (MvPolynomial.isHomogeneous_X R 0)
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
  have hdeg : c.degree = d := by
    have hw := hf (MvPolynomial.mem_support_iff.mp hc)
    rw [Finsupp.degree_eq_sum]
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    MvPolynomial.algebraMap_eq, map_finsuppProd]
  have hprod : (c.prod fun i e => linearShearP3 p hp0 (MvPolynomial.X i) ^ e).IsHomogeneous d := by
    rw [Finsupp.prod, ← hdeg, Finsupp.degree_eq_sum]
    have hsum : ∀ s : Finset (Fin 4),
        (∏ i ∈ s, linearShearP3 p hp0 (MvPolynomial.X i) ^ c i).IsHomogeneous (∑ i ∈ s, c i) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : (linearShearP3 p hp0 (MvPolynomial.X a) ^ c a).IsHomogeneous (c a) := by
          simpa using (hgen a).pow (c a)
        exact hpow.mul ih
    have hsup : ∑ i ∈ c.support, c i = ∑ i : Fin 4, c i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    rw [← hsup]
    exact hsum c.support
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (f.coeff c)).mul hprod

private lemma linearShearP3_symm_isHomogeneous {R : Type*} [CommRing R] (p : Fin 4 → R)
    (hp0 : p 0 = 1) {d : ℕ} {f : MvPolynomial (Fin 4) R} (hf : f.IsHomogeneous d) :
    ((linearShearP3 p hp0).symm f).IsHomogeneous d := by
  have hgen : ∀ i : Fin 4, ((linearShearP3 p hp0).symm (MvPolynomial.X i)).IsHomogeneous 1 := by
    intro i
    rw [linearShearP3_symm_X]
    split_ifs
    · exact MvPolynomial.isHomogeneous_X R 0
    · refine (MvPolynomial.isHomogeneous_X R i).sub ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (p i)).mul (MvPolynomial.isHomogeneous_X R 0)
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
  have hdeg : c.degree = d := by
    have hw := hf (MvPolynomial.mem_support_iff.mp hc)
    rw [Finsupp.degree_eq_sum]
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    MvPolynomial.algebraMap_eq, map_finsuppProd]
  have hprod : (c.prod fun i e => (linearShearP3 p hp0).symm (MvPolynomial.X i) ^ e).IsHomogeneous d := by
    rw [Finsupp.prod, ← hdeg, Finsupp.degree_eq_sum]
    have hsum : ∀ s : Finset (Fin 4),
        (∏ i ∈ s, (linearShearP3 p hp0).symm (MvPolynomial.X i) ^ c i).IsHomogeneous (∑ i ∈ s, c i) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : ((linearShearP3 p hp0).symm (MvPolynomial.X a) ^ c a).IsHomogeneous (c a) := by
          simpa using (hgen a).pow (c a)
        exact hpow.mul ih
    have hsup : ∑ i ∈ c.support, c i = ∑ i : Fin 4, c i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    rw [← hsup]
    exact hsum c.support
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (f.coeff c)).mul hprod

/-- **Infinite-Field Linear Projection (`exists_disjoint_line_P3_of_relPrime`):**
Over an infinite field `K` inside a field `κ`, given any two nonzero coprime homogeneous
polynomials `F, G ∈ κ[x₀, x₁, x₂, x₃]`, there exist two `K`-linearly independent linear forms
`L₁, L₂ ∈ K[x₀, x₁, x₂, x₃]₁` such that the homogeneous ideal `(L₁, L₂, F, G)` over `κ` contains
a power of every coordinate `X_i` (so `{L₁ = L₂ = 0} ∩ {F = G = 0} = ∅` scheme-theoretically in
`ℙ³_κ` and over every field extension of `κ`!). -/
theorem exists_disjoint_line_P3_of_relPrime
    {K κ : Type*} [Field K] [Infinite K] [Field κ] [Algebra K κ]
    {dF dG : ℕ} {F G : MvPolynomial (Fin 4) κ}
    (hFhom : F.IsHomogeneous dF) (hGhom : G.IsHomogeneous dG)
    (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hrel : IsRelPrime F G) :
    ∃ (L₁ L₂ : MvPolynomial (Fin 4) K),
      L₁.IsHomogeneous 1 ∧ L₂.IsHomogeneous 1 ∧
      (∀ a b : K, a • L₁ + b • L₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ i : Fin 4, ∃ N : ℕ,
        MvPolynomial.X i ^ N ∈
          Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
            MvPolynomial.map (algebraMap K κ) L₂, F, G} : Set (MvPolynomial (Fin 4) κ)) := by
  classical
  -- Helper for trivial case when an ideal is `⊤`:
  have hlin_indep_X : ∀ a b : K, a • (MvPolynomial.X 0 : MvPolynomial (Fin 4) K) +
      b • MvPolynomial.X 1 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h0 := congrArg (MvPolynomial.eval (Pi.single 0 1)) hab
    have h1 := congrArg (MvPolynomial.eval (Pi.single 1 1)) hab
    simp at h0 h1
    exact ⟨h0, h1⟩
  -- Handle `dF = 0` or `dG = 0` (unit in ideal):
  have hhom_zero_C : ∀ {σ : Type} [Fintype σ] {H : MvPolynomial σ κ}, H.IsHomogeneous 0 →
      H = MvPolynomial.C (MvPolynomial.constantCoeff H) := by
    intro σ _ H hH
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · refine hH.coeff_eq_zero ?_
      intro hdeg
      apply hm
      ext i
      rw [Finsupp.zero_apply]
      have hle : m i ≤ m.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  have hsum_of_hom : ∀ {σ : Type} [Fintype σ] {d : ℕ} {f : MvPolynomial σ κ},
      f.IsHomogeneous d → ∀ m ∈ f.support, ∑ i : σ, m i = d := by
    intro σ _ d f hf m hm
    have hw := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  rcases Nat.eq_zero_or_pos dF with rfl | hdF_pos
  · refine ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.isHomogeneous_X K 0,
      MvPolynomial.isHomogeneous_X K 1, hlin_indep_X, fun i => ⟨1, ?_⟩⟩
    have hF_const : F = MvPolynomial.C (MvPolynomial.constantCoeff F) := hhom_zero_C hFhom
    have hc_ne : MvPolynomial.constantCoeff F ≠ 0 := fun h => hF0 (by rw [hF_const, h, map_zero])
    have hunit : IsUnit F := by
      rw [hF_const]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
    have htop : Ideal.span ({MvPolynomial.map (algebraMap K κ) (MvPolynomial.X 0),
        MvPolynomial.map (algebraMap K κ) (MvPolynomial.X 1), F, G} : Set (MvPolynomial (Fin 4) κ)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hunit
    rw [htop]; trivial
  rcases Nat.eq_zero_or_pos dG with rfl | hdG_pos
  · refine ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.isHomogeneous_X K 0,
      MvPolynomial.isHomogeneous_X K 1, hlin_indep_X, fun i => ⟨1, ?_⟩⟩
    have hG_const : G = MvPolynomial.C (MvPolynomial.constantCoeff G) := hhom_zero_C hGhom
    have hc_ne : MvPolynomial.constantCoeff G ≠ 0 := fun h => hG0 (by rw [hG_const, h, map_zero])
    have hunit : IsUnit G := by
      rw [hG_const]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
    have htop : Ideal.span ({MvPolynomial.map (algebraMap K κ) (MvPolynomial.X 0),
        MvPolynomial.map (algebraMap K κ) (MvPolynomial.X 1), F, G} : Set (MvPolynomial (Fin 4) κ)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hunit
    rw [htop]; trivial
  -- Step 1: Pick `p₀ : Fin 4 → K` with `F(p₀) ≠ 0` and `G(p₀) ≠ 0`!
  obtain ⟨p₀, hp₀⟩ := mvPoly_exists_eval_range_ne_zero (K := K) (mul_ne_zero hF0 hG0)
  rw [map_mul] at hp₀
  have hp₀F : MvPolynomial.eval (algebraMap K κ ∘ p₀) F ≠ 0 := left_ne_zero_of_mul hp₀
  have hp₀G : MvPolynomial.eval (algebraMap K κ ∘ p₀) G ≠ 0 := right_ne_zero_of_mul hp₀
  -- Since `dF > 0`, `F(0) = 0`, so `∃ i₀, p₀ i₀ ≠ 0`.
  have hex_nz : ∃ i₀ : Fin 4, p₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (algebraMap K κ ∘ p₀) = 0 := funext fun i => by simp [hall i]
    rw [hzero] at hp₀F
    have hFzero : MvPolynomial.eval (0 : Fin 4 → κ) F = 0 := by
      have hsm := hFhom.eval_smul (0 : κ) (0 : Fin 4 → κ)
      simpa [zero_pow (Nat.ne_of_gt hdF_pos)] using hsm
    exact hp₀F hFzero
  obtain ⟨i₀, hi₀⟩ := hex_nz
  -- Compose coordinate swap `Equiv.swap i₀ 0` and shear `linearShearP3` so `p ↦ (1, 0, 0, 0)`!
  let sw : Fin 4 ≃ Fin 4 := Equiv.swap i₀ 0
  let p₁ : Fin 4 → K := fun i => (p₀ i₀)⁻¹ * p₀ (sw i)
  have hp₁0 : p₁ 0 = 1 := by simp [p₁, sw, inv_mul_cancel₀ hi₀]
  let σK : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
    (MvPolynomial.renameEquiv K sw).trans (linearShearP3 p₁ hp₁0)
  let σκ : MvPolynomial (Fin 4) κ ≃ₐ[κ] MvPolynomial (Fin 4) κ :=
    (MvPolynomial.renameEquiv κ sw).trans (linearShearP3 (algebraMap K κ ∘ p₁) (by simp [hp₁0]))
  have hσ_map : ∀ L : MvPolynomial (Fin 4) K,
      MvPolynomial.map (algebraMap K κ) (σK.symm L) = σκ.symm (MvPolynomial.map (algebraMap K κ) L) := by
    intro L
    induction L using MvPolynomial.induction_on with
    | C a =>
      have hK : σK.symm (MvPolynomial.C a) = MvPolynomial.C a := σK.symm.commutes a
      have hκ : σκ.symm (MvPolynomial.C (algebraMap K κ a)) = MvPolynomial.C (algebraMap K κ a) :=
        σκ.symm.commutes (algebraMap K κ a)
      rw [hK, MvPolynomial.map_C, hκ]
    | add u v hu hv =>
      rw [map_add, map_add, map_add, map_add, hu, hv]
    | mul_X u i hu =>
      rw [map_mul, map_mul, map_mul, map_mul, hu]
      congr 1
      dsimp only [σK, σκ]
      rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply, MvPolynomial.map_X,
        linearShearP3_symm_X, linearShearP3_symm_X]
      simp only [MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply]
      split_ifs <;> simp
  -- Transform `F, G` to `F' := σκ F`, `G' := σκ G`.
  let F' : MvPolynomial (Fin 4) κ := σκ F
  let G' : MvPolynomial (Fin 4) κ := σκ G
  have hF'hom : F'.IsHomogeneous dF :=
    linearShearP3_isHomogeneous (algebraMap K κ ∘ p₁) (by simp [hp₁0]) hFhom.rename_isHomogeneous
  have hG'hom : G'.IsHomogeneous dG :=
    linearShearP3_isHomogeneous (algebraMap K κ ∘ p₁) (by simp [hp₁0]) hGhom.rename_isHomogeneous
  have hF'rel : IsRelPrime F' G' := fun d h1 h2 => by
    have h1' : σκ.symm d ∣ F := by
      have := map_dvd σκ.symm h1; simpa [F'] using this
    have h2' : σκ.symm d ∣ G := by
      have := map_dvd σκ.symm h2; simpa [G'] using this
    have hu := hrel h1' h2'
    simpa using hu.map σκ.toRingHom
  -- Check `eval (Pi.single 0 1) F' ≠ 0` and `eval (Pi.single 0 1) G' ≠ 0`!
  have heval_σ : ∀ f : MvPolynomial (Fin 4) κ,
      MvPolynomial.eval (Pi.single 0 1) (σκ f) =
        MvPolynomial.eval (fun j => algebraMap K κ (p₀ i₀)⁻¹ * algebraMap K κ (p₀ j)) f := by
    intro f
    have h1 : ∀ i : Fin 4, MvPolynomial.eval (Pi.single 0 1) (σκ (MvPolynomial.X i)) =
        algebraMap K κ (p₀ i₀)⁻¹ * algebraMap K κ (p₀ i) := by
      intro i
      dsimp only [σκ]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, linearShearP3_X]
      split_ifs with h0
      · have hi : i = i₀ := by
          have : sw i = sw i₀ := by simp [sw, h0]
          exact sw.injective this
        subst hi
        rw [MvPolynomial.eval_X, Pi.single_eq_same, ← map_mul, inv_mul_cancel₀ hi₀, map_one]
      · simp [h0, p₁, sw]
    have hcomp : (MvPolynomial.eval (Pi.single 0 (1 : κ))).comp σκ.toRingHom =
        MvPolynomial.eval (fun j => algebraMap K κ (p₀ i₀)⁻¹ * algebraMap K κ (p₀ j)) :=
      MvPolynomial.ringHom_ext (fun c => by
        change MvPolynomial.eval (Pi.single 0 (1 : κ)) (σκ (MvPolynomial.C c)) = _
        have hC : σκ (MvPolynomial.C c) = MvPolynomial.C c := σκ.commutes c
        rw [hC, MvPolynomial.eval_C, MvPolynomial.eval_C])
        (fun i => by simpa [MvPolynomial.eval_X] using h1 i)
    exact RingHom.congr_fun hcomp f
  have hF'1 : MvPolynomial.eval (Pi.single 0 1) F' ≠ 0 := by
    rw [heval_σ F]
    have hsc := hFhom.eval_smul (algebraMap K κ (p₀ i₀)⁻¹) (algebraMap K κ ∘ p₀)
    have harg : (fun j => algebraMap K κ (p₀ i₀)⁻¹ * algebraMap K κ (p₀ j)) =
        algebraMap K κ (p₀ i₀)⁻¹ • (algebraMap K κ ∘ p₀) := rfl
    rw [harg, hsc]
    exact mul_ne_zero (pow_ne_zero dF ((map_ne_zero_iff _ (algebraMap K κ).injective).mpr (inv_ne_zero hi₀))) hp₀F
  have hG'1 : MvPolynomial.eval (Pi.single 0 1) G' ≠ 0 := by
    rw [heval_σ G]
    have hsc := hGhom.eval_smul (algebraMap K κ (p₀ i₀)⁻¹) (algebraMap K κ ∘ p₀)
    have harg : (fun j => algebraMap K κ (p₀ i₀)⁻¹ * algebraMap K κ (p₀ j)) =
        algebraMap K κ (p₀ i₀)⁻¹ • (algebraMap K κ ∘ p₀) := rfl
    rw [harg, hsc]
    exact mul_ne_zero (pow_ne_zero dG ((map_ne_zero_iff _ (algebraMap K κ).injective).mpr (inv_ne_zero hi₀))) hp₀G
  -- Step 2: View `F', G'` as univariate polynomials over `R₃ := MvPolynomial (Fin 3) κ` via `finSuccEquiv κ 3`!
  let R₃ := MvPolynomial (Fin 3) κ
  let K₃ := FractionRing R₃
  let e3 : MvPolynomial (Fin 4) κ ≃ₐ[κ] R₃[X] := MvPolynomial.finSuccEquiv κ 3
  let Fp : R₃[X] := e3 F'
  let Gp : R₃[X] := e3 G'
  -- For any homogeneous `f` of degree `d` with `c := eval (Pi.single 0 1) f ≠ 0`, `e3 f` has
  -- `natDegree = d` and `leadingCoeff = C c` (a unit in `R₃`, hence `IsPrimitive`)!
  have hlead_prim : ∀ {d : ℕ} {f : MvPolynomial (Fin 4) κ},
      f.IsHomogeneous d → MvPolynomial.eval (Pi.single 0 1) f ≠ 0 →
      (e3 f).IsPrimitive ∧ (e3 f).natDegree = d ∧
        (e3 f).coeff d = MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) f) ∧
        MvPolynomial.eval (Pi.single 0 1) f = f.coeff (Finsupp.single 0 d) := by
    intro d f hf hc
    have he3_mon : ∀ (m : Fin 4 →₀ ℕ) (a : κ),
        e3 (MvPolynomial.monomial m a) =
          Polynomial.monomial (m 0) (MvPolynomial.C a * ∏ j : Fin 3, MvPolynomial.X j ^ m j.succ) := by
      intro m a
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        map_finsuppProd,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => by rw [pow_zero, map_one]),
        Fin.prod_univ_succ]
      simp only [e3, map_pow]
      rw [MvPolynomial.finSuccEquiv_X_zero]
      have hprod_e3 : (∏ x : Fin 3, (MvPolynomial.finSuccEquiv κ 3) (MvPolynomial.X x.succ) ^ m x.succ) =
          ∏ x : Fin 3, Polynomial.C (MvPolynomial.X x) ^ m x.succ :=
        Finset.prod_congr rfl fun x _ =>
          congrArg (· ^ m x.succ) (MvPolynomial.finSuccEquiv_X_succ (R := κ) (n := 3) (j := x))
      rw [hprod_e3]
      have halg : algebraMap κ R₃[X] a = Polynomial.C (MvPolynomial.C a) := by
        rw [IsScalarTower.algebraMap_apply κ R₃ R₃[X], Polynomial.algebraMap_eq,
          MvPolynomial.algebraMap_eq]
      rw [halg, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, map_prod]
      simp only [map_pow]
      ring
    have hcoeff_sum : ∀ k : ℕ, (e3 f).coeff k =
        ∑ m ∈ f.support,
          if m 0 = k then MvPolynomial.C (f.coeff m) * ∏ j : Fin 3, MvPolynomial.X j ^ m j.succ
          else 0 := by
      intro k
      have hf_eq : e3 f = ∑ m ∈ f.support, e3 (MvPolynomial.monomial m (f.coeff m)) := by
        conv_lhs => rw [f.as_sum]
        exact map_sum e3 _ _
      rw [hf_eq]
      change Polynomial.lcoeff R₃ k (∑ m ∈ f.support, e3 (MvPolynomial.monomial m (f.coeff m))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.lcoeff_apply, he3_mon, Polynomial.coeff_monomial]
      exact Finsupp.single_apply
    have hdeg_le : ∀ m ∈ f.support, m 0 ≤ d := by
      intro m hm
      have hsum := hsum_of_hom hf m hm
      rw [Fin.sum_univ_succ] at hsum
      omega
    have hdeg_eq : ∀ m ∈ f.support, m 0 = d ↔ m = Finsupp.single 0 d := by
      intro m hm
      constructor
      · intro hm0
        have hsum := hsum_of_hom hf m hm
        rw [Fin.sum_univ_succ, hm0] at hsum
        have htail0 : ∑ j : Fin 3, m j.succ = 0 := by omega
        ext i
        refine Fin.cases (by simp [hm0]) (fun j => ?_) i
        have hj : m j.succ = 0 := (Finset.sum_eq_zero_iff.mp htail0) j (Finset.mem_univ j)
        simp [hj]
      · intro h; subst h; simp
    have hcoeff_gt : ∀ k : ℕ, d < k → (e3 f).coeff k = 0 := by
      intro k hk
      rw [hcoeff_sum k]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : m 0 ≠ k := ne_of_lt (lt_of_le_of_lt (hdeg_le m hm) hk)
      simp [hne]
    have heval_eq : MvPolynomial.eval (Pi.single 0 1) f = f.coeff (Finsupp.single 0 d) := by
      conv_lhs => rw [f.as_sum, map_sum]
      have hterm : ∀ m ∈ f.support,
          MvPolynomial.eval (Pi.single 0 1) (MvPolynomial.monomial m (f.coeff m)) =
            if m = Finsupp.single 0 d then f.coeff m else 0 := by
        intro m hm
        rw [MvPolynomial.eval_monomial,
          Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_succ]
        simp only [Pi.single_eq_same, one_pow, one_mul]
        by_cases hmeq : m = Finsupp.single 0 d
        · subst hmeq
          simp
        · rw [ite_eq_right hmeq]
          have hne0 : m 0 ≠ d := fun h0 => hmeq ((hdeg_eq m hm).mp h0)
          have hsum := hsum_of_hom hf m hm
          rw [Fin.sum_univ_succ] at hsum
          have hexj : ∃ j : Fin 3, m j.succ ≠ 0 := by
            by_contra hall; push Not at hall
            have : ∑ j : Fin 3, m j.succ = 0 := Finset.sum_eq_zero fun j _ => hall j
            omega
          obtain ⟨j, hj⟩ := hexj
          have hprod0 : (∏ i : Fin 3, (Pi.single (M := fun _ : Fin 4 => κ) (0 : Fin 4) (1 : κ) i.succ) ^ m i.succ) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp [Fin.succ_ne_zero, zero_pow hj]
          rw [hprod0, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : Finsupp.single 0 d ∈ f.support
      · simp [hmem]
      · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
    have hcoeff_d : (e3 f).coeff d = MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) f) := by
      rw [hcoeff_sum d, heval_eq]
      have hterm : ∀ m ∈ f.support,
          (if m 0 = d then MvPolynomial.C (f.coeff m) * ∏ j : Fin 3, MvPolynomial.X j ^ m j.succ
            else 0) =
          if m = Finsupp.single 0 d then MvPolynomial.C (f.coeff m) else 0 := by
        intro m hm
        by_cases hmeq : m = Finsupp.single 0 d
        · subst hmeq; simp
        · have hne : m 0 ≠ d := fun h0 => hmeq ((hdeg_eq m hm).mp h0)
          simp [hmeq, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : Finsupp.single 0 d ∈ f.support
      · simp [hmem]
      · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
    have hnatDeg : (e3 f).natDegree = d := by
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hcoeff_d]
      exact (map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 3) κ)).mpr hc
    have hprim : (e3 f).IsPrimitive := by
      intro r hr
      have hlead_dvd : r ∣ (e3 f).leadingCoeff := by
        obtain ⟨q, hq⟩ := hr
        refine ⟨q.coeff d, ?_⟩
        rw [Polynomial.leadingCoeff, hnatDeg, hq, Polynomial.coeff_C_mul]
      rw [Polynomial.leadingCoeff, hnatDeg, hcoeff_d] at hlead_dvd
      have hunit : IsUnit (MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) f) : R₃) :=
        (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
      exact isUnit_of_dvd_unit hlead_dvd hunit
    exact ⟨hprim, hnatDeg, hcoeff_d, heval_eq⟩
  obtain ⟨hFp_prim, hFp_deg, hFp_lead, hF'c⟩ := hlead_prim hF'hom hF'1
  obtain ⟨hGp_prim, hGp_deg, hGp_lead, _⟩ := hlead_prim hG'hom hG'1
  -- Show `Fp.map (algebraMap R₃ K₃)` and `Gp.map (algebraMap R₃ K₃)` are coprime in `K₃[X]`!
  let Fk : K₃[X] := Fp.map (algebraMap R₃ K₃)
  let Gk : K₃[X] := Gp.map (algebraMap R₃ K₃)
  have hrel_p : IsRelPrime Fp Gp := fun d h1 h2 => by
    have h1' : e3.symm d ∣ F' := by simpa [Fp] using map_dvd e3.symm h1
    have h2' : e3.symm d ∣ G' := by simpa [Gp] using map_dvd e3.symm h2
    simpa using (hF'rel h1' h2').map e3.toRingHom
  have hcop_k : IsCoprime Fk Gk := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnu
    let gK := EuclideanDomain.gcd Fk Gk
    have hgK_ne : gK ≠ 0 := by
      intro h0
      have hFk0 : Fk = 0 := by
        have hdiv : gK ∣ Fk := EuclideanDomain.gcd_dvd_left Fk Gk
        rwa [h0, zero_dvd_iff] at hdiv
      have hFp0 : Fp = 0 :=
        Polynomial.map_injective (algebraMap R₃ K₃) (IsFractionRing.injective R₃ K₃)
          (by simpa [Fk] using hFk0)
      have hF'0 : F' = 0 := e3.injective (by simpa [Fp] using hFp0)
      exact hF0 (σκ.injective (by simpa [F'] using hF'0))
    -- Pick an irreducible factor `H` of `gK` in `K₃[X]`, normalize it to primitive `H₀ ∈ R₃[X]`.
    obtain ⟨H, hHirr, hHg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hgK_ne
    have hHF : H ∣ Fk := hHg.trans (EuclideanDomain.gcd_dvd_left Fk Gk)
    have hHG : H ∣ Gk := hHg.trans (EuclideanDomain.gcd_dvd_right Fk Gk)
    let : NormalizationMonoid R₃ :=
      UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
    let : NormalizedGCDMonoid R₃ := UniqueFactorizationMonoid.toNormalizedGCDMonoid R₃
    obtain ⟨c₀, hc₀, hH_int⟩ := IsLocalization.integerNormalization_spec R₃⁰ H
    let H₁ : R₃[X] := IsLocalization.integerNormalization R₃⁰ H
    have hH₁_ne : H₁ ≠ 0 := by
      intro h0
      have hH_int' : H₁.map (algebraMap R₃ K₃) = c₀ • H := hH_int
      rw [h0, Polynomial.map_zero] at hH_int'
      have hc₀_ne : algebraMap R₃ K₃ c₀ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R₃ K₃)).mpr (nonZeroDivisors.ne_zero hc₀)
      have hC_ne : Polynomial.C (algebraMap R₃ K₃ c₀) ≠ 0 := by
        rwa [ne_eq, Polynomial.C_eq_zero]
      exact hHirr.ne_zero (mul_left_cancel₀ hC_ne
        (by simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using hH_int'.symm))
    let H₀ : R₃[X] := H₁.primPart
    have hH₀_prim : H₀.IsPrimitive := H₁.isPrimitive_primPart
    have hH₀_assoc : Associated (H₀.map (algebraMap R₃ K₃)) H := by
      have h1 : Polynomial.C (H₁.content) * H₀ = H₁ := H₁.eq_C_content_mul_primPart.symm
      have h2 := congrArg (Polynomial.map (algebraMap R₃ K₃)) h1
      rw [Polynomial.map_mul, Polynomial.map_C, hH_int] at h2
      have hcont_ne : H₁.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hH₁_ne
      have hc₁ : IsUnit (Polynomial.C (algebraMap R₃ K₃ H₁.content)) :=
        (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R₃ K₃)).mpr hcont_ne)).map Polynomial.C
      have hc₂ : IsUnit (Polynomial.C (algebraMap R₃ K₃ c₀)) :=
        (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R₃ K₃)).mpr (nonZeroDivisors.ne_zero hc₀))).map Polynomial.C
      obtain ⟨u₁, hu₁⟩ := hc₁
      obtain ⟨u₂, hu₂⟩ := hc₂
      refine ⟨u₁ * u₂⁻¹, ?_⟩
      have h2' : (u₁ : K₃[X]) * H₀.map (algebraMap R₃ K₃) = (u₂ : K₃[X]) * H := by
        simpa [hu₁, hu₂, Algebra.smul_def, Polynomial.algebraMap_eq] using h2
      calc H₀.map (algebraMap R₃ K₃) * ((u₁ * u₂⁻¹ : K₃[X]ˣ) : K₃[X])
          = ((u₂⁻¹ : K₃[X]ˣ) : K₃[X]) * ((u₁ : K₃[X]) * H₀.map (algebraMap R₃ K₃)) := by
              rw [Units.val_mul]; ring
        _ = ((u₂⁻¹ : K₃[X]ˣ) : K₃[X]) * ((u₂ : K₃[X]) * H) := by rw [h2']
        _ = H := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have hH₀F : H₀ ∣ Fp :=
      (hH₀_prim.dvd_iff_fraction_map_dvd_fraction_map K₃).mpr (hH₀_assoc.dvd_iff_dvd_left.mpr hHF)
    have hH₀G : H₀ ∣ Gp :=
      (hH₀_prim.dvd_iff_fraction_map_dvd_fraction_map K₃).mpr (hH₀_assoc.dvd_iff_dvd_left.mpr hHG)
    have hH₀_unit : IsUnit H₀ := hrel_p hH₀F hH₀G
    have hH_unit : IsUnit H := hH₀_assoc.isUnit_iff.mp (hH₀_unit.map (Polynomial.mapRingHom (algebraMap R₃ K₃)))
    exact hHirr.not_isUnit hH_unit
  -- Clear denominators in `U * Fk + V * Gk = 1` to get `A * Fp + B * Gp = C r` with `r ∈ R₃, r ≠ 0`!
  obtain ⟨U, V, hUV⟩ := hcop_k
  obtain ⟨cU, hcU, hU_int⟩ := IsLocalization.integerNormalization_spec R₃⁰ U
  obtain ⟨cV, hcV, hV_int⟩ := IsLocalization.integerNormalization_spec R₃⁰ V
  let r : R₃ := cU * cV
  have hr_ne : r ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hcU) (nonZeroDivisors.ne_zero hcV)
  let A_p : R₃[X] := Polynomial.C cV * IsLocalization.integerNormalization R₃⁰ U
  let B_p : R₃[X] := Polynomial.C cU * IsLocalization.integerNormalization R₃⁰ V
  have hBez_p : A_p * Fp + B_p * Gp = Polynomial.C r := by
    apply Polynomial.map_injective (algebraMap R₃ K₃) (IsFractionRing.injective R₃ K₃)
    simp only [A_p, B_p, r, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul,
      hU_int, hV_int, Algebra.smul_def]
    calc Polynomial.C (algebraMap R₃ K₃ cV) * (Polynomial.C (algebraMap R₃ K₃ cU) * U) * Fk +
          Polynomial.C (algebraMap R₃ K₃ cU) * (Polynomial.C (algebraMap R₃ K₃ cV) * V) * Gk
        = Polynomial.C (algebraMap R₃ K₃ cU) * Polynomial.C (algebraMap R₃ K₃ cV) * (U * Fk + V * Gk) := by ring
      _ = Polynomial.C (algebraMap R₃ K₃ cU) * Polynomial.C (algebraMap R₃ K₃ cV) := by rw [hUV, mul_one]
  -- Pull back to `MvPolynomial (Fin 4) κ` and extract a nonzero homogeneous component `R_m` of `r`!
  let emb34 : R₃ →ₐ[κ] MvPolynomial (Fin 4) κ := MvPolynomial.rename Fin.succ
  have he3_C : ∀ q : R₃, e3.symm (Polynomial.C q) = emb34 q := by
    intro q
    apply e3.injective
    rw [AlgEquiv.apply_symm_apply]
    induction q using MvPolynomial.induction_on with
    | C a =>
      dsimp only [emb34]
      rw [MvPolynomial.rename_C]
      symm
      change e3 (algebraMap κ (MvPolynomial (Fin 4) κ) a) = Polynomial.C (MvPolynomial.C a)
      rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply κ R₃ R₃[X], Polynomial.algebraMap_eq,
        MvPolynomial.algebraMap_eq]
    | add u v hu hv =>
      rw [map_add, map_add, map_add, hu, hv]
    | mul_X u j hu =>
      dsimp only [emb34] at hu ⊢
      rw [map_mul, map_mul, map_mul, hu, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ]
  have hr_mem_I : emb34 r ∈ Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) κ)) := by
    have h1 : e3.symm A_p * F' + e3.symm B_p * G' = emb34 r := by
      rw [← he3_C, ← hBez_p, map_add]
      congr 1
      · conv_rhs => rw [map_mul]
        exact congrArg (e3.symm A_p * ·) (e3.symm_apply_apply F').symm
      · conv_rhs => rw [map_mul]
        exact congrArg (e3.symm B_p * ·) (e3.symm_apply_apply G').symm
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  -- Pick `m` such that `R_m := r.homogeneousComponent m ≠ 0`!
  have hex_m : ∃ m : ℕ, MvPolynomial.homogeneousComponent m r ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hr_ne
    rw [← MvPolynomial.sum_homogeneousComponent r]
    exact Finset.sum_eq_zero fun k _ => hall k
  obtain ⟨m, hRm_ne⟩ := hex_m
  let Rm : R₃ := MvPolynomial.homogeneousComponent m r
  have hRm_hom : Rm.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m r
  -- `Ideal.span {F', G'}` is homogeneous, so `emb34 Rm = homogeneousComponent m (emb34 r) ∈ span {F', G'}`!
  have hRm_mem : emb34 Rm ∈ Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) κ)) := by
    let := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := κ)
    have hI_hom : (Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) κ))).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Fin 4) κ) := by
      refine Ideal.homogeneous_span _ _ fun f hf => ?_
      rcases Set.mem_insert_iff.mp hf with rfl | hf2
      · exact ⟨dF, hF'hom⟩
      · rcases Set.mem_singleton_iff.mp hf2 with rfl
        exact ⟨dG, hG'hom⟩
    have hren : emb34 Rm = MvPolynomial.homogeneousComponent m (emb34 r) :=
      MvPolynomial.rename_homogeneousComponent m r
    rw [hren]
    exact MvPolynomial.homogeneousComponent_mem_of_mem hI_hom hr_mem_I m
  -- Step 3: Pick `q : Fin 3 → K` with `eval (algebraMap K κ ∘ q) Rm ≠ 0`!
  obtain ⟨q, hqRm⟩ := mvPoly_exists_eval_range_ne_zero (K := K) hRm_ne
  -- Helper to transport a solution `(L₁', L₂')` for `(F', G')` back along `σK.symm` to `(F, G)`!
  have hpullback : ∀ (L₁' L₂' : MvPolynomial (Fin 4) K),
      L₁'.IsHomogeneous 1 → L₂'.IsHomogeneous 1 →
      (∀ a b : K, a • L₁' + b • L₂' = 0 → a = 0 ∧ b = 0) →
      (∀ i : Fin 4, ∃ N : ℕ, MvPolynomial.X i ^ N ∈
        Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁',
          MvPolynomial.map (algebraMap K κ) L₂', F', G'} : Set (MvPolynomial (Fin 4) κ))) →
      ∃ (L₁ L₂ : MvPolynomial (Fin 4) K),
        L₁.IsHomogeneous 1 ∧ L₂.IsHomogeneous 1 ∧
        (∀ a b : K, a • L₁ + b • L₂ = 0 → a = 0 ∧ b = 0) ∧
        ∀ i : Fin 4, ∃ N : ℕ, MvPolynomial.X i ^ N ∈
          Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
            MvPolynomial.map (algebraMap K κ) L₂, F, G} : Set (MvPolynomial (Fin 4) κ)) := by
    intro L₁' L₂' hL₁' hL₂' hind' hpow'
    let L₁ := σK.symm L₁'
    let L₂ := σK.symm L₂'
    refine ⟨L₁, L₂, ?_, ?_, ?_, ?_⟩
    · exact (linearShearP3_symm_isHomogeneous p₁ hp₁0 hL₁').rename_isHomogeneous
    · exact (linearShearP3_symm_isHomogeneous p₁ hp₁0 hL₂').rename_isHomogeneous
    · intro a b hab
      apply hind' a b
      apply σK.symm.injective
      simpa [L₁, L₂, map_add, map_smul] using hab
    · -- Every `X i` is mapped by `σκ` into `(X 0, X 1, X 2, X 3)`, and `∀ j, X j ^ N_j ∈ I'`!
      choose N hN using hpow'
      let I' := Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁',
        MvPolynomial.map (algebraMap K κ) L₂', F', G'} : Set (MvPolynomial (Fin 4) κ))
      let I := Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
        MvPolynomial.map (algebraMap K κ) L₂, F, G} : Set (MvPolynomial (Fin 4) κ))
      have hmap_le : I'.map σκ.symm.toRingHom ≤ I := by
        rw [Ideal.map_span]
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases Set.mem_insert_iff.mp hy with rfl | hy1
        · change σκ.symm (MvPolynomial.map (algebraMap K κ) L₁') ∈ I
          rw [← hσ_map L₁']; exact Ideal.subset_span (by simp [L₁])
        · rcases Set.mem_insert_iff.mp hy1 with rfl | hy2
          · change σκ.symm (MvPolynomial.map (algebraMap K κ) L₂') ∈ I
            rw [← hσ_map L₂']; exact Ideal.subset_span (by simp [L₂])
          · rcases Set.mem_insert_iff.mp hy2 with rfl | hy3
            · change σκ.symm F' ∈ I
              have : σκ.symm F' = F := σκ.symm_apply_apply F
              rw [this]; exact Ideal.subset_span (by simp)
            · rcases Set.mem_singleton_iff.mp hy3 with rfl
              change σκ.symm G' ∈ I
              have : σκ.symm G' = G := σκ.symm_apply_apply G
              rw [this]; exact Ideal.subset_span (by simp)
      have hrad_X : ∀ j : Fin 4, MvPolynomial.X j ∈ I'.radical := fun j => ⟨N j, hN j⟩
      have hrad_σX : ∀ i : Fin 4, σκ (MvPolynomial.X i) ∈ I'.radical := by
        intro i
        dsimp only [σκ]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, linearShearP3_X]
        split_ifs
        · exact hrad_X 0
        · exact I'.radical.add_mem (hrad_X (sw i)) (I'.radical.mul_mem_left _ (hrad_X 0))
      intro i
      obtain ⟨M, hM⟩ := hrad_σX i
      refine ⟨M, hmap_le ?_⟩
      have hpow_eq : MvPolynomial.X i ^ M = σκ.symm (σκ (MvPolynomial.X i) ^ M) := by
        rw [map_pow, AlgEquiv.symm_apply_apply]
      rw [hpow_eq]
      exact Ideal.mem_map_of_mem _ hM
  -- Now construct `(L₁', L₂')` for `(F', G')`!
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · -- `m = 0`: `Rm` is a nonzero constant in `span {F', G'}`, so `span {X 0, X 1, F', G'} = ⊤`!
    refine hpullback (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X K 0)
      (MvPolynomial.isHomogeneous_X K 1) hlin_indep_X fun i => ⟨1, ?_⟩
    have hRm_const : Rm = MvPolynomial.C (MvPolynomial.constantCoeff Rm) := hhom_zero_C hRm_hom
    have hRm_ne' : Rm ≠ 0 := hRm_ne
    have hc_ne : MvPolynomial.constantCoeff Rm ≠ 0 := fun h => hRm_ne' (by rw [hRm_const, h, map_zero])
    have hunit : IsUnit (emb34 Rm) := by
      rw [hRm_const]
      dsimp only [emb34]
      rw [MvPolynomial.rename_C]
      exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
    have hle : Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) κ)) ≤
        Ideal.span ({MvPolynomial.map (algebraMap K κ) (MvPolynomial.X 0),
          MvPolynomial.map (algebraMap K κ) (MvPolynomial.X 1), F', G'} : Set (MvPolynomial (Fin 4) κ)) :=
      Ideal.span_mono fun y hy => by
        rcases Set.mem_insert_iff.mp hy with rfl | hy1
        · simp
        · rcases Set.mem_singleton_iff.mp hy1 with rfl
          simp
    have htop := Ideal.eq_top_of_isUnit_mem _ (hle hRm_mem) hunit
    rw [htop]; trivial
  · -- `m ≥ 1`: since `Rm(q) ≠ 0`, `∃ j₀ : Fin 3, q j₀ ≠ 0`.
    have hex_j₀ : ∃ j₀ : Fin 3, q j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (algebraMap K κ ∘ q) = 0 := funext fun j => by simp [hall j]
      rw [h0] at hqRm
      have hRm0 : MvPolynomial.eval (0 : Fin 3 → κ) Rm = 0 := by
        simpa [zero_pow (Nat.ne_of_gt hm_pos)] using hRm_hom.eval_smul (0 : κ) (0 : Fin 3 → κ)
      exact hqRm hRm0
    obtain ⟨j₀, hj₀⟩ := hex_j₀
    -- Let `j₁, j₂` be the other two indices of `Fin 3` (`j₁ ≠ j₀, j₂ ≠ j₀, j₁ ≠ j₂`).
    let e3fin : Fin 3 ≃ Fin 3 := Equiv.swap j₀ 0
    let j₁ : Fin 3 := e3fin 1
    let j₂ : Fin 3 := e3fin 2
    let L₁' : MvPolynomial (Fin 4) K :=
      MvPolynomial.C (q j₀) * MvPolynomial.X j₁.succ - MvPolynomial.C (q j₁) * MvPolynomial.X j₀.succ
    let L₂' : MvPolynomial (Fin 4) K :=
      MvPolynomial.C (q j₀) * MvPolynomial.X j₂.succ - MvPolynomial.C (q j₂) * MvPolynomial.X j₀.succ
    have hL₁'_hom : L₁'.IsHomogeneous 1 := by
      refine MvPolynomial.IsHomogeneous.sub ?_ ?_
      · simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (q j₀)).mul (MvPolynomial.isHomogeneous_X K j₁.succ)
      · simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (q j₁)).mul (MvPolynomial.isHomogeneous_X K j₀.succ)
    have hL₂'_hom : L₂'.IsHomogeneous 1 := by
      refine MvPolynomial.IsHomogeneous.sub ?_ ?_
      · simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (q j₀)).mul (MvPolynomial.isHomogeneous_X K j₂.succ)
      · simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (q j₂)).mul (MvPolynomial.isHomogeneous_X K j₀.succ)
    have he0 : e3fin 0 = j₀ := Equiv.swap_apply_right j₀ 0
    have hj₁_ne_j₀ : j₁ ≠ j₀ := by
      intro h; exact (by decide : (1 : Fin 3) ≠ 0) (e3fin.injective (h.trans he0.symm))
    have hj₂_ne_j₀ : j₂ ≠ j₀ := by
      intro h; exact (by decide : (2 : Fin 3) ≠ 0) (e3fin.injective (h.trans he0.symm))
    have hj₁_ne_j₂ : j₁ ≠ j₂ := fun h => (by decide : (1 : Fin 3) ≠ 2) (e3fin.injective h)
    have hind' : ∀ a b : K, a • L₁' + b • L₂' = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h1 := congrArg (MvPolynomial.eval (Pi.single j₁.succ 1)) hab
      have h2 := congrArg (MvPolynomial.eval (Pi.single j₂.succ 1)) hab
      have h1' : a * q j₀ = 0 := by
        simpa [L₁', L₂', Pi.single_apply, Fin.succ_inj, hj₁_ne_j₀, hj₁_ne_j₂, hj₁_ne_j₂.symm] using h1
      have h2' : b * q j₀ = 0 := by
        simpa [L₁', L₂', Pi.single_apply, Fin.succ_inj, hj₂_ne_j₀, hj₁_ne_j₂, hj₁_ne_j₂.symm] using h2
      exact ⟨(mul_eq_zero.mp h1').resolve_right hj₀, (mul_eq_zero.mp h2').resolve_right hj₀⟩
    refine hpullback L₁' L₂' hL₁'_hom hL₂'_hom hind' ?_
    let I' : Ideal (MvPolynomial (Fin 4) κ) :=
      Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁',
        MvPolynomial.map (algebraMap K κ) L₂', F', G'} : Set (MvPolynomial (Fin 4) κ))
    have hL₁_mem : MvPolynomial.C (algebraMap K κ (q j₀)) * MvPolynomial.X j₁.succ -
        MvPolynomial.C (algebraMap K κ (q j₁)) * MvPolynomial.X j₀.succ ∈ I' := by
      have h : MvPolynomial.map (algebraMap K κ) L₁' ∈ I' := Ideal.subset_span (by simp)
      simpa [L₁', map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X] using h
    have hL₂_mem : MvPolynomial.C (algebraMap K κ (q j₀)) * MvPolynomial.X j₂.succ -
        MvPolynomial.C (algebraMap K κ (q j₂)) * MvPolynomial.X j₀.succ ∈ I' := by
      have h : MvPolynomial.map (algebraMap K κ) L₂' ∈ I' := Ideal.subset_span (by simp)
      simpa [L₂', map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X] using h
    -- For every `j : Fin 3`, `X j.succ ≡ (q j / q j₀) * X j₀.succ (mod I')`!
    have hmod : ∀ j : Fin 3,
        Ideal.Quotient.mk I' (MvPolynomial.X j.succ) =
          Ideal.Quotient.mk I' (MvPolynomial.C (algebraMap K κ ((q j₀)⁻¹ * q j)) * MvPolynomial.X j₀.succ) := by
      intro j
      have hcases : j = j₀ ∨ j = j₁ ∨ j = j₂ := by
        have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k => by
          fin_cases k
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        have h3 := hfin3 (e3fin.symm j)
        rcases h3 with h | h | h
        · left; exact (e3fin.apply_symm_apply j).symm.trans ((congrArg e3fin h).trans he0)
        · right; left; exact (e3fin.apply_symm_apply j).symm.trans (congrArg e3fin h)
        · right; right; exact (e3fin.apply_symm_apply j).symm.trans (congrArg e3fin h)
      rcases hcases with rfl | rfl | rfl
      · simp [inv_mul_cancel₀ hj₀]
      · rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have heq : MvPolynomial.X j₁.succ - MvPolynomial.C (algebraMap K κ ((q j₀)⁻¹ * q j₁)) * MvPolynomial.X j₀.succ =
            MvPolynomial.C (algebraMap K κ (q j₀)⁻¹) *
              (MvPolynomial.C (algebraMap K κ (q j₀)) * MvPolynomial.X j₁.succ -
                MvPolynomial.C (algebraMap K κ (q j₁)) * MvPolynomial.X j₀.succ) := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
            inv_mul_cancel₀ hj₀, map_one, map_one, one_mul]
        rw [heq]
        exact I'.mul_mem_left _ hL₁_mem
      · rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have heq : MvPolynomial.X j₂.succ - MvPolynomial.C (algebraMap K κ ((q j₀)⁻¹ * q j₂)) * MvPolynomial.X j₀.succ =
            MvPolynomial.C (algebraMap K κ (q j₀)⁻¹) *
              (MvPolynomial.C (algebraMap K κ (q j₀)) * MvPolynomial.X j₂.succ -
                MvPolynomial.C (algebraMap K κ (q j₂)) * MvPolynomial.X j₀.succ) := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
            inv_mul_cancel₀ hj₀, map_one, map_one, one_mul]
        rw [heq]
        exact I'.mul_mem_left _ hL₂_mem
    -- Substitute into `emb34 Rm ∈ I'` to get `X j₀.succ ^ m ∈ I'`!
    have hRm_I' : emb34 Rm ∈ I' := by
      refine Ideal.span_mono (fun y hy => ?_) hRm_mem
      rcases Set.mem_insert_iff.mp hy with rfl | hy1
      · simp
      · rcases Set.mem_singleton_iff.mp hy1 with rfl
        simp
    have hmk_Rm : Ideal.Quotient.mk I' (emb34 Rm) =
        Ideal.Quotient.mk I'
          (MvPolynomial.C (MvPolynomial.eval (fun j => algebraMap K κ ((q j₀)⁻¹ * q j)) Rm) *
            MvPolynomial.X j₀.succ ^ m) := by
      have h1 : ∀ f : R₃, Ideal.Quotient.mk I' (emb34 f) =
          Ideal.Quotient.mk I' (MvPolynomial.aeval
            (fun j => MvPolynomial.C (algebraMap K κ ((q j₀)⁻¹ * q j)) * MvPolynomial.X j₀.succ) f) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a =>
          dsimp only [emb34]
          rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        | add u v hu hv =>
          rw [map_add, map_add, map_add, map_add, hu, hv]
        | mul_X u j hu =>
          dsimp only [emb34] at hu ⊢
          rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X,
            hu, hmod j]
      rw [h1 Rm]
      congr 1
      conv_lhs => rw [Rm.as_sum, map_sum]
      conv_rhs => rw [Rm.as_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hsum : ∑ j : Fin 3, c j = m := hsum_of_hom hRm_hom c hc
      rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset c (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset c (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hsum, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    have heval_Rm_ne : MvPolynomial.eval (fun j => algebraMap K κ ((q j₀)⁻¹ * q j)) Rm ≠ 0 := by
      have harg : (fun j => algebraMap K κ ((q j₀)⁻¹ * q j)) =
          algebraMap K κ (q j₀)⁻¹ • (algebraMap K κ ∘ q) := by
        funext j; simp [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [harg, hRm_hom.eval_smul]
      exact mul_ne_zero (pow_ne_zero m ((map_ne_zero_iff _ (algebraMap K κ).injective).mpr (inv_ne_zero hj₀))) hqRm
    have hXj₀_mem : MvPolynomial.X j₀.succ ^ m ∈ I' := by
      have h0 : Ideal.Quotient.mk I' (emb34 Rm) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hRm_I'
      rw [hmk_Rm, Ideal.Quotient.eq_zero_iff_mem] at h0
      have h1 := I'.mul_mem_left (MvPolynomial.C (MvPolynomial.eval (fun j => algebraMap K κ ((q j₀)⁻¹ * q j)) Rm)⁻¹) h0
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ heval_Rm_ne, map_one, one_mul] at h1
      exact h1
    have hXsucc_mem : ∀ j : Fin 3, MvPolynomial.X j.succ ^ m ∈ I' := by
      intro j
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hmod j, ← map_pow, mul_pow, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr hXj₀_mem, mul_zero]
    -- Finally prove `X 0 ∈ I'.radical` from `F' ∈ I'` and `F'(1,0,0,0) ≠ 0`!
    have hX0_rad : MvPolynomial.X 0 ∈ I'.radical := by
      have hrad_succ : ∀ j : Fin 3, MvPolynomial.X j.succ ∈ I'.radical := fun j => ⟨m, hXsucc_mem j⟩
      have hF'_mem : F' ∈ I'.radical := Ideal.le_radical (Ideal.subset_span (by simp))
      -- Every monomial of `F'` other than `single 0 dF` is divisible by some `X j.succ`, hence in `I'.radical`!
      have hrest : F' - MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) F') * MvPolynomial.X 0 ^ dF ∈
          I'.radical := by
        have hsing_eq : MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) F') * MvPolynomial.X (0 : Fin 4) ^ dF =
            MvPolynomial.monomial (Finsupp.single 0 dF) (F'.coeff (Finsupp.single 0 dF)) := by
          rw [hF'c, MvPolynomial.monomial_eq]
          simp [Finsupp.prod_single_index]
        have hdiff_sum : F' - MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) F') * MvPolynomial.X (0 : Fin 4) ^ dF =
            ∑ c ∈ F'.support.erase (Finsupp.single 0 dF), MvPolynomial.monomial c (F'.coeff c) := by
          calc F' - MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) F') * MvPolynomial.X (0 : Fin 4) ^ dF
              = (∑ c ∈ F'.support, MvPolynomial.monomial c (F'.coeff c)) -
                  MvPolynomial.monomial (Finsupp.single 0 dF) (F'.coeff (Finsupp.single 0 dF)) :=
                congrArg₂ (· - ·) F'.as_sum hsing_eq
            _ = ∑ c ∈ F'.support.erase (Finsupp.single 0 dF), MvPolynomial.monomial c (F'.coeff c) := by
                by_cases hmem : Finsupp.single 0 dF ∈ F'.support
                · rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
                · rw [Finset.erase_eq_of_notMem hmem, MvPolynomial.notMem_support_iff.mp hmem,
                    map_zero, sub_zero]
        rw [hdiff_sum]
        refine I'.radical.sum_mem fun c hc => ?_
        have hc_ne : c ≠ Finsupp.single 0 dF := (Finset.mem_erase.mp hc).1
        have hc_supp : c ∈ F'.support := (Finset.mem_erase.mp hc).2
        have hsum : ∑ i : Fin 4, c i = dF := hsum_of_hom hF'hom c hc_supp
        have hexj : ∃ j : Fin 3, 0 < c j.succ := by
          by_contra hall; push Not at hall
          rw [Fin.sum_univ_succ] at hsum
          have htail0 : ∑ j : Fin 3, c j.succ = 0 :=
            Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
          have hc0 : c 0 = dF := by omega
          apply hc_ne
          ext i
          refine Fin.cases (by simp [hc0]) (fun j => ?_) i
          simp [Nat.eq_zero_of_le_zero (hall j)]
        obtain ⟨j, hj⟩ := hexj
        rw [MvPolynomial.monomial_eq,
          Finsupp.prod_of_support_subset c (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        have hmul_j : ∏ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) κ) ^ c i =
            (∏ i ∈ Finset.univ.erase j.succ, (MvPolynomial.X i : MvPolynomial (Fin 4) κ) ^ c i) *
              ((MvPolynomial.X j.succ : MvPolynomial (Fin 4) κ) ^ (c j.succ - 1) * MvPolynomial.X j.succ) := by
          rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j.succ), ← pow_succ,
            Nat.sub_add_cancel hj]
        rw [hmul_j, ← mul_assoc]
        exact I'.radical.mul_mem_left _ (I'.radical.mul_mem_left _ (hrad_succ j))
      have hterm_rad : MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) F') * MvPolynomial.X 0 ^ dF ∈
          I'.radical := by
        have h1 := I'.radical.sub_mem hF'_mem hrest
        simpa using h1
      have hpow_rad : MvPolynomial.X 0 ^ dF ∈ I'.radical := by
        have h1 := I'.radical.mul_mem_left (MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1) F')⁻¹) hterm_rad
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hF'1, map_one, one_mul] at h1
        exact h1
      obtain ⟨k, hk⟩ := hpow_rad
      exact ⟨dF * k, by rw [pow_mul]; exact hk⟩
    intro i
    refine Fin.cases ?_ (fun j => ⟨m, hXsucc_mem j⟩) i
    exact hX0_rad

/-- **Infinite-Field Linear Projection for Any Dim `≤ 1` Homogeneous Ideal (`exists_disjoint_line_P3`):**
Over an infinite field `K` inside a field `κ`, given any homogeneous ideal `I₀` of `κ[x₀, x₁, x₂, x₃]`
containing a nonzero homogeneous polynomial `F` such that no prime factor `P` of `F` contains `I₀`
(the exact algebraic condition `dim V₊(I₀) ≤ 1`), there exist two `K`-linearly independent linear
forms `L₁, L₂ ∈ K[x₀, x₁, x₂, x₃]₁` such that `(L₁, L₂) + I₀` contains a power of every `X_i`. -/
theorem exists_disjoint_line_P3
    {K κ : Type*} [Field K] [Infinite K] [Field κ] [Algebra K κ]
    (I₀ : Ideal (MvPolynomial (Fin 4) κ))
    (hI₀ : ∀ g ∈ I₀, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ I₀)
    {dF : ℕ} {F : MvPolynomial (Fin 4) κ} (hFmem : F ∈ I₀)
    (hFhom : F.IsHomogeneous dF) (hF0 : F ≠ 0)
    (hdim : ∀ P : MvPolynomial (Fin 4) κ, Prime P → P ∣ F → ¬ (I₀ ≤ Ideal.span ({P} : Set _))) :
    ∃ (L₁ L₂ : MvPolynomial (Fin 4) K),
      L₁.IsHomogeneous 1 ∧ L₂.IsHomogeneous 1 ∧
      (∀ a b : K, a • L₁ + b • L₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ i : Fin 4, ∃ N : ℕ,
        MvPolynomial.X i ^ N ∈
          Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
            MvPolynomial.map (algebraMap K κ) L₂} : Set (MvPolynomial (Fin 4) κ)) ⊔ I₀ := by
  classical
  have : Infinite κ := Infinite.of_injective (algebraMap K κ) (algebraMap K κ).injective
  let : NormalizationMonoid (MvPolynomial (Fin 4) κ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  let S : Finset (MvPolynomial (Fin 4) κ) :=
    (UniqueFactorizationMonoid.normalizedFactors F).toFinset
  by_cases hS : S = ∅
  · -- `F` has no prime factors, so `F` is a unit, hence `I₀ = ⊤`!
    have hfac0 : UniqueFactorizationMonoid.normalizedFactors F = 0 := by
      rwa [Multiset.toFinset_eq_empty] at hS
    have hFunit : IsUnit F := by
      have hass := UniqueFactorizationMonoid.prod_normalizedFactors hF0
      rw [hfac0, Multiset.prod_zero] at hass
      exact associated_one_iff_isUnit.mp hass.symm
    have htop : I₀ = ⊤ := Ideal.eq_top_of_isUnit_mem I₀ hFmem hFunit
    refine ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.isHomogeneous_X K 0,
      MvPolynomial.isHomogeneous_X K 1, fun a b hab => ?_, fun i => ⟨1, ?_⟩⟩
    · have h0 := congrArg (MvPolynomial.eval (Pi.single 0 1)) hab
      have h1 := congrArg (MvPolynomial.eval (Pi.single 1 1)) hab
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rw [htop, sup_top_eq]; trivial
  · -- Pick for each prime factor `P ∈ S` a homogeneous `h_P ∈ I₀` not divisible by `P`,
    -- equalize all degrees using a coordinate variable not divisible by `P`, and apply subspace avoidance!
    have hex_h : ∀ P ∈ S, ∃ (d : ℕ) (h : MvPolynomial (Fin 4) κ),
        h ∈ I₀ ∧ h.IsHomogeneous d ∧ ¬ (P ∣ h) := by
      intro P hP
      have hPfac : P ∈ UniqueFactorizationMonoid.normalizedFactors F := Multiset.mem_toFinset.mp hP
      have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPfac
      have hPdvd : P ∣ F := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPfac
      have hnotle := hdim P hPprime hPdvd
      have hex_g : ∃ g ∈ I₀, ¬ (P ∣ g) := by
        by_contra hall; push Not at hall
        exact hnotle fun g hg => Ideal.mem_span_singleton.mpr (hall g hg)
      obtain ⟨g, hgI, hPg⟩ := hex_g
      have hex_d : ∃ d : ℕ, ¬ (P ∣ MvPolynomial.homogeneousComponent d g) := by
        by_contra hall; push Not at hall
        apply hPg
        rw [← MvPolynomial.sum_homogeneousComponent g]
        exact Finset.dvd_sum fun d _ => hall d
      obtain ⟨d, hd⟩ := hex_d
      exact ⟨d, MvPolynomial.homogeneousComponent d g,
        hI₀ g hgI d,
        MvPolynomial.homogeneousComponent_isHomogeneous d g, hd⟩
    have hex_h' : ∀ P : S, ∃ (d : ℕ) (h : MvPolynomial (Fin 4) κ),
        h ∈ I₀ ∧ h.IsHomogeneous d ∧ ¬ (P.1 ∣ h) := fun P => hex_h P.1 P.2
    choose dP hP hhP_mem hhP_hom hhP_ndvd using hex_h'
    let D : ℕ := Finset.univ.sup dP + 1
    -- For each `P : S`, pick `vP ∈ {X 0, X 1}` not divisible by `P`!
    have hex_v : ∀ P : S, ∃ i : Fin 4, ¬ (P.1 ∣ MvPolynomial.X i) := by
      intro P
      by_cases h0 : P.1 ∣ MvPolynomial.X 0
      · refine ⟨1, fun h1 => ?_⟩
        have hPfac : P.1 ∈ UniqueFactorizationMonoid.normalizedFactors F := Multiset.mem_toFinset.mp P.2
        have hPprime : Prime P.1 := UniqueFactorizationMonoid.prime_of_normalized_factor P.1 hPfac
        obtain ⟨q₀, hq₀⟩ := h0
        obtain ⟨q₁, hq₁⟩ := h1
        have hX0_irr : Irreducible (MvPolynomial.X 0 : MvPolynomial (Fin 4) κ) := by
          let e3 := MvPolynomial.finSuccEquiv κ 3
          have hX : e3 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
          have hirrX : Irreducible (Polynomial.X : (MvPolynomial (Fin 3) κ)[X]) :=
            Polynomial.irreducible_X
          exact (MulEquiv.irreducible_iff (f := e3.toMulEquiv)).mp (hX ▸ hirrX)
        have hq0_unit : IsUnit q₀ := (hX0_irr.isUnit_or_isUnit hq₀).resolve_left hPprime.not_isUnit
        have hX0_dvd_X1 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) κ) ∣ MvPolynomial.X 1 := by
          obtain ⟨u, rfl⟩ := hq0_unit
          refine ⟨((u⁻¹ : (MvPolynomial (Fin 4) κ)ˣ) : MvPolynomial (Fin 4) κ) * q₁, ?_⟩
          calc MvPolynomial.X 1 = P.1 * q₁ := hq₁
            _ = (P.1 * (u : MvPolynomial (Fin 4) κ)) *
                (((u⁻¹ : (MvPolynomial (Fin 4) κ)ˣ) : MvPolynomial (Fin 4) κ) * q₁) := by
                rw [mul_assoc, ← mul_assoc (u : MvPolynomial (Fin 4) κ), Units.mul_inv, one_mul]
            _ = MvPolynomial.X 0 *
                (((u⁻¹ : (MvPolynomial (Fin 4) κ)ˣ) : MvPolynomial (Fin 4) κ) * q₁) := by
                rw [hq₀]
        obtain ⟨r, hr⟩ := hX0_dvd_X1
        have hev := congrArg (MvPolynomial.eval (Pi.single 1 1)) hr
        simp at hev
      · exact ⟨0, h0⟩
    choose iP hiP using hex_v
    let HP : S → MvPolynomial (Fin 4) κ := fun P => MvPolynomial.X (iP P) ^ (D - dP P) * hP P
    have hHP_mem : ∀ P : S, HP P ∈ I₀ := fun P => I₀.mul_mem_left _ (hhP_mem P)
    have hHP_hom : ∀ P : S, (HP P).IsHomogeneous D := by
      intro P
      have hle : dP P ≤ D := (Finset.le_sup (Finset.mem_univ P)).trans (Nat.le_succ _)
      have h1 : (MvPolynomial.X (iP P) ^ (D - dP P) : MvPolynomial (Fin 4) κ).IsHomogeneous (D - dP P) := by
        simpa using (MvPolynomial.isHomogeneous_X κ (iP P)).pow (D - dP P)
      have hmul := h1.mul (hhP_hom P)
      rwa [Nat.sub_add_cancel hle] at hmul
    have hHP_ndvd : ∀ P : S, ¬ (P.1 ∣ HP P) := by
      intro P hdvd
      have hPfac : P.1 ∈ UniqueFactorizationMonoid.normalizedFactors F := Multiset.mem_toFinset.mp P.2
      have hPprime : Prime P.1 := UniqueFactorizationMonoid.prime_of_normalized_factor P.1 hPfac
      rcases hPprime.dvd_or_dvd hdvd with hpow | hh
      · exact hiP P (hPprime.dvd_of_dvd_pow hpow)
      · exact hhP_ndvd P hh
    -- Define for each `P : S` the proper `κ`-subspace `V P = {c : S → κ | P ∣ ∑ Q, c Q • HP Q}`!
    let V : S → Submodule κ (S → κ) := fun P =>
      { carrier := {c : S → κ | P.1 ∣ ∑ Q : S, MvPolynomial.C (c Q) * HP Q}
        add_mem' := fun {c₁ c₂} h₁ h₂ => by
          change P.1 ∣ ∑ Q : S, MvPolynomial.C (c₁ Q + c₂ Q) * HP Q
          have heq : ∑ Q : S, MvPolynomial.C (c₁ Q + c₂ Q) * HP Q =
              (∑ Q : S, MvPolynomial.C (c₁ Q) * HP Q) + (∑ Q : S, MvPolynomial.C (c₂ Q) * HP Q) := by
            simp only [map_add, add_mul, Finset.sum_add_distrib]
          rw [heq]; exact dvd_add h₁ h₂
        zero_mem' := by simp
        smul_mem' := fun a {c} hc => by
          change P.1 ∣ ∑ Q : S, MvPolynomial.C (a * c Q) * HP Q
          have heq : ∑ Q : S, MvPolynomial.C (a * c Q) * HP Q =
              MvPolynomial.C a * ∑ Q : S, MvPolynomial.C (c Q) * HP Q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q _ => by rw [map_mul, mul_assoc]
          rw [heq]; exact dvd_mul_of_dvd_right hc _ }
    have hV_ne_top : ∀ P ∈ (Finset.univ : Finset S), V P ≠ ⊤ := by
      intro P _ htop
      have hmem : (Pi.single (M := fun _ : S => κ) P (1 : κ) : S → κ) ∈ V P := by rw [htop]; trivial
      change P.1 ∣ ∑ Q : S, MvPolynomial.C (Pi.single (M := fun _ : S => κ) P (1 : κ) Q) * HP Q at hmem
      have hsum : ∑ Q : S, MvPolynomial.C (Pi.single (M := fun _ : S => κ) P (1 : κ) Q) * HP Q = HP P := by
        rw [Finset.sum_eq_single P]
        · simp
        · intro Q _ hQP; simp [Pi.single_eq_of_ne hQP]
        · intro h; exact (h (Finset.mem_univ P)).elim
      rw [hsum] at hmem
      exact hHP_ndvd P hmem
    obtain ⟨c, hc⟩ := exists_notMem_finset_submodules (Finset.univ : Finset S) V hV_ne_top
    let G : MvPolynomial (Fin 4) κ := ∑ Q : S, MvPolynomial.C (c Q) * HP Q
    have hG_mem : G ∈ I₀ := I₀.sum_mem fun Q _ => I₀.mul_mem_left _ (hHP_mem Q)
    have hG_hom : G.IsHomogeneous D :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun Q _ => by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (c Q)).mul (hHP_hom Q)
    have hG_ndvd : ∀ P : S, ¬ (P.1 ∣ G) := fun P => hc P (Finset.mem_univ P)
    obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hG0 : G ≠ 0 := fun h0 => hG_ndvd ⟨P₀, hP₀⟩ (by rw [h0]; exact dvd_zero _)
    have hrel : IsRelPrime F G := by
      intro d hdF hdG
      by_contra hdu
      have hd_ne : d ≠ 0 := fun h0 => hF0 (by rwa [h0, zero_dvd_iff] at hdF)
      obtain ⟨P, hPirr, hPd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd_ne
      have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
      obtain ⟨P', hP'fac, hP'ass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hF0 hPirr (hPd.trans hdF)
      have hP'G : P' ∣ G := hP'ass.dvd_iff_dvd_left.mp (hPd.trans hdG)
      exact hG_ndvd ⟨P', Multiset.mem_toFinset.mpr hP'fac⟩ hP'G
    obtain ⟨L₁, L₂, hL₁, hL₂, hind, hpow⟩ :=
      exists_disjoint_line_P3_of_relPrime (K := K) hFhom hG_hom hF0 hG0 hrel
    refine ⟨L₁, L₂, hL₁, hL₂, hind, fun i => ?_⟩
    obtain ⟨N, hN⟩ := hpow i
    refine ⟨N, ?_⟩
    have hle : Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
        MvPolynomial.map (algebraMap K κ) L₂, F, G} : Set (MvPolynomial (Fin 4) κ)) ≤
        Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
          MvPolynomial.map (algebraMap K κ) L₂} : Set (MvPolynomial (Fin 4) κ)) ⊔ I₀ := by
      refine Ideal.span_le.mpr ?_
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy1
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · rcases Set.mem_insert_iff.mp hy1 with rfl | hy2
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · rcases Set.mem_insert_iff.mp hy2 with rfl | hy3
          · exact Ideal.mem_sup_right hFmem
          · rcases Set.mem_singleton_iff.mp hy3 with rfl
            exact Ideal.mem_sup_right hG_mem
    exact hle hN

/-- Pointwise corollary of `exists_disjoint_line_P3`: over any field extension `Ω / κ`,
no nonzero vector `v : Fin 4 → Ω` vanishes simultaneously on `L₁, L₂` and `I₀`. -/
lemma disjoint_line_P3_eval_ne_zero
    {K κ Ω : Type*} [Field K] [Field κ] [Field Ω] [Algebra K κ] [Algebra κ Ω] [Algebra K Ω]
    [IsScalarTower K κ Ω]
    {I₀ : Ideal (MvPolynomial (Fin 4) κ)} {L₁ L₂ : MvPolynomial (Fin 4) K}
    (hpow : ∀ i : Fin 4, ∃ N : ℕ, MvPolynomial.X i ^ N ∈
      Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
        MvPolynomial.map (algebraMap K κ) L₂} : Set (MvPolynomial (Fin 4) κ)) ⊔ I₀)
    {v : Fin 4 → Ω} (hv : v ≠ 0)
    (h1 : MvPolynomial.aeval v L₁ = 0) (h2 : MvPolynomial.aeval v L₂ = 0)
    (hI : ∀ f ∈ I₀, MvPolynomial.aeval v f = 0) : False := by
  have hvan : ∀ f ∈ Ideal.span ({MvPolynomial.map (algebraMap K κ) L₁,
      MvPolynomial.map (algebraMap K κ) L₂} : Set (MvPolynomial (Fin 4) κ)) ⊔ I₀,
      MvPolynomial.aeval v f = 0 := by
    intro f hf
    rw [Submodule.mem_sup] at hf
    obtain ⟨a, ha, b, hb, rfl⟩ := hf
    rw [map_add, hI b hb, add_zero]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy2
      · simpa [MvPolynomial.aeval_map_algebraMap] using h1
      · rcases Set.mem_singleton_iff.mp hy2 with rfl
        simpa [MvPolynomial.aeval_map_algebraMap] using h2
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  apply hv
  funext i
  obtain ⟨N, hN⟩ := hpow i
  have h0 := hvan _ hN
  rw [map_pow, MvPolynomial.aeval_X] at h0
  exact by_contra fun h => pow_ne_zero N h h0

end DisjointLineP3

end FptCech
