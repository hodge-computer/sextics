import Proposal.FptPurityAffine3
import Proposal.FptNormContactMap
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# FptPurityThreefold: Codimension-2 Algebraic de Rham Purity on Smooth Cyclic Triple Covers

Codimension-2 algebraic de Rham purity (`H^q_{T_H \ U_{F,G}}(T_H) = 0`
for all `q < 4`) on ANY smooth cyclic triple cover `T_H = Proj (CyclicGradRing.grade K H)` of `ℙ³_K`
branched over a smooth sextic `H ∈ K[X₀, X₁, X₂, X₃]₆` over any char-0 field `K`:

1. **Section 1 (`CyclicAffine3 K h` & Free `Ω¹`-Bases):**
   - Rank-3 free `Poly3 K`-algebra `CyclicAffine3 K h` (`u³ = -h`, basis `![1, u, u²]`).
   - General `kaehlerBasisOfDerivations` lifting explicit `Derivation K C S` to a free `Ω¹`-basis
     on any formally étale localization `S` of `C` via `tensorKaehlerEquivOfFormallyEtale`.
   - `etaleDataRu : EtalePoly3Data K (Localization.Away uGen (CyclicAffine3 K h))` (étale locus
     `D(u)` feeding directly into Part 1 `specSupportVanishes_etale3`).
   - `omegaBasisR2` and `RamifiedPoly3Data K (Localization.Away (ofBase h.derivative) ...)` (ramified
     locus `D(∂₂ h)` with free `Ω¹`-basis `![dy₀, dy₁, du]`).
2. **Section 2 (Part 2 — Ramified Chart & Smooth Affine Triple Cover Purity):**
   - `sqfree_gcd_split`, 3 ramified smooth-CI bridges (`vanish_y0_y1_u`, `vanish_y0_u`,
     `vanish_y1_u`), Ramified Levels 0–2 → `specSupportVanishes_ramified_vgu` →
     `specSupportVanishes_ramified` → coordinate-permutation invariance (`j = 0, 1, 2`) →
     `specSupportVanishes_cyclicAffine3_of_smooth`.
3. **Section 3 (Part 3 — Global Assembly on `T_H = Proj (CyclicGradRing.grade K H)`):**
   - `cyclicZeroEquiv`, `sTH hH` (`sTH genericH_isHomogeneous = sTK := rfl`),
     `dehomog`, `IsRelPrime.dehomog`, Euler smoothness cover on each affine chart `D_+(X_k)`,
     `chartEquiv k : CyclicAffine3 K H_k ≃ₐ[K] HomogeneousLocalization.Away (grade K H) (ofBase (X k))`,
     and the main theorem `H_dR_support_vanish_cyclicThreefold`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open FptNormContactMap
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

/-! ## Section 1: `CyclicAffine3 K h` and Free `Ω¹`-Bases via Explicit Derivations -/

section KaehlerDerivations

/-- Master `Ω¹`-basis builder on any formally étale extension (e.g., any localization) `C → S`:
if `D : Fin n → Derivation K C S` are dual to `x : Fin n → C` and expand `D K S (alg r)` for every
`r : C`, then `![D K S (alg (x 0)), …, D K S (alg (x (n-1)))]` is a free `S`-basis of `Ω[S⁄K]`. -/
def kaehlerBasisOfDerivations {K C S : Type u} [CommRing K] [CommRing C] [CommRing S]
    [Algebra K C] [Algebra K S] [Algebra C S] [IsScalarTower K C S] [Algebra.FormallyEtale C S]
    {n : ℕ} (x : Fin n → C) (D : Fin n → Derivation K C S)
    (hspan : ∀ r : C, KaehlerDifferential.D K S (algebraMap C S r) =
      ∑ j : Fin n, D j r • KaehlerDifferential.D K S (algebraMap C S (x j)))
    (hdual : ∀ i j : Fin n, D i (x j) = if i = j then 1 else 0) :
    Module.Basis (Fin n) S (KaehlerDifferential K S) := by
  let e : S ⊗[C] KaehlerDifferential K C ≃ₗ[S] KaehlerDifferential K S :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K C S
  let L : Fin n → (KaehlerDifferential K S →ₗ[S] S) := fun i =>
    (LinearMap.liftBaseChange S (D i).liftKaehlerDifferential).comp e.symm.toLinearMap
  have hL : ∀ (i : Fin n) (r : C),
      L i (KaehlerDifferential.D K S (algebraMap C S r)) = D i r := fun i r => by
    dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  let toFun : (Fin n → S) →ₗ[S] KaehlerDifferential K S :=
    { toFun := fun c => ∑ j : Fin n, c j • KaehlerDifferential.D K S (algebraMap C S (x j))
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let invFun : KaehlerDifferential K S →ₗ[S] (Fin n → S) :=
    { toFun := fun ω i => L i ω
      map_add' := fun ω₁ ω₂ => by ext i; exact map_add (L i) ω₁ ω₂
      map_smul' := fun s ω => by ext i; exact map_smul (L i) s ω }
  have hleft : invFun.comp toFun = LinearMap.id := by
    apply LinearMap.ext; intro c; ext i
    change L i (∑ j : Fin n, c j • KaehlerDifferential.D K S (algebraMap C S (x j))) = c i
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        L i (c j • KaehlerDifferential.D K S (algebraMap C S (x j))) =
          if i = j then c j else 0 := fun j => by
      rw [map_smul, hL i (x j), hdual i j]
      split_ifs <;> simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hright : toFun.comp invFun = LinearMap.id := by
    apply LinearMap.ext; intro ω
    have hω : ω = e (e.symm ω) := (e.apply_symm_apply ω).symm
    rw [hω]
    generalize e.symm ω = z
    refine TensorProduct.inductionOn z ?_ ?_
    · intro s η
      have hst : s ⊗ₜ[C] η = s • ((1 : S) ⊗ₜ[C] η) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hst, map_smul, map_smul, LinearMap.id_apply]
      congr 1
      have hη : η ∈ Submodule.span C (Set.range (KaehlerDifferential.D K C)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
      · rintro _ ⟨r, rfl⟩
        have he1 : e ((1 : S) ⊗ₜ[C] KaehlerDifferential.D K C r) =
            KaehlerDifferential.D K S (algebraMap C S r) := by
          rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K C S r]
          exact e.apply_symm_apply _
        rw [he1]
        change ∑ j : Fin n, L j (KaehlerDifferential.D K S (algebraMap C S r)) •
            KaehlerDifferential.D K S (algebraMap C S (x j)) =
          KaehlerDifferential.D K S (algebraMap C S r)
        simp_rw [hL]
        exact (hspan r).symm
      · simp
      · intro η₁ η₂ _ _ h₁ h₂
        rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
      · intro c η₁ _ h₁
        have hsmul : (1 : S) ⊗ₜ[C] (c • η₁) = algebraMap C S c • ((1 : S) ⊗ₜ[C] η₁) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul,
            mul_one]
        rw [hsmul, map_smul, map_smul, h₁]
    · intro z₁ z₂ h₁ h₂
      simp only [LinearMap.id_apply] at h₁ h₂ ⊢
      rw [map_add, map_add, h₁, h₂]
  exact Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap invFun toFun hleft hright)

lemma kaehlerBasisOfDerivations_apply {K C S : Type u} [CommRing K] [CommRing C] [CommRing S]
    [Algebra K C] [Algebra K S] [Algebra C S] [IsScalarTower K C S] [Algebra.FormallyEtale C S]
    {n : ℕ} (x : Fin n → C) (D : Fin n → Derivation K C S)
    (hspan : ∀ r : C, KaehlerDifferential.D K S (algebraMap C S r) =
      ∑ j : Fin n, D j r • KaehlerDifferential.D K S (algebraMap C S (x j)))
    (hdual : ∀ i j : Fin n, D i (x j) = if i = j then 1 else 0) (i : Fin n) :
    kaehlerBasisOfDerivations x D hspan hdual i =
      KaehlerDifferential.D K S (algebraMap C S (x i)) := by
  classical
  unfold kaehlerBasisOfDerivations
  rw [Module.Basis.coe_ofEquivFun]
  change ∑ j : Fin n, (Pi.single (M := fun _ : Fin n => S) i (1 : S) j) •
      KaehlerDifferential.D K S (algebraMap C S (x j)) =
    KaehlerDifferential.D K S (algebraMap C S (x i))
  simp [Pi.single_apply]

/-- Bundled partial derivations `∂_0, ∂_1, ∂_2 : Derivation K (Poly3 K) (Poly3 K)` transported from
`MvPolynomial.pderiv` via `mvPoly3Equiv K`. -/
def poly3PDeriv (K : Type u) [CommRing K] (j : Fin 3) : Derivation K (Poly3 K) (Poly3 K) where
  toFun p := mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm p))
  map_add' p q := by simp
  map_smul' c p := by simp
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm (p * q))) =
      p • mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm q)) +
      q • mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm p))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      (mvPoly3Equiv K).apply_symm_apply, (mvPoly3Equiv K).apply_symm_apply]
    rfl

lemma poly3PDeriv_smul {K : Type u} [CommRing K] (j : Fin 3) (c : K) (p : Poly3 K) :
    poly3PDeriv K j (c • p) = c • poly3PDeriv K j p := by
  change mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm (c • p))) = _
  simp; rfl

lemma poly3PDeriv_Y {K : Type u} [CommRing K] (i j : Fin 3) :
    poly3PDeriv K i (![poly3Y0 K, poly3Y1 K, poly3Y2 K] j) = if i = j then 1 else 0 := by
  have hY : (mvPoly3Equiv K).symm (![poly3Y0 K, poly3Y1 K, poly3Y2 K] j) = MvPolynomial.X j := by
    fin_cases j
    · exact (mvPoly3Equiv K).symm_apply_eq.mpr mvPoly3Equiv_X0.symm
    · exact (mvPoly3Equiv K).symm_apply_eq.mpr mvPoly3Equiv_X1.symm
    · exact (mvPoly3Equiv K).symm_apply_eq.mpr mvPoly3Equiv_X2.symm
  change mvPoly3Equiv K (MvPolynomial.pderiv i ((mvPoly3Equiv K).symm _)) = _
  rw [hY, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma coeff_poly2Deriv0 {K : Type u} [CommRing K] (p : Poly2 K) (n : ℕ) :
    (poly2Deriv0 p).coeff n = (p.coeff n).derivative := by
  classical
  unfold poly2Deriv0
  have hsum : (∑ i ∈ p.support, Polynomial.monomial i (p.coeff i).derivative).coeff n =
      ∑ i ∈ p.support, (Polynomial.monomial i (p.coeff i).derivative).coeff n :=
    map_sum (Polynomial.lcoeff (Poly1 K) n) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq' p.support n]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

private lemma coeff_poly3Deriv0 {K : Type u} [CommRing K] (p : Poly3 K) (n : ℕ) :
    (poly3Deriv0 p).coeff n = poly2Deriv0 (p.coeff n) := by
  classical
  unfold poly3Deriv0
  have hsum : (∑ i ∈ p.support, Polynomial.monomial i (poly2Deriv0 (p.coeff i))).coeff n =
      ∑ i ∈ p.support, (Polynomial.monomial i (poly2Deriv0 (p.coeff i))).coeff n :=
    map_sum (Polynomial.lcoeff (Poly2 K) n) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq' p.support n]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn, poly2Deriv0]

private lemma coeff_poly3Deriv1 {K : Type u} [CommRing K] (p : Poly3 K) (n : ℕ) :
    (poly3Deriv1 p).coeff n = (p.coeff n).derivative := by
  classical
  unfold poly3Deriv1
  have hsum : (∑ i ∈ p.support, Polynomial.monomial i (p.coeff i).derivative).coeff n =
      ∑ i ∈ p.support, (Polynomial.monomial i (p.coeff i).derivative).coeff n :=
    map_sum (Polynomial.lcoeff (Poly2 K) n) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq' p.support n]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

lemma poly3PDeriv_zero_eq {K : Type u} [CommRing K] (p : Poly3 K) :
    poly3PDeriv K 0 p = poly3Deriv0 p := by
  obtain ⟨q, rfl⟩ := (mvPoly3Equiv K).surjective p
  change mvPoly3Equiv K (MvPolynomial.pderiv 0 ((mvPoly3Equiv K).symm (mvPoly3Equiv K q))) = _
  rw [(mvPoly3Equiv K).symm_apply_apply]
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hC : mvPoly3Equiv K (MvPolynomial.C c) = Polynomial.C (Polynomial.C (Polynomial.C c)) :=
      (mvPoly3Equiv K).commutes c
    rw [hC]
    refine (poly_ext fun n => ?_).symm
    rw [coeff_poly3Deriv0, Polynomial.coeff_zero]
    refine poly_ext fun k => ?_
    rw [coeff_poly2Deriv0, Polynomial.coeff_zero, Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_C]; split_ifs <;> simp
    · simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, poly3Deriv0_add, hf, hg]
  | mul_X f j hf =>
    have hmul : ∀ a b : Poly3 K, poly3Deriv0 (a * b) = a * poly3Deriv0 b + b * poly3Deriv0 a := by
      intro a b
      have h2 : ∀ u v : Poly2 K, poly2Deriv0 (u * v) = u * poly2Deriv0 v + v * poly2Deriv0 u := by
        intro u v
        refine poly_ext fun n => ?_
        rw [coeff_poly2Deriv0, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
          Polynomial.coeff_mul, map_sum]
        simp_rw [Polynomial.derivative_mul, coeff_poly2Deriv0]
        rw [Finset.sum_add_distrib, add_comm]
        refine congrArg₂ (· + ·) rfl ?_
        exact (Finset.sum_congr rfl fun xy _ => mul_comm _ _).trans
          (Finset.Nat.sum_antidiagonal_swap (n := n)
            (f := fun xy => v.coeff xy.1 * (u.coeff xy.2).derivative))
      refine poly_ext fun n => ?_
      rw [coeff_poly3Deriv0, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
        Polynomial.coeff_mul]
      have hsum : poly2Deriv0 (∑ xy ∈ Finset.antidiagonal n, a.coeff xy.1 * b.coeff xy.2) =
          ∑ xy ∈ Finset.antidiagonal n, poly2Deriv0 (a.coeff xy.1 * b.coeff xy.2) := by
        induction Finset.antidiagonal n using Finset.induction_on with
        | empty => simp [poly2Deriv0]
        | insert x s hx ihs => rw [Finset.sum_insert hx, Finset.sum_insert hx, poly2Deriv0_add, ihs]
      rw [hsum]
      simp_rw [h2, coeff_poly3Deriv0]
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) rfl ?_
      exact Finset.Nat.sum_antidiagonal_swap (n := n)
        (f := fun xy => b.coeff xy.1 * poly2Deriv0 (a.coeff xy.2))
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, hmul]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mvPoly3Equiv_X0]
      have hX0 : poly3Deriv0 (poly3Y0 K) = 1 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv0, poly3Y0, Polynomial.coeff_C, Polynomial.coeff_one]
        split_ifs
        · refine poly_ext fun k => ?_
          rw [coeff_poly2Deriv0, Polynomial.coeff_C, Polynomial.coeff_one]
          split_ifs <;> simp
        · simp [poly2Deriv0]
      rw [hX0, mul_one]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X1]
      have hX1 : poly3Deriv0 (poly3Y1 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv0, poly3Y1, Polynomial.coeff_C, Polynomial.coeff_zero]
        split_ifs
        · refine poly_ext fun k => ?_
          rw [coeff_poly2Deriv0, Polynomial.coeff_X, Polynomial.coeff_zero]
          split_ifs <;> simp
        · simp [poly2Deriv0]
      rw [hX1, mul_zero, zero_add]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X2]
      have hX2 : poly3Deriv0 (poly3Y2 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv0, poly3Y2, Polynomial.coeff_X, Polynomial.coeff_zero]
        split_ifs
        · refine poly_ext fun k => ?_
          rw [coeff_poly2Deriv0, Polynomial.coeff_one, Polynomial.coeff_zero]
          split_ifs <;> simp
        · simp [poly2Deriv0]
      rw [hX2, mul_zero, zero_add]; ring

lemma poly3PDeriv_one_eq {K : Type u} [CommRing K] (p : Poly3 K) :
    poly3PDeriv K 1 p = poly3Deriv1 p := by
  obtain ⟨q, rfl⟩ := (mvPoly3Equiv K).surjective p
  change mvPoly3Equiv K (MvPolynomial.pderiv 1 ((mvPoly3Equiv K).symm (mvPoly3Equiv K q))) = _
  rw [(mvPoly3Equiv K).symm_apply_apply]
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hC : mvPoly3Equiv K (MvPolynomial.C c) = Polynomial.C (Polynomial.C (Polynomial.C c)) :=
      (mvPoly3Equiv K).commutes c
    rw [hC]
    refine (poly_ext fun n => ?_).symm
    rw [coeff_poly3Deriv1, Polynomial.coeff_C, Polynomial.coeff_zero]
    split_ifs <;> simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, poly3Deriv1_add, hf, hg]
  | mul_X f j hf =>
    have hmul : ∀ a b : Poly3 K, poly3Deriv1 (a * b) = a * poly3Deriv1 b + b * poly3Deriv1 a := by
      intro a b
      refine poly_ext fun n => ?_
      rw [coeff_poly3Deriv1, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
        Polynomial.coeff_mul, map_sum]
      simp_rw [Polynomial.derivative_mul, coeff_poly3Deriv1]
      rw [Finset.sum_add_distrib, add_comm]
      refine congrArg₂ (· + ·) rfl ?_
      exact (Finset.sum_congr rfl fun xy _ => mul_comm _ _).trans
        (Finset.Nat.sum_antidiagonal_swap (n := n)
          (f := fun xy => b.coeff xy.1 * (a.coeff xy.2).derivative))
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, hmul]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X0]
      have hX0 : poly3Deriv1 (poly3Y0 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv1, poly3Y0, Polynomial.coeff_C, Polynomial.coeff_zero]
        split_ifs <;> simp
      rw [hX0, mul_zero, zero_add]; ring
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mvPoly3Equiv_X1]
      have hX1 : poly3Deriv1 (poly3Y1 K) = 1 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv1, poly3Y1, Polynomial.coeff_C, Polynomial.coeff_one]
        split_ifs <;> simp
      rw [hX1, mul_one]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X2]
      have hX2 : poly3Deriv1 (poly3Y2 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv1, poly3Y2, Polynomial.coeff_X, Polynomial.coeff_zero]
        split_ifs <;> simp
      rw [hX2, mul_zero, zero_add]; ring

lemma poly3PDeriv_two_eq {K : Type u} [CommRing K] (p : Poly3 K) :
    poly3PDeriv K 2 p = p.derivative := by
  obtain ⟨q, rfl⟩ := (mvPoly3Equiv K).surjective p
  change mvPoly3Equiv K (MvPolynomial.pderiv 2 ((mvPoly3Equiv K).symm (mvPoly3Equiv K q))) = _
  rw [(mvPoly3Equiv K).symm_apply_apply]
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hC : mvPoly3Equiv K (MvPolynomial.C c) = Polynomial.C (Polynomial.C (Polynomial.C c)) :=
      (mvPoly3Equiv K).commutes c
    rw [hC]; simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, Polynomial.derivative_add, hf, hg]
  | mul_X f j hf =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, Polynomial.derivative_mul]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X0]
      have hX0 : (poly3Y0 K).derivative = 0 := by simp [poly3Y0]
      rw [hX0, mul_zero, add_zero]
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X1]
      have hX1 : (poly3Y1 K).derivative = 0 := by simp [poly3Y1]
      rw [hX1, mul_zero, add_zero]
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mvPoly3Equiv_X2]
      have hX2 : (poly3Y2 K).derivative = 1 := by simp [poly3Y2]
      rw [hX2, mul_one, add_comm]

lemma kaehlerD_poly3_pderiv {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (q : Poly3 K) :
    KaehlerDifferential.D K R (φ q) =
      φ (poly3PDeriv K 0 q) • KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (poly3PDeriv K 1 q) • KaehlerDifferential.D K R (φ (poly3Y1 K)) +
      φ (poly3PDeriv K 2 q) • KaehlerDifferential.D K R (φ (poly3Y2 K)) := by
  rw [poly3PDeriv_zero_eq, poly3PDeriv_one_eq, poly3PDeriv_two_eq]
  exact kaehlerD_poly3 φ q

end KaehlerDerivations

/-! ### Explicit Rank-3 Cyclic Affine Algebra `CyclicAffine3 K h` -/

/-- Explicit rank-3 free `Poly3 K`-algebra `Poly3 K [u] / (u³ + h)`. -/
@[ext]
structure CyclicAffine3 (K : Type u) [CommRing K] (h : Poly3 K) where
  p0 : Poly3 K
  p1 : Poly3 K
  p2 : Poly3 K

namespace CyclicAffine3

variable {K : Type u} [CommRing K] {h : Poly3 K}

instance : Zero (CyclicAffine3 K h) := ⟨⟨0, 0, 0⟩⟩
instance : One (CyclicAffine3 K h) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CyclicAffine3 K h) := ⟨fun x y => ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2⟩⟩
instance : Neg (CyclicAffine3 K h) := ⟨fun x => ⟨-x.p0, -x.p1, -x.p2⟩⟩
instance : Sub (CyclicAffine3 K h) := ⟨fun x y => ⟨x.p0 - y.p0, x.p1 - y.p1, x.p2 - y.p2⟩⟩
instance : Mul (CyclicAffine3 K h) :=
  ⟨fun x y =>
    ⟨x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1),
     x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2),
     x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0⟩⟩

@[simp] lemma zero_p0 : (0 : CyclicAffine3 K h).p0 = 0 := rfl
@[simp] lemma zero_p1 : (0 : CyclicAffine3 K h).p1 = 0 := rfl
@[simp] lemma zero_p2 : (0 : CyclicAffine3 K h).p2 = 0 := rfl
@[simp] lemma one_p0 : (1 : CyclicAffine3 K h).p0 = 1 := rfl
@[simp] lemma one_p1 : (1 : CyclicAffine3 K h).p1 = 0 := rfl
@[simp] lemma one_p2 : (1 : CyclicAffine3 K h).p2 = 0 := rfl
@[simp] lemma add_p0 (x y : CyclicAffine3 K h) : (x + y).p0 = x.p0 + y.p0 := rfl
@[simp] lemma add_p1 (x y : CyclicAffine3 K h) : (x + y).p1 = x.p1 + y.p1 := rfl
@[simp] lemma add_p2 (x y : CyclicAffine3 K h) : (x + y).p2 = x.p2 + y.p2 := rfl
@[simp] lemma neg_p0 (x : CyclicAffine3 K h) : (-x).p0 = -x.p0 := rfl
@[simp] lemma neg_p1 (x : CyclicAffine3 K h) : (-x).p1 = -x.p1 := rfl
@[simp] lemma neg_p2 (x : CyclicAffine3 K h) : (-x).p2 = -x.p2 := rfl
@[simp] lemma sub_p0 (x y : CyclicAffine3 K h) : (x - y).p0 = x.p0 - y.p0 := rfl
@[simp] lemma sub_p1 (x y : CyclicAffine3 K h) : (x - y).p1 = x.p1 - y.p1 := rfl
@[simp] lemma sub_p2 (x y : CyclicAffine3 K h) : (x - y).p2 = x.p2 - y.p2 := rfl
@[simp] lemma mul_p0 (x y : CyclicAffine3 K h) :
    (x * y).p0 = x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
@[simp] lemma mul_p1 (x y : CyclicAffine3 K h) :
    (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2) := rfl
@[simp] lemma mul_p2 (x y : CyclicAffine3 K h) :
    (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl

instance : CommRing (CyclicAffine3 K h) where
  add_assoc a b c := by apply CyclicAffine3.ext <;> simp [add_assoc]
  zero_add a := by apply CyclicAffine3.ext <;> simp
  add_zero a := by apply CyclicAffine3.ext <;> simp
  add_comm a b := by apply CyclicAffine3.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply CyclicAffine3.ext <;> simp
  sub_eq_add_neg a b := by apply CyclicAffine3.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)
  one_mul a := by apply CyclicAffine3.ext <;> simp
  mul_one a := by apply CyclicAffine3.ext <;> simp
  left_distrib a b c := by
    apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  right_distrib a b c := by
    apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  zero_mul a := by apply CyclicAffine3.ext <;> simp
  mul_zero a := by apply CyclicAffine3.ext <;> simp
  mul_comm a b := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)

/-- Canonical ring inclusion `Poly3 K →+* CyclicAffine3 K h`. -/
def ofBaseHom : Poly3 K →+* CyclicAffine3 K h where
  toFun p := ⟨p, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)
  map_zero' := rfl
  map_add' p q := by apply CyclicAffine3.ext <;> simp

instance : Algebra (Poly3 K) (CyclicAffine3 K h) where
  algebraMap := ofBaseHom
  smul p x := ⟨p * x.p0, p * x.p1, p * x.p2⟩
  commutes' p x := by apply CyclicAffine3.ext <;> (dsimp [ofBaseHom, mul_p0, mul_p1, mul_p2]; ring)
  smul_def' p x := by apply CyclicAffine3.ext <;> (change p * _ = _; dsimp [ofBaseHom]; ring)

instance : Algebra K (CyclicAffine3 K h) where
  algebraMap := ofBaseHom.comp (algebraMap K (Poly3 K))
  smul c x := ⟨c • x.p0, c • x.p1, c • x.p2⟩
  commutes' c x := by
    apply CyclicAffine3.ext <;>
      (simp only [mul_p0, mul_p1, mul_p2, RingHom.comp_apply, ofBaseHom, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk]; ring)
  smul_def' c x := by
    apply CyclicAffine3.ext <;>
      (change c • _ = _; rw [Algebra.smul_def];
        simp only [mul_p0, mul_p1, mul_p2, RingHom.comp_apply, ofBaseHom, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]; ring)

instance : IsScalarTower K (Poly3 K) (CyclicAffine3 K h) where
  smul_assoc c p x := by
    apply CyclicAffine3.ext <;>
      (change (c • p) * _ = c • (p * _); rw [smul_mul_assoc])

/-- Canonical `K`-algebra inclusion `Poly3 K →ₐ[K] CyclicAffine3 K h`. -/
def ofBase : Poly3 K →ₐ[K] CyclicAffine3 K h where
  __ := ofBaseHom
  commutes' _ := rfl

@[simp] lemma ofBase_p0 (p : Poly3 K) : (ofBase (h := h) p).p0 = p := rfl
@[simp] lemma ofBase_p1 (p : Poly3 K) : (ofBase (h := h) p).p1 = 0 := rfl
@[simp] lemma ofBase_p2 (p : Poly3 K) : (ofBase (h := h) p).p2 = 0 := rfl

/-- The cyclic cover generator `u = ⟨0, 1, 0⟩` satisfying `u³ = -ofBase h`. -/
def uGen : CyclicAffine3 K h := ⟨0, 1, 0⟩

@[simp] lemma uGen_p0 : (uGen (K := K) (h := h)).p0 = 0 := rfl
@[simp] lemma uGen_p1 : (uGen (K := K) (h := h)).p1 = 1 := rfl
@[simp] lemma uGen_p2 : (uGen (K := K) (h := h)).p2 = 0 := rfl

theorem uGen_cube : (uGen (K := K) (h := h)) ^ 3 = -(ofBase h) := by
  apply CyclicAffine3.ext <;> (simp only [pow_succ, pow_zero, uGen, ofBase, ofBaseHom,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mul_p0, mul_p1, mul_p2, neg_p0, neg_p1, neg_p2, one_p0, one_p1, one_p2]; ring)

lemma eq_decomp (x : CyclicAffine3 K h) :
    x = ofBase x.p0 + ofBase x.p1 * uGen + ofBase x.p2 * uGen ^ 2 := by
  apply CyclicAffine3.ext <;> (simp only [pow_two, uGen, ofBase, ofBaseHom,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    add_p0, add_p1, add_p2, mul_p0, mul_p1, mul_p2]; ring)

/-- General `K`-derivation `CyclicAffine3 K h → S` determined by a `K`-derivation `δ : Poly3 K → S`
and an image `du : S` of `uGen` satisfying `3 * u² * du = -δ h`. -/
def mkDeriv {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S)
    (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S)
    (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h) :
    Derivation K (CyclicAffine3 K h) S :=
  let ι : CyclicAffine3 K h →+* S := algebraMap (CyclicAffine3 K h) S
  let U : S := ι uGen
  have hδ_mul' : ∀ p q, δ (p * q) = ι (ofBase p) * δ q + ι (ofBase q) * δ p := hδ_mul
  have hdu' : (3 : S) * U ^ 2 * du = -δ h := hdu
  have hδ0 : δ 0 = 0 := by
    have h0 := hδ_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  have hδ1 : δ 1 = 0 := by
    have h1 := hδ_mul' 1 1; rw [mul_one, map_one, map_one, one_mul] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  have hδ_neg : ∀ p, δ (-p) = -δ p := fun p => by
    have hn := hδ_add p (-p); rw [add_neg_cancel, hδ0] at hn
    exact eq_neg_of_add_eq_zero_right hn.symm
  have hδ_sub : ∀ p q, δ (p - q) = δ p - δ q := fun p q => by
    rw [sub_eq_add_neg, hδ_add, hδ_neg, ← sub_eq_add_neg]
  have hU3 : U ^ 3 = -(ι (ofBase h)) := by
    dsimp only [U]
    rw [← map_pow, uGen_cube, map_neg]
  have hι_decomp : ∀ x : CyclicAffine3 K h,
      ι x = ι (ofBase x.p0) + ι (ofBase x.p1) * U + ι (ofBase x.p2) * U ^ 2 := fun x => by
    conv_lhs => rw [x.eq_decomp]
    simp only [map_add, map_mul, map_pow, U]
  { toFun := fun x =>
      δ x.p0 + (δ x.p1 * U + ι (ofBase x.p1) * du) +
      (δ x.p2 * U ^ 2 + (2 : S) * (ι (ofBase x.p2) * U * du))
    map_add' := fun x y => by
      simp only [add_p0, add_p1, add_p2, hδ_add, map_add]
      ring
    map_smul' := fun c x => by
      have hsc : ∀ (p : Poly3 K), ι (ofBase (c • p)) = c • ι (ofBase p) := fun p => by
        change algebraMap (CyclicAffine3 K h) S (ofBase (c • p)) = _
        rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
          IsScalarTower.algebraMap_apply K (CyclicAffine3 K h) S]
      change δ (c • x.p0) + (δ (c • x.p1) * U + ι (ofBase (c • x.p1)) * du) +
          (δ (c • x.p2) * U ^ 2 + (2 : S) * (ι (ofBase (c • x.p2)) * U * du)) =
        c • (δ x.p0 + (δ x.p1 * U + ι (ofBase x.p1) * du) +
          (δ x.p2 * U ^ 2 + (2 : S) * (ι (ofBase x.p2) * U * du)))
      rw [hδ_smul, hδ_smul, hδ_smul, hsc, hsc]
      simp only [Algebra.smul_def]
      ring
    map_one_eq_zero' := by
      change δ 1 + (δ 0 * U + ι (ofBase 0) * du) +
        (δ 0 * U ^ 2 + (2 : S) * (ι (ofBase 0) * U * du)) = 0
      rw [hδ1, hδ0, map_zero, map_zero]; ring
    leibniz' := fun x y => by
      simp only [Algebra.smul_def]
      change δ (x * y).p0 + (δ (x * y).p1 * U + ι (ofBase (x * y).p1) * du) +
          (δ (x * y).p2 * U ^ 2 + (2 : S) * (ι (ofBase (x * y).p2) * U * du)) =
        ι x * (δ y.p0 + (δ y.p1 * U + ι (ofBase y.p1) * du) +
            (δ y.p2 * U ^ 2 + (2 : S) * (ι (ofBase y.p2) * U * du))) +
        ι y * (δ x.p0 + (δ x.p1 * U + ι (ofBase x.p1) * du) +
            (δ x.p2 * U ^ 2 + (2 : S) * (ι (ofBase x.p2) * U * du)))
      rw [hι_decomp x, hι_decomp y]
      simp only [mul_p0, mul_p1, mul_p2, hδ_sub, hδ_add, hδ_mul', map_sub, map_add, map_mul]
      set a := ι (ofBase x.p0)
      set b := ι (ofBase x.p1)
      set c := ι (ofBase x.p2)
      set d := ι (ofBase y.p0)
      set e := ι (ofBase y.p1)
      set f := ι (ofBase y.p2)
      set a' := δ x.p0
      set b' := δ x.p1
      set c' := δ x.p2
      set d' := δ y.p0
      set e' := δ y.p1
      set f' := δ y.p2
      linear_combination
        (-(b * f' + f * b' + c * e' + e * c') - (c * f' + f * c') * U - c * f * du) * hU3 +
        (-(b * f + c * e) - c * f * U) * hdu' }

lemma mkDeriv_apply {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S) (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S) (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h)
    (x : CyclicAffine3 K h) :
    mkDeriv δ hδ_add hδ_smul hδ_mul du hdu x =
      δ x.p0 + (δ x.p1 * algebraMap (CyclicAffine3 K h) S uGen +
        algebraMap (CyclicAffine3 K h) S (ofBase x.p1) * du) +
      (δ x.p2 * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 +
        (2 : S) * (algebraMap (CyclicAffine3 K h) S (ofBase x.p2) *
          algebraMap (CyclicAffine3 K h) S uGen * du)) :=
  rfl

@[simp] lemma mkDeriv_ofBase {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S) (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S) (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h)
    (p : Poly3 K) :
    mkDeriv δ hδ_add hδ_smul hδ_mul du hdu (ofBase p) = δ p := by
  have hδ0 : δ 0 = 0 := by
    have h0 := hδ_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  rw [mkDeriv_apply]
  change δ p + (δ 0 * _ + algebraMap _ S (ofBase 0) * du) +
    (δ 0 * _ + (2 : S) * (algebraMap _ S (ofBase 0) * _ * du)) = δ p
  rw [hδ0, map_zero, map_zero]; ring

@[simp] lemma mkDeriv_uGen {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S) (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S) (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h) :
    mkDeriv δ hδ_add hδ_smul hδ_mul du hdu uGen = du := by
  have hδ0 : δ 0 = 0 := by
    have h0 := hδ_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  have hδ1 : δ 1 = 0 := by
    have h1 := hδ_mul 1 1; rw [mul_one, map_one, map_one, one_mul] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  rw [mkDeriv_apply]
  change δ 0 + (δ 1 * _ + algebraMap _ S (ofBase 1) * du) +
    (δ 0 * _ + (2 : S) * (algebraMap _ S (ofBase 0) * _ * du)) = du
  rw [hδ0, hδ1, map_one, map_one, map_zero, map_zero]; ring

/-! ### Localization Basis `basis3Away` & Regularity Permanence -/

private def powEl {A : Type u} [CommMonoid A] (s : A) (n : ℕ) : Submonoid.powers s :=
  ⟨s ^ n, ⟨n, rfl⟩⟩

private lemma coe_powEl {A : Type u} [CommMonoid A] (s : A) (n : ℕ) :
    ((powEl s n : Submonoid.powers s) : A) = s ^ n :=
  rfl

private lemma powEl_mul {A : Type u} [CommMonoid A] (s : A) (m n : ℕ) :
    powEl s m * powEl s n = powEl s (m + n) := by
  apply Subtype.ext; exact (pow_add s m n).symm

private lemma powEl_zero {A : Type u} [CommMonoid A] (s : A) :
    powEl s 0 = 1 := by
  apply Subtype.ext; exact pow_zero s

/-- For any `s : Poly3 K`, `Localization.Away (ofBase s) (CyclicAffine3 K h)` is a free
`Localization.Away s`-module of rank 3 with basis `![1, uGen, uGen ^ 2]`. -/
@[instance_reducible]
def awayBaseAlg (s : Poly3 K) :
    Algebra (Localization.Away s) (Localization.Away (ofBase (h := h) s)) :=
  (IsLocalization.Away.lift s (g := (awayMap (ofBase (h := h) s)).comp ofBaseHom)
    (by
      change IsUnit (awayMap (ofBase (h := h) s) (ofBase s))
      exact IsLocalization.Away.algebraMap_isUnit (ofBase (h := h) s))).toAlgebra

lemma awayBaseAlg_algebraMap_mk (s : Poly3 K) (p : Poly3 K) (n : ℕ) :
    let _ := awayBaseAlg (h := h) s
    algebraMap (Localization.Away s) (Localization.Away (ofBase (h := h) s))
      (Localization.mk p (powEl s n)) =
      Localization.mk (ofBase (h := h) p) (powEl (ofBase (h := h) s) n) := by
  let _ := awayBaseAlg (h := h) s
  have hlift : ∀ q : Poly3 K,
      algebraMap (Localization.Away s) (Localization.Away (ofBase (h := h) s)) (awayMap s q) =
        awayMap (ofBase (h := h) s) (ofBase q) := fun q =>
    IsLocalization.Away.lift_eq s _ q
  have hmk : Localization.mk p (powEl s n) * awayMap s (s ^ n) = awayMap s p := by
    change Localization.mk p (powEl s n) * Localization.mk (s ^ n) 1 = Localization.mk p 1
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by change 1 * (1 * (p * s ^ n)) = 1 * (s ^ n * p); ring⟩
  have h1 : algebraMap (Localization.Away s) (Localization.Away (ofBase (h := h) s))
      (Localization.mk p (powEl s n)) *
        awayMap (ofBase (h := h) s) (ofBase (s ^ n)) =
      awayMap (ofBase (h := h) s) (ofBase p) := by
    rw [← hlift (s ^ n), ← map_mul, hmk, hlift p]
  have h2 : Localization.mk (ofBase (h := h) p) (powEl (ofBase (h := h) s) n) *
      awayMap (ofBase (h := h) s) (ofBase (s ^ n)) =
      awayMap (ofBase (h := h) s) (ofBase p) := by
    rw [map_pow]
    change Localization.mk (ofBase (h := h) p) (powEl (ofBase (h := h) s) n) *
      Localization.mk ((ofBase (h := h) s) ^ n) 1 = Localization.mk (ofBase (h := h) p) 1
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by
      change 1 * (1 * (ofBase p * (ofBase s) ^ n)) = 1 * ((ofBase s) ^ n * ofBase p); ring⟩
  have hu : IsUnit (awayMap (ofBase (h := h) s) (ofBase (s ^ n))) := by
    rw [map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (ofBase (h := h) s)).pow n
  exact hu.mul_right_cancel (h1.trans h2.symm)

private lemma loc_add_mk_powEl {A : Type*} [CommRing A] (s a b : A) (n₁ n₂ : ℕ) :
    (Localization.mk a (powEl s n₁) : Localization.Away s) +
      Localization.mk b (powEl s n₂) =
    Localization.mk (s ^ n₂ * a + s ^ n₁ * b) (powEl s (n₁ + n₂)) := by
  rw [Localization.add_mk, powEl_mul]
  change Localization.mk (s ^ n₁ * b + s ^ n₂ * a) _ = _
  rw [add_comm]

private def basis3AwayCoordFun (s : Poly3 K) (k : Fin 3)
    (z : Localization.Away (ofBase (h := h) s)) : Localization.Away s :=
  let C := CyclicAffine3 K h
  have hden : ∀ y : Submonoid.powers (ofBase (h := h) s), ∃ n : ℕ, (y : C) = (ofBase s) ^ n :=
    fun y => by rcases y.2 with ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  Localization.liftOn z
    (fun x y =>
      let n := Classical.choose (hden y)
      Localization.mk (![x.p0, x.p1, x.p2] k) (powEl s n))
    (by
      intro x₁ x₂ y₁ y₂ hr
      rcases Localization.r_iff_exists.mp hr with ⟨⟨_, m, rfl⟩, hEq⟩
      set n₁ := Classical.choose (hden y₁)
      set n₂ := Classical.choose (hden y₂)
      have hy₁ : (y₁ : C) = (ofBase s) ^ n₁ := Classical.choose_spec (hden y₁)
      have hy₂ : (y₂ : C) = (ofBase s) ^ n₂ := Classical.choose_spec (hden y₂)
      change (ofBase s) ^ m * ((y₂ : C) * x₁) = (ofBase s) ^ m * ((y₁ : C) * x₂) at hEq
      rw [hy₁, hy₂] at hEq
      have hpow : ∀ (e : ℕ) (x : CyclicAffine3 K h),
          ((ofBase (h := h) s) ^ e * x).p0 = s ^ e * x.p0 ∧
          ((ofBase (h := h) s) ^ e * x).p1 = s ^ e * x.p1 ∧
          ((ofBase (h := h) s) ^ e * x).p2 = s ^ e * x.p2 := fun e x => by
        have hof : (ofBase (h := h) s) ^ e = ofBase (s ^ e) := (map_pow _ _ _).symm
        rw [hof]
        exact ⟨by simp only [mul_p0, ofBase_p0, ofBase_p1, ofBase_p2]; ring,
               by simp only [mul_p1, ofBase_p0, ofBase_p1, ofBase_p2]; ring,
               by simp only [mul_p2, ofBase_p0, ofBase_p1, ofBase_p2]; ring⟩
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨powEl s m, ?_⟩
      change s ^ m * (s ^ n₂ * ![x₁.p0, x₁.p1, x₁.p2] k) =
        s ^ m * (s ^ n₁ * ![x₂.p0, x₂.p1, x₂.p2] k)
      fin_cases k
      · have h0 := congrArg CyclicAffine3.p0 hEq
        simp only [(hpow _ _).1] at h0; exact h0
      · have h1 := congrArg CyclicAffine3.p1 hEq
        simp only [(hpow _ _).2.1] at h1; exact h1
      · have h2 := congrArg CyclicAffine3.p2 hEq
        simp only [(hpow _ _).2.2] at h2; exact h2)

private lemma basis3AwayCoordFun_mk (s : Poly3 K) (k : Fin 3) (x : CyclicAffine3 K h) (n : ℕ) :
    basis3AwayCoordFun (h := h) s k (Localization.mk x (powEl (ofBase (h := h) s) n)) =
      Localization.mk (![x.p0, x.p1, x.p2] k) (powEl s n) := by
  dsimp only [basis3AwayCoordFun]
  rw [Localization.liftOn_mk]
  have hden : ∀ y : Submonoid.powers (ofBase (h := h) s),
      ∃ m : ℕ, (y : CyclicAffine3 K h) = (ofBase s) ^ m :=
    fun y => by rcases y.2 with ⟨m, hm⟩; exact ⟨m, hm.symm⟩
  set n' := Classical.choose (hden (powEl (ofBase (h := h) s) n))
  have hn' : (ofBase (h := h) s) ^ n = (ofBase s) ^ n' :=
    Classical.choose_spec (hden (powEl (ofBase (h := h) s) n))
  have hpow_eq : s ^ n = s ^ n' := by
    have h0 := congrArg CyclicAffine3.p0 hn'
    simpa only [← map_pow, ofBase_p0] using h0
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  change 1 * (s ^ n * _) = 1 * (s ^ n' * _)
  rw [hpow_eq]

/-- Free `Localization.Away s`-basis `![1, uGen, uGen ^ 2]` of `Localization.Away (ofBase s)`. -/
def basis3Away (s : Poly3 K) :
    let _ := awayBaseAlg (h := h) s
    Module.Basis (Fin 3) (Localization.Away s) (Localization.Away (ofBase (h := h) s)) := by
  let _ := awayBaseAlg (h := h) s
  let A_s := Localization.Away s
  let C := CyclicAffine3 K h
  let C_s := Localization.Away (ofBase (h := h) s)
  have hden : ∀ y : Submonoid.powers (ofBase (h := h) s), ∃ n : ℕ, (y : C) = (ofBase s) ^ n :=
    fun y => by rcases y.2 with ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  let coordFun : Fin 3 → C_s → A_s := basis3AwayCoordFun (h := h) s
  have hcoord_mk : ∀ (k : Fin 3) (x : C) (n : ℕ),
      coordFun k (Localization.mk x (powEl (ofBase (h := h) s) n)) =
        Localization.mk (![x.p0, x.p1, x.p2] k) (powEl s n) :=
    basis3AwayCoordFun_mk (h := h) s
  let toFun : C_s →ₗ[A_s] (Fin 3 → A_s) :=
    { toFun := fun z k => coordFun k z
      map_add' := fun z₁ z₂ => by
        refine Localization.induction_on₂ z₁ z₂ fun p₁ p₂ => ?_
        rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
        obtain ⟨n₁, hn₁⟩ := hden y₁; obtain ⟨n₂, hn₂⟩ := hden y₂
        have hy₁ : y₁ = powEl (ofBase (h := h) s) n₁ := Subtype.ext hn₁
        have hy₂ : y₂ = powEl (ofBase (h := h) s) n₂ := Subtype.ext hn₂
        subst hy₁; subst hy₂
        ext k
        change coordFun k (Localization.mk x₁ (powEl (ofBase (h := h) s) n₁) +
            Localization.mk x₂ (powEl (ofBase (h := h) s) n₂)) =
          coordFun k (Localization.mk x₁ (powEl (ofBase (h := h) s) n₁)) +
          coordFun k (Localization.mk x₂ (powEl (ofBase (h := h) s) n₂))
        rw [Localization.add_mk, powEl_mul, hcoord_mk, hcoord_mk, hcoord_mk, loc_add_mk_powEl]
        refine congrArg (fun a => Localization.mk a (powEl s (n₁ + n₂))) ?_
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, coe_powEl,
            add_p0, add_p1, add_p2, ← map_pow, mul_p0, mul_p1, mul_p2, ofBase_p0, ofBase_p1,
            ofBase_p2]; ring)
      map_smul' := fun a z => by
        refine Localization.induction_on a fun p₁ => Localization.induction_on z fun p₂ => ?_
        rcases p₁ with ⟨q, y₁⟩; rcases p₂ with ⟨x, y₂⟩
        obtain ⟨n₁, hn₁⟩ := y₁.2; obtain ⟨n₂, hn₂⟩ := hden y₂
        have hy₁ : y₁ = powEl s n₁ := Subtype.ext hn₁.symm
        have hy₂ : y₂ = powEl (ofBase (h := h) s) n₂ := Subtype.ext hn₂
        subst hy₁; subst hy₂
        ext k
        change coordFun k (algebraMap A_s C_s (Localization.mk q (powEl s n₁)) *
            Localization.mk x (powEl (ofBase (h := h) s) n₂)) =
          Localization.mk q (powEl s n₁) *
            coordFun k (Localization.mk x (powEl (ofBase (h := h) s) n₂))
        rw [awayBaseAlg_algebraMap_mk, Localization.mk_mul, powEl_mul, hcoord_mk, hcoord_mk,
          Localization.mk_mul, powEl_mul]
        refine congrArg (fun a => Localization.mk a (powEl s (n₁ + n₂))) ?_
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            mul_p0, mul_p1, mul_p2, ofBase_p0, ofBase_p1, ofBase_p2]; ring) }
  let invFun : (Fin 3 → A_s) →ₗ[A_s] C_s :=
    { toFun := fun v =>
        v 0 • (1 : C_s) + v 1 • awayMap (ofBase (h := h) s) uGen +
        v 2 • awayMap (ofBase (h := h) s) (uGen ^ 2)
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hleft : invFun.comp toFun = LinearMap.id := by
    apply LinearMap.ext; intro z
    refine Localization.induction_on z fun p => ?_
    rcases p with ⟨x, y⟩
    obtain ⟨n, hn⟩ := hden y
    have hy : y = powEl (ofBase (h := h) s) n := Subtype.ext hn
    subst hy
    change coordFun 0 (Localization.mk x (powEl (ofBase (h := h) s) n)) • (1 : C_s) +
        coordFun 1 (Localization.mk x (powEl (ofBase (h := h) s) n)) •
          awayMap (ofBase s) uGen +
        coordFun 2 (Localization.mk x (powEl (ofBase (h := h) s) n)) •
          awayMap (ofBase s) (uGen ^ 2) =
      Localization.mk x (powEl (ofBase (h := h) s) n)
    simp only [hcoord_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.smul_def, mul_one]
    rw [awayBaseAlg_algebraMap_mk, awayBaseAlg_algebraMap_mk, awayBaseAlg_algebraMap_mk]
    have hmk_u : ∀ (q : Poly3 K) (w : C),
        Localization.mk (ofBase q) (powEl (ofBase (h := h) s) n) *
          awayMap (ofBase s) w =
          Localization.mk (ofBase q * w) (powEl (ofBase (h := h) s) n) :=
      fun q w => by
        change Localization.mk (ofBase q) _ * Localization.mk w 1 = _
        rw [Localization.mk_mul, mul_one]
    rw [hmk_u x.p1 uGen, hmk_u x.p2 (uGen ^ 2), Localization.add_mk_self, Localization.add_mk_self,
      ← x.eq_decomp]
  have hright : toFun.comp invFun = LinearMap.id := by
    apply LinearMap.ext; intro v; ext k
    change coordFun k (v 0 • (1 : C_s) + v 1 • awayMap (ofBase s) uGen +
        v 2 • awayMap (ofBase s) (uGen ^ 2)) = v k
    have hlin := map_add toFun (v 0 • (1 : C_s) + v 1 • awayMap (ofBase s) uGen)
      (v 2 • awayMap (ofBase s) (uGen ^ 2))
    have hlin2 := map_add toFun (v 0 • (1 : C_s)) (v 1 • awayMap (ofBase s) uGen)
    have hmk0 : ∀ w : C, awayMap (ofBase (h := h) s) w =
        Localization.mk w (powEl (ofBase (h := h) s) 0) := fun w => by
      rw [powEl_zero]; rfl
    have hmkA1 : Localization.mk (1 : Poly3 K) (1 : Submonoid.powers s) = (1 : A_s) :=
      map_one (awayMap s)
    have hmkA0 : Localization.mk (0 : Poly3 K) (1 : Submonoid.powers s) = (0 : A_s) :=
      map_zero (awayMap s)
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    have h0 : coordFun k (1 : C_s) = if k = 0 then 1 else 0 := by
      rw [← map_one (awayMap (ofBase (h := h) s)), hmk0, hcoord_mk, powEl_zero]
      rcases hk_cases with rfl | rfl | rfl <;> simp [hmkA1, hmkA0]
    have h1 : coordFun k (awayMap (ofBase s) uGen) = if k = 1 then 1 else 0 := by
      rw [hmk0, hcoord_mk, powEl_zero]
      rcases hk_cases with rfl | rfl | rfl <;> simp [hmkA1, hmkA0]
    have h2 : coordFun k (awayMap (ofBase s) (uGen ^ 2)) = if k = 2 then 1 else 0 := by
      rw [hmk0, hcoord_mk, powEl_zero]
      rcases hk_cases with rfl | rfl | rfl <;> simp [pow_two, hmkA1, hmkA0]
    have hval := congrFun (hlin.trans (by rw [hlin2, map_smul, map_smul, map_smul])) k
    change coordFun k _ = _ at hval
    rw [hval]
    change v 0 * coordFun k 1 + v 1 * coordFun k (awayMap (ofBase s) uGen) +
      v 2 * coordFun k (awayMap (ofBase s) (uGen ^ 2)) = v k
    rw [h0, h1, h2]
    rcases hk_cases with rfl | rfl | rfl <;> simp
  exact Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap toFun invFun hright hleft)

lemma basis3Away_apply (s : Poly3 K) (k : Fin 3) :
    basis3Away (h := h) s k =
      ![(1 : Localization.Away (ofBase (h := h) s)),
        awayMap (ofBase (h := h) s) uGen,
        (awayMap (ofBase (h := h) s) uGen) ^ 2] k := by
  let _ := awayBaseAlg (h := h) s
  unfold basis3Away
  rw [Module.Basis.coe_ofEquivFun]
  fin_cases k <;> simp [map_pow]

/-- Permutable regularity passes from `Localization.Away s (Poly3 K)` to any localization
`Localization.Away a (CyclicAffine3 K h)` localized at `ofBase s`. -/
lemma perm_reg_localization_away (a : CyclicAffine3 K h) (s : Poly3 K)
    {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Localization.Away s) (fun i => awayMap s (t i))) :
    IsPermRegular (Localization.Away (awayMap a (ofBase s)))
      (fun i => awayMap (awayMap a (ofBase s)) (awayMap a (ofBase (t i)))) := by
  let C := CyclicAffine3 K h
  let C_s := Localization.Away (ofBase (h := h) s)
  let _ := awayBaseAlg (h := h) s
  have h1 : IsPermRegular C_s (fun i => awayMap (ofBase (h := h) s) (ofBase (t i))) := by
    have hmap := IsPermRegular.map_of_basis (basis3Away (h := h) s) ht
    have hcomp : (⇑(algebraMap (Localization.Away s) C_s) ∘ fun i => awayMap s (t i)) =
        fun i => awayMap (ofBase (h := h) s) (ofBase (t i)) := by
      funext i
      exact IsLocalization.Away.lift_eq s _ (t i)
    rwa [hcomp] at hmap
  let S₁ := Localization.Away (algebraMap C C_s a)
  let S₂ := Localization.Away (algebraMap C (Localization.Away a) (ofBase (h := h) s))
  have h12 : IsPermRegular S₁
      (algebraMap C_s S₁ ∘ fun i => awayMap (ofBase (h := h) s) (ofBase (t i))) :=
    IsPermRegular.localization (Submonoid.powers (algebraMap C C_s a)) S₁ h1
  have hloc1 : IsLocalization.Away (a * ofBase (h := h) s) S₁ :=
    IsLocalization.Away.mul (S := C_s) S₁ (ofBase (h := h) s) a
  have hloc2' : IsLocalization.Away (ofBase (h := h) s * a) S₂ :=
    IsLocalization.Away.mul (S := Localization.Away a) S₂ a (ofBase (h := h) s)
  have hloc2 : IsLocalization.Away (a * ofBase (h := h) s) S₂ := by
    rwa [mul_comm] at hloc2'
  let e : S₁ ≃ₐ[C] S₂ := IsLocalization.algEquiv (Submonoid.powers (a * ofBase (h := h) s)) S₁ S₂
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
  have hcomp : (⇑e.toRingEquiv ∘ algebraMap C_s S₁ ∘
      fun i => awayMap (ofBase (h := h) s) (ofBase (t i))) =
      fun i => awayMap (awayMap a (ofBase s)) (awayMap a (ofBase (t i))) := by
    funext i
    change e (algebraMap C_s S₁ (algebraMap C C_s (ofBase (t i)))) =
      algebraMap (Localization.Away a) S₂ (algebraMap C (Localization.Away a) (ofBase (t i)))
    rw [← IsScalarTower.algebraMap_apply C C_s S₁,
      ← IsScalarTower.algebraMap_apply C (Localization.Away a) S₂]
    exact e.commutes (ofBase (t i))
  rwa [hcomp] at hreg

/-- Ramified cubic cover regularity permanence: if `(t 0, …, t (c-1), h)` is permutably regular in
`Localization.Away s (Poly3 K)`, then `(ofBase (t 0), …, ofBase (t (c-1)), uGen)` is permutably
regular in `Localization.Away (awayMap a (ofBase s)) (Localization.Away a)`. -/
lemma perm_reg_u_localization_away (a : CyclicAffine3 K h) (s : Poly3 K)
    {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Localization.Away s) (fun i => awayMap s (finSnoc t h i))) :
    IsPermRegular (Localization.Away (awayMap a (ofBase s)))
      (fun i => awayMap (awayMap a (ofBase s))
        (finSnoc (fun j => awayMap a (ofBase (t j))) (awayMap a uGen) i)) := by
  let C := CyclicAffine3 K h
  let C_s := Localization.Away (ofBase (h := h) s)
  let _ := awayBaseAlg (h := h) s
  have hsnoc_eq : (fun i => awayMap s (finSnoc t h i)) =
      finSnoc (fun j => awayMap s (t j)) (awayMap s h) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finSnoc]
  rw [hsnoc_eq] at ht
  have hu3 : (awayMap (ofBase (h := h) s) uGen) ^ 3 =
      -(algebraMap (Localization.Away s) C_s (awayMap s h)) := by
    have hlift : algebraMap (Localization.Away s) C_s (awayMap s h) =
        awayMap (ofBase (h := h) s) (ofBase h) :=
      IsLocalization.Away.lift_eq s _ h
    rw [hlift, ← map_pow, uGen_cube, map_neg]
  have h1 := IsPermRegular.snoc_cube ht hu3 (basis3Away (h := h) s) (basis3Away_apply (h := h) s)
  have h1_eq : Fin.snoc (fun j => algebraMap (Localization.Away s) C_s (awayMap s (t j)))
      (awayMap (ofBase (h := h) s) uGen) =
      fun i => awayMap (ofBase (h := h) s) (finSnoc (fun j => ofBase (t j)) uGen i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [finSnoc]
    · simp only [finSnoc, Fin.snoc_castSucc]
      exact IsLocalization.Away.lift_eq s _ (t j)
  rw [h1_eq] at h1
  let S₁ := Localization.Away (algebraMap C C_s a)
  let S₂ := Localization.Away (algebraMap C (Localization.Away a) (ofBase (h := h) s))
  have h12 : IsPermRegular S₁
      (algebraMap C_s S₁ ∘
        fun i => awayMap (ofBase (h := h) s) (finSnoc (fun j => ofBase (t j)) uGen i)) :=
    IsPermRegular.localization (Submonoid.powers (algebraMap C C_s a)) S₁ h1
  have hloc1 : IsLocalization.Away (a * ofBase (h := h) s) S₁ :=
    IsLocalization.Away.mul (S := C_s) S₁ (ofBase (h := h) s) a
  have hloc2' : IsLocalization.Away (ofBase (h := h) s * a) S₂ :=
    IsLocalization.Away.mul (S := Localization.Away a) S₂ a (ofBase (h := h) s)
  have hloc2 : IsLocalization.Away (a * ofBase (h := h) s) S₂ := by
    rwa [mul_comm] at hloc2'
  let e : S₁ ≃ₐ[C] S₂ := IsLocalization.algEquiv (Submonoid.powers (a * ofBase (h := h) s)) S₁ S₂
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
  have hcomp : (⇑e.toRingEquiv ∘ algebraMap C_s S₁ ∘
      fun i => awayMap (ofBase (h := h) s) (finSnoc (fun j => ofBase (t j)) uGen i)) =
      fun i => awayMap (awayMap a (ofBase s))
        (finSnoc (fun j => awayMap a (ofBase (t j))) (awayMap a uGen) i) := by
    funext i
    have hsn : finSnoc (fun j => awayMap a (ofBase (h := h) (t j))) (awayMap a uGen) i =
        awayMap a (finSnoc (fun j => ofBase (t j)) uGen i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finSnoc]
    rw [hsn]
    change e (algebraMap C_s S₁ (algebraMap C C_s _)) =
      algebraMap (Localization.Away a) S₂ (algebraMap C (Localization.Away a) _)
    rw [← IsScalarTower.algebraMap_apply C C_s S₁,
      ← IsScalarTower.algebraMap_apply C (Localization.Away a) S₂]
    exact e.commutes _
  rwa [hcomp] at hreg

/-! ### Étale Data on `D(u)` and Free `Ω¹`-Basis on `D(∂₂ h)` -/

section ChartBases

variable {K : Type u} [Field K] [CharZero K] (h : Poly3 K)

/-- On the étale locus `R_u = Localization.Away uGen (CyclicAffine3 K h)`, `![dy₀, dy₁, dy₂]` is a
free `Ω¹`-basis and `R_u` carries `EtalePoly3Data K R_u` (feeding directly into Part 1!). -/
def etaleDataRu : EtalePoly3Data K (Localization.Away (uGen (K := K) (h := h))) := by
  let C := CyclicAffine3 K h
  let R_u := Localization.Away (uGen (K := K) (h := h))
  let ι : C →+* R_u := algebraMap C R_u
  let φ : Poly3 K →ₐ[K] R_u := (IsScalarTower.toAlgHom K C R_u).comp ofBase
  have hu_unit : IsUnit (ι uGen) := IsLocalization.Away.algebraMap_isUnit uGen
  have h3_unit : IsUnit (algebraMap K R_u (3 : K)) := by
    have h3K : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    exact h3K.map (algebraMap K R_u)
  have h3u2_unit : IsUnit ((3 : R_u) * (ι uGen) ^ 2) := by
    have h3eq : (3 : R_u) = algebraMap K R_u (3 : K) := (map_ofNat (algebraMap K R_u) 3).symm
    rw [h3eq]
    exact h3_unit.mul (hu_unit.pow 2)
  let inv3u2 : R_u := (h3u2_unit.unit⁻¹ : R_uˣ)
  have hinv3u2 : (3 : R_u) * (ι uGen) ^ 2 * inv3u2 = 1 := by
    change (h3u2_unit.unit : R_u) * (h3u2_unit.unit⁻¹ : R_uˣ) = 1
    exact Units.mul_inv _
  have hsc_u : ∀ (c : K) (q : Poly3 K), ι (ofBase (c • q)) = algebraMap K R_u c * ι (ofBase q) :=
    fun c q => by
      rw [map_smul, Algebra.smul_def, map_mul]
      exact congrArg (· * ι (ofBase q)) (IsScalarTower.algebraMap_apply K C R_u c).symm
  let Dk : Fin 3 → Derivation K C R_u := fun k =>
    mkDeriv (fun q => ι (ofBase (poly3PDeriv K k q)))
      (fun p q => by rw [map_add, map_add, map_add])
      (fun c p => by rw [poly3PDeriv_smul, hsc_u, Algebra.smul_def])
      (fun p q => by
        rw [Derivation.leibniz, map_add, map_add, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, map_mul, map_mul])
      (-(inv3u2 * ι (ofBase (poly3PDeriv K k h))))
      (by
        calc (3 : R_u) * (ι uGen) ^ 2 * -(inv3u2 * ι (ofBase (poly3PDeriv K k h)))
            = -(((3 : R_u) * (ι uGen) ^ 2 * inv3u2) * ι (ofBase (poly3PDeriv K k h))) := by ring
          _ = -(ι (ofBase (poly3PDeriv K k h))) := by rw [hinv3u2, one_mul])
  have hDk_apply : ∀ (k : Fin 3) (r : C), Dk k r =
      ι (ofBase (poly3PDeriv K k r.p0)) +
      (ι (ofBase (poly3PDeriv K k r.p1)) * ι uGen +
        ι (ofBase r.p1) * -(inv3u2 * ι (ofBase (poly3PDeriv K k h)))) +
      (ι (ofBase (poly3PDeriv K k r.p2)) * (ι uGen) ^ 2 +
        (2 : R_u) * (ι (ofBase r.p2) * ι uGen * -(inv3u2 * ι (ofBase (poly3PDeriv K k h))))) :=
    fun _ _ => rfl
  have hDk_ofBase : ∀ (k : Fin 3) (q : Poly3 K),
      Dk k (ofBase q) = ι (ofBase (poly3PDeriv K k q)) :=
    fun k q => mkDeriv_ofBase ..
  let x : Fin 3 → C := fun i => ofBase (![poly3Y0 K, poly3Y1 K, poly3Y2 K] i)
  have hDu : KaehlerDifferential.D K R_u (ι uGen) =
      ∑ k : Fin 3, (-(inv3u2 * ι (ofBase (poly3PDeriv K k h)))) •
        KaehlerDifferential.D K R_u (ι (x k)) := by
    have hcube : KaehlerDifferential.D K R_u ((ι uGen) ^ 3) =
        -(KaehlerDifferential.D K R_u (ι (ofBase h))) := by
      rw [← map_pow, uGen_cube, map_neg, map_neg]
    have hpow3 : KaehlerDifferential.D K R_u ((ι uGen) ^ 3) =
        ((3 : R_u) * (ι uGen) ^ 2) • KaehlerDifferential.D K R_u (ι uGen) := by
      rw [Derivation.leibniz_pow]
      change (3 : ℕ) • ((ι uGen) ^ 2 • KaehlerDifferential.D K R_u (ι uGen)) = _
      rw [← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
    have hdh : KaehlerDifferential.D K R_u (ι (ofBase h)) =
        ∑ k : Fin 3, ι (ofBase (poly3PDeriv K k h)) • KaehlerDifferential.D K R_u (ι (x k)) := by
      rw [Fin.sum_univ_three]
      exact kaehlerD_poly3_pderiv φ h
    have h3eq : ((3 : R_u) * (ι uGen) ^ 2) • KaehlerDifferential.D K R_u (ι uGen) =
        -(∑ k : Fin 3, ι (ofBase (poly3PDeriv K k h)) • KaehlerDifferential.D K R_u (ι (x k))) := by
      rw [← hpow3, hcube, hdh]
    calc KaehlerDifferential.D K R_u (ι uGen)
        = (1 : R_u) • KaehlerDifferential.D K R_u (ι uGen) := (one_smul _ _).symm
      _ = (inv3u2 * ((3 : R_u) * (ι uGen) ^ 2)) • KaehlerDifferential.D K R_u (ι uGen) := by
          rw [mul_comm, hinv3u2]
      _ = inv3u2 • (((3 : R_u) * (ι uGen) ^ 2) • KaehlerDifferential.D K R_u (ι uGen)) :=
          mul_smul _ _ _
      _ = inv3u2 • -(∑ k : Fin 3, ι (ofBase (poly3PDeriv K k h)) •
            KaehlerDifferential.D K R_u (ι (x k))) := by rw [h3eq]
      _ = ∑ k : Fin 3, (-(inv3u2 * ι (ofBase (poly3PDeriv K k h)))) •
            KaehlerDifferential.D K R_u (ι (x k)) := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, neg_smul]
  have hspan : ∀ r : C, KaehlerDifferential.D K R_u (ι r) =
      ∑ k : Fin 3, Dk k r • KaehlerDifferential.D K R_u (ι (x k)) := fun r => by
    have hr : ι r = ι (ofBase r.p0) + ι (ofBase r.p1) * ι uGen + ι (ofBase r.p2) * (ι uGen) ^ 2 := by
      conv_lhs => rw [r.eq_decomp]
      simp only [map_add, map_mul, map_pow]
    have hq : ∀ q : Poly3 K, KaehlerDifferential.D K R_u (ι (ofBase q)) =
        ∑ k : Fin 3, ι (ofBase (poly3PDeriv K k q)) • KaehlerDifferential.D K R_u (ι (x k)) := fun q => by
      rw [Fin.sum_univ_three]
      exact kaehlerD_poly3_pderiv φ q
    have hDu2 : KaehlerDifferential.D K R_u ((ι uGen) ^ 2) =
        ((2 : R_u) * ι uGen) • KaehlerDifferential.D K R_u (ι uGen) := by
      rw [Derivation.leibniz_pow]
      change (2 : ℕ) • ((ι uGen) ^ 1 • KaehlerDifferential.D K R_u (ι uGen)) = _
      rw [pow_one, ← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hr, map_add, map_add, Derivation.leibniz, Derivation.leibniz, hDu2, hq r.p0, hq r.p1,
      hq r.p2, hDu]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← add_smul, ← add_smul, ← add_smul]
    refine congrArg (· • KaehlerDifferential.D K R_u (ι (x k))) ?_
    rw [hDk_apply]
    ring
  have hdual : ∀ i j : Fin 3, Dk i (x j) = if i = j then 1 else 0 := fun i j => by
    change Dk i (ofBase (![poly3Y0 K, poly3Y1 K, poly3Y2 K] j)) = _
    rw [hDk_ofBase, poly3PDeriv_Y]
    split_ifs <;> simp
  have _ : Algebra.FormallyEtale C R_u := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers uGen)
  exact
    { φ := φ
      perm_reg := fun s c t ht => perm_reg_localization_away uGen s t ht
      omegaBasis := kaehlerBasisOfDerivations x Dk hspan hdual
      omegaBasis_apply := fun i => kaehlerBasisOfDerivations_apply x Dk hspan hdual i }

private lemma omegaBasisR2_span_alg {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module S M] (a0 a1 a2 b0 b1 b2 c0 c1 c2 p1 p2 u : S) (d0 d1 d2 : M) :
    (a0 • d0 + b0 • d1 + c0 • d2) +
      (p1 • d2 + u • (a1 • d0 + b1 • d1 + c1 • d2)) +
      (p2 • (((2 : S) * u) • d2) + u ^ 2 • (a2 • d0 + b2 • d1 + c2 • d2)) =
    (a0 + a1 * u + a2 * u ^ 2) • d0 +
      (b0 + b1 * u + b2 * u ^ 2) • d1 +
      (c0 + (c1 * u + p1) + (c2 * u ^ 2 + (2 : S) * (p2 * u))) • d2 := by
  simp only [smul_add, add_smul, smul_smul]
  have h1 : u * a1 = a1 * u := mul_comm _ _
  have h2 : u ^ 2 * a2 = a2 * u ^ 2 := mul_comm _ _
  have h3 : u * b1 = b1 * u := mul_comm _ _
  have h4 : u ^ 2 * b2 = b2 * u ^ 2 := mul_comm _ _
  have h5 : u * c1 = c1 * u := mul_comm _ _
  have h6 : u ^ 2 * c2 = c2 * u ^ 2 := mul_comm _ _
  have h7 : p2 * ((2 : S) * u) = (2 : S) * (p2 * u) := by ring
  rw [h1, h2, h3, h4, h5, h6, h7]
  abel

/-- On the ramified locus `R_2 = Localization.Away (ofBase h.derivative) (CyclicAffine3 K h)`,
`![dy₀, dy₁, du]` is a free `Ω¹`-basis! -/
def omegaBasisR2 :
    Module.Basis (Fin 3) (Localization.Away (ofBase (h := h) h.derivative))
      (KaehlerDifferential K (Localization.Away (ofBase (h := h) h.derivative))) := by
  let C := CyclicAffine3 K h
  let R_2 := Localization.Away (ofBase (h := h) h.derivative)
  let ι : C →+* R_2 := algebraMap C R_2
  let φ : Poly3 K →ₐ[K] R_2 := (IsScalarTower.toAlgHom K C R_2).comp ofBase
  have hh2_unit : IsUnit (ι (ofBase (poly3PDeriv K 2 h))) := by
    rw [poly3PDeriv_two_eq]
    exact IsLocalization.Away.algebraMap_isUnit (ofBase (h := h) h.derivative)
  let invh2 : R_2 := (hh2_unit.unit⁻¹ : R_2ˣ)
  have hinvh2 : ι (ofBase (poly3PDeriv K 2 h)) * invh2 = 1 := by
    change (hh2_unit.unit : R_2) * (hh2_unit.unit⁻¹ : R_2ˣ) = 1
    exact Units.mul_inv _
  have hsc : ∀ (c : K) (q : Poly3 K), ι (ofBase (c • q)) = algebraMap K R_2 c * ι (ofBase q) :=
    fun c q => by
      rw [map_smul, Algebra.smul_def, map_mul]
      exact congrArg (· * ι (ofBase q)) (IsScalarTower.algebraMap_apply K C R_2 c).symm
  let E0 : Derivation K C R_2 :=
    mkDeriv (fun q => ι (ofBase (poly3PDeriv K 0 q)) -
        invh2 * ι (ofBase (poly3PDeriv K 0 h)) * ι (ofBase (poly3PDeriv K 2 q)))
      (fun p q => by simp only [map_add]; ring)
      (fun c p => by rw [poly3PDeriv_smul, poly3PDeriv_smul, hsc, hsc, Algebra.smul_def]; ring)
      (fun p q => by
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
      0
      (by
        rw [mul_zero, zero_eq_neg]
        calc ι (ofBase (poly3PDeriv K 0 h)) -
              invh2 * ι (ofBase (poly3PDeriv K 0 h)) * ι (ofBase (poly3PDeriv K 2 h))
            = ι (ofBase (poly3PDeriv K 0 h)) *
                (1 - ι (ofBase (poly3PDeriv K 2 h)) * invh2) := by ring
          _ = 0 := by rw [hinvh2, sub_self, mul_zero])
  let E1 : Derivation K C R_2 :=
    mkDeriv (fun q => ι (ofBase (poly3PDeriv K 1 q)) -
        invh2 * ι (ofBase (poly3PDeriv K 1 h)) * ι (ofBase (poly3PDeriv K 2 q)))
      (fun p q => by simp only [map_add]; ring)
      (fun c p => by rw [poly3PDeriv_smul, poly3PDeriv_smul, hsc, hsc, Algebra.smul_def]; ring)
      (fun p q => by
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
      0
      (by
        rw [mul_zero, zero_eq_neg]
        calc ι (ofBase (poly3PDeriv K 1 h)) -
              invh2 * ι (ofBase (poly3PDeriv K 1 h)) * ι (ofBase (poly3PDeriv K 2 h))
            = ι (ofBase (poly3PDeriv K 1 h)) *
                (1 - ι (ofBase (poly3PDeriv K 2 h)) * invh2) := by ring
          _ = 0 := by rw [hinvh2, sub_self, mul_zero])
  let Eu : Derivation K C R_2 :=
    mkDeriv (fun q => -(invh2 * ((3 : R_2) * (ι uGen) ^ 2) * ι (ofBase (poly3PDeriv K 2 q))))
      (fun p q => by simp only [map_add]; ring)
      (fun c p => by rw [poly3PDeriv_smul, hsc, Algebra.smul_def]; ring)
      (fun p q => by
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
      1
      (by
        rw [mul_one, neg_neg]
        calc (3 : R_2) * (ι uGen) ^ 2
            = (3 : R_2) * (ι uGen) ^ 2 * (ι (ofBase (poly3PDeriv K 2 h)) * invh2) := by
                rw [hinvh2, mul_one]
          _ = invh2 * ((3 : R_2) * (ι uGen) ^ 2) * ι (ofBase (poly3PDeriv K 2 h)) := by ring)
  have hE0_ofBase : ∀ q : Poly3 K, E0 (ofBase q) = ι (ofBase (poly3PDeriv K 0 q)) -
      invh2 * ι (ofBase (poly3PDeriv K 0 h)) * ι (ofBase (poly3PDeriv K 2 q)) :=
    fun _ => mkDeriv_ofBase ..
  have hE1_ofBase : ∀ q : Poly3 K, E1 (ofBase q) = ι (ofBase (poly3PDeriv K 1 q)) -
      invh2 * ι (ofBase (poly3PDeriv K 1 h)) * ι (ofBase (poly3PDeriv K 2 q)) :=
    fun _ => mkDeriv_ofBase ..
  have hEu_ofBase : ∀ q : Poly3 K, Eu (ofBase q) =
      -(invh2 * ((3 : R_2) * (ι uGen) ^ 2) * ι (ofBase (poly3PDeriv K 2 q))) :=
    fun _ => mkDeriv_ofBase ..
  have hE0_uGen : E0 uGen = 0 := mkDeriv_uGen ..
  have hE1_uGen : E1 uGen = 0 := mkDeriv_uGen ..
  have hEu_uGen : Eu uGen = 1 := mkDeriv_uGen ..
  have hE0_r : ∀ r : C, E0 r = E0 (ofBase r.p0) + E0 (ofBase r.p1) * ι uGen +
      E0 (ofBase r.p2) * (ι uGen) ^ 2 := fun r => by
    rw [hE0_ofBase, hE0_ofBase, hE0_ofBase]
    dsimp only [E0]; rw [mkDeriv_apply]; ring
  have hE1_r : ∀ r : C, E1 r = E1 (ofBase r.p0) + E1 (ofBase r.p1) * ι uGen +
      E1 (ofBase r.p2) * (ι uGen) ^ 2 := fun r => by
    rw [hE1_ofBase, hE1_ofBase, hE1_ofBase]
    dsimp only [E1]; rw [mkDeriv_apply]; ring
  have hEu_r : ∀ r : C, Eu r = Eu (ofBase r.p0) + (Eu (ofBase r.p1) * ι uGen + ι (ofBase r.p1)) +
      (Eu (ofBase r.p2) * (ι uGen) ^ 2 + (2 : R_2) * (ι (ofBase r.p2) * ι uGen)) := fun r => by
    rw [hEu_ofBase, hEu_ofBase, hEu_ofBase]
    dsimp only [Eu]; rw [mkDeriv_apply]; ring
  let d0 : KaehlerDifferential K R_2 := KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y0 K)))
  let d1 : KaehlerDifferential K R_2 := KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y1 K)))
  let d2 : KaehlerDifferential K R_2 := KaehlerDifferential.D K R_2 (ι uGen)
  have hDy2 : KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K))) =
      (-(invh2 * ι (ofBase (poly3PDeriv K 0 h)))) • d0 +
      (-(invh2 * ι (ofBase (poly3PDeriv K 1 h)))) • d1 +
      (-(invh2 * ((3 : R_2) * (ι uGen) ^ 2))) • d2 := by
    have hcube : KaehlerDifferential.D K R_2 ((ι uGen) ^ 3) =
        -(KaehlerDifferential.D K R_2 (ι (ofBase h))) := by
      rw [← map_pow, uGen_cube, map_neg, map_neg]
    have hpow3 : KaehlerDifferential.D K R_2 ((ι uGen) ^ 3) =
        ((3 : R_2) * (ι uGen) ^ 2) • d2 := by
      rw [Derivation.leibniz_pow]
      change (3 : ℕ) • ((ι uGen) ^ 2 • d2) = _
      rw [← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
    have hdh : KaehlerDifferential.D K R_2 (ι (ofBase h)) =
        ι (ofBase (poly3PDeriv K 0 h)) • d0 +
        ι (ofBase (poly3PDeriv K 1 h)) • d1 +
        ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K))) :=
      kaehlerD_poly3_pderiv φ h
    have hsolve : ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K))) =
        -(ι (ofBase (poly3PDeriv K 0 h)) • d0 +
          ι (ofBase (poly3PDeriv K 1 h)) • d1 +
          ((3 : R_2) * (ι uGen) ^ 2) • d2) := by
      have hsum0 : ι (ofBase (poly3PDeriv K 0 h)) • d0 +
          ι (ofBase (poly3PDeriv K 1 h)) • d1 +
          ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K))) +
          ((3 : R_2) * (ι uGen) ^ 2) • d2 = 0 := by
        rw [← hdh, ← hpow3, hcube, add_neg_cancel]
      exact eq_neg_of_add_eq_zero_left (by rw [← hsum0]; abel)
    calc KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K)))
        = (1 : R_2) • KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K))) := (one_smul _ _).symm
      _ = (invh2 * ι (ofBase (poly3PDeriv K 2 h))) • KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K))) := by
          rw [mul_comm, hinvh2]
      _ = invh2 • (ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K)))) :=
          mul_smul _ _ _
      _ = invh2 • -(ι (ofBase (poly3PDeriv K 0 h)) • d0 +
            ι (ofBase (poly3PDeriv K 1 h)) • d1 +
            ((3 : R_2) * (ι uGen) ^ 2) • d2) := by rw [hsolve]
      _ = _ := by
          rw [smul_neg, smul_add, smul_add, neg_add, neg_add, smul_smul, smul_smul, smul_smul,
            ← neg_smul, ← neg_smul, ← neg_smul]
  have hq : ∀ q : Poly3 K, KaehlerDifferential.D K R_2 (ι (ofBase q)) =
      E0 (ofBase q) • d0 + E1 (ofBase q) • d1 + Eu (ofBase q) • d2 := fun q => by
    have h0 : KaehlerDifferential.D K R_2 (ι (ofBase q)) =
        ι (ofBase (poly3PDeriv K 0 q)) • d0 +
        ι (ofBase (poly3PDeriv K 1 q)) • d1 +
        ι (ofBase (poly3PDeriv K 2 q)) • KaehlerDifferential.D K R_2 (ι (ofBase (poly3Y2 K))) :=
      kaehlerD_poly3_pderiv φ q
    rw [h0, hDy2, hE0_ofBase, hE1_ofBase, hEu_ofBase]
    simp only [smul_add, neg_smul, smul_neg, smul_smul, sub_smul]
    have hm0 : ι (ofBase (poly3PDeriv K 2 q)) * (invh2 * ι (ofBase (poly3PDeriv K 0 h))) =
        invh2 * ι (ofBase (poly3PDeriv K 0 h)) * ι (ofBase (poly3PDeriv K 2 q)) := by ring
    have hm1 : ι (ofBase (poly3PDeriv K 2 q)) * (invh2 * ι (ofBase (poly3PDeriv K 1 h))) =
        invh2 * ι (ofBase (poly3PDeriv K 1 h)) * ι (ofBase (poly3PDeriv K 2 q)) := by ring
    have hm2 : ι (ofBase (poly3PDeriv K 2 q)) * (invh2 * ((3 : R_2) * (ι uGen) ^ 2)) =
        invh2 * ((3 : R_2) * (ι uGen) ^ 2) * ι (ofBase (poly3PDeriv K 2 q)) := by ring
    rw [hm0, hm1, hm2]
    abel
  let x : Fin 3 → C := ![ofBase (poly3Y0 K), ofBase (poly3Y1 K), uGen]
  let Ds : Fin 3 → Derivation K C R_2 := ![E0, E1, Eu]
  have hspan : ∀ r : C, KaehlerDifferential.D K R_2 (ι r) =
      ∑ j : Fin 3, Ds j r • KaehlerDifferential.D K R_2 (ι (x j)) := fun r => by
    rw [Fin.sum_univ_three]
    change KaehlerDifferential.D K R_2 (ι r) = E0 r • d0 + E1 r • d1 + Eu r • d2
    have hr : ι r = ι (ofBase r.p0) + ι (ofBase r.p1) * ι uGen + ι (ofBase r.p2) * (ι uGen) ^ 2 := by
      conv_lhs => rw [r.eq_decomp]
      simp only [map_add, map_mul, map_pow]
    have hL1 : KaehlerDifferential.D K R_2 (ι (ofBase r.p1) * ι uGen) =
        ι (ofBase r.p1) • d2 + ι uGen • KaehlerDifferential.D K R_2 (ι (ofBase r.p1)) :=
      Derivation.leibniz (KaehlerDifferential.D K R_2) _ _
    have hDu2 : KaehlerDifferential.D K R_2 ((ι uGen) ^ 2) = ((2 : R_2) * ι uGen) • d2 := by
      rw [Derivation.leibniz_pow]
      change (2 : ℕ) • ((ι uGen) ^ 1 • d2) = _
      rw [pow_one, ← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hr, map_add, map_add, hL1, Derivation.leibniz, hDu2, hq r.p0, hq r.p1,
      hq r.p2, hE0_r r, hE1_r r, hEu_r r]
    exact omegaBasisR2_span_alg _ _ _ _ _ _ _ _ _ _ _ _ d0 d1 d2
  have hdual : ∀ i j : Fin 3, Ds i (x j) = if i = j then 1 else 0 := fun i j => by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · change E0 (ofBase (poly3Y0 K)) = 1
      rw [hE0_ofBase, show poly3PDeriv K 0 (poly3Y0 K) = 1 from poly3PDeriv_Y 0 0,
        show poly3PDeriv K 2 (poly3Y0 K) = 0 from poly3PDeriv_Y 2 0]; simp
    · change E0 (ofBase (poly3Y1 K)) = 0
      rw [hE0_ofBase, show poly3PDeriv K 0 (poly3Y1 K) = 0 from poly3PDeriv_Y 0 1,
        show poly3PDeriv K 2 (poly3Y1 K) = 0 from poly3PDeriv_Y 2 1]; simp
    · change E0 uGen = 0; exact hE0_uGen
    · change E1 (ofBase (poly3Y0 K)) = 0
      rw [hE1_ofBase, show poly3PDeriv K 1 (poly3Y0 K) = 0 from poly3PDeriv_Y 1 0,
        show poly3PDeriv K 2 (poly3Y0 K) = 0 from poly3PDeriv_Y 2 0]; simp
    · change E1 (ofBase (poly3Y1 K)) = 1
      rw [hE1_ofBase, show poly3PDeriv K 1 (poly3Y1 K) = 1 from poly3PDeriv_Y 1 1,
        show poly3PDeriv K 2 (poly3Y1 K) = 0 from poly3PDeriv_Y 2 1]; simp
    · change E1 uGen = 0; exact hE1_uGen
    · change Eu (ofBase (poly3Y0 K)) = 0
      rw [hEu_ofBase, show poly3PDeriv K 2 (poly3Y0 K) = 0 from poly3PDeriv_Y 2 0]; simp
    · change Eu (ofBase (poly3Y1 K)) = 0
      rw [hEu_ofBase, show poly3PDeriv K 2 (poly3Y1 K) = 0 from poly3PDeriv_Y 2 1]; simp
    · change Eu uGen = 1; exact hEu_uGen
  have _ : Algebra.FormallyEtale C R_2 :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (ofBase (h := h) h.derivative))
  exact kaehlerBasisOfDerivations x Ds hspan hdual

omit [CharZero K] in
lemma omegaBasisR2_apply (i : Fin 3) :
    omegaBasisR2 h i = KaehlerDifferential.D K (Localization.Away (ofBase (h := h) h.derivative))
      (algebraMap (CyclicAffine3 K h) _
        (![ofBase (poly3Y0 K), ofBase (poly3Y1 K), uGen] i)) := by
  unfold omegaBasisR2
  exact kaehlerBasisOfDerivations_apply _ _ _ _ i

end ChartBases

end CyclicAffine3

/-! ## Section 2: Part 2 — Ramified Chart & Smooth Affine Triple Cover Codimension-2 Purity -/

section RamifiedHelpers

variable {K : Type u}

/-- Over a char-0 field `F`, any nonzero `h : F[X]` and arbitrary `g : F[X]` admit monic coprime
factors `d₁, q₁` of the squarefree part of `h` such that `d₁ ∣ g`, `IsCoprime q₁ g`,
`(d₁ * q₁) ∣ h`, and `h ∣ (d₁ * q₁) ^ N`. -/
lemma sqfree_gcd_split {F : Type u} [Field F] [CharZero F] {h : F[X]} (hh : h ≠ 0) (g : F[X]) :
    ∃ (d₁ q₁ : F[X]) (N : ℕ), d₁.Monic ∧ q₁.Monic ∧ IsCoprime d₁ q₁ ∧ IsCoprime q₁ g ∧
      d₁ ∣ g ∧ (d₁ * q₁) ∣ h ∧ h ∣ (d₁ * q₁) ^ N := by
  classical
  obtain ⟨r, N, hr_mon, hr_cop, hr_dvd, hh_dvd, _⟩ := exists_sqfreePart h hh
  have hr_ne : r ≠ 0 := hr_mon.ne_zero
  have hr_sqf : Squarefree r := by
    intro x hx
    have hxd : x ∣ r.derivative := by
      obtain ⟨q, hq⟩ := hx
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left x _) (dvd_mul_right x _)) _)
        (dvd_mul_of_dvd_left (dvd_mul_right x x) _)
    have hxr : x ∣ r := (dvd_mul_right x x).trans hx
    obtain ⟨u, v, huv⟩ := hr_cop
    exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hxr u)
      (dvd_mul_of_dvd_right hxd v))
  let d₀ := EuclideanDomain.gcd r g
  have hd₀_ne : d₀ ≠ 0 := fun h0 => hr_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left r g))
  let d₁ : F[X] := normalize d₀
  have hd₁_mon : d₁.Monic := Polynomial.monic_normalize hd₀_ne
  have hd₁_assoc : Associated d₀ d₁ := associated_normalize d₀
  have hd₁_dvd_r : d₁ ∣ r := hd₁_assoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_left r g)
  have hd₁_dvd_g : d₁ ∣ g := hd₁_assoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_right r g)
  obtain ⟨q₁, hq₁⟩ := hd₁_dvd_r
  have hq₁_mon : q₁.Monic := by
    have hlc : d₁.leadingCoeff * q₁.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hq₁, hr_mon.leadingCoeff]
    rw [hd₁_mon.leadingCoeff, one_mul] at hlc
    exact hlc
  have hcop_of_unit : ∀ x y : F[X], IsUnit (EuclideanDomain.gcd x y) → IsCoprime x y := by
    intro x y hu
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨(u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA x y, (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB x y, ?_⟩
    calc (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA x y * x +
            (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB x y * y
        = (u⁻¹ : F[X]ˣ) * (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) := by ring
      _ = (u⁻¹ : F[X]ˣ) * (u : F[X]) := by rw [← EuclideanDomain.gcd_eq_gcd_ab, hu_eq]
      _ = 1 := Units.inv_mul u
  have hcop_dq : IsCoprime d₁ q₁ := by
    refine hcop_of_unit d₁ q₁ (hr_sqf (EuclideanDomain.gcd d₁ q₁) ?_)
    rw [hq₁]
    exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left d₁ q₁) (EuclideanDomain.gcd_dvd_right d₁ q₁)
  have hcop_qg : IsCoprime q₁ g := by
    refine hcop_of_unit q₁ g ?_
    let c := EuclideanDomain.gcd q₁ g
    have hc_q : c ∣ q₁ := EuclideanDomain.gcd_dvd_left q₁ g
    have hc_g : c ∣ g := EuclideanDomain.gcd_dvd_right q₁ g
    have hc_r : c ∣ r := hc_q.trans (hq₁ ▸ dvd_mul_left q₁ d₁)
    have hc_d₀ : c ∣ d₀ := EuclideanDomain.dvd_gcd hc_r hc_g
    have hc_d₁ : c ∣ d₁ := hc_d₀.trans hd₁_assoc.dvd
    refine hr_sqf c ?_
    rw [hq₁]
    exact mul_dvd_mul hc_d₁ hc_q
  refine ⟨d₁, q₁, N, hd₁_mon, hq₁_mon, hcop_dq, hcop_qg, hd₁_dvd_g, ?_, ?_⟩
  · rwa [← hq₁]
  · rwa [← hq₁]

/-- General length-3 permutable regularity criterion: if all three pairs `![a, b]`, `![a, c]`,
`![b, c]` are permutably regular and `c` is regular modulo `(a, b)`, then `![a, b, c]` is
permutably regular in any commutative ring `A`. -/
theorem IsPermRegular.of_three_pairs {A : Type u} [CommRing A] {a b c : A}
    (hab : IsPermRegular A ![a, b]) (hac : IsPermRegular A ![a, c])
    (hbc : IsPermRegular A ![b, c])
    (hc : ∀ z u v : A, c * z = u * a + v * b → ∃ w₁ w₂ : A, z = w₁ * a + w₂ * b) :
    IsPermRegular A ![a, b, c] := by
  have hc' : ∀ z : A, c * z ∈ Ideal.span {a, b} → z ∈ Ideal.span {a, b} := fun z hz => by
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hz
    obtain ⟨w₁, w₂, hw⟩ := hc z u v huv.symm
    exact Ideal.mem_span_pair.mpr ⟨w₁, w₂, hw.symm⟩
  have ha0 : ∀ x, a * x = 0 → x = 0 := fun x hx => by
    have h := hab ∅ 0 (by simp) x (by simp [hx])
    simpa using h
  have hb0 : ∀ x, b * x = 0 → x = 0 := fun x hx => by
    have h := hab ∅ 1 (by simp) x (by simp [hx])
    simpa using h
  have hc0 : ∀ x, c * x = 0 → x = 0 := fun x hx => by
    have h := hac ∅ 1 (by simp) x (by simp [hx])
    simpa using h
  have hab1 : ∀ x, a * x ∈ Ideal.span {b} → x ∈ Ideal.span {b} := fun x hx => by
    have h := hab {1} 0 (by decide) x (by simpa using hx)
    simpa using h
  have hba1 : ∀ x, b * x ∈ Ideal.span {a} → x ∈ Ideal.span {a} := fun x hx => by
    have h := hab {0} 1 (by decide) x (by simpa using hx)
    simpa using h
  have hac1 : ∀ x, a * x ∈ Ideal.span {c} → x ∈ Ideal.span {c} := fun x hx => by
    have h := hac {1} 0 (by decide) x (by simpa using hx)
    simpa using h
  have hca1 : ∀ x, c * x ∈ Ideal.span {a} → x ∈ Ideal.span {a} := fun x hx => by
    have h := hac {0} 1 (by decide) x (by simpa using hx)
    simpa using h
  have hbc1 : ∀ x, b * x ∈ Ideal.span {c} → x ∈ Ideal.span {c} := fun x hx => by
    have h := hbc {1} 0 (by decide) x (by simpa using hx)
    simpa using h
  have hcb1 : ∀ x, c * x ∈ Ideal.span {b} → x ∈ Ideal.span {b} := fun x hx => by
    have h := hbc {0} 1 (by decide) x (by simpa using hx)
    simpa using h
  intro S i hi x hx
  fin_cases i
  · -- `i = 0`, `t 0 = a`, so `0 ∉ S`.
    have hi0 : (0 : Fin 3) ∉ S := hi
    change a * x ∈ Ideal.span (![a, b, c] '' (S : Set (Fin 3))) at hx
    by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {1, 2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have himg : (![a, b, c] '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) = {b, c} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢
      rw [Ideal.mem_span_pair] at hx ⊢
      obtain ⟨y, z, hyz⟩ := hx
      have hcz : c * z ∈ Ideal.span {a, b} := by
        rw [Ideal.mem_span_pair]
        exact ⟨x, -y, by linear_combination -hyz⟩
      obtain ⟨z₁, z₂, hz⟩ := Ideal.mem_span_pair.mp (hc' z hcz)
      have hax : a * (x - z₁ * c) ∈ Ideal.span {b} := by
        rw [Ideal.mem_span_singleton]
        exact ⟨y + z₂ * c, by linear_combination -hyz - c * hz⟩
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hab1 _ hax)
      exact ⟨w, z₁, by linear_combination -hw⟩
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have himg : (![a, b, c] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢; exact hab1 x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have himg : (![a, b, c] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {c} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢; exact hac1 x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS; simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact ha0 x hx
  · -- `i = 1`, `t 1 = b`, so `1 ∉ S`.
    have hi1 : (1 : Fin 3) ∉ S := hi
    change b * x ∈ Ideal.span (![a, b, c] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {0, 2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have himg : (![a, b, c] '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) = {a, c} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢
      rw [Ideal.mem_span_pair] at hx ⊢
      obtain ⟨y, z, hyz⟩ := hx
      have hcz : c * z ∈ Ideal.span {a, b} := by
        rw [Ideal.mem_span_pair]
        exact ⟨-y, x, by linear_combination -hyz⟩
      obtain ⟨z₁, z₂, hz⟩ := Ideal.mem_span_pair.mp (hc' z hcz)
      have hbx : b * (x - z₂ * c) ∈ Ideal.span {a} := by
        rw [Ideal.mem_span_singleton]
        exact ⟨y + z₁ * c, by linear_combination -hyz - c * hz⟩
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hba1 _ hbx)
      exact ⟨w, z₂, by linear_combination -hw⟩
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have himg : (![a, b, c] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢; exact hba1 x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have himg : (![a, b, c] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {c} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢; exact hbc1 x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS; simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact hb0 x hx
  · -- `i = 2`, `t 2 = c`, so `2 ∉ S`.
    have hi2 : (2 : Fin 3) ∉ S := hi
    change c * x ∈ Ideal.span (![a, b, c] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S
    · have hS : S = {0, 1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have himg : (![a, b, c] '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) = {a, b} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢; exact hc' x hx
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have himg : (![a, b, c] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢; exact hca1 x hx
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have himg : (![a, b, c] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by
        ext z; simp [Fin.isValue]
      rw [himg] at hx ⊢; exact hcb1 x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS; simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact hc0 x hx

/-- `Polynomial.C r` is prime in `A[X]` whenever `r` is irreducible in a UFD `A`. -/
lemma prime_C_of_irreducible {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {r : A} (hr : Irreducible r) : Prime (Polynomial.C r : A[X]) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => hr.not_isUnit (Polynomial.isUnit_C.mp hu), fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h0 => hr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hpq, h0, zero_mul]))
  have hq0 : q ≠ 0 := fun h0 => hr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hpq, h0, mul_zero]))
  have hdeg : p.natDegree + q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, Polynomial.natDegree_C]
  have hp_deg : p.natDegree = 0 := by omega
  have hq_deg : q.natDegree = 0 := by omega
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hr_eq : r = p.coeff 0 * q.coeff 0 := by
    apply Polynomial.C_injective
    rw [map_mul, ← hpC, ← hqC, hpq]
  rcases hr.isUnit_or_isUnit hr_eq with hu | hv
  · exact Or.inl (hpC ▸ hu.map Polynomial.C)
  · exact Or.inr (hqC ▸ hv.map Polynomial.C)

private lemma isRelPrime_of_prime_not_dvd {A : Type u} [CommMonoidWithZero A] [IsCancelMulZero A]
    {p x : A} (hp : Prime p) (hndvd : ¬p ∣ x) : IsRelPrime p x := by
  intro d hdp hdx
  obtain ⟨q, hq⟩ := hdp
  rcases hp.irreducible.isUnit_or_isUnit hq with hd | hq_u
  · exact hd
  · exfalso; apply hndvd
    obtain ⟨u, hu⟩ := hq_u
    have hpd : p ∣ d := ⟨(u⁻¹ : Aˣ), by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hpd.trans hdx

/-- A monic polynomial `b₀ : Poly2 K` whose reduction modulo a monic irreducible `a₀ : Poly1 K`
is irreducible in `K₁[X]` is itself irreducible in `Poly2 K`. -/
lemma irreducible_poly2_of_monic_map_irreducible {K K₁ : Type u} [Field K] [Field K₁]
    {b₀ : Poly2 K} (hb₀_mon : b₀.Monic) (π₁ : Poly1 K →+* K₁)
    (hb₀_irr : Irreducible (b₀.map π₁)) : Irreducible b₀ := by
  refine ⟨fun hu => hb₀_irr.not_isUnit (hu.map (Polynomial.mapRingHom π₁)), fun u v huv => ?_⟩
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← huv, hb₀_mon.leadingCoeff]
  have hu_lc : IsUnit u.leadingCoeff := isUnit_of_mul_isUnit_left (hlc.symm ▸ isUnit_one)
  have hv_lc : IsUnit v.leadingCoeff := isUnit_of_mul_isUnit_right (hlc.symm ▸ isUnit_one)
  have hmap : b₀.map π₁ = u.map π₁ * v.map π₁ := by rw [huv, Polynomial.map_mul]
  have hdeg_u : (u.map π₁).natDegree = u.natDegree :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [Polynomial.coeff_map]; exact (hu_lc.map π₁).ne_zero))
  have hdeg_v : (v.map π₁).natDegree = v.natDegree :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [Polynomial.coeff_map]; exact (hv_lc.map π₁).ne_zero))
  rcases hb₀_irr.isUnit_or_isUnit hmap with hu | hv
  · have hd0 : u.natDegree = 0 := by rw [← hdeg_u]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
    have huC : u = Polynomial.C u.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd0]; exact Polynomial.eq_C_of_natDegree_eq_zero hd0
    exact Or.inl (huC ▸ hu_lc.map Polynomial.C)
  · have hd0 : v.natDegree = 0 := by rw [← hdeg_v]; exact Polynomial.natDegree_eq_zero_of_isUnit hv
    have hvC : v = Polynomial.C v.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd0]; exact Polynomial.eq_C_of_natDegree_eq_zero hd0
    exact Or.inr (hvC ▸ hv_lc.map Polynomial.C)

/-- Level-0 lifting over an opaque residue field `K₂ ≅ Poly2 K ⧸ (C a₀, b₀)` without constructing
any `Ideal (Poly3 K)`. -/
lemma lift_poly3_level0 {K K₂ : Type u} [Field K] [CommRing K₂]
    {a₀ : Poly1 K} {b₀ : Poly2 K}
    (π₂ : Poly2 K →+* K₂) (hπ₂_surj : Function.Surjective π₂)
    (hker₂ : RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b₀})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : target.map π₂ ∈ Ideal.span (Set.range fun i => (hs i).map π₂)) :
    ∃ (W₁ W₂ : Poly3 K) (U : Fin m → Poly3 K),
      target = W₁ * Polynomial.C (Polynomial.C a₀) + W₂ * Polynomial.C b₀ + ∑ i : Fin m, U i * hs i := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨e, he⟩ := hmem
  have hsurj : Function.Surjective (Polynomial.mapRingHom π₂) :=
    Polynomial.map_surjective π₂ hπ₂_surj
  have hU_ex : ∀ i : Fin m, ∃ U : Poly3 K, U.map π₂ = e i := fun i => hsurj (e i)
  choose U hU using hU_ex
  let diff : Poly3 K := target - ∑ i : Fin m, U i * hs i
  have hdiff0 : diff.map π₂ = 0 := by
    dsimp only [diff]
    rw [Polynomial.map_sub, Polynomial.map_sum, sub_eq_zero, ← he]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.map_mul, hU i]
  have hcoeff : ∀ n : ℕ, ∃ w₁ w₂ : Poly2 K,
      diff.coeff n = w₁ * Polynomial.C a₀ + w₂ * b₀ := fun n => by
    have hn : (diff.map π₂).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₂, Ideal.mem_span_pair] at hn
    obtain ⟨w₁, w₂, hw⟩ := hn
    exact ⟨w₁, w₂, hw.symm⟩
  choose w₁ w₂ hw using hcoeff
  let W₁ : Poly3 K := ∑ n ∈ diff.support, Polynomial.monomial n (w₁ n)
  let W₂ : Poly3 K := ∑ n ∈ diff.support, Polynomial.monomial n (w₂ n)
  have hdiff_eq : diff = W₁ * Polynomial.C (Polynomial.C a₀) + W₂ * Polynomial.C b₀ := by
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
    have h1 : W₁.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (w₁ i)).coeff n :=
      map_sum (Polynomial.lcoeff (Poly2 K) n) _ _
    have h2 : W₂.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (w₂ i)).coeff n :=
      map_sum (Polynomial.lcoeff (Poly2 K) n) _ _
    rw [h1, h2]
    simp_rw [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' diff.support n, Finset.sum_ite_eq' diff.support n]
    by_cases hn : n ∈ diff.support
    · simp only [hn, ↓reduceIte, hw n]
    · simp only [hn, ↓reduceIte, zero_mul, add_zero, Polynomial.notMem_support_iff.mp hn]
  refine ⟨W₁, W₂, U, ?_⟩
  dsimp only [diff] at hdiff_eq
  linear_combination hdiff_eq

end RamifiedHelpers

/-! ### `RamifiedPoly3Data` & The 3 Ramified Smooth-CI Bridges -/

section RamifiedData

variable {K : Type u} [Field K] [CharZero K]

/-- Data certifying that a `K`-algebra `R` is a localization of the ramified chart
`R_2 = Localization.Away (ofBase h.derivative) (CyclicAffine3 K h)`, carrying free `Ω¹`-basis
`![dy₀, dy₁, du]` and ramified cubic cover regularity permanence. -/
structure RamifiedPoly3Data (K R : Type u) [CommRing K] [CommRing R] [Algebra K R] (h : Poly3 K) where
  ψ : CyclicAffine3 K h →ₐ[K] R
  perm_reg_u : ∀ (s : Poly3 K) {c : ℕ} (t : Fin c → Poly3 K),
    IsPermRegular (Localization.Away s) (fun i => awayMap s (finSnoc t h i)) →
    IsPermRegular (Localization.Away (ψ (CyclicAffine3.ofBase s)))
      (fun i => awayMap (ψ (CyclicAffine3.ofBase s))
        (finSnoc (fun j => ψ (CyclicAffine3.ofBase (t j))) (ψ CyclicAffine3.uGen) i))
  h_deriv_unit : IsUnit (ψ (CyclicAffine3.ofBase h.derivative))
  omegaBasis : Module.Basis (Fin 3) R (KaehlerDifferential K R)
  omegaBasis_apply : ∀ i : Fin 3,
    omegaBasis i = KaehlerDifferential.D K R
      (ψ (![CyclicAffine3.ofBase (poly3Y0 K), CyclicAffine3.ofBase (poly3Y1 K), CyclicAffine3.uGen] i))

/-- Base `Poly3 K →ₐ[K] R` map inside `RamifiedPoly3Data`. -/
abbrev RamifiedPoly3Data.φ {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) : Poly3 K →ₐ[K] R :=
  D.ψ.comp CyclicAffine3.ofBase

/-- The canonical `RamifiedPoly3Data` on `R_2 = Localization.Away (ofBase h.derivative) (CyclicAffine3 K h)`. -/
def RamifiedPoly3Data.ofR2 (h : Poly3 K) :
    RamifiedPoly3Data K (Localization.Away (CyclicAffine3.ofBase (h := h) h.derivative)) h where
  ψ := IsScalarTower.toAlgHom K (CyclicAffine3 K h) _
  perm_reg_u s _ t ht := CyclicAffine3.perm_reg_u_localization_away
    (CyclicAffine3.ofBase (h := h) h.derivative) s t ht
  h_deriv_unit := IsLocalization.Away.algebraMap_isUnit (CyclicAffine3.ofBase (h := h) h.derivative)
  omegaBasis := CyclicAffine3.omegaBasisR2 h
  omegaBasis_apply := CyclicAffine3.omegaBasisR2_apply h

/-- `RamifiedPoly3Data` is closed under localization at any element `a : R`. -/
def RamifiedPoly3Data.localization_away {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) (a : R) :
    RamifiedPoly3Data K (Localization.Away a) h where
  ψ := (IsScalarTower.toAlgHom K R (Localization.Away a)).comp D.ψ
  perm_reg_u s c t ht := by
    let R' := Localization.Away a
    let S₁ := Localization.Away (D.φ s)
    let S₁₂ := Localization.Away (algebraMap R S₁ a)
    let S₂₁ := Localization.Away (algebraMap R R' (D.φ s))
    have h1 := D.perm_reg_u s t ht
    have h12 : IsPermRegular S₁₂ (algebraMap S₁ S₁₂ ∘ fun i => awayMap (D.φ s)
        (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen) i)) :=
      IsPermRegular.localization (Submonoid.powers (algebraMap R S₁ a)) S₁₂ h1
    have hloc12 : IsLocalization.Away (a * D.φ s) S₁₂ :=
      IsLocalization.Away.mul (S := S₁) S₁₂ (D.φ s) a
    have hloc21' : IsLocalization.Away (D.φ s * a) S₂₁ :=
      IsLocalization.Away.mul (S := R') S₂₁ a (D.φ s)
    have hloc21 : IsLocalization.Away (a * D.φ s) S₂₁ := by rwa [mul_comm] at hloc21'
    let e : S₁₂ ≃ₐ[R] S₂₁ := IsLocalization.algEquiv (Submonoid.powers (a * D.φ s)) S₁₂ S₂₁
    have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
    have hcomp : (⇑e.toRingEquiv ∘ algebraMap S₁ S₁₂ ∘ fun i => awayMap (D.φ s)
        (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen) i)) =
        fun i => awayMap (algebraMap R R' (D.φ s))
          (finSnoc (fun j => algebraMap R R' (D.φ (t j))) (algebraMap R R' (D.ψ CyclicAffine3.uGen)) i) := by
      funext i
      have hsn : finSnoc (fun j => algebraMap R R' (D.φ (t j))) (algebraMap R R' (D.ψ CyclicAffine3.uGen)) i =
          algebraMap R R' (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen) i) := by
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finSnoc]
      rw [hsn]
      change e (algebraMap S₁ S₁₂ (algebraMap R S₁ _)) = algebraMap R' S₂₁ (algebraMap R R' _)
      rw [← IsScalarTower.algebraMap_apply R S₁ S₁₂, ← IsScalarTower.algebraMap_apply R R' S₂₁]
      exact e.commutes _
    rwa [hcomp] at hreg
  h_deriv_unit := D.h_deriv_unit.map (awayMap a)
  omegaBasis := kaehlerBasisLocalizationAway D.omegaBasis a
  omegaBasis_apply i := kaehlerBasisLocalizationAway_apply D.omegaBasis a i _ (D.omegaBasis_apply i)

omit [CharZero K] in
lemma RamifiedPoly3Data.perm_reg_u_one {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Poly3 K) (finSnoc t h)) :
    IsPermRegular R (finSnoc (fun j => D.φ (t j)) (D.ψ CyclicAffine3.uGen)) := by
  have h1 : IsPermRegular (Localization.Away (1 : Poly3 K))
      (awayMap (1 : Poly3 K) ∘ finSnoc t h) :=
    IsPermRegular.localization (Submonoid.powers (1 : Poly3 K)) _ ht
  have h2 := D.perm_reg_u 1 t h1
  have hu1 : IsUnit (D.φ (1 : Poly3 K)) := by rw [map_one]; exact isUnit_one
  exact IsPermRegular.of_localization_away_isUnit hu1 h2

omit [CharZero K] in
lemma RamifiedPoly3Data.u_cube {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) :
    (D.ψ CyclicAffine3.uGen) ^ 3 = -(D.φ h) := by
  rw [← map_pow, CyclicAffine3.uGen_cube, map_neg]; rfl

omit [CharZero K] in
lemma RamifiedPoly3Data.h_mem_of_u_mem {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {I : Ideal R} (hu : D.ψ CyclicAffine3.uGen ∈ I) :
    D.φ h ∈ I := by
  have h1 : -(D.φ h) ∈ I := D.u_cube ▸ I.pow_mem_of_mem hu 3 (by norm_num)
  exact neg_neg (D.φ h) ▸ I.neg_mem h1

/-- **Ramified Smooth-CI Bridge 1 (`V(C (C a₀), C b₀, u)`):** codim-3 smooth CI in `![dy₀, dy₁, du]`
vanishing below degree `6` (hence `4`). -/
theorem RamifiedPoly3Data.vanish_y0_y1_u {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K} {b₀ : Poly2 K}
    (hreg3 : IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h])
    (ha₀' : IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb₀' : IsUnit (D.φ (Polynomial.C b₀.derivative))) :
    SpecSupportVanishes K R
      ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] 4 := by
  have hsnoc : finSnoc ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] h =
      ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h] := by
    funext i; fin_cases i <;> rfl
  have hreg : IsPermRegular R
      ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] := by
    have h0 := D.perm_reg_u_one ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] (hsnoc ▸ hreg3)
    have h1 : finSnoc (fun j => D.φ (![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] j))
        (D.ψ CyclicAffine3.uGen) =
        ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] := by
      funext i; fin_cases i <;> rfl
    rwa [h1] at h0
  let v : Fin 3 → KaehlerDifferential K R :=
    fun i => KaehlerDifferential.D K R
      (![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] i)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![D.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       D.φ (Polynomial.C (poly2Deriv0 b₀)), D.φ (Polynomial.C b₀.derivative), 0;
       0, 0, 1]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := fun i => by
    fin_cases i
    · exact ha₀'
    · exact hb₀'
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • D.omegaBasis j := fun i => by
    rw [Fin.sum_univ_three]
    fin_cases i
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C (Polynomial.C a₀))) = _
      rw [kaehlerD_poly1, D.omegaBasis_apply 0, D.omegaBasis_apply 1, D.omegaBasis_apply 2]
      simp [mat, poly3Y0]
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C b₀)) = _
      rw [kaehlerD_poly2, D.omegaBasis_apply 0, D.omegaBasis_apply 1, D.omegaBasis_apply 2]
      simp [mat, poly3Y0, poly3Y1]
    · change KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen) = _
      rw [D.omegaBasis_apply 0, D.omegaBasis_apply 1, D.omegaBasis_apply 2]
      simp [mat]
  let b3 := basis_of_lowerTriangular D.omegaBasis v mat htri hdiag hv
  let b : Module.Basis (Fin 3 ⊕ Fin 0) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 3) (n := 0)).symm
  have hb : ∀ i : Fin 3, b (Sum.inl i) = KaehlerDifferential.D K R
      (![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] i) := by
    intro i; fin_cases i
    · change b (Sum.inl 0) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply D.omegaBasis v mat htri hdiag hv 0
    · change b (Sum.inl 1) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply D.omegaBasis v mat htri hdiag hv 1
    · change b (Sum.inl 2) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply D.omegaBasis v mat htri hdiag hv 2
  exact (SpecSupportVanishes.of_permRegular
    ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen]
    hreg b hb).mono (by norm_num)

/-- **Ramified Smooth-CI Bridge 2 (`V(C (C a₀), u)`):** codim-2 smooth CI in `![dy₀, du, dy₁]`
vanishing below degree `4`. -/
theorem RamifiedPoly3Data.vanish_y0_u {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) (hh : h ≠ 0)
    (hrel : IsRelPrime (Polynomial.C (Polynomial.C a₀)) h)
    (ha₀' : IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative)))) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] 4 := by
  have hreg2 : IsPermRegular (Poly3 K) (finSnoc ![Polynomial.C (Polynomial.C a₀)] h) := by
    have hsn : finSnoc ![Polynomial.C (Polynomial.C a₀)] h = ![Polynomial.C (Polynomial.C a₀), h] := by
      funext i; fin_cases i <;> rfl
    rw [hsn]
    exact IsPermRegular.of_isRelPrime (Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr ha₀)) hh hrel
  have hreg : IsPermRegular R ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] := by
    have h0 := D.perm_reg_u_one ![Polynomial.C (Polynomial.C a₀)] hreg2
    have h1 : finSnoc (fun j => D.φ (![Polynomial.C (Polynomial.C a₀)] j)) (D.ψ CyclicAffine3.uGen) =
        ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] := by
      funext i; fin_cases i <;> rfl
    rwa [h1] at h0
  let e : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    D.omegaBasis.reindex (Equiv.swap (1 : Fin 3) 2)
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (D.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen),
      KaehlerDifferential.D K R (D.φ (poly3Y1 K))]
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![D.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       0, 1, 0;
       0, 0, 1]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := fun i => by
    fin_cases i
    · exact ha₀'
    · exact isUnit_one
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • e j := fun i => by
    rw [Fin.sum_univ_three]
    have he0 : e 0 = KaehlerDifferential.D K R (D.φ (poly3Y0 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 0
    have he1 : e 1 = KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 2
    have he2 : e 2 = KaehlerDifferential.D K R (D.φ (poly3Y1 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 1
    rw [he0, he1, he2]
    fin_cases i
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C (Polynomial.C a₀))) = _
      rw [kaehlerD_poly1]; simp [mat]
    · simp [v, mat]
    · simp [v, mat]
  let b3 := basis_of_lowerTriangular e v mat htri hdiag hv
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 2) (n := 1)).symm
  have hb : ∀ i : Fin 2, b (Sum.inl i) =
      KaehlerDifferential.D K R (![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] i) := by
    intro i; fin_cases i
    · change b (Sum.inl 0) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply e v mat htri hdiag hv 0
    · change b (Sum.inl 1) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply e v mat htri hdiag hv 1
  exact SpecSupportVanishes.of_permRegular
    ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] hreg b hb

/-- **Ramified Smooth-CI Bridge 3 (`V(C P, u)`):** codim-2 smooth CI in `![dy₁, du, dy₀]`
vanishing below degree `4`. -/
theorem RamifiedPoly3Data.vanish_y1_u {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {P : Poly2 K} (hP : P ≠ 0) (hh : h ≠ 0)
    (hrel : IsRelPrime (Polynomial.C P) h)
    (hP' : IsUnit (D.φ (Polynomial.C P.derivative))) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] 4 := by
  have hreg2 : IsPermRegular (Poly3 K) (finSnoc ![Polynomial.C P] h) := by
    have hsn : finSnoc ![Polynomial.C P] h = ![Polynomial.C P, h] := by
      funext i; fin_cases i <;> rfl
    rw [hsn]
    exact IsPermRegular.of_isRelPrime (Polynomial.C_ne_zero.mpr hP) hh hrel
  have hreg : IsPermRegular R ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] := by
    have h0 := D.perm_reg_u_one ![Polynomial.C P] hreg2
    have h1 : finSnoc (fun j => D.φ (![Polynomial.C P] j)) (D.ψ CyclicAffine3.uGen) =
        ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] := by
      funext i; fin_cases i <;> rfl
    rwa [h1] at h0
  -- Cyclic shift `e 0 = dy₁`, `e 1 = du`, `e 2 = dy₀`.
  let perm : Fin 3 ≃ Fin 3 := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  let e : Module.Basis (Fin 3) R (KaehlerDifferential K R) := D.omegaBasis.reindex perm
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (D.φ (Polynomial.C P)),
      KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen),
      KaehlerDifferential.D K R (D.φ (poly3Y0 K))]
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![D.φ (Polynomial.C P.derivative), 0, D.φ (Polynomial.C (poly2Deriv0 P));
       0, 1, 0;
       0, 0, 1]
  have htri : ∀ i j : Fin 3, j < i → mat i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := fun i => by
    fin_cases i
    · exact hP'
    · exact isUnit_one
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • e j := fun i => by
    rw [Fin.sum_univ_three]
    have he0 : e 0 = KaehlerDifferential.D K R (D.φ (poly3Y1 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 1
    have he1 : e 1 = KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 2
    have he2 : e 2 = KaehlerDifferential.D K R (D.φ (poly3Y0 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 0
    rw [he0, he1, he2]
    fin_cases i
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C P)) = _
      rw [kaehlerD_poly2]; simp [mat, add_comm]
    · simp [v, mat]
    · simp [v, mat]
  let b3 := basis_of_upperTriangular e v mat htri hdiag hv
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 2) (n := 1)).symm
  have hb : ∀ i : Fin 2, b (Sum.inl i) =
      KaehlerDifferential.D K R (![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] i) := by
    intro i; fin_cases i
    · change b (Sum.inl 0) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_upperTriangular_apply e v mat htri hdiag hv 0
    · change b (Sum.inl 1) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_upperTriangular_apply e v mat htri hdiag hv 1
  exact SpecSupportVanishes.of_permRegular
    ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] hreg b hb

end RamifiedData

/-! ### Ramified Levels 0 & 1 (`V(a₀, b₀, fs, u)` and `V(a₀, fs, u)`) -/

section RamifiedLevels01

variable {K : Type u} [Field K] [CharZero K]

private lemma ramified_level0_irred {K₁ K₂ : Type u} [Field K₁] [Field K₂] [CharZero K₂]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀})
    {b₀ : Poly2 K} (hb₀_mon : b₀.Monic) (hb₀_irr : Irreducible (b₀.map π₁))
    (q₂ : K₁[X] →+* K₂) (hq₂_surj : Function.Surjective q₂)
    (hker_q₂ : RingHom.ker q₂ = Ideal.span {b₀.map π₁})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 := by
  classical
  let π₂ : Poly2 K →+* K₂ := q₂.comp (Polynomial.mapRingHom π₁)
  have hπ₂_surj : Function.Surjective π₂ :=
    hq₂_surj.comp (Polynomial.map_surjective π₁ hπ₁_surj)
  have hker₂ : RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b₀} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_pair]
    change q₂ (p.map π₁) = 0 ↔ _
    rw [← RingHom.mem_ker, hker_q₂, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨W, hW⟩ := Polynomial.map_surjective π₁ hπ₁_surj w
      let diff : Poly2 K := p - b₀ * W
      have hdiff0 : diff.map π₁ = 0 := by
        dsimp only [diff]
        rw [Polynomial.map_sub, Polynomial.map_mul, hW, hw, sub_self]
      have hcoeff : ∀ n : ℕ, ∃ c : Poly1 K, diff.coeff n = a₀ * c := fun n => by
        have hn : (diff.map π₁).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cf hcf using hcoeff
      let U : Poly2 K := ∑ n ∈ diff.support, Polynomial.monomial n (cf n)
      have hdiff_eq : diff = U * Polynomial.C a₀ := by
        refine poly_ext fun n => ?_
        rw [Polynomial.coeff_mul_C]
        have hsum : U.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (cf i)).coeff n :=
          map_sum (Polynomial.lcoeff (Poly1 K) n) _ _
        rw [hsum]
        simp_rw [Polynomial.coeff_monomial_apply]
        rw [Finset.sum_ite_eq' diff.support n]
        by_cases hn : n ∈ diff.support
        · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcf n]
        · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
      exact ⟨U, W, by dsimp only [diff] at hdiff_eq; linear_combination -hdiff_eq⟩
    · rintro ⟨u, v, huv⟩
      have ha0 : π₁ a₀ = 0 := by rw [← RingHom.mem_ker, hker₁]; exact Ideal.subset_span rfl
      refine ⟨v.map π₁, ?_⟩
      rw [← huv, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ha0, map_zero, mul_zero, zero_add, mul_comm]
  by_cases hh0 : h.map π₂ = 0
  · -- `h.map π₂ = 0` ⇒ `h'.map π₂ = 0` ⇒ `h' ∈ (C (C a₀), C b₀)` ⇒ empty locus!
    have hh'0 : h.derivative.map π₂ = 0 := by rw [← Polynomial.derivative_map, hh0, Polynomial.derivative_zero]
    have hmem : h.derivative.map π₂ ∈ Ideal.span (Set.range fun i : Fin 0 => (Fin.elim0 i : Poly3 K).map π₂) := by
      rw [hh'0]; exact Ideal.zero_mem _
    obtain ⟨W₁, W₂, _, hEq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ Fin.elim0 h.derivative hmem
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hEq
    refine SpecSupportVanishes.of_one_mem ?_
    have hh'_eq : D.φ h.derivative =
        D.φ W₁ * D.φ (Polynomial.C (Polynomial.C a₀)) + D.φ W₂ * D.φ (Polynomial.C b₀) := by
      have h0 := congrArg D.φ hEq
      simpa only [map_add, map_mul] using h0
    have hin : D.φ h.derivative ∈ Ideal.span (Set.range
        (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))))) := by
      rw [hh'_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    exact Ideal.eq_top_of_isUnit_mem _ hin D.h_deriv_unit ▸ Submodule.mem_top
  · -- `h.map π₂ ≠ 0`: split `sqfreePart (h.map π₂) = d₁ * q₁` relative to `gcd (fs.map π₂)`.
    let J : Ideal K₂[X] := Ideal.span (Set.range fun i => (fs i).map π₂)
    obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
    obtain ⟨d₁, q₁, N, _, _, hcop_dq, hcop_qg, hd₁_g, _, hh_dvd⟩ := sqfree_gcd_split hh0 g0
    have hsurj3 : Function.Surjective (Polynomial.mapRingHom π₂) :=
      Polynomial.map_surjective π₂ hπ₂_surj
    obtain ⟨D₁, hD₁⟩ := hsurj3 d₁
    obtain ⟨Q₁, hQ₁⟩ := hsurj3 q₁
    have hD₁_map : D₁.map π₂ = d₁ := hD₁
    have hQ₁_map : Q₁.map π₂ = q₁ := hQ₁
    -- 1. `IsCoprime d₁ q₁` ⇒ `1 = W₁ * C(C a₀) + W₂ * C b₀ + U₁ * D₁ + V₁ * Q₁`.
    have h1_dq : (1 : Poly3 K).map π₂ ∈ Ideal.span (Set.range fun i : Fin 2 => (![D₁, Q₁] i).map π₂) := by
      obtain ⟨u, v, huv⟩ := hcop_dq
      rw [Polynomial.map_one, ← huv]
      have h0 : (![D₁, Q₁] 0).map π₂ = d₁ := hD₁_map
      have h1 : (![D₁, Q₁] 1).map π₂ = q₁ := hQ₁_map
      rw [← h0, ← h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨W₁a, W₁b, U₁, hEq_dq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ ![D₁, Q₁] 1 h1_dq
    rw [Fin.sum_univ_two] at hEq_dq
    -- 2. `IsCoprime q₁ g0` ⇒ `1 = W₂a * C(C a₀) + W₂b * C b₀ + U₂ * Q₁ + ∑ V₂ i * fs i`.
    have h1_qg : (1 : Poly3 K).map π₂ ∈
        Ideal.span (Set.range fun k : Fin (m + 1) => (finCons Q₁ fs k).map π₂) := by
      obtain ⟨u, v, huv⟩ := hcop_qg
      rw [Polynomial.map_one, ← huv]
      have hQ : (finCons Q₁ fs 0).map π₂ = q₁ := hQ₁_map
      have hgJ : g0 ∈ J := by rw [hg0]; exact Ideal.subset_span rfl
      have hJle : J ≤ Ideal.span (Set.range fun k : Fin (m + 1) => (finCons Q₁ fs k).map π₂) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i.succ, rfl⟩
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (hQ ▸ Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (hJle hgJ))
    obtain ⟨W₂a, W₂b, U₂, hEq_qg⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ (finCons Q₁ fs) 1 h1_qg
    -- 3. `d₁ ∣ g0 ∣ fs i mod π₂` ⇒ `fs i = W₃a i * C(C a₀) + W₃b i * C b₀ + V₃ i * D₁`.
    have hfs_D₁ : ∀ i : Fin m, ∃ W₃a W₃b V₃ : Poly3 K,
        fs i = W₃a * Polynomial.C (Polynomial.C a₀) + W₃b * Polynomial.C b₀ + V₃ * D₁ := fun i => by
      have hiJ : (fs i).map π₂ ∈ Ideal.span {g0} := by
        change _ ∈ K₂[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i, rfl⟩
      rw [Ideal.mem_span_singleton] at hiJ
      obtain ⟨w, hw⟩ := hd₁_g.trans hiJ
      have hmem : (fs i).map π₂ ∈ Ideal.span (Set.range fun _ : Fin 1 => D₁.map π₂) := by
        rw [hw, mul_comm, ← hD₁_map]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      obtain ⟨Wa, Wb, U, hEq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ (fun _ : Fin 1 => D₁) (fs i) hmem
      refine ⟨Wa, Wb, U 0, ?_⟩; simpa [Fin.sum_univ_one] using hEq
    choose W₃a W₃b V₃ hEq_fs using hfs_D₁
    -- 4. `h.map π₂ ∣ (d₁ * q₁)^N` ⇒ `(D₁ * Q₁)^N = W₄a * C(C a₀) + W₄b * C b₀ + V₄ * h`.
    have hDQ_mem : ((D₁ * Q₁) ^ N).map π₂ ∈ Ideal.span (Set.range fun _ : Fin 1 => h.map π₂) := by
      rw [Polynomial.map_pow, Polynomial.map_mul, hD₁_map, hQ₁_map]
      obtain ⟨w, hw⟩ := hh_dvd
      rw [hw, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨W₄a, W₄b, U₄, hEq_DQ⟩ :=
      lift_poly3_level0 π₂ hπ₂_surj hker₂ (fun _ : Fin 1 => h) ((D₁ * Q₁) ^ N) hDQ_mem
    rw [Fin.sum_univ_one] at hEq_DQ
    -- Cover `Spec R` by `D(D.φ D₁)` and `D(D.φ Q₁)`.
    have hcov : (1 : R) ∈
        Ideal.span (Set.range (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))))) ⊔
        Ideal.span (Set.range ![D.φ D₁, D.φ Q₁]) := by
      have h1_R : (1 : R) = D.φ W₁a * D.φ (Polynomial.C (Polynomial.C a₀)) +
          D.φ W₁b * D.φ (Polynomial.C b₀) + (D.φ (U₁ 0) * D.φ D₁ + D.φ (U₁ 1) * D.φ Q₁) := by
        have h0 := congrArg D.φ hEq_dq
        simpa only [map_one, map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] using h0
      rw [h1_R]
      exact Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
        (Ideal.add_mem _
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
    refine SpecSupportVanishes.of_cover ![D.φ D₁, D.φ Q₁] hcov fun j => ?_
    fin_cases j
    · -- On `D(D.φ D₁)`: `Q₁` vanishes on `V(a₀, b₀, u, fs)` and `1 ∈ (a₀, b₀, Q₁, fs)` ⇒ empty!
      change SpecSupportVanishes K (Localization.Away (D.φ D₁))
        (awayMap (D.φ D₁) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
      let D' := D.localization_away (D.φ D₁)
      have hD₁_u : IsUnit (D'.φ D₁) := IsLocalization.Away.algebraMap_isUnit (D.φ D₁)
      have hDQ_D' : (D'.φ D₁ * D'.φ Q₁) ^ N =
          D'.φ W₄a * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ W₄b * D'.φ (Polynomial.C b₀) + D'.φ (U₄ 0) * D'.φ h := by
        have h0 := congrArg D'.φ hEq_DQ
        simpa only [map_add, map_mul, map_pow] using h0
      have h1_qg_D' : (1 : Localization.Away (D.φ D₁)) =
          D'.φ W₂a * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ W₂b * D'.φ (Polynomial.C b₀) +
          (D'.φ (U₂ 0) * D'.φ Q₁ + ∑ i : Fin m, D'.φ (U₂ i.succ) * D'.φ (fs i)) := by
        have h0 := congrArg D'.φ hEq_qg
        rw [Fin.sum_univ_succ] at h0
        simpa only [map_one, map_add, map_mul, map_sum, finCons, Fin.cons_zero, Fin.cons_succ] using h0
      have hzl_empty : ∀ p : PrimeSpectrum (Localization.Away (D.φ D₁)),
          (∀ k : Fin 1, (![(1 : Localization.Away (D.φ D₁))] k) ∈ p.asIdeal) ↔
          (∀ k : Fin (m + 3), (awayMap (D.φ D₁) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D.φ (Polynomial.C b₀))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h1 _; exact Ideal.eq_top_of_isUnit_mem p.asIdeal (h1 0) isUnit_one ▸ Submodule.mem_top
        · intro hall k
          fin_cases k
          have hh_in : D'.φ h ∈ p.asIdeal := D'.h_mem_of_u_mem (hall 2)
          have hpow : (D'.φ D₁ * D'.φ Q₁) ^ N ∈ p.asIdeal := by
            rw [hDQ_D']
            exact p.asIdeal.add_mem
              (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
                (p.asIdeal.mul_mem_left _ (hall 1)))
              (p.asIdeal.mul_mem_left _ hh_in)
          have hprod_in : D'.φ D₁ * D'.φ Q₁ ∈ p.asIdeal := p.isPrime.mem_of_pow_mem N hpow
          have hQ₁_in : D'.φ Q₁ ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hprod_in).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hD₁_u)
          change (1 : Localization.Away (D.φ D₁)) ∈ p.asIdeal
          rw [h1_qg_D']
          exact p.asIdeal.add_mem
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
              (p.asIdeal.mul_mem_left _ (hall 1)))
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hQ₁_in)
              (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hall i.succ.succ.succ)))
      exact SpecSupportVanishes.of_zeroLocus_eq hzl_empty
        (SpecSupportVanishes.of_one_mem (Ideal.subset_span ⟨0, rfl⟩))
    · -- On `D(D.φ Q₁)`: `V(a₀, b₀, u, fs) = V(a₀, b₀, u)` → smooth codim-3 CI!
      change SpecSupportVanishes K (Localization.Away (D.φ Q₁))
        (awayMap (D.φ Q₁) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
      let D' := D.localization_away (D.φ Q₁)
      have hQ₁_u : IsUnit (D'.φ Q₁) := IsLocalization.Away.algebraMap_isUnit (D.φ Q₁)
      have hDQ_D' : (D'.φ D₁ * D'.φ Q₁) ^ N =
          D'.φ W₄a * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ W₄b * D'.φ (Polynomial.C b₀) + D'.φ (U₄ 0) * D'.φ h := by
        have h0 := congrArg D'.φ hEq_DQ
        simpa only [map_add, map_mul, map_pow] using h0
      have hfs_D' : ∀ i : Fin m, D'.φ (fs i) =
          D'.φ (W₃a i) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
          D'.φ (W₃b i) * D'.φ (Polynomial.C b₀) + D'.φ (V₃ i) * D'.φ D₁ := fun i => by
        have h0 := congrArg D'.φ (hEq_fs i)
        simpa only [map_add, map_mul] using h0
      have hzl : ∀ p : PrimeSpectrum (Localization.Away (D.φ Q₁)),
          (∀ k : Fin 3, ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀),
            D'.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
          (∀ k : Fin (m + 3), (awayMap (D.φ Q₁) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D.φ (Polynomial.C b₀))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h3 k
          refine Fin.cases (h3 0) (fun k₁ => Fin.cases (h3 1) (fun k₂ => Fin.cases (h3 2) (fun i => ?_) k₂) k₁) k
          have hh_in : D'.φ h ∈ p.asIdeal := D'.h_mem_of_u_mem (h3 2)
          have hpow : (D'.φ D₁ * D'.φ Q₁) ^ N ∈ p.asIdeal := by
            rw [hDQ_D']
            exact p.asIdeal.add_mem
              (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
                (p.asIdeal.mul_mem_left _ (h3 1)))
              (p.asIdeal.mul_mem_left _ hh_in)
          have hD₁_in : D'.φ D₁ ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_right fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hQ₁_u)
          change D'.φ (fs i) ∈ p.asIdeal
          rw [hfs_D' i]
          exact p.asIdeal.add_mem
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
              (p.asIdeal.mul_mem_left _ (h3 1)))
            (p.asIdeal.mul_mem_left _ hD₁_in)
        · intro hall k; fin_cases k
          · exact hall 0
          · exact hall 1
          · exact hall 2
      refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
      -- Permutable regularity of `![C (C a₀), C b₀, h]` in `Poly3 K` via `of_three_pairs`.
      have hreg3 : IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h] := by
        have hh_ne : h ≠ 0 := fun h0 => hh0 (by rw [h0, Polynomial.map_zero])
        have ha₀_prime : Prime (Polynomial.C (Polynomial.C a₀) : Poly3 K) :=
          prime_C_of_irreducible (prime_C_of_irreducible ha₀_irr).irreducible
        have hb₀_irr2 : Irreducible b₀ := irreducible_poly2_of_monic_map_irreducible hb₀_mon π₁ hb₀_irr
        have hb₀_prime : Prime (Polynomial.C b₀ : Poly3 K) := prime_C_of_irreducible hb₀_irr2
        have ha_ndvd : ¬(Polynomial.C (Polynomial.C a₀) ∣ h) := fun ⟨w, hw⟩ => by
          have ha_ker : π₂ (Polynomial.C a₀) = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          exact hh0 (by rw [hw, Polynomial.map_mul, Polynomial.map_C, ha_ker, map_zero, zero_mul])
        have hb_ndvd : ¬(Polynomial.C b₀ ∣ h) := fun ⟨w, hw⟩ => by
          have hb_ker : π₂ b₀ = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          exact hh0 (by rw [hw, Polynomial.map_mul, Polynomial.map_C, hb_ker, map_zero, zero_mul])
        refine IsPermRegular.of_three_pairs (permReg_poly3_y0_y1 ha₀_mon.ne_zero hb₀_mon)
          (IsPermRegular.of_isRelPrime ha₀_prime.ne_zero hh_ne (isRelPrime_of_prime_not_dvd ha₀_prime ha_ndvd))
          (IsPermRegular.of_isRelPrime hb₀_prime.ne_zero hh_ne (isRelPrime_of_prime_not_dvd hb₀_prime hb_ndvd))
          (fun z u v huv => ?_)
        have hmul0 : (h * z).map π₂ = 0 := by
          have h0 : (h * z).map π₂ = (u * Polynomial.C (Polynomial.C a₀) + v * Polynomial.C b₀).map π₂ := by
            rw [huv]
          have ha_ker : π₂ (Polynomial.C a₀) = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          have hb_ker : π₂ b₀ = 0 := by
            rw [← RingHom.mem_ker, hker₂]; exact Ideal.subset_span (by simp)
          rw [h0, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_C, ha_ker, hb_ker, map_zero, mul_zero, mul_zero, add_zero]
        rw [Polynomial.map_mul] at hmul0
        have hz0 : z.map π₂ = 0 := (mul_eq_zero.mp hmul0).resolve_left hh0
        have hmem0 : z.map π₂ ∈ Ideal.span (Set.range fun i : Fin 0 => (Fin.elim0 i : Poly3 K).map π₂) := by
          rw [hz0]; exact Ideal.zero_mem _
        obtain ⟨Wa, Wb, _, hzEq⟩ := lift_poly3_level0 π₂ hπ₂_surj hker₂ Fin.elim0 z hmem0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hzEq
        exact ⟨Wa, Wb, hzEq⟩
      -- Cover by `D(C (C a₀') * C b₀')` using separability of `a₀` and `b₀ mod a₀`.
      let d_jac : Poly3 K := Polynomial.C (Polynomial.C a₀.derivative) * Polynomial.C b₀.derivative
      have hcov_jac : (1 : Localization.Away (D.φ Q₁)) ∈
          Ideal.span (Set.range ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀),
            D'.ψ CyclicAffine3.uGen]) ⊔
          Ideal.span (Set.range ![D'.φ d_jac]) := by
        let Ibase := Ideal.span (Set.range ![D'.φ (Polynomial.C (Polynomial.C a₀)),
          D'.φ (Polynomial.C b₀), D'.ψ CyclicAffine3.uGen])
        have ha'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {D'.φ (Polynomial.C (Polynomial.C a₀.derivative))} := by
          obtain ⟨u, v, huv⟩ := irreducible_isCoprime_derivative ha₀_irr
          have h1 : D'.φ (Polynomial.C (Polynomial.C u)) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
              D'.φ (Polynomial.C (Polynomial.C v)) * D'.φ (Polynomial.C (Polynomial.C a₀.derivative)) = 1 := by
            have h0 := congrArg (D'.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) huv
            simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.C_add, Polynomial.C_mul, map_add, map_mul, map_one] using h0
          rw [← h1]
          exact Submodule.add_mem_sup
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
        have hb'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {D'.φ (Polynomial.C b₀.derivative)} := by
          have : CharZero K₁ := charZero_of_ringHom (π₁.comp Polynomial.C)
          obtain ⟨u, v, huv⟩ := irreducible_isCoprime_derivative hb₀_irr
          have hb'_nz : π₂ b₀.derivative ≠ 0 := by
            intro h0
            have h1 : q₂ (b₀.map π₁).derivative = 0 := by
              rw [Polynomial.derivative_map]; exact h0
            have hb_ker : q₂ (b₀.map π₁) = 0 := by
              rw [← RingHom.mem_ker, hker_q₂]; exact Ideal.subset_span rfl
            have hq1 : q₂ 1 = 0 := by
              rw [← huv, map_add, map_mul, map_mul, hb_ker, h1, mul_zero, mul_zero, add_zero]
            rw [map_one] at hq1
            exact one_ne_zero hq1
          obtain ⟨V, hV⟩ := hπ₂_surj (π₂ b₀.derivative)⁻¹
          have hker_mem : 1 - V * b₀.derivative ∈ RingHom.ker π₂ := by
            rw [RingHom.mem_ker, map_sub, map_one, map_mul, hV, inv_mul_cancel₀ hb'_nz, sub_self]
          rw [hker₂, Ideal.mem_span_pair] at hker_mem
          obtain ⟨Wa, Wb, hWab⟩ := hker_mem
          have h1eq : (1 : Poly2 K) = Wa * Polynomial.C a₀ + Wb * b₀ + V * b₀.derivative := by
            linear_combination -hWab
          have h1R : (1 : Localization.Away (D.φ Q₁)) =
              D'.φ (Polynomial.C Wa) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
              D'.φ (Polynomial.C Wb) * D'.φ (Polynomial.C b₀) +
              D'.φ (Polynomial.C V) * D'.φ (Polynomial.C b₀.derivative) := by
            have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) h1eq
            simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              map_one, Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
          rw [h1R]
          exact Ideal.add_mem _
            (Ideal.add_mem _
              (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
              (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
        have hprod1 := one_mem_sup_span_mul Ibase ha'mem hb'mem
        have hdj : D'.φ d_jac = D'.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            D'.φ (Polynomial.C b₀.derivative) := map_mul D'.φ _ _
        have hrange : Set.range ![D'.φ d_jac] =
            ({D'.φ (Polynomial.C (Polynomial.C a₀.derivative)) * D'.φ (Polynomial.C b₀.derivative)} : Set _) := by
          ext x
          simp only [Set.mem_range, Matrix.cons_val_fin_one, Set.mem_singleton_iff, hdj]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
        rwa [hrange]
      refine SpecSupportVanishes.of_cover ![D'.φ d_jac] hcov_jac fun k => ?_
      fin_cases k
      change SpecSupportVanishes K (Localization.Away (D'.φ d_jac))
        (awayMap (D'.φ d_jac) ∘
          ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀), D'.ψ CyclicAffine3.uGen]) 4
      let D'' := D'.localization_away (D'.φ d_jac)
      have hd_u : IsUnit (D''.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (D'.φ d_jac)
      have hmul_u : IsUnit (D''.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
          D''.φ (Polynomial.C b₀.derivative)) := by
        have hdj : D''.φ d_jac = D''.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            D''.φ (Polynomial.C b₀.derivative) := map_mul D''.φ _ _
        rwa [hdj] at hd_u
      have hfun : (awayMap (D'.φ d_jac) ∘
          ![D'.φ (Polynomial.C (Polynomial.C a₀)), D'.φ (Polynomial.C b₀), D'.ψ CyclicAffine3.uGen]) =
          ![D''.φ (Polynomial.C (Polynomial.C a₀)), D''.φ (Polynomial.C b₀), D''.ψ CyclicAffine3.uGen] := by
        funext i; fin_cases i <;> rfl
      rw [hfun]
      exact D''.vanish_y0_y1_u hreg3 (isUnit_of_mul_isUnit_left hmul_u)
        (isUnit_of_mul_isUnit_right hmul_u)

end RamifiedLevels01

section RamifiedLevelsFull

variable {K : Type u} [Field K] [CharZero K]

private lemma ramified_level0_aux {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀}) (d : ℕ) :
    ∀ {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
      (b : Poly2 K) (q : K₁[X]),
      b.Monic → q.Monic → IsCoprime q q.derivative → b.map π₁ = q → q.natDegree = d →
      ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b))
            (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro R _ _ D b q hb_mon hq_mon hq_cop hb_map hdeg m fs
    rcases monic_separable_split hq_mon hq_cop with hdeg0 | hq_irr |
      ⟨q₁, q₂, hq₁_mon, hq₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg0
      have h1mem : (1 - b).map π₁ = 0 := by rw [Polynomial.map_sub, Polynomial.map_one, hb_map, hq1, sub_self]
      have hcoeff : ∀ n : ℕ, ∃ c : Poly1 K, (1 - b).coeff n = a₀ * c := fun n => by
        have hn : ((1 - b).map π₁).coeff n = 0 := by rw [h1mem, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cf hcf using hcoeff
      let W : Poly2 K := ∑ n ∈ (1 - b).support, Polynomial.monomial n (cf n)
      have hdiff : 1 - b = W * Polynomial.C a₀ := by
        refine poly_ext fun n => ?_
        rw [Polynomial.coeff_mul_C]
        have hsum : W.coeff n = ∑ i ∈ (1 - b).support, (Polynomial.monomial i (cf i)).coeff n :=
          map_sum (Polynomial.lcoeff (Poly1 K) n) _ _
        rw [hsum]; simp_rw [Polynomial.coeff_monomial_apply]
        rw [Finset.sum_ite_eq' (1 - b).support n]
        by_cases hn : n ∈ (1 - b).support
        · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcf n]
        · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
      have h1eq : (1 : Poly2 K) = W * Polynomial.C a₀ + b := by linear_combination hdiff
      refine SpecSupportVanishes.of_one_mem ?_
      have h1R : (1 : R) = D.φ (Polynomial.C W) * D.φ (Polynomial.C (Polynomial.C a₀)) +
          D.φ (Polynomial.C b) := by
        have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) h1eq
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_one, Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
      rw [h1R]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.subset_span ⟨1, rfl⟩)
    · have hb_irr : Irreducible (b.map π₁) := hb_map.symm ▸ hq_irr
      have : (Ideal.span {b.map π₁}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hb_irr
      let fK₂ : Field (K₁[X] ⧸ Ideal.span {b.map π₁}) := Ideal.Quotient.field (Ideal.span {b.map π₁})
      have hcK₂ : @CharZero (K₁[X] ⧸ Ideal.span {b.map π₁}) fK₂.toAddMonoidWithOne :=
        @charZero_of_ringHom K₁ (K₁[X] ⧸ Ideal.span {b.map π₁}) _ _ fK₂
          ((Ideal.Quotient.mk (Ideal.span {b.map π₁})).comp Polynomial.C)
      exact @ramified_level0_irred K _ _ K₁ (K₁[X] ⧸ Ideal.span {b.map π₁}) _ fK₂ hcK₂ h a₀
        ha₀_mon ha₀_irr π₁ hπ₁_surj hker₁ b hb_mon hb_irr
        (Ideal.Quotient.mk (Ideal.span {b.map π₁})) Ideal.Quotient.mk_surjective Ideal.mk_ker
        R _ _ D m fs
    · obtain ⟨b₁, hb₁_mon, hb₁_map⟩ := exists_monic_lift_of_surjective π₁ hπ₁_surj hq₁_mon
      obtain ⟨b₂, hb₂_mon, hb₂_map⟩ := exists_monic_lift_of_surjective π₁ hπ₁_surj hq₂_mon
      have hdiff0 : (b - b₁ * b₂).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hb_map, hb₁_map, hb₂_map, hprod, sub_self]
      have hcoeff_d : ∀ n : ℕ, ∃ c : Poly1 K, (b - b₁ * b₂).coeff n = a₀ * c := fun n => by
        have hn : ((b - b₁ * b₂).map π₁).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cfd hcfd using hcoeff_d
      let Wd : Poly2 K := ∑ n ∈ (b - b₁ * b₂).support, Polynomial.monomial n (cfd n)
      have hb_rel : b = Wd * Polynomial.C a₀ + b₁ * b₂ := by
        have h1 : b - b₁ * b₂ = Wd * Polynomial.C a₀ := by
          refine poly_ext fun n => ?_
          rw [Polynomial.coeff_mul_C]
          have hsum : Wd.coeff n = ∑ i ∈ (b - b₁ * b₂).support, (Polynomial.monomial i (cfd i)).coeff n :=
            map_sum (Polynomial.lcoeff (Poly1 K) n) _ _
          rw [hsum]; simp_rw [Polynomial.coeff_monomial_apply]
          rw [Finset.sum_ite_eq' (b - b₁ * b₂).support n]
          by_cases hn : n ∈ (b - b₁ * b₂).support
          · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcfd n]
          · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
        linear_combination h1
      obtain ⟨u, v, huv⟩ := hcop₁₂
      obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ hπ₁_surj u
      obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ hπ₁_surj v
      have hc0 : (1 - (U * b₁ + V * b₂)).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_mul, hU, hV, hb₁_map, hb₂_map, huv, sub_self]
      have hcoeff_c : ∀ n : ℕ, ∃ c : Poly1 K, (1 - (U * b₁ + V * b₂)).coeff n = a₀ * c := fun n => by
        have hn : ((1 - (U * b₁ + V * b₂)).map π₁).coeff n = 0 := by rw [hc0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cfc hcfc using hcoeff_c
      let Wc : Poly2 K := ∑ n ∈ (1 - (U * b₁ + V * b₂)).support, Polynomial.monomial n (cfc n)
      have h1_rel : (1 : Poly2 K) = Wc * Polynomial.C a₀ + U * b₁ + V * b₂ := by
        have h1 : 1 - (U * b₁ + V * b₂) = Wc * Polynomial.C a₀ := by
          refine poly_ext fun n => ?_
          rw [Polynomial.coeff_mul_C]
          have hsum : Wc.coeff n =
              ∑ i ∈ (1 - (U * b₁ + V * b₂)).support, (Polynomial.monomial i (cfc i)).coeff n :=
            map_sum (Polynomial.lcoeff (Poly1 K) n) _ _
          rw [hsum]; simp_rw [Polynomial.coeff_monomial_apply]
          rw [Finset.sum_ite_eq' (1 - (U * b₁ + V * b₂)).support n]
          by_cases hn : n ∈ (1 - (U * b₁ + V * b₂)).support
          · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcfc n]
          · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
        linear_combination h1
      have hcov : (1 : R) ∈
          Ideal.span (Set.range (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
            (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))))) ⊔
          Ideal.span (Set.range ![D.φ (Polynomial.C b₁), D.φ (Polynomial.C b₂)]) := by
        have h1R : (1 : R) = D.φ (Polynomial.C Wc) * D.φ (Polynomial.C (Polynomial.C a₀)) +
            D.φ (Polynomial.C U) * D.φ (Polynomial.C b₁) +
            D.φ (Polynomial.C V) * D.φ (Polynomial.C b₂) := by
          have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) h1_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_one, Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        rw [h1R]
        exact Ideal.add_mem _
          (Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      refine SpecSupportVanishes.of_cover ![D.φ (Polynomial.C b₁), D.φ (Polynomial.C b₂)] hcov fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C b₁)))
          (awayMap (D.φ (Polynomial.C b₁)) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
            (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
        let D' := D.localization_away (D.φ (Polynomial.C b₁))
        have hu1 : IsUnit (D'.φ (Polynomial.C b₁)) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C b₁))
        have hb_D' : D'.φ (Polynomial.C b) =
            D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
            D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hb_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C b₁))),
            (∀ k : Fin (m + 3), (finCons (D'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D'.φ (Polynomial.C b₂)) (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs)))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 3), (awayMap (D.φ (Polynomial.C b₁)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            change D'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_D']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0))
              (p.asIdeal.mul_mem_left _ (h 1))
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            have hmul : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have hsub : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) =
                  D'.φ (Polynomial.C b) - D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) := by
                linear_combination -hb_D'
              rw [hsub]
              exact p.asIdeal.sub_mem (h 1) (p.asIdeal.mul_mem_left _ (h 0))
            exact (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih q₂.natDegree (hdeg ▸ hlt₂) D' b₂ q₂ hb₂_mon hq₂_mon hcop₂ hb₂_map rfl fs)
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C b₂)))
          (awayMap (D.φ (Polynomial.C b₂)) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
            (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
        let D' := D.localization_away (D.φ (Polynomial.C b₂))
        have hu2 : IsUnit (D'.φ (Polynomial.C b₂)) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C b₂))
        have hb_D' : D'.φ (Polynomial.C b) =
            D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
            D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hb_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C b₂))),
            (∀ k : Fin (m + 3), (finCons (D'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D'.φ (Polynomial.C b₁)) (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs)))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 3), (awayMap (D.φ (Polynomial.C b₂)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            change D'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_D']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0))
              (p.asIdeal.mul_mem_right _ (h 1))
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            have hmul : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have hsub : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) =
                  D'.φ (Polynomial.C b) - D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) := by
                linear_combination -hb_D'
              rw [hsub]
              exact p.asIdeal.sub_mem (h 1) (p.asIdeal.mul_mem_left _ (h 0))
            exact (p.isPrime.mem_or_mem hmul).resolve_right fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih q₁.natDegree (hdeg ▸ hlt₁) D' b₁ q₁ hb₁_mon hq₁_mon hcop₁ hb₁_map rfl fs)

/-- **Ramified Level 0:** `V(C (C a₀), C b₀, u, fs…)` vanishes below degree 4 whenever `a₀` is
monic irreducible and `b₀.map π₁ ≠ 0` (for any opaque residue field `K₁ ≅ Poly1 K ⧸ (a₀)`). -/
private lemma specSupportVanishes_ramified_level0 {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {b₀ : Poly2 K} (hb₀ : b₀.map π₁ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 := by
  classical
  obtain ⟨q, N, hq_mon, hq_cop, hq_dvd, hb₀_dvd, _⟩ := exists_sqfreePart (b₀.map π₁) hb₀
  obtain ⟨b, hb_mon, hb_map⟩ := exists_monic_lift_of_surjective π₁ hπ₁_surj hq_mon
  obtain ⟨u, hu⟩ := hq_dvd
  obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ hπ₁_surj u
  have hd1 : (b₀ - b * U).map π₁ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hb_map, hU, hu, sub_self]
  have hc1 : ∀ n : ℕ, ∃ c : Poly1 K, (b₀ - b * U).coeff n = a₀ * c := fun n => by
    have hn : ((b₀ - b * U).map π₁).coeff n = 0 := by rw [hd1, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
    exact hn
  choose c1 hc1 using hc1
  let W1 : Poly2 K := ∑ n ∈ (b₀ - b * U).support, Polynomial.monomial n (c1 n)
  have hb₀_eq : b₀ = W1 * Polynomial.C a₀ + b * U := by
    have h1 : b₀ - b * U = W1 * Polynomial.C a₀ := by
      refine poly_ext fun n => ?_
      rw [Polynomial.coeff_mul_C]
      have hsum : W1.coeff n = ∑ i ∈ (b₀ - b * U).support, (Polynomial.monomial i (c1 i)).coeff n :=
        map_sum (Polynomial.lcoeff (Poly1 K) n) _ _
      rw [hsum]; simp_rw [Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq' (b₀ - b * U).support n]
      by_cases hn : n ∈ (b₀ - b * U).support
      · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hc1 n]
      · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
    linear_combination h1
  obtain ⟨v, hv⟩ := hb₀_dvd
  obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ hπ₁_surj v
  have hd2 : (b ^ N - b₀ * V).map π₁ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hb_map, hV, hv, sub_self]
  have hc2 : ∀ n : ℕ, ∃ c : Poly1 K, (b ^ N - b₀ * V).coeff n = a₀ * c := fun n => by
    have hn : ((b ^ N - b₀ * V).map π₁).coeff n = 0 := by rw [hd2, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
    exact hn
  choose c2 hc2 using hc2
  let W2 : Poly2 K := ∑ n ∈ (b ^ N - b₀ * V).support, Polynomial.monomial n (c2 n)
  have hbN_eq : b ^ N = W2 * Polynomial.C a₀ + b₀ * V := by
    have h1 : b ^ N - b₀ * V = W2 * Polynomial.C a₀ := by
      refine poly_ext fun n => ?_
      rw [Polynomial.coeff_mul_C]
      have hsum : W2.coeff n = ∑ i ∈ (b ^ N - b₀ * V).support, (Polynomial.monomial i (c2 i)).coeff n :=
        map_sum (Polynomial.lcoeff (Poly1 K) n) _ _
      rw [hsum]; simp_rw [Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq' (b ^ N - b₀ * V).support n]
      by_cases hn : n ∈ (b ^ N - b₀ * V).support
      · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hc2 n]
      · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
    linear_combination h1
  have hb₀_R : D.φ (Polynomial.C b₀) =
      D.φ (Polynomial.C W1) * D.φ (Polynomial.C (Polynomial.C a₀)) +
      D.φ (Polynomial.C b) * D.φ (Polynomial.C U) := by
    have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) hb₀_eq
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
  have hbN_R : (D.φ (Polynomial.C b)) ^ N =
      D.φ (Polynomial.C W2) * D.φ (Polynomial.C (Polynomial.C a₀)) +
      D.φ (Polynomial.C b₀) * D.φ (Polynomial.C V) := by
    have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) hbN_eq
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_add, map_mul, map_pow] using h0
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 3), (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 3), (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h k
      refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_ (fun k₂ => h k₂.succ.succ) k₁) k
      change D.φ (Polynomial.C b₀) ∈ p.asIdeal
      rw [hb₀_R]
      exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0)) (p.asIdeal.mul_mem_right _ (h 1))
    · intro h k
      refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_ (fun k₂ => h k₂.succ.succ) k₁) k
      have hpow : (D.φ (Polynomial.C b)) ^ N ∈ p.asIdeal := by
        rw [hbN_R]
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0)) (p.asIdeal.mul_mem_right _ (h 1))
      exact p.isPrime.mem_of_pow_mem N hpow
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (ramified_level0_aux ha₀_mon ha₀_irr π₁ hπ₁_surj hker₁ q.natDegree D b q hb_mon hq_mon hq_cop
      hb_map rfl fs)

private lemma ramified_level1_irred {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have : CharZero F₁ := charZero_of_ringHom (ι₁.comp Polynomial.C)
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hΨ₁_surj : Function.Surjective Ψ₁ := Polynomial.map_surjective Φ₁ hΦ₁_surj
  by_cases hh0 : Ψ₁F h = 0
  · -- `Ψ₁F h = 0` ⇒ `C (C a) ∣ h'` ⇒ `C (C a)` is a unit in `R` ⇒ empty locus!
    have hh1 : Ψ₁ h = 0 := by
      apply Polynomial.map_injective ι₁ (IsFractionRing.injective K₁[X] F₁)
      rw [Polynomial.map_zero]; exact hh0
    have hh'1 : Ψ₁ h.derivative = 0 := by
      change h.derivative.map Φ₁ = 0
      rw [← Polynomial.derivative_map]; change (Ψ₁ h).derivative = 0; rw [hh1, Polynomial.derivative_zero]
    obtain ⟨W, hW⟩ := (dvd_CC_iff_map_eq_zero_of_ker π₁ hker₁ h.derivative).mpr hh'1
    refine SpecSupportVanishes.of_one_mem ?_
    have hh'_R : D.φ h.derivative = D.φ (Polynomial.C (Polynomial.C a)) * D.φ W := by
      have h0 := congrArg D.φ hW; simpa only [map_mul] using h0
    have hin : D.φ h.derivative ∈ Ideal.span (Set.range
        (finCons (D.φ (Polynomial.C (Polynomial.C a)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) := by
      rw [hh'_R]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
    exact Ideal.eq_top_of_isUnit_mem _ hin D.h_deriv_unit ▸ Submodule.mem_top
  · -- `Ψ₁F h ≠ 0`: split `sqfreePart (Ψ₁F h) = d₁ * q₁` relative to `gcd (Ψ₁F ∘ fs)`.
    let J : Ideal F₁[X] := Ideal.span (Set.range fun i => Ψ₁F (fs i))
    obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
    obtain ⟨d₁, q₁, N, hd₁_mon, hq₁_mon, hcop_dq, hcop_qg, hd₁_g, _, hh_dvd⟩ :=
      sqfree_gcd_split hh0 g0
    obtain ⟨bd, pd, hbd_ne, _, _, hpd_map⟩ := exists_clear_denom_poly_monic hd₁_mon
    obtain ⟨bq, pq, hbq_ne, _, _, hpq_map⟩ := exists_clear_denom_poly_monic hq₁_mon
    obtain ⟨D₁, hD₁⟩ := hΨ₁_surj pd
    obtain ⟨Q₁, hQ₁⟩ := hΨ₁_surj pq
    have hbdF : ι₁ bd ≠ 0 := fun h0 =>
      hbd_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
    have hbqF : ι₁ bq ≠ 0 := fun h0 =>
      hbq_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
    have hΨ_D₁ : Ψ₁F D₁ = Polynomial.C (ι₁ bd) * d₁ := by
      change (Ψ₁ D₁).map ι₁ = _; rw [hD₁, hpd_map]
    have hΨ_Q₁ : Ψ₁F Q₁ = Polynomial.C (ι₁ bq) * q₁ := by
      change (Ψ₁ Q₁).map ι₁ = _; rw [hQ₁, hpq_map]
    -- 1. `IsCoprime d₁ q₁`
    have h1_dq : Ψ₁F 1 ∈ Ideal.span (Set.range fun i : Fin 2 => Ψ₁F (![D₁, Q₁] i)) := by
      obtain ⟨u, v, huv⟩ := hcop_dq
      rw [map_one]
      have h1 : (1 : F₁[X]) =
          (Polynomial.C (ι₁ bd)⁻¹ * u) * Ψ₁F (![D₁, Q₁] 0) +
          (Polynomial.C (ι₁ bq)⁻¹ * v) * Ψ₁F (![D₁, Q₁] 1) := by
        change (1 : F₁[X]) =
          (Polynomial.C (ι₁ bd)⁻¹ * u) * Ψ₁F D₁ + (Polynomial.C (ι₁ bq)⁻¹ * v) * Ψ₁F Q₁
        rw [hΨ_D₁, hΨ_Q₁]
        have t1 : Polynomial.C (ι₁ bd)⁻¹ * u * (Polynomial.C (ι₁ bd) * d₁) = u * d₁ := by
          calc _ = Polynomial.C ((ι₁ bd)⁻¹ * ι₁ bd) * (u * d₁) := by rw [map_mul]; ring
            _ = u * d₁ := by rw [inv_mul_cancel₀ hbdF, map_one, one_mul]
        have t2 : Polynomial.C (ι₁ bq)⁻¹ * v * (Polynomial.C (ι₁ bq) * q₁) = v * q₁ := by
          calc _ = Polynomial.C ((ι₁ bq)⁻¹ * ι₁ bq) * (v * q₁) := by rw [map_mul]; ring
            _ = v * q₁ := by rw [inv_mul_cancel₀ hbqF, map_one, one_mul]
        rw [t1, t2, huv]
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨B₁, W₁, U₁, hB₁_ne, hB₁_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ ![D₁, Q₁] 1 h1_dq
    rw [mul_one, Fin.sum_univ_two] at hB₁_eq
    -- 2. `IsCoprime q₁ g0`
    have h1_qg : Ψ₁F 1 ∈ Ideal.span (Set.range fun k : Fin (m + 1) => Ψ₁F (finCons Q₁ fs k)) := by
      obtain ⟨u, v, huv⟩ := hcop_qg
      rw [map_one, ← huv]
      have hQ_mem : u * q₁ ∈ Ideal.span (Set.range fun k : Fin (m + 1) => Ψ₁F (finCons Q₁ fs k)) := by
        have h1 : u * q₁ = (Polynomial.C (ι₁ bq)⁻¹ * u) * Ψ₁F (finCons Q₁ fs 0) := by
          change u * q₁ = (Polynomial.C (ι₁ bq)⁻¹ * u) * Ψ₁F Q₁
          rw [hΨ_Q₁]
          calc u * q₁ = Polynomial.C ((ι₁ bq)⁻¹ * ι₁ bq) * (u * q₁) := by
                rw [inv_mul_cancel₀ hbqF, map_one, one_mul]
            _ = _ := by rw [map_mul]; ring
        rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      have hgJ : g0 ∈ J := by rw [hg0]; exact Ideal.subset_span rfl
      have hJle : J ≤ Ideal.span (Set.range fun k : Fin (m + 1) => Ψ₁F (finCons Q₁ fs k)) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i.succ, rfl⟩
      exact Ideal.add_mem _ hQ_mem (Ideal.mul_mem_left _ _ (hJle hgJ))
    obtain ⟨B₂, W₂, U₂, hB₂_ne, hB₂_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ (finCons Q₁ fs) 1 h1_qg
    rw [mul_one] at hB₂_eq
    -- 3. `d₁ ∣ g0 ∣ Ψ₁F (fs i)`
    have hfs_D₁ : ∀ i : Fin m, ∃ (Bi : Poly2 K) (Wi Vi : Poly3 K), Bi.map π₁ ≠ 0 ∧
        Polynomial.C Bi * fs i = Wi * Polynomial.C (Polynomial.C a) + Vi * D₁ := fun i => by
      have hiJ : Ψ₁F (fs i) ∈ Ideal.span {g0} := by
        change _ ∈ F₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i, rfl⟩
      rw [Ideal.mem_span_singleton] at hiJ
      obtain ⟨w, hw⟩ := hd₁_g.trans hiJ
      have hmem : Ψ₁F (fs i) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F D₁) := by
        have h1 : Ψ₁F (fs i) = (Polynomial.C (ι₁ bd)⁻¹ * w) * Ψ₁F D₁ := by
          rw [hw, hΨ_D₁]
          calc d₁ * w = Polynomial.C ((ι₁ bd)⁻¹ * ι₁ bd) * (d₁ * w) := by
                rw [inv_mul_cancel₀ hbdF, map_one, one_mul]
            _ = _ := by rw [map_mul]; ring
        rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      obtain ⟨Bi, Wi, Ui, hBi_ne, hBi_eq⟩ :=
        exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ (fun _ : Fin 1 => D₁) (fs i) hmem
      refine ⟨Bi, Wi, Ui 0, hBi_ne, ?_⟩; simpa [Fin.sum_univ_one] using hBi_eq
    choose B₃f W₃f V₃f hB₃f_ne hB₃f_eq using hfs_D₁
    let B₃ : Poly2 K := ∏ i : Fin m, B₃f i
    have hB₃_ne : B₃.map π₁ ≠ 0 := by
      rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hB₃f_ne i
    -- 4. `Ψ₁F h ∣ (d₁ * q₁)^N`
    have hDQ_mem : Ψ₁F ((D₁ * Q₁) ^ N) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F h) := by
      rw [map_pow, map_mul, hΨ_D₁, hΨ_Q₁]
      obtain ⟨w, hw⟩ := hh_dvd
      have h1 : (Polynomial.C (ι₁ bd) * d₁ * (Polynomial.C (ι₁ bq) * q₁)) ^ N =
          ((Polynomial.C (ι₁ bd) * Polynomial.C (ι₁ bq)) ^ N * w) * Ψ₁F h := by
        calc _ = (Polynomial.C (ι₁ bd) * Polynomial.C (ι₁ bq)) ^ N * (d₁ * q₁) ^ N := by ring
          _ = (Polynomial.C (ι₁ bd) * Polynomial.C (ι₁ bq)) ^ N * (Ψ₁F h * w) := by rw [hw]
          _ = _ := by ring
      rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨B₄, W₄, U₄, hB₄_ne, hB₄_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ (fun _ : Fin 1 => h) ((D₁ * Q₁) ^ N) hDQ_mem
    rw [Fin.sum_univ_one] at hB₄_eq
    let B : Poly2 K := B₁ * B₂ * B₃ * B₄
    have hB_ne : B.map π₁ ≠ 0 := by
      simp only [B, Polynomial.map_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB₁_ne hB₂_ne) hB₃_ne) hB₄_ne
    refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C B)) ?_ ?_
    · -- Closed stratum `V(C(C a), u, fs, C B)` → Ramified Level 0!
      have hzl0 : ∀ p : PrimeSpectrum R,
          (∀ k : Fin (m + 3), (finCons (D.φ (Polynomial.C (Polynomial.C a)))
            (finCons (D.φ (Polynomial.C B)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) ↔
          (∀ k : Fin (m + 3), (finSnoc (finCons (D.φ (Polynomial.C (Polynomial.C a)))
            (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) (D.φ (Polynomial.C B))) k ∈ p.asIdeal) :=
        fun p => by
        constructor
        · intro h k
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · rw [finSnoc, Fin.snoc_last]; exact h 1
          · rw [finSnoc, Fin.snoc_castSucc]
            refine Fin.cases (h 0) (fun k'' => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k'') k'
        · intro h k
          refine Fin.cases ?_ (fun k₁ => Fin.cases ?_ (fun k₂ => Fin.cases ?_ (fun i => ?_) k₂) k₁) k
          · have h0 := h (0 : Fin (m + 2)).castSucc; rwa [finSnoc, Fin.snoc_castSucc] at h0
          · have hl := h (Fin.last (m + 2)); rwa [finSnoc, Fin.snoc_last] at hl
          · have h1 := h (1 : Fin (m + 2)).castSucc; rwa [finSnoc, Fin.snoc_castSucc] at h1
          · have hi := h i.succ.succ.castSucc; rwa [finSnoc, Fin.snoc_castSucc] at hi
      exact SpecSupportVanishes.of_zeroLocus_eq hzl0
        (specSupportVanishes_ramified_level0 ha_mon ha_irr π₁ hπ₁_surj hker₁ D hB_ne fs)
    · -- Open stratum `D(D.φ (C B))`: cover by `D(D₁)` (empty) and `D(Q₁)` (`V(a, u)` → smooth CI)!
      let D' := D.localization_away (D.φ (Polynomial.C B))
      have hB_unit : IsUnit (D'.φ (Polynomial.C B)) :=
        IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C B))
      have hB_prod : IsUnit (D'.φ (Polynomial.C B₁) * D'.φ (Polynomial.C B₂) *
          D'.φ (Polynomial.C B₃) * D'.φ (Polynomial.C B₄)) := by
        have hmul : D'.φ (Polynomial.C B) = D'.φ (Polynomial.C B₁) * D'.φ (Polynomial.C B₂) *
            D'.φ (Polynomial.C B₃) * D'.φ (Polynomial.C B₄) := by
          dsimp only [B]
          simp only [map_mul]
        rwa [hmul] at hB_unit
      have hB₁₂₃_u := isUnit_of_mul_isUnit_left hB_prod
      have hB₁₂_u := isUnit_of_mul_isUnit_left hB₁₂₃_u
      have hB₁_u := isUnit_of_mul_isUnit_left hB₁₂_u
      have hB₂_u := isUnit_of_mul_isUnit_right hB₁₂_u
      have hB₃_u := isUnit_of_mul_isUnit_right hB₁₂₃_u
      have hB₄_u := isUnit_of_mul_isUnit_right hB_prod
      have hB₃f_u : ∀ i : Fin m, IsUnit (D'.φ (Polynomial.C (B₃f i))) := fun i => by
        have hfac : D'.φ (Polynomial.C B₃) =
            D'.φ (Polynomial.C (B₃f i)) * D'.φ (Polynomial.C (∏ j ∈ Finset.univ.erase i, B₃f j)) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C)
            (Finset.mul_prod_erase Finset.univ B₃f (Finset.mem_univ i)).symm
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        rw [hfac] at hB₃_u
        exact isUnit_of_mul_isUnit_left hB₃_u
      have hB₁_D' : D'.φ (Polynomial.C B₁) =
          D'.φ W₁ * D'.φ (Polynomial.C (Polynomial.C a)) +
            (D'.φ (U₁ 0) * D'.φ D₁ + D'.φ (U₁ 1) * D'.φ Q₁) := by
        have h0 := congrArg D'.φ hB₁_eq
        simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
      have hcov : (1 : Localization.Away (D.φ (Polynomial.C B))) ∈
          Ideal.span (Set.range (awayMap (D.φ (Polynomial.C B)) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a))) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) ⊔
          Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
        have hB₁_in : D'.φ (Polynomial.C B₁) ∈
            Ideal.span (Set.range (awayMap (D.φ (Polynomial.C B)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a))) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) ⊔
            Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
          rw [hB₁_D']
          exact Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.add_mem _
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
        exact Ideal.eq_top_of_isUnit_mem _ hB₁_in hB₁_u ▸ Submodule.mem_top
      refine SpecSupportVanishes.of_cover ![D'.φ D₁, D'.φ Q₁] hcov fun j => ?_
      fin_cases j
      · -- On `D(D'.φ D₁)`: empty locus!
        change SpecSupportVanishes K (Localization.Away (D'.φ D₁))
          (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a)))
              (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4
        let D'' := D'.localization_away (D'.φ D₁)
        have hD₁_u : IsUnit (D''.φ D₁) := IsLocalization.Away.algebraMap_isUnit (D'.φ D₁)
        have hB₂_u'' : IsUnit (D''.φ (Polynomial.C B₂)) := hB₂_u.map (awayMap (D'.φ D₁))
        have hB₄_u'' : IsUnit (D''.φ (Polynomial.C B₄)) := hB₄_u.map (awayMap (D'.φ D₁))
        have hB₄_D'' : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N =
            D''.φ W₄ * D''.φ (Polynomial.C (Polynomial.C a)) + D''.φ (U₄ 0) * D''.φ h := by
          have h0 := congrArg D''.φ hB₄_eq
          simpa only [map_add, map_mul, map_pow] using h0
        have hB₂_D'' : D''.φ (Polynomial.C B₂) =
            D''.φ W₂ * D''.φ (Polynomial.C (Polynomial.C a)) +
            (D''.φ (U₂ 0) * D''.φ Q₁ + ∑ i : Fin m, D''.φ (U₂ i.succ) * D''.φ (fs i)) := by
          have h0 := congrArg D''.φ hB₂_eq
          rw [Fin.sum_univ_succ] at h0
          simpa only [map_add, map_mul, map_sum, finCons, Fin.cons_zero, Fin.cons_succ] using h0
        have hzl_empty : ∀ p : PrimeSpectrum (Localization.Away (D'.φ D₁)),
            (∀ k : Fin 1, (![(1 : Localization.Away (D'.φ D₁))] k) ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a)))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h1 _; exact Ideal.eq_top_of_isUnit_mem p.asIdeal (h1 0) isUnit_one ▸ Submodule.mem_top
          · intro hall _
            have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (hall 1)
            have hmul : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
              rw [hB₄_D'']
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
                (p.asIdeal.mul_mem_left _ hh_in)
            have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₄_u'')
            have hQ₁_in : D''.φ Q₁ ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hD₁_u)
            have hB₂_in : D''.φ (Polynomial.C B₂) ∈ p.asIdeal := by
              rw [hB₂_D'']
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
                (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hQ₁_in)
                  (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hall i.succ.succ)))
            exact Ideal.eq_top_of_isUnit_mem p.asIdeal hB₂_in hB₂_u'' ▸ Submodule.mem_top
        exact SpecSupportVanishes.of_zeroLocus_eq hzl_empty
          (SpecSupportVanishes.of_one_mem (Ideal.subset_span ⟨0, rfl⟩))
      · -- On `D(D'.φ Q₁)`: `V(a, u, fs) = V(a, u)` → cover by `D(a')` → `vanish_y0_u`!
        change SpecSupportVanishes K (Localization.Away (D'.φ Q₁))
          (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a)))
              (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4
        let D'' := D'.localization_away (D'.φ Q₁)
        have hQ₁_u : IsUnit (D''.φ Q₁) := IsLocalization.Away.algebraMap_isUnit (D'.φ Q₁)
        have hB₄_u'' : IsUnit (D''.φ (Polynomial.C B₄)) := hB₄_u.map (awayMap (D'.φ Q₁))
        have hB₃f_u'' : ∀ i : Fin m, IsUnit (D''.φ (Polynomial.C (B₃f i))) :=
          fun i => (hB₃f_u i).map (awayMap (D'.φ Q₁))
        have hB₄_D'' : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N =
            D''.φ W₄ * D''.φ (Polynomial.C (Polynomial.C a)) + D''.φ (U₄ 0) * D''.φ h := by
          have h0 := congrArg D''.φ hB₄_eq
          simpa only [map_add, map_mul, map_pow] using h0
        have hB₃f_D'' : ∀ i : Fin m, D''.φ (Polynomial.C (B₃f i)) * D''.φ (fs i) =
            D''.φ (W₃f i) * D''.φ (Polynomial.C (Polynomial.C a)) + D''.φ (V₃f i) * D''.φ D₁ := fun i => by
          have h0 := congrArg D''.φ (hB₃f_eq i)
          simpa only [map_add, map_mul] using h0
        have hzl : ∀ p : PrimeSpectrum (Localization.Away (D'.φ Q₁)),
            (∀ k : Fin 2, ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a)))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h2 k
            refine Fin.cases (h2 0) (fun k₁ => Fin.cases (h2 1) (fun i => ?_) k₁) k
            have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (h2 1)
            have hmul : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
              rw [hB₄_D'']
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0))
                (p.asIdeal.mul_mem_left _ hh_in)
            have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₄_u'')
            have hD₁_in : D''.φ D₁ ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_right fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hQ₁_u)
            have hfs_mul : D''.φ (Polynomial.C (B₃f i)) * D''.φ (fs i) ∈ p.asIdeal := by
              rw [hB₃f_D'' i]
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0))
                (p.asIdeal.mul_mem_left _ hD₁_in)
            exact (p.isPrime.mem_or_mem hfs_mul).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu (hB₃f_u'' i))
          · intro hall k; fin_cases k
            · exact hall 0
            · exact hall 1
        refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
        have hcov_a' : (1 : Localization.Away (D'.φ Q₁)) ∈
            Ideal.span (Set.range ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen]) ⊔
            Ideal.span (Set.range ![D''.φ (Polynomial.C (Polynomial.C a.derivative))]) := by
          obtain ⟨u, v, huv⟩ := irreducible_isCoprime_derivative ha_irr
          have h1 : D''.φ (Polynomial.C (Polynomial.C u)) * D''.φ (Polynomial.C (Polynomial.C a)) +
              D''.φ (Polynomial.C (Polynomial.C v)) * D''.φ (Polynomial.C (Polynomial.C a.derivative)) = 1 := by
            have h0 := congrArg (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) huv
            simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.C_add, Polynomial.C_mul, map_add, map_mul, map_one] using h0
          rw [← h1]
          exact Submodule.add_mem_sup
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        refine SpecSupportVanishes.of_cover ![D''.φ (Polynomial.C (Polynomial.C a.derivative))]
          hcov_a' fun l => ?_
        fin_cases l
        change SpecSupportVanishes K (Localization.Away (D''.φ (Polynomial.C (Polynomial.C a.derivative))))
          (awayMap (D''.φ (Polynomial.C (Polynomial.C a.derivative))) ∘
            ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen]) 4
        let D''' := D''.localization_away (D''.φ (Polynomial.C (Polynomial.C a.derivative)))
        have ha'_u : IsUnit (D'''.φ (Polynomial.C (Polynomial.C a.derivative))) :=
          IsLocalization.Away.algebraMap_isUnit (D''.φ (Polynomial.C (Polynomial.C a.derivative)))
        have hh_ne : h ≠ 0 := fun h0 => hh0 (by rw [h0, map_zero])
        have ha_prime : Prime (Polynomial.C (Polynomial.C a) : Poly3 K) :=
          prime_C_of_irreducible (prime_C_of_irreducible ha_irr).irreducible
        have ha_ndvd : ¬(Polynomial.C (Polynomial.C a) ∣ h) := fun hd =>
          hh0 (by
            have h1 : Ψ₁ h = 0 := (dvd_CC_iff_map_eq_zero_of_ker π₁ hker₁ h).mp hd
            change (Ψ₁ h).map ι₁ = 0; rw [h1, Polynomial.map_zero])
        have hfun : (awayMap (D''.φ (Polynomial.C (Polynomial.C a.derivative))) ∘
            ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen]) =
            ![D'''.φ (Polynomial.C (Polynomial.C a)), D'''.ψ CyclicAffine3.uGen] := by
          funext i; fin_cases i <;> rfl
        rw [hfun]
        exact D'''.vanish_y0_u ha_mon.ne_zero hh_ne
          (isRelPrime_of_prime_not_dvd ha_prime ha_ndvd) ha'_u

/-- **Ramified Level 1:** `V(C (C a₀), u, fs…)` vanishes below degree 4 for any nonzero `a₀ : Poly1 K`. -/
theorem specSupportVanishes_ramified_level1 {h : Poly3 K}
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 := by
  classical
  obtain ⟨a, N, ha_mon, ha_cop, ha_dvd, ha₀_dvd, hdeg⟩ := exists_sqfreePart a₀ ha₀
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 2), (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2), (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k
      refine Fin.cases ?_ (fun k' => h k'.succ) k
      obtain ⟨w, hw⟩ := ha_dvd
      have heq : D.φ (Polynomial.C (Polynomial.C a₀)) =
          D.φ (Polynomial.C (Polynomial.C a)) * D.φ (Polynomial.C (Polynomial.C w)) := by
        have h0 := congrArg (D.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hw
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.C_mul, map_mul] using h0
      change D.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal
      rw [heq]; exact p.asIdeal.mul_mem_right _ (h 0)
    · intro h k
      refine Fin.cases ?_ (fun k' => h k'.succ) k
      obtain ⟨w, hw⟩ := ha₀_dvd
      have heq : (D.φ (Polynomial.C (Polynomial.C a))) ^ N =
          D.φ (Polynomial.C (Polynomial.C a₀)) * D.φ (Polynomial.C (Polynomial.C w)) := by
        have h0 := congrArg (D.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hw
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.C_pow, Polynomial.C_mul, map_pow, map_mul] using h0
      have hpow : (D.φ (Polynomial.C (Polynomial.C a))) ^ N ∈ p.asIdeal := by
        rw [heq]; exact p.asIdeal.mul_mem_right _ (h 0)
      exact p.isPrime.mem_of_pow_mem N hpow
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  clear ha₀ ha_dvd ha₀_dvd hdeg hzl a₀ N
  induction hd : a.natDegree using Nat.strong_induction_on generalizing R a with
  | ind d ih =>
    rcases monic_separable_split ha_mon ha_cop with hdeg0 | ha_irr |
      ⟨a₁, a₂, ha₁_mon, ha₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha_mon hdeg0
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : D.φ (Polynomial.C (Polynomial.C a)) = 1 := by rw [ha1, map_one, map_one, map_one]
      rw [← h0]; exact Ideal.subset_span ⟨0, rfl⟩
    · have : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha_irr
      let fK₁ : Field (Poly1 K ⧸ Ideal.span {a}) := Ideal.Quotient.field (Ideal.span {a})
      have hcK₁ : @CharZero (Poly1 K ⧸ Ideal.span {a}) fK₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (Poly1 K ⧸ Ideal.span {a}) _ _ fK₁
          ((Ideal.Quotient.mk (Ideal.span {a})).comp Polynomial.C)
      exact @ramified_level1_irred K _ _ (Poly1 K ⧸ Ideal.span {a}) fK₁ hcK₁ h a ha_mon ha_irr
        (Ideal.Quotient.mk (Ideal.span {a})) Ideal.Quotient.mk_surjective Ideal.mk_ker R _ _ D m fs
    · have hcov : (1 : R) ∈
          Ideal.span (Set.range (finCons (D.φ (Polynomial.C (Polynomial.C a)))
            (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) ⊔
          Ideal.span (Set.range ![D.φ (Polynomial.C (Polynomial.C a₁)),
            D.φ (Polynomial.C (Polynomial.C a₂))]) := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        have h1 : D.φ (Polynomial.C (Polynomial.C u)) * D.φ (Polynomial.C (Polynomial.C a₁)) +
            D.φ (Polynomial.C (Polynomial.C v)) * D.φ (Polynomial.C (Polynomial.C a₂)) = 1 := by
          have h0 := congrArg (D.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) huv
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul, map_one] using h0
        rw [← h1]
        exact Ideal.mem_sup_right (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      refine SpecSupportVanishes.of_cover
        ![D.φ (Polynomial.C (Polynomial.C a₁)), D.φ (Polynomial.C (Polynomial.C a₂))] hcov fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₁))))
          (awayMap (D.φ (Polynomial.C (Polynomial.C a₁))) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a)))
              (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4
        let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C a₁)))
        have hu1 : IsUnit (D'.φ (Polynomial.C (Polynomial.C a₁))) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C a₁)))
        have hprod_D' : D'.φ (Polynomial.C (Polynomial.C a)) =
            D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) := by
          have h0 := congrArg (D'.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hprod
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₁)))),
            (∀ k : Fin (m + 2), (finCons (D'.φ (Polynomial.C (Polynomial.C a₂)))
              (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (awayMap (D.φ (Polynomial.C (Polynomial.C a₁))) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a)))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            change D'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod_D']; exact p.asIdeal.mul_mem_left _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            have hm : D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by rw [← hprod_D']; exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_left fun h1 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih a₂.natDegree (hd ▸ hlt₂) D' a₂ ha₂_mon hcop₂ rfl)
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₂))))
          (awayMap (D.φ (Polynomial.C (Polynomial.C a₂))) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a)))
              (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4
        let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C a₂)))
        have hu2 : IsUnit (D'.φ (Polynomial.C (Polynomial.C a₂))) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C a₂)))
        have hprod_D' : D'.φ (Polynomial.C (Polynomial.C a)) =
            D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) := by
          have h0 := congrArg (D'.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hprod
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₂)))),
            (∀ k : Fin (m + 2), (finCons (D'.φ (Polynomial.C (Polynomial.C a₁)))
              (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (awayMap (D.φ (Polynomial.C (Polynomial.C a₂))) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a)))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            change D'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod_D']; exact p.asIdeal.mul_mem_right _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            have hm : D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by rw [← hprod_D']; exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_right fun h2 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih a₁.natDegree (hd ▸ hlt₁) D' a₁ ha₁_mon hcop₁ rfl)

/-! ### Ramified Level 2 (`V(g, u)` for `IsRelPrime h g`) & `specSupportVanishes_ramified` -/

private lemma ramified_level2_strat_closed {h : Poly3 K}
    {S : Type u} [CommRing S] [Algebra K S] (DS : RamifiedPoly3Data K S h)
    (P : Poly2 K) (g : Poly3 K) (c : Poly1 K) (hc : c ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc ![DS.φ (Polynomial.C P), DS.φ g, DS.ψ CyclicAffine3.uGen]
        (DS.φ (Polynomial.C (Polynomial.C c)))) 4 := by
  have hzl : ∀ p : PrimeSpectrum S,
      (∀ k : Fin 4, (finCons (DS.φ (Polynomial.C (Polynomial.C c)))
        (finCons (DS.ψ CyclicAffine3.uGen) (DS.φ ∘ ![Polynomial.C P, g]))) k ∈ p.asIdeal) ↔
      (∀ k : Fin 4, (finSnoc ![DS.φ (Polynomial.C P), DS.φ g, DS.ψ CyclicAffine3.uGen]
        (DS.φ (Polynomial.C (Polynomial.C c)))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k; fin_cases k
      · exact h 2
      · exact h 3
      · exact h 1
      · exact h 0
    · intro h k; fin_cases k
      · exact h 3
      · exact h 2
      · exact h 0
      · exact h 1
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_ramified_level1 DS hc ![Polynomial.C P, g])

private lemma ramified_level2_irred {E₁ : Type u} [Field E₁] [CharZero E₁]
    {h g : Poly3 K} {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K)
    (hp_irr : Irreducible p) (hp_cop : IsCoprime p p.derivative)
    (hc₀ : c₀ ≠ 0) (hPlc : P.leadingCoeff = c₀)
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (hc₀_u : IsUnit (D.φ (Polynomial.C (Polynomial.C c₀))))
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p}) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen] 4 := by
  classical
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective Φ₀ := Polynomial.map_injective ι₀ hι₀_inj
  let π₀ : Poly2 K →+* E₁ := qP.comp Φ₀
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀ (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
  by_cases hh0 : h.map π₀ = 0
  · -- `h.map π₀ = 0` ⇒ `h'.map π₀ = 0` ⇒ `C(C c) * h' = W * C P` ⇒ empty on `D(C(C c))`!
    have hh'0 : h.derivative.map π₀ = 0 := by
      rw [← Polynomial.derivative_map, hh0, Polynomial.derivative_zero]
    have hmem : h.derivative.map π₀ ∈
        Ideal.span (Set.range fun i : Fin 0 => (Fin.elim0 i : Poly3 K).map π₀) := by
      rw [hh'0]; exact Ideal.zero_mem _
    obtain ⟨c, W, _, hc_ne, hEq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP Fin.elim0 h.derivative hmem
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hEq
    refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c)))
      (ramified_level2_strat_closed D P g c hc_ne) ?_
    let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c)))
    have hc_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c))) :=
      IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c)))
    have hch'_D' : D'.φ (Polynomial.C (Polynomial.C c)) * D'.φ h.derivative =
        D'.φ W * D'.φ (Polynomial.C P) := by
      have h0 := congrArg D'.φ hEq; simpa only [map_mul] using h0
    refine SpecSupportVanishes.of_one_mem ?_
    have hin : D'.φ (Polynomial.C (Polynomial.C c)) * D'.φ h.derivative ∈
        Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) := by
      rw [hch'_D']; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    exact Ideal.eq_top_of_isUnit_mem _ hin (hc_u.mul D'.h_deriv_unit) ▸ Submodule.mem_top
  · -- `h.map π₀ ≠ 0`: split `sqfreePart (h.map π₀) = d₁ * q₁` relative to `g.map π₀`.
    obtain ⟨d₁, q₁, N, hd₁_mon, hq₁_mon, hcop_dq, hcop_qg, hd₁_g, _, hh_dvd⟩ :=
      sqfree_gcd_split hh0 (g.map π₀)
    obtain ⟨d₁F, _, hd₁F_map⟩ := exists_monic_lift_of_surjective qP hqP_surj hd₁_mon
    obtain ⟨q₁F, _, hq₁F_map⟩ := exists_monic_lift_of_surjective qP hqP_surj hq₁_mon
    obtain ⟨cD, D₁, hcD_ne, hD₁_map⟩ := exists_clear_denom_poly3_poly1 d₁F
    obtain ⟨cQ, Q₁, hcQ_ne, hQ₁_map⟩ := exists_clear_denom_poly3_poly1 q₁F
    have hcDF : ι₀ cD ≠ 0 := fun h0 => hcD_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
    have hcQF : ι₀ cQ ≠ 0 := fun h0 => hcQ_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
    have hcD_E₁ : qP (Polynomial.C (ι₀ cD)) ≠ 0 := by
      intro h0
      rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at h0
      have hle := Polynomial.natDegree_le_of_dvd h0 (Polynomial.C_ne_zero.mpr hcDF)
      rw [Polynomial.natDegree_C] at hle
      exact not_lt_of_ge hle (natDegree_pos_of_irreducible hp_irr)
    have hcQ_E₁ : qP (Polynomial.C (ι₀ cQ)) ≠ 0 := by
      intro h0
      rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at h0
      have hle := Polynomial.natDegree_le_of_dvd h0 (Polynomial.C_ne_zero.mpr hcQF)
      rw [Polynomial.natDegree_C] at hle
      exact not_lt_of_ge hle (natDegree_pos_of_irreducible hp_irr)
    have hD₁_pi0 : D₁.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cD))) * d₁ := by
      have hc : D₁.map π₀ = (D₁.map Φ₀).map qP := by
        change D₁.map (qP.comp Φ₀) = _; rw [Polynomial.map_map]
      rw [hc, hD₁_map, Polynomial.map_mul, Polynomial.map_C, hd₁F_map]
    have hQ₁_pi0 : Q₁.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁ := by
      have hc : Q₁.map π₀ = (Q₁.map Φ₀).map qP := by
        change Q₁.map (qP.comp Φ₀) = _; rw [Polynomial.map_map]
      rw [hc, hQ₁_map, Polynomial.map_mul, Polynomial.map_C, hq₁F_map]
    -- 1. `IsCoprime d₁ q₁`
    have h1_dq : (1 : Poly3 K).map π₀ ∈ Ideal.span (Set.range fun i : Fin 2 => (![D₁, Q₁] i).map π₀) := by
      obtain ⟨u, v, huv⟩ := hcop_dq
      rw [Polynomial.map_one]
      have h1 : (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * u) * (![D₁, Q₁] 0).map π₀ +
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * (![D₁, Q₁] 1).map π₀ := by
        change (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * u) * D₁.map π₀ +
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * Q₁.map π₀
        rw [hD₁_pi0, hQ₁_pi0]
        have t1 : Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cD))) * d₁) = u * d₁ := by
          calc _ = Polynomial.C ((qP (Polynomial.C (ι₀ cD)))⁻¹ * qP (Polynomial.C (ι₀ cD))) *
                (u * d₁) := by rw [map_mul]; ring
            _ = u * d₁ := by rw [inv_mul_cancel₀ hcD_E₁, map_one, one_mul]
        have t2 : Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) = v * q₁ := by
          calc _ = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) *
                (v * q₁) := by rw [map_mul]; ring
            _ = v * q₁ := by rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        rw [t1, t2, huv]
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨c₁, W₁, U₁, hc₁_ne, hc₁_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![D₁, Q₁] 1 h1_dq
    rw [mul_one, Fin.sum_univ_two] at hc₁_eq
    -- 2. `IsCoprime q₁ (g.map π₀)`
    have h1_qg : (1 : Poly3 K).map π₀ ∈ Ideal.span (Set.range fun i : Fin 2 => (![Q₁, g] i).map π₀) := by
      obtain ⟨u, v, huv⟩ := hcop_qg
      rw [Polynomial.map_one]
      have h1 : (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * (![Q₁, g] 0).map π₀ +
          v * (![Q₁, g] 1).map π₀ := by
        change (1 : E₁[X]) =
          (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ + v * g.map π₀
        rw [hQ₁_pi0]
        have t1 : Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) = u * q₁ := by
          calc _ = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) *
                (u * q₁) := by rw [map_mul]; ring
            _ = u * q₁ := by rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        rw [t1, huv]
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨c₂, W₂, U₂, hc₂_ne, hc₂_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![Q₁, g] 1 h1_qg
    rw [mul_one, Fin.sum_univ_two] at hc₂_eq
    -- 3. `d₁ ∣ g.map π₀`
    have hg_D₁ : g.map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => D₁.map π₀) := by
      obtain ⟨w, hw⟩ := hd₁_g
      have h1 : g.map π₀ = (Polynomial.C (qP (Polynomial.C (ι₀ cD)))⁻¹ * w) * D₁.map π₀ := by
        rw [hw, hD₁_pi0]
        calc d₁ * w = Polynomial.C ((qP (Polynomial.C (ι₀ cD)))⁻¹ * qP (Polynomial.C (ι₀ cD))) *
              (d₁ * w) := by rw [inv_mul_cancel₀ hcD_E₁, map_one, one_mul]
          _ = _ := by rw [map_mul]; ring
      rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨c₃, W₃, U₃, hc₃_ne, hc₃_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => D₁) g hg_D₁
    rw [Fin.sum_univ_one] at hc₃_eq
    -- 4. `h.map π₀ ∣ (d₁ * q₁)^N`
    have hDQ_mem : ((D₁ * Q₁) ^ N).map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => h.map π₀) := by
      rw [Polynomial.map_pow, Polynomial.map_mul, hD₁_pi0, hQ₁_pi0]
      obtain ⟨w, hw⟩ := hh_dvd
      have h1 : (Polynomial.C (qP (Polynomial.C (ι₀ cD))) * d₁ *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁)) ^ N =
          ((Polynomial.C (qP (Polynomial.C (ι₀ cD))) * Polynomial.C (qP (Polynomial.C (ι₀ cQ)))) ^ N * w) *
            h.map π₀ := by
        calc _ = (Polynomial.C (qP (Polynomial.C (ι₀ cD))) *
                Polynomial.C (qP (Polynomial.C (ι₀ cQ)))) ^ N * (d₁ * q₁) ^ N := by ring
          _ = (Polynomial.C (qP (Polynomial.C (ι₀ cD))) *
                Polynomial.C (qP (Polynomial.C (ι₀ cQ)))) ^ N * (h.map π₀ * w) := by rw [hw]
          _ = _ := by ring
      rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨c₄, W₄, U₄, hc₄_ne, hc₄_eq⟩ :=
      exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => h) ((D₁ * Q₁) ^ N) hDQ_mem
    rw [Fin.sum_univ_one] at hc₄_eq
    -- 5. `IsCoprime p p.derivative` ⇒ `C c₅ = U₅ * P + V₅ * P.derivative`
    have h_P'_clear : ∃ (c₅ : Poly1 K) (U₅ V₅ : Poly2 K), c₅ ≠ 0 ∧
        Polynomial.C c₅ = U₅ * P + V₅ * P.derivative := by
      obtain ⟨u, v, huv⟩ := hp_cop
      obtain ⟨cu, U, hcu, hU⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * u)
      obtain ⟨cv, V, hcv, hV⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * v)
      refine ⟨cu * cv, Polynomial.C cv * U, Polynomial.C cu * V, mul_ne_zero hcu hcv, ?_⟩
      apply hΦ₀_inj
      change (Polynomial.C (cu * cv)).map ι₀ = (Polynomial.C cv * U * P + Polynomial.C cu * V * P.derivative).map ι₀
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
        hU, hV, hPmap, ← Polynomial.derivative_map, hPmap, Polynomial.derivative_C_mul]
      symm
      calc Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ c₀)⁻¹ * u)) *
              (Polynomial.C (ι₀ c₀) * p) +
            Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ c₀)⁻¹ * v)) *
              (Polynomial.C (ι₀ c₀) * p.derivative)
          = Polynomial.C (ι₀ (cu * cv)) *
              (Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ c₀) * (u * p + v * p.derivative)) := by
            rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
        _ = Polynomial.C (ι₀ (cu * cv)) := by
            rw [inv_mul_cancel₀ hc₀F, map_one, one_mul, huv, mul_one]
    obtain ⟨c₅, U₅, V₅, hc₅_ne, hc₅_eq⟩ := h_P'_clear
    let c_all : Poly1 K := c₁ * c₂ * c₃ * c₄ * c₅
    have hc_all_ne : c_all ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁_ne hc₂_ne) hc₃_ne) hc₄_ne) hc₅_ne
    refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c_all)))
      (ramified_level2_strat_closed D P g c_all hc_all_ne) ?_
    let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hc_all_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c_all))) :=
      IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hprod_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₁)) *
        D'.φ (Polynomial.C (Polynomial.C c₂)) * D'.φ (Polynomial.C (Polynomial.C c₃)) *
        D'.φ (Polynomial.C (Polynomial.C c₄)) * D'.φ (Polynomial.C (Polynomial.C c₅))) := by
      have hmul : D'.φ (Polynomial.C (Polynomial.C c_all)) =
          D'.φ (Polynomial.C (Polynomial.C c₁)) * D'.φ (Polynomial.C (Polynomial.C c₂)) *
          D'.φ (Polynomial.C (Polynomial.C c₃)) * D'.φ (Polynomial.C (Polynomial.C c₄)) *
          D'.φ (Polynomial.C (Polynomial.C c₅)) := by
        dsimp only [c_all]; simp only [map_mul]
      rwa [hmul] at hc_all_u
    have h1234 := isUnit_of_mul_isUnit_left hprod_u
    have h123 := isUnit_of_mul_isUnit_left h1234
    have h12 := isUnit_of_mul_isUnit_left h123
    have hc₁_u := isUnit_of_mul_isUnit_left h12
    have hc₂_u := isUnit_of_mul_isUnit_right h12
    have hc₃_u := isUnit_of_mul_isUnit_right h123
    have hc₄_u := isUnit_of_mul_isUnit_right h1234
    have hc₅_u := isUnit_of_mul_isUnit_right hprod_u
    have hc₀_u' : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₀))) :=
      hc₀_u.map (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))))
    have hc₁_D' : D'.φ (Polynomial.C (Polynomial.C c₁)) =
        D'.φ W₁ * D'.φ (Polynomial.C P) + (D'.φ (U₁ 0) * D'.φ D₁ + D'.φ (U₁ 1) * D'.φ Q₁) := by
      have h0 := congrArg D'.φ hc₁_eq
      simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
    have hcov : (1 : Localization.Away (D.φ (Polynomial.C (Polynomial.C c_all)))) ∈
        Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) ⊔
        Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
      have hc₁_in : D'.φ (Polynomial.C (Polynomial.C c₁)) ∈
          Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) ⊔
          Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
        rw [hc₁_D']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.add_mem _
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
      exact Ideal.eq_top_of_isUnit_mem _ hc₁_in hc₁_u ▸ Submodule.mem_top
    refine SpecSupportVanishes.of_cover ![D'.φ D₁, D'.φ Q₁] hcov fun j => ?_
    fin_cases j
    · -- On `D(D'.φ D₁)`: empty locus!
      change SpecSupportVanishes K (Localization.Away (D'.φ D₁))
        (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
      let D'' := D'.localization_away (D'.φ D₁)
      have hD₁_u : IsUnit (D''.φ D₁) := IsLocalization.Away.algebraMap_isUnit (D'.φ D₁)
      have hc₂_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₂))) := hc₂_u.map (awayMap (D'.φ D₁))
      have hc₄_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₄))) := hc₄_u.map (awayMap (D'.φ D₁))
      have hc₄_D'' : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N =
          D''.φ W₄ * D''.φ (Polynomial.C P) + D''.φ (U₄ 0) * D''.φ h := by
        have h0 := congrArg D''.φ hc₄_eq
        simpa only [map_add, map_mul, map_pow] using h0
      have hc₂_D'' : D''.φ (Polynomial.C (Polynomial.C c₂)) =
          D''.φ W₂ * D''.φ (Polynomial.C P) + (D''.φ (U₂ 0) * D''.φ Q₁ + D''.φ (U₂ 1) * D''.φ g) := by
        have h0 := congrArg D''.φ hc₂_eq
        simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
      have hzl_empty : ∀ p : PrimeSpectrum (Localization.Away (D'.φ D₁)),
          (∀ k : Fin 1, (![(1 : Localization.Away (D'.φ D₁))] k) ∈ p.asIdeal) ↔
          (∀ k : Fin 3, (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h1 _; exact Ideal.eq_top_of_isUnit_mem p.asIdeal (h1 0) isUnit_one ▸ Submodule.mem_top
        · intro h3 _
          have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (h3 2)
          have hmul : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
            rw [hc₄_D'']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
              (p.asIdeal.mul_mem_left _ hh_in)
          have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₄_u'')
          have hQ₁_in : D''.φ Q₁ ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hD₁_u)
          have hc₂_in : D''.φ (Polynomial.C (Polynomial.C c₂)) ∈ p.asIdeal := by
            rw [hc₂_D'']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
              (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hQ₁_in)
                (p.asIdeal.mul_mem_left _ (h3 1)))
          exact Ideal.eq_top_of_isUnit_mem p.asIdeal hc₂_in hc₂_u'' ▸ Submodule.mem_top
      exact SpecSupportVanishes.of_zeroLocus_eq hzl_empty
        (SpecSupportVanishes.of_one_mem (Ideal.subset_span ⟨0, rfl⟩))
    · -- On `D(D'.φ Q₁)`: `V(C P, g, u) = V(C P.primPart, u)` → cover by `D(C P')` → `vanish_y1_u`!
      change SpecSupportVanishes K (Localization.Away (D'.φ Q₁))
        (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
      let D'' := D'.localization_away (D'.φ Q₁)
      have hQ₁_u : IsUnit (D''.φ Q₁) := IsLocalization.Away.algebraMap_isUnit (D'.φ Q₁)
      have hc₀_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₀))) := hc₀_u'.map (awayMap (D'.φ Q₁))
      have hc₃_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₃))) := hc₃_u.map (awayMap (D'.φ Q₁))
      have hc₄_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₄))) := hc₄_u.map (awayMap (D'.φ Q₁))
      have hc₅_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₅))) := hc₅_u.map (awayMap (D'.φ Q₁))
      have hP_ne : P ≠ 0 := fun h0 => hc₀ (by rw [← hPlc, h0, Polynomial.leadingCoeff_zero])
      have hcont_dvd : P.content ∣ c₀ := hPlc ▸ Polynomial.content_dvd_coeff P.natDegree
      have hcont_u : IsUnit (D''.φ (Polynomial.C (Polynomial.C P.content))) := by
        obtain ⟨w, hw⟩ := hcont_dvd
        have h1 : D''.φ (Polynomial.C (Polynomial.C c₀)) =
            D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C (Polynomial.C w)) := by
          have h0 := congrArg (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hw
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        rw [h1] at hc₀_u''
        exact isUnit_of_mul_isUnit_left hc₀_u''
      have hP_fact : D''.φ (Polynomial.C P) =
          D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C P.primPart) := by
        have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) (Polynomial.eq_C_content_mul_primPart P)
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.C_mul, map_mul] using h0
      have hc₃_D'' : D''.φ (Polynomial.C (Polynomial.C c₃)) * D''.φ g =
          D''.φ W₃ * D''.φ (Polynomial.C P) + D''.φ (U₃ 0) * D''.φ D₁ := by
        have h0 := congrArg D''.φ hc₃_eq; simpa only [map_add, map_mul] using h0
      have hc₄_D'' : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N =
          D''.φ W₄ * D''.φ (Polynomial.C P) + D''.φ (U₄ 0) * D''.φ h := by
        have h0 := congrArg D''.φ hc₄_eq; simpa only [map_add, map_mul, map_pow] using h0
      have hzl : ∀ p : PrimeSpectrum (Localization.Away (D'.φ Q₁)),
          (∀ k : Fin 2, ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
          (∀ k : Fin 3, (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h2 k
          have hP_in : D''.φ (Polynomial.C P) ∈ p.asIdeal := by
            rw [hP_fact]; exact p.asIdeal.mul_mem_left _ (h2 0)
          fin_cases k
          · exact hP_in
          · have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (h2 1)
            have hmul : D''.φ (Polynomial.C (Polynomial.C c₄)) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
              rw [hc₄_D'']
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hP_in)
                (p.asIdeal.mul_mem_left _ hh_in)
            have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₄_u'')
            have hD₁_in : D''.φ D₁ ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_right fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hQ₁_u)
            have hg_mul : D''.φ (Polynomial.C (Polynomial.C c₃)) * D''.φ g ∈ p.asIdeal := by
              rw [hc₃_D'']
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hP_in)
                (p.asIdeal.mul_mem_left _ hD₁_in)
            exact (p.isPrime.mem_or_mem hg_mul).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₃_u'')
          · exact h2 1
        · intro h3 k; fin_cases k
          · have hm : D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C P.primPart) ∈
                p.asIdeal := by rw [← hP_fact]; exact h3 0
            exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hcont_u)
          · exact h3 2
      refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
      have hP'_fact : P.derivative = Polynomial.C P.content * P.primPart.derivative := by
        conv_lhs => rw [Polynomial.eq_C_content_mul_primPart P]
        rw [Polynomial.derivative_C_mul]
      have hcov_P' : (1 : Localization.Away (D'.φ Q₁)) ∈
          Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) ⊔
          Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart.derivative)]) := by
        have hc₅_D'' : D''.φ (Polynomial.C (Polynomial.C c₅)) =
            (D''.φ (Polynomial.C U₅) * D''.φ (Polynomial.C (Polynomial.C P.content))) *
              D''.φ (Polynomial.C P.primPart) +
            (D''.φ (Polynomial.C V₅) * D''.φ (Polynomial.C (Polynomial.C P.content))) *
              D''.φ (Polynomial.C P.primPart.derivative) := by
          have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) hc₅_eq
          have h1 : D''.φ (Polynomial.C (Polynomial.C c₅)) =
              D''.φ (Polynomial.C U₅) * D''.φ (Polynomial.C P) +
              D''.φ (Polynomial.C V₅) * D''.φ (Polynomial.C P.derivative) := by
            simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
          have h2 : D''.φ (Polynomial.C P.derivative) =
              D''.φ (Polynomial.C (Polynomial.C P.content)) * D''.φ (Polynomial.C P.primPart.derivative) := by
            have h0' := congrArg (D''.φ.toRingHom.comp Polynomial.C) hP'_fact
            simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.C_mul, map_mul] using h0'
          rw [h1, hP_fact, h2]; ring
        have hc₅_in : D''.φ (Polynomial.C (Polynomial.C c₅)) ∈
            Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) ⊔
            Ideal.span (Set.range ![D''.φ (Polynomial.C P.primPart.derivative)]) := by
          rw [hc₅_D'']
          exact Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
        exact Ideal.eq_top_of_isUnit_mem _ hc₅_in hc₅_u'' ▸ Submodule.mem_top
      refine SpecSupportVanishes.of_cover ![D''.φ (Polynomial.C P.primPart.derivative)]
        hcov_P' fun l => ?_
      fin_cases l
      change SpecSupportVanishes K (Localization.Away (D''.φ (Polynomial.C P.primPart.derivative)))
        (awayMap (D''.φ (Polynomial.C P.primPart.derivative)) ∘
          ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) 4
      let D''' := D''.localization_away (D''.φ (Polynomial.C P.primPart.derivative))
      have hP'_u : IsUnit (D'''.φ (Polynomial.C P.primPart.derivative)) :=
        IsLocalization.Away.algebraMap_isUnit (D''.φ (Polynomial.C P.primPart.derivative))
      have hPprim_ne : P.primPart ≠ 0 := (Polynomial.isPrimitive_primPart P).ne_zero
      have hPprim_irr : Irreducible P.primPart := by
        have _ : IsFractionRing K[X] F₀ :=
          inferInstanceAs (IsFractionRing (Poly1 K) (FractionRing (Poly1 K)))
        rw [(Polynomial.isPrimitive_primPart P).irreducible_iff_irreducible_map_fraction_map (K := F₀)]
        have hcont_ne : P.content ≠ 0 := fun h0 => hc₀ (zero_dvd_iff.mp (h0 ▸ hcont_dvd))
        have hcontF : ι₀ P.content ≠ 0 := fun h0 => hcont_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
        have hmap_eq : P.primPart.map ι₀ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by
          have h1 : Polynomial.C (ι₀ P.content) * P.primPart.map ι₀ = Polynomial.C (ι₀ c₀) * p := by
            rw [← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart P, hPmap]
          calc P.primPart.map ι₀ = Polynomial.C (ι₀ P.content)⁻¹ *
                (Polynomial.C (ι₀ P.content) * P.primPart.map ι₀) := by
                rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcontF, map_one, one_mul]
            _ = Polynomial.C (ι₀ P.content)⁻¹ * (Polynomial.C (ι₀ c₀) * p) := by rw [h1]
            _ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by rw [Polynomial.C_mul, mul_assoc]
        rw [hmap_eq]
        have huC : IsUnit (Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀)) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hcontF) hc₀F))
        exact (associated_unit_mul_left p _ huC).symm.irreducible hp_irr
      have hPprim_prime : Prime (Polynomial.C P.primPart : Poly3 K) :=
        prime_C_of_irreducible hPprim_irr
      have hh_ne : h ≠ 0 := fun h0 => hh0 (by rw [h0, Polynomial.map_zero])
      have hPprim_ndvd : ¬(Polynomial.C P.primPart ∣ h) := fun ⟨w, hw⟩ => by
        have hcont_ne : P.content ≠ 0 := fun h0 => hc₀ (zero_dvd_iff.mp (h0 ▸ hcont_dvd))
        have hcontF : ι₀ P.content ≠ 0 := fun h0 => hcont_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
        have hpi0_prim : π₀ P.primPart = 0 := by
          have h1 : P.primPart.map ι₀ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by
            have h2 : Polynomial.C (ι₀ P.content) * P.primPart.map ι₀ = Polynomial.C (ι₀ c₀) * p := by
              rw [← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart P, hPmap]
            calc P.primPart.map ι₀ = Polynomial.C (ι₀ P.content)⁻¹ *
                  (Polynomial.C (ι₀ P.content) * P.primPart.map ι₀) := by
                  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcontF, map_one, one_mul]
              _ = Polynomial.C (ι₀ P.content)⁻¹ * (Polynomial.C (ι₀ c₀) * p) := by rw [h2]
              _ = Polynomial.C ((ι₀ P.content)⁻¹ * ι₀ c₀) * p := by rw [Polynomial.C_mul, mul_assoc]
          change qP (P.primPart.map ι₀) = 0
          rw [h1, map_mul]
          have hp0 : qP p = 0 := by rw [← RingHom.mem_ker, hker_qP]; exact Ideal.subset_span rfl
          rw [hp0, mul_zero]
        exact hh0 (by rw [hw, Polynomial.map_mul, Polynomial.map_C, hpi0_prim, map_zero, zero_mul])
      have hfun : (awayMap (D''.φ (Polynomial.C P.primPart.derivative)) ∘
          ![D''.φ (Polynomial.C P.primPart), D''.ψ CyclicAffine3.uGen]) =
          ![D'''.φ (Polynomial.C P.primPart), D'''.ψ CyclicAffine3.uGen] := by
        funext i; fin_cases i <;> rfl
      rw [hfun]
      exact D'''.vanish_y1_u hPprim_ne hh_ne
        (isRelPrime_of_prime_not_dvd hPprim_prime hPprim_ndvd) hP'_u

private lemma ramified_level2_aux {h g : Poly3 K} :
    let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
    ∀ (d : ℕ) {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
      (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K),
      p.Monic → IsCoprime p p.derivative → p.natDegree = d →
      c₀ ≠ 0 → P.leadingCoeff = c₀ → P.map ι₀ = Polynomial.C (ι₀ c₀) * p →
      IsUnit (D.φ (Polynomial.C (Polynomial.C c₀))) →
      SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen] 4 := by
  classical
  dsimp only
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective Φ₀ := Polynomial.map_injective ι₀ hι₀_inj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro R _ _ D p P c₀ hp_mon hp_cop hdeg hc₀ hPlc hPmap hc₀_u
    rcases monic_separable_split hp_mon hp_cop with hdeg0 | hp_irr |
      ⟨p₁, p₂, hp₁_mon, hp₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hdeg0
      have hPeq : P = Polynomial.C c₀ := by
        apply hΦ₀_inj
        change P.map ι₀ = (Polynomial.C c₀).map ι₀
        rw [hPmap, hp1, mul_one, Polynomial.map_C]
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : D.φ (Polynomial.C (Polynomial.C c₀)) ∈
          Ideal.span (Set.range ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) := by
        rw [← hPeq]; exact Ideal.subset_span ⟨0, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ h0 hc₀_u ▸ Submodule.mem_top
    · have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irr
      let fE₁ : Field (F₀[X] ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
      have hcE₁ : @CharZero (F₀[X] ⧸ Ideal.span {p}) fE₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (F₀[X] ⧸ Ideal.span {p}) _ _ fE₁
          ((Ideal.Quotient.mk (Ideal.span {p})).comp (Polynomial.C.comp (ι₀.comp Polynomial.C)))
      exact @ramified_level2_irred K _ _ (F₀[X] ⧸ Ideal.span {p}) fE₁ hcE₁ h g R _ _ D p P c₀
        hp_irr hp_cop hc₀ hPlc hPmap hc₀_u
        (Ideal.Quotient.mk (Ideal.span {p})) Ideal.Quotient.mk_surjective Ideal.mk_ker
    · obtain ⟨c₁, P₁, hc₁_ne, hP₁_lc, _, hP₁_map⟩ := exists_clear_denom_poly_monic hp₁_mon
      obtain ⟨c₂, P₂, hc₂_ne, hP₂_lc, _, hP₂_map⟩ := exists_clear_denom_poly_monic hp₂_mon
      have hc₁F : ι₀ c₁ ≠ 0 := fun h0 => hc₁_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hc₂F : ι₀ c₂ ≠ 0 := fun h0 => hc₂_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hP_rel : Polynomial.C c₀ * (P₁ * P₂) = Polynomial.C (c₁ * c₂) * P := by
        apply hΦ₀_inj
        change (Polynomial.C c₀ * (P₁ * P₂)).map ι₀ = (Polynomial.C (c₁ * c₂) * P).map ι₀
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_C, hP₁_map, hP₂_map, hPmap, hprod, map_mul, Polynomial.C_mul]; ring
      have hcop_clear : ∃ (c₃ : Poly1 K) (U₃ V₃ : Poly2 K), c₃ ≠ 0 ∧
          Polynomial.C c₃ = U₃ * P₁ + V₃ * P₂ := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        obtain ⟨cu, U, hcu, hU⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₁)⁻¹ * u)
        obtain ⟨cv, V, hcv, hV⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₂)⁻¹ * v)
        refine ⟨cu * cv, Polynomial.C cv * U, Polynomial.C cu * V, mul_ne_zero hcu hcv, ?_⟩
        apply hΦ₀_inj
        change (Polynomial.C (cu * cv)).map ι₀ = (Polynomial.C cv * U * P₁ + Polynomial.C cu * V * P₂).map ι₀
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
          hU, hV, hP₁_map, hP₂_map]
        have h1 : Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ c₁)⁻¹ * u)) *
            (Polynomial.C (ι₀ c₁) * p₁) = Polynomial.C (ι₀ (cu * cv)) * (u * p₁) := by
          calc _ = Polynomial.C (ι₀ (cu * cv)) * (Polynomial.C ((ι₀ c₁)⁻¹ * ι₀ c₁) * (u * p₁)) := by
                rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
            _ = Polynomial.C (ι₀ (cu * cv)) * (u * p₁) := by
                rw [inv_mul_cancel₀ hc₁F, map_one, one_mul]
        have h2 : Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ c₂)⁻¹ * v)) *
            (Polynomial.C (ι₀ c₂) * p₂) = Polynomial.C (ι₀ (cu * cv)) * (v * p₂) := by
          calc _ = Polynomial.C (ι₀ (cu * cv)) * (Polynomial.C ((ι₀ c₂)⁻¹ * ι₀ c₂) * (v * p₂)) := by
                rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
            _ = Polynomial.C (ι₀ (cu * cv)) * (v * p₂) := by
                rw [inv_mul_cancel₀ hc₂F, map_one, one_mul]
        rw [h1, h2, ← mul_add, huv, mul_one]
      obtain ⟨c₃, U₃, V₃, hc₃_ne, hc₃_eq⟩ := hcop_clear
      let c_all : Poly1 K := c₁ * c₂ * c₃
      have hc_all_ne : c_all ≠ 0 := mul_ne_zero (mul_ne_zero hc₁_ne hc₂_ne) hc₃_ne
      refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c_all)))
        (ramified_level2_strat_closed D P g c_all hc_all_ne) ?_
      let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c_all)))
      have hc_all_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c_all))) :=
        IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c_all)))
      have hprod_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₁)) *
          D'.φ (Polynomial.C (Polynomial.C c₂)) * D'.φ (Polynomial.C (Polynomial.C c₃))) := by
        have hmul : D'.φ (Polynomial.C (Polynomial.C c_all)) =
            D'.φ (Polynomial.C (Polynomial.C c₁)) * D'.φ (Polynomial.C (Polynomial.C c₂)) *
            D'.φ (Polynomial.C (Polynomial.C c₃)) := by
          dsimp only [c_all]; simp only [map_mul]
        rwa [hmul] at hc_all_u
      have hc₁₂_u := isUnit_of_mul_isUnit_left hprod_u
      have hc₁_u := isUnit_of_mul_isUnit_left hc₁₂_u
      have hc₂_u := isUnit_of_mul_isUnit_right hc₁₂_u
      have hc₃_u := isUnit_of_mul_isUnit_right hprod_u
      have hc₀_u' : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₀))) :=
        hc₀_u.map (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))))
      have hcov : (1 : Localization.Away (D.φ (Polynomial.C (Polynomial.C c_all)))) ∈
          Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) ⊔
          Ideal.span (Set.range ![D'.φ (Polynomial.C P₁), D'.φ (Polynomial.C P₂)]) := by
        have hc₃_D' : D'.φ (Polynomial.C (Polynomial.C c₃)) =
            D'.φ (Polynomial.C U₃) * D'.φ (Polynomial.C P₁) +
            D'.φ (Polynomial.C V₃) * D'.φ (Polynomial.C P₂) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hc₃_eq
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        have hc₃_in : D'.φ (Polynomial.C (Polynomial.C c₃)) ∈
            Ideal.span (Set.range ![D'.φ (Polynomial.C P₁), D'.φ (Polynomial.C P₂)]) := by
          rw [hc₃_D']
          exact Ideal.add_mem _
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
        exact Ideal.mem_sup_right (Ideal.eq_top_of_isUnit_mem _ hc₃_in hc₃_u ▸ Submodule.mem_top)
      refine SpecSupportVanishes.of_cover ![D'.φ (Polynomial.C P₁), D'.φ (Polynomial.C P₂)] hcov
        fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (D'.φ (Polynomial.C P₁)))
          (awayMap (D'.φ (Polynomial.C P₁)) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
        let D'' := D'.localization_away (D'.φ (Polynomial.C P₁))
        have hP₁_u : IsUnit (D''.φ (Polynomial.C P₁)) :=
          IsLocalization.Away.algebraMap_isUnit (D'.φ (Polynomial.C P₁))
        have hc₀_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (D'.φ (Polynomial.C P₁)))
        have hc₁₂_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              D''.φ (Polynomial.C (Polynomial.C c₁)) * D''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (D'.φ (Polynomial.C P₁)))).mul
            (hc₂_u.map (awayMap (D'.φ (Polynomial.C P₁))))
        have hrel_D'' : D''.φ (Polynomial.C (Polynomial.C c₀)) *
            (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) =
            D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) := by
          have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) hP_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (D'.φ (Polynomial.C P₁))),
            (∀ k : Fin 3, ![D''.φ (Polynomial.C P₂), D''.φ g, D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (D'.φ (Polynomial.C P₁)) ∘
              awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_D'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_left _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_D'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₁_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih p₂.natDegree (hdeg ▸ hlt₂) D'' p₂ P₂ c₂ hp₂_mon hcop₂ rfl hc₂_ne hP₂_lc hP₂_map
            (hc₂_u.map (awayMap (D'.φ (Polynomial.C P₁)))))
      · change SpecSupportVanishes K (Localization.Away (D'.φ (Polynomial.C P₂)))
          (awayMap (D'.φ (Polynomial.C P₂)) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
        let D'' := D'.localization_away (D'.φ (Polynomial.C P₂))
        have hP₂_u : IsUnit (D''.φ (Polynomial.C P₂)) :=
          IsLocalization.Away.algebraMap_isUnit (D'.φ (Polynomial.C P₂))
        have hc₀_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (D'.φ (Polynomial.C P₂)))
        have hc₁₂_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              D''.φ (Polynomial.C (Polynomial.C c₁)) * D''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (D'.φ (Polynomial.C P₂)))).mul
            (hc₂_u.map (awayMap (D'.φ (Polynomial.C P₂))))
        have hrel_D'' : D''.φ (Polynomial.C (Polynomial.C c₀)) *
            (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) =
            D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) := by
          have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) hP_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (D'.φ (Polynomial.C P₂))),
            (∀ k : Fin 3, ![D''.φ (Polynomial.C P₁), D''.φ g, D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (D'.φ (Polynomial.C P₂)) ∘
              awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_D'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_D'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_right fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₂_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih p₁.natDegree (hdeg ▸ hlt₁) D'' p₁ P₁ c₁ hp₁_mon hcop₁ rfl hc₁_ne hP₁_lc hP₁_map
            (hc₁_u.map (awayMap (D'.φ (Polynomial.C P₂)))))

/-- **Ramified Level 2 (`V(g, u)`):** on any localization `R` of `R_2`, if `IsRelPrime h g` then
supported cohomology along `V(g, u)` vanishes locally below degree 4. -/
theorem specSupportVanishes_ramified_vgu {h g : Poly3 K} (hhg : IsRelPrime h g)
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h) :
    SpecSupportVanishes K R ![D.φ g, D.ψ CyclicAffine3.uGen] 4 := by
  classical
  obtain ⟨u, v, r₃, hr₃_ne, huv⟩ := bezout_elim_ufd hhg
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  have : CharZero F₀ := charZero_of_ringHom (ι₀.comp Polynomial.C)
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective (Polynomial.mapRingHom ι₀) :=
    Polynomial.map_injective ι₀ hι₀_inj
  have hr₃F_ne : r₃.map ι₀ ≠ 0 := fun h0 => hr₃_ne (hΦ₀_inj (by simpa using h0))
  obtain ⟨p, N, hp_mon, hp_cop, hp_dvd, hr₃_dvd, _⟩ := exists_sqfreePart (r₃.map ι₀) hr₃F_ne
  obtain ⟨c₀, P, hc₀_ne, hPlc, _, hPmap⟩ := exists_clear_denom_poly_monic hp_mon
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀_ne (hι₀_inj (by simpa using h0))
  obtain ⟨q₂, hq₂⟩ := hr₃_dvd
  obtain ⟨c₂, Q₂, hc₂_ne, hQ₂⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀) ^ N * q₂)
  have hPN_in_r₃ : Polynomial.C c₂ * P ^ N = Q₂ * r₃ := by
    apply hΦ₀_inj
    change (Polynomial.C c₂ * P ^ N).map ι₀ = (Q₂ * r₃).map ι₀
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hQ₂, hPmap,
      mul_pow, hq₂]; ring
  let c_all : Poly1 K := c₀ * c₂
  have hc_all_ne : c_all ≠ 0 := mul_ne_zero hc₀_ne hc₂_ne
  refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c_all))) ?_ ?_
  · have hzl : ∀ p : PrimeSpectrum R,
        (∀ k : Fin 3, (finCons (D.φ (Polynomial.C (Polynomial.C c_all)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ ![g]))) k ∈ p.asIdeal) ↔
        (∀ k : Fin 3, (finSnoc ![D.φ g, D.ψ CyclicAffine3.uGen]
          (D.φ (Polynomial.C (Polynomial.C c_all)))) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h k; fin_cases k
        · exact h 2
        · exact h 1
        · exact h 0
      · intro h k; fin_cases k
        · exact h 2
        · exact h 1
        · exact h 0
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_ramified_level1 D hc_all_ne ![g])
  · let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hc_all_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c_all))) :=
      IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hprod_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₀)) *
        D'.φ (Polynomial.C (Polynomial.C c₂))) := by
      have hmul : D'.φ (Polynomial.C (Polynomial.C c_all)) =
          D'.φ (Polynomial.C (Polynomial.C c₀)) * D'.φ (Polynomial.C (Polynomial.C c₂)) := by
        dsimp only [c_all]; simp only [map_mul]
      rwa [hmul] at hc_all_u
    have hc₀_u := isUnit_of_mul_isUnit_left hprod_u
    have hc₂_u := isUnit_of_mul_isUnit_right hprod_u
    have hr₃_eq : D'.φ (Polynomial.C r₃) = D'.φ u * D'.φ h + D'.φ v * D'.φ g := by
      have h0 := congrArg D'.φ huv.symm; simpa only [map_add, map_mul] using h0
    have hPN_eq : D'.φ (Polynomial.C (Polynomial.C c₂)) * (D'.φ (Polynomial.C P)) ^ N =
        D'.φ (Polynomial.C Q₂) * D'.φ (Polynomial.C r₃) := by
      have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hPN_in_r₃
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow] using h0
    have hzl : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C (Polynomial.C c_all)))),
        (∀ k : Fin 3, ![D'.φ (Polynomial.C P), D'.φ g, D'.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
        (∀ k : Fin 2, (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h3 k; fin_cases k
        · exact h3 1
        · exact h3 2
      · intro h2 k; fin_cases k
        · have hh_in : D'.φ h ∈ p.asIdeal := D'.h_mem_of_u_mem (h2 1)
          have hr₃_in : D'.φ (Polynomial.C r₃) ∈ p.asIdeal := by
            rw [hr₃_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hh_in)
              (p.asIdeal.mul_mem_left _ (h2 0))
          have hm : D'.φ (Polynomial.C (Polynomial.C c₂)) * (D'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal := by
            rw [hPN_eq]; exact p.asIdeal.mul_mem_left _ hr₃_in
          have hpow : (D'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₂_u)
          exact p.isPrime.mem_of_pow_mem N hpow
        · exact h2 0
        · exact h2 1
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (ramified_level2_aux p.natDegree D' p P c₀ hp_mon hp_cop rfl hc₀_ne hPlc hPmap hc₀_u)

/-- **Part 2 (Ramified Chart Codim-2 Purity on `R_2 = Localization.Away (ofBase h.derivative)`):**
for any `h f g : Poly3 K` with `IsRelPrime f g` and `IsRelPrime h g`, supported cohomology along
`V(ofBase (h * f), ofBase g)` on `Spec R_2` vanishes locally below degree 4! -/
theorem specSupportVanishes_ramified {h f g : Poly3 K}
    (hfg : IsRelPrime f g) (hhg : IsRelPrime h g) :
    let R₂ := Localization.Away (CyclicAffine3.ofBase (h := h) h.derivative)
    SpecSupportVanishes K R₂
      ![awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase (h * f)),
        awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase g)] 4 := by
  dsimp only
  let C := CyclicAffine3 K h
  let h' : C := CyclicAffine3.ofBase h.derivative
  let R₂ := Localization.Away h'
  let D₂ := RamifiedPoly3Data.ofR2 h
  refine SpecSupportVanishes.of_strat (awayMap h' CyclicAffine3.uGen) ?_ ?_
  · -- Closed stratum `V(h*f, g, u) = V(g, u)` → `specSupportVanishes_ramified_vgu`!
    have hzl : ∀ p : PrimeSpectrum R₂,
        (∀ k : Fin 2, ![D₂.φ g, D₂.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
        (∀ k : Fin 3, (finSnoc ![awayMap h' (CyclicAffine3.ofBase (h * f)),
          awayMap h' (CyclicAffine3.ofBase g)] (awayMap h' CyclicAffine3.uGen)) k ∈ p.asIdeal) :=
      fun p => by
      constructor
      · intro h2 k; fin_cases k
        · change D₂.φ (h * f) ∈ p.asIdeal
          rw [map_mul]
          exact p.asIdeal.mul_mem_right _ (D₂.h_mem_of_u_mem (h2 1))
        · exact h2 0
        · exact h2 1
      · intro h3 k; fin_cases k
        · exact h3 1
        · exact h3 2
    exact SpecSupportVanishes.of_zeroLocus_eq hzl (specSupportVanishes_ramified_vgu hhg D₂)
  · -- Open stratum `D(u)` on `R₂`: isomorphic to `D(h')` on `R_u` → Part 1 (`specSupportVanishes_etale3`)!
    let R_u := Localization.Away (CyclicAffine3.uGen (K := K) (h := h))
    let S₁ := Localization.Away (algebraMap C R_u h')
    let S₂ := Localization.Away (algebraMap C R₂ (CyclicAffine3.uGen (K := K) (h := h)))
    have hloc1' : IsLocalization.Away (h' * CyclicAffine3.uGen) S₁ :=
      IsLocalization.Away.mul (S := R_u) S₁ CyclicAffine3.uGen h'
    have hloc1 : IsLocalization.Away (CyclicAffine3.uGen * h') S₁ := by rwa [mul_comm] at hloc1'
    have hloc2 : IsLocalization.Away (CyclicAffine3.uGen * h') S₂ :=
      IsLocalization.Away.mul (S := R₂) S₂ h' CyclicAffine3.uGen
    let eC : S₁ ≃ₐ[C] S₂ :=
      IsLocalization.algEquiv (Submonoid.powers (CyclicAffine3.uGen * h')) S₁ S₂
    let eK : S₁ ≃ₐ[K] S₂ :=
      { toRingEquiv := eC.toRingEquiv
        commutes' := fun c => by
          change eC (algebraMap K S₁ c) = algebraMap K S₂ c
          rw [IsScalarTower.algebraMap_apply K C S₁, IsScalarTower.algebraMap_apply K C S₂]
          exact eC.commutes _ }
    let Eu := (CyclicAffine3.etaleDataRu h).localization_away (algebraMap C R_u h')
    have hu_S₁ : IsUnit (algebraMap R_u S₁ (algebraMap C R_u CyclicAffine3.uGen)) :=
      (IsLocalization.Away.algebraMap_isUnit (CyclicAffine3.uGen (K := K) (h := h))).map _
    have hh_S₁ : IsUnit (Eu.φ h) := by
      have hcube : -(Eu.φ h) = (algebraMap R_u S₁ (algebraMap C R_u CyclicAffine3.uGen)) ^ 3 := by
        change -(algebraMap R_u S₁ (algebraMap C R_u (CyclicAffine3.ofBase h))) = _
        rw [← map_pow, ← map_pow, CyclicAffine3.uGen_cube, map_neg, map_neg]
      have hneg : IsUnit (-(Eu.φ h)) := hcube ▸ hu_S₁.pow 3
      simpa using hneg.mul isUnit_one.neg
    have hS₁_van : SpecSupportVanishes K S₁ ![Eu.φ (h * f), Eu.φ g] 4 := by
      have hzl : ∀ p : PrimeSpectrum S₁,
          (∀ k : Fin 2, ![Eu.φ f, Eu.φ g] k ∈ p.asIdeal) ↔
          (∀ k : Fin 2, ![Eu.φ (h * f), Eu.φ g] k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h2 k; fin_cases k
          · change Eu.φ (h * f) ∈ p.asIdeal; rw [map_mul]; exact p.asIdeal.mul_mem_left _ (h2 0)
          · exact h2 1
        · intro h2 k; fin_cases k
          · have hm : Eu.φ h * Eu.φ f ∈ p.asIdeal := by rw [← map_mul]; exact h2 0
            exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hh_S₁)
          · exact h2 1
      exact SpecSupportVanishes.of_zeroLocus_eq hzl (specSupportVanishes_etale3 Eu hfg)
    have htrans := SpecSupportVanishes.algEquiv eK hS₁_van
    have hcomp : (⇑eK ∘ ![Eu.φ (h * f), Eu.φ g]) =
        (awayMap (awayMap h' CyclicAffine3.uGen) ∘
          ![awayMap h' (CyclicAffine3.ofBase (h * f)), awayMap h' (CyclicAffine3.ofBase g)]) := by
      funext k
      have hmap : ∀ q : Poly3 K, eK (Eu.φ q) =
          awayMap (awayMap h' CyclicAffine3.uGen) (awayMap h' (CyclicAffine3.ofBase q)) := fun q => by
        change eC (algebraMap R_u S₁ (algebraMap C R_u (CyclicAffine3.ofBase q))) =
          algebraMap R₂ S₂ (algebraMap C R₂ (CyclicAffine3.ofBase q))
        rw [← IsScalarTower.algebraMap_apply C R_u S₁, ← IsScalarTower.algebraMap_apply C R₂ S₂]
        exact eC.commutes (CyclicAffine3.ofBase q)
      fin_cases k
      · exact hmap (h * f)
      · exact hmap g
    rwa [hcomp] at htrans

/-! ### Coordinate Permutations & Smooth Affine Triple Cover Theorem -/

/-- Variable permutation on `Poly3 K` induced by `σ : Fin 3 ≃ Fin 3`. -/
def poly3Perm (σ : Fin 3 ≃ Fin 3) : Poly3 K ≃ₐ[K] Poly3 K :=
  ((mvPoly3Equiv K).symm.trans (MvPolynomial.renameEquiv K σ)).trans (mvPoly3Equiv K)

/-- `K`-algebra isomorphism `CyclicAffine3 K h ≃ₐ[K] CyclicAffine3 K (poly3Perm σ h)`. -/
def cyclicAffine3Perm (σ : Fin 3 ≃ Fin 3) (h : Poly3 K) :
    CyclicAffine3 K h ≃ₐ[K] CyclicAffine3 K (poly3Perm σ h) where
  toFun x := ⟨poly3Perm σ x.p0, poly3Perm σ x.p1, poly3Perm σ x.p2⟩
  invFun y := ⟨(poly3Perm σ).symm y.p0, (poly3Perm σ).symm y.p1, (poly3Perm σ).symm y.p2⟩
  left_inv x := by apply CyclicAffine3.ext <;> exact (poly3Perm σ).symm_apply_apply _
  right_inv y := by apply CyclicAffine3.ext <;> exact (poly3Perm σ).apply_symm_apply _
  map_mul' x y := by
    apply CyclicAffine3.ext <;>
      simp [CyclicAffine3.mul_p0, CyclicAffine3.mul_p1, CyclicAffine3.mul_p2, map_sub, map_add, map_mul]
  map_add' x y := by apply CyclicAffine3.ext <;> simp
  commutes' c := by
    apply CyclicAffine3.ext
    · exact (poly3Perm σ).commutes c
    · exact map_zero (poly3Perm σ)
    · exact map_zero (poly3Perm σ)

omit [CharZero K] in
lemma isRelPrime_algEquiv {R A B : Type u} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {a b : A} (hab : IsRelPrime a b) :
    IsRelPrime (e a) (e b) := by
  intro d hda hdb
  have hda' : e.symm d ∣ a := by
    obtain ⟨q, hq⟩ := hda
    exact ⟨e.symm q, by rw [← map_mul, ← hq, e.symm_apply_apply]⟩
  have hdb' : e.symm d ∣ b := by
    obtain ⟨q, hq⟩ := hdb
    exact ⟨e.symm q, by rw [← map_mul, ← hq, e.symm_apply_apply]⟩
  have hu := (hab hda' hdb').map e.toRingHom
  change IsUnit (e (e.symm d)) at hu
  rwa [e.apply_symm_apply] at hu

omit [CharZero K] in
lemma poly3Perm_pderiv2_swap (r : Fin 3) (h : MvPolynomial (Fin 3) K) :
    (poly3Perm (Equiv.swap r 2) (mvPoly3Equiv K h)).derivative =
      poly3Perm (Equiv.swap r 2) (mvPoly3Equiv K (MvPolynomial.pderiv r h)) := by
  rw [← poly3PDeriv_two_eq]
  change mvPoly3Equiv K (MvPolynomial.pderiv 2
      ((mvPoly3Equiv K).symm (mvPoly3Equiv K (MvPolynomial.rename (Equiv.swap r 2)
        ((mvPoly3Equiv K).symm (mvPoly3Equiv K h)))))) =
    mvPoly3Equiv K (MvPolynomial.rename (Equiv.swap r 2)
      ((mvPoly3Equiv K).symm (mvPoly3Equiv K (MvPolynomial.pderiv r h))))
  simp only [AlgEquiv.symm_apply_apply]
  congr 1
  have hren := MvPolynomial.pderiv_rename (Equiv.swap r 2).injective r h
  rwa [Equiv.swap_apply_left] at hren

/-- Ramified chart purity on `D(∂_r h)` for any coordinate `r : Fin 3` via `Equiv.swap r 2`. -/
private lemma specSupportVanishes_ramified_coord (r : Fin 3)
    {h f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) (hhg : IsRelPrime h g) :
    let h3 := mvPoly3Equiv K h
    let dr : CyclicAffine3 K h3 := CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv r h))
    SpecSupportVanishes K (Localization.Away dr)
      (awayMap dr ∘ ![CyclicAffine3.ofBase (h3 * mvPoly3Equiv K f),
        CyclicAffine3.ofBase (mvPoly3Equiv K g)]) 4 := by
  dsimp only
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap r 2
  let h3 := mvPoly3Equiv K h
  let f3 := mvPoly3Equiv K f
  let g3 := mvPoly3Equiv K g
  let dr : CyclicAffine3 K h3 := CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv r h))
  let h' : Poly3 K := poly3Perm σ h3
  let f' : Poly3 K := poly3Perm σ f3
  let g' : Poly3 K := poly3Perm σ g3
  let d2 : CyclicAffine3 K h' := CyclicAffine3.ofBase h'.derivative
  let eC : CyclicAffine3 K h' ≃ₐ[K] CyclicAffine3 K h3 := (cyclicAffine3Perm σ h3).symm
  have heC_d2 : eC d2 = dr := by
    apply CyclicAffine3.ext
    · change (poly3Perm σ).symm h'.derivative = mvPoly3Equiv K (MvPolynomial.pderiv r h)
      rw [show h'.derivative = poly3Perm σ (mvPoly3Equiv K (MvPolynomial.pderiv r h)) from
        poly3Perm_pderiv2_swap r h, (poly3Perm σ).symm_apply_apply]
    · simp [eC, cyclicAffine3Perm, d2, dr]
    · simp [eC, cyclicAffine3Perm, d2, dr]
  have heC_ofBase : ∀ q : Poly3 K, eC (CyclicAffine3.ofBase (poly3Perm σ q)) =
      CyclicAffine3.ofBase q := fun q => by
    apply CyclicAffine3.ext
    · exact (poly3Perm σ).symm_apply_apply q
    · simp [eC, cyclicAffine3Perm]
    · simp [eC, cyclicAffine3Perm]
  have hto_u : IsUnit ((awayMap dr).comp eC.toRingHom d2) := by
    change IsUnit (awayMap dr (eC d2))
    rw [heC_d2]; exact IsLocalization.Away.algebraMap_isUnit dr
  have hinv_u : IsUnit ((awayMap d2).comp eC.symm.toRingHom dr) := by
    change IsUnit (awayMap d2 (eC.symm dr))
    rw [← heC_d2, eC.symm_apply_apply]; exact IsLocalization.Away.algebraMap_isUnit d2
  let toLoc : Localization.Away d2 →+* Localization.Away dr :=
    IsLocalization.Away.lift d2 hto_u
  let invLoc : Localization.Away dr →+* Localization.Away d2 :=
    IsLocalization.Away.lift dr hinv_u
  have hleft : ∀ z : Localization.Away d2, invLoc (toLoc z) = z := fun z => by
    have hcomp : invLoc.comp toLoc = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d2)
      ext x
      change invLoc (toLoc (awayMap d2 x)) = awayMap d2 x
      have h1 : toLoc (awayMap d2 x) = awayMap dr (eC x) :=
        IsLocalization.Away.lift_eq d2 hto_u x
      have h2 : invLoc (awayMap dr (eC x)) = awayMap d2 (eC.symm (eC x)) :=
        IsLocalization.Away.lift_eq dr hinv_u (eC x)
      rw [h1, h2, eC.symm_apply_apply]
    exact RingHom.congr_fun hcomp z
  have hright : ∀ z : Localization.Away dr, toLoc (invLoc z) = z := fun z => by
    have hcomp : toLoc.comp invLoc = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers dr)
      ext x
      change toLoc (invLoc (awayMap dr x)) = awayMap dr x
      have h1 : invLoc (awayMap dr x) = awayMap d2 (eC.symm x) :=
        IsLocalization.Away.lift_eq dr hinv_u x
      have h2 : toLoc (awayMap d2 (eC.symm x)) = awayMap dr (eC (eC.symm x)) :=
        IsLocalization.Away.lift_eq d2 hto_u (eC.symm x)
      rw [h1, h2, eC.apply_symm_apply]
    exact RingHom.congr_fun hcomp z
  let eLoc : Localization.Away d2 ≃ₐ[K] Localization.Away dr :=
    { toFun := toLoc
      invFun := invLoc
      left_inv := hleft
      right_inv := hright
      map_mul' := toLoc.map_mul
      map_add' := toLoc.map_add
      commutes' := fun c => by
        dsimp only [toLoc]
        change IsLocalization.Away.lift d2 hto_u
            (algebraMap (CyclicAffine3 K h') (Localization.Away d2)
              (algebraMap K (CyclicAffine3 K h') c)) =
          awayMap dr (algebraMap K (CyclicAffine3 K h3) c)
        rw [IsLocalization.Away.lift_eq d2 hto_u]
        change awayMap dr (eC (algebraMap K (CyclicAffine3 K h') c)) = _
        rw [eC.commutes c] }
  have hfg' : IsRelPrime f' g' :=
    isRelPrime_algEquiv (poly3Perm σ) (isRelPrime_algEquiv (mvPoly3Equiv K) hfg)
  have hhg' : IsRelPrime h' g' :=
    isRelPrime_algEquiv (poly3Perm σ) (isRelPrime_algEquiv (mvPoly3Equiv K) hhg)
  have hvan := SpecSupportVanishes.algEquiv eLoc (specSupportVanishes_ramified hfg' hhg')
  have hcomp : (⇑eLoc ∘ ![awayMap d2 (CyclicAffine3.ofBase (h' * f')),
      awayMap d2 (CyclicAffine3.ofBase g')]) =
      (awayMap dr ∘ ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) := by
    funext k
    fin_cases k
    · change IsLocalization.Away.lift d2 hto_u
          (algebraMap (CyclicAffine3 K h') (Localization.Away d2)
            (CyclicAffine3.ofBase (poly3Perm σ h3 * poly3Perm σ f3))) =
        awayMap dr (CyclicAffine3.ofBase (h3 * f3))
      rw [← map_mul (poly3Perm σ), IsLocalization.Away.lift_eq d2 hto_u]
      change awayMap dr (eC (CyclicAffine3.ofBase (poly3Perm σ (h3 * f3)))) = _
      rw [heC_ofBase]
    · change IsLocalization.Away.lift d2 hto_u
          (algebraMap (CyclicAffine3 K h') (Localization.Away d2)
            (CyclicAffine3.ofBase (poly3Perm σ g3))) =
        awayMap dr (CyclicAffine3.ofBase g3)
      rw [IsLocalization.Away.lift_eq d2 hto_u]
      change awayMap dr (eC (CyclicAffine3.ofBase (poly3Perm σ g3))) = _
      rw [heC_ofBase]
  rwa [hcomp] at hvan

/-- **Smooth Affine Triple Cover Codimension-2 Purity:** on `CyclicAffine3 K (mvPoly3Equiv K h)`,
if `1 ∈ Ideal.span {u, ∂₀ h, ∂₁ h, ∂₂ h}` and `IsRelPrime f g`, `IsRelPrime h g`, then supported
cohomology along `V(ofBase (h * f), ofBase g)` vanishes locally below degree 4! -/
theorem specSupportVanishes_cyclicAffine3_of_smooth
    {h f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) (hhg : IsRelPrime h g)
    (hsmooth : (1 : CyclicAffine3 K (mvPoly3Equiv K h)) ∈
      Ideal.span (Set.range
        ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K h),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 h)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 h)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 h))])) :
    let h3 := mvPoly3Equiv K h
    SpecSupportVanishes K (CyclicAffine3 K h3)
      ![CyclicAffine3.ofBase (mvPoly3Equiv K (h * f)),
        CyclicAffine3.ofBase (mvPoly3Equiv K g)] 4 := by
  dsimp only
  let h3 := mvPoly3Equiv K h
  let f3 := mvPoly3Equiv K f
  let g3 := mvPoly3Equiv K g
  let C := CyclicAffine3 K h3
  let aCov : Fin 4 → C :=
    ![CyclicAffine3.uGen,
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 h)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 h)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 h))]
  have hcov : (1 : C) ∈
      Ideal.span (Set.range ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) ⊔
      Ideal.span (Set.range aCov) := Ideal.mem_sup_right hsmooth
  have hhf : mvPoly3Equiv K (h * f) = h3 * f3 := map_mul (mvPoly3Equiv K) h f
  rw [hhf]
  refine SpecSupportVanishes.of_cover aCov hcov fun j => ?_
  fin_cases j
  · -- `j = 0`: Étale open `D(uGen)` → Part 1 (`specSupportVanishes_etale3`)!
    change SpecSupportVanishes K (Localization.Away (CyclicAffine3.uGen (K := K) (h := h3)))
      (awayMap CyclicAffine3.uGen ∘ ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) 4
    let Eu := CyclicAffine3.etaleDataRu h3
    have hu_u : IsUnit (awayMap (CyclicAffine3.uGen (K := K) (h := h3)) CyclicAffine3.uGen) :=
      IsLocalization.Away.algebraMap_isUnit CyclicAffine3.uGen
    have hh_u : IsUnit (Eu.φ h3) := by
      have hcube : -(Eu.φ h3) = (awayMap CyclicAffine3.uGen CyclicAffine3.uGen) ^ 3 := by
        change -(awayMap _ (CyclicAffine3.ofBase h3)) = _
        rw [← map_pow, CyclicAffine3.uGen_cube, map_neg]
      have hneg : IsUnit (-(Eu.φ h3)) := hcube ▸ hu_u.pow 3
      simpa using hneg.mul isUnit_one.neg
    have hzl : ∀ p : PrimeSpectrum (Localization.Away (CyclicAffine3.uGen (K := K) (h := h3))),
        (∀ k : Fin 2, ![Eu.φ f3, Eu.φ g3] k ∈ p.asIdeal) ↔
        (∀ k : Fin 2, (awayMap CyclicAffine3.uGen ∘
          ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h2 k; fin_cases k
        · change Eu.φ (h3 * f3) ∈ p.asIdeal; rw [map_mul]; exact p.asIdeal.mul_mem_left _ (h2 0)
        · exact h2 1
      · intro h2 k; fin_cases k
        · have hm : Eu.φ h3 * Eu.φ f3 ∈ p.asIdeal := by rw [← map_mul]; exact h2 0
          exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hh_u)
        · exact h2 1
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_etale3 Eu (isRelPrime_algEquiv (mvPoly3Equiv K) hfg))
  · exact specSupportVanishes_ramified_coord 0 hfg hhg
  · exact specSupportVanishes_ramified_coord 1 hfg hhg
  · exact specSupportVanishes_ramified_coord 2 hfg hhg

end RamifiedLevelsFull

/-! ## Section 3: Part 3 — Global Codimension-2 Purity on Any Smooth Cyclic Triple Cover `T_H` -/

section GlobalThreefold

variable {K : Type u} [Field K]

/-- Canonical ring isomorphism `K ≃+* CyclicGradRing.grade K H 0` for any homogeneous sextic
`H : MvPolynomial (Fin 4) K`, matching `FptNormContactMap.tkZeroEquiv` definitionally. -/
def cyclicZeroEquiv (K : Type u) [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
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
            exact hm (Finsupp.ext fun i =>
              if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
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

/-- Structure morphism `sTH : Proj (CyclicGradRing.grade K H) ⟶ Spec K` for any homogeneous sextic
`H : MvPolynomial (Fin 4) K`, matching `FptNormContactMap.sTK`. -/
def sTH {K : Type u} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    Proj (CyclicGradRing.grade K H) ⟶ Spec (CommRingCat.of K) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  Proj.toSpecZero (CyclicGradRing.grade K H) ≫
    Spec.map (CommRingCat.ofHom (cyclicZeroEquiv K hH).toRingHom)

/-- Exact agreement `sTH genericH_isHomogeneous = sTK`. -/
theorem sTH_genericH_eq_sTK :
    sTH FptNormContactMap.genericH_isHomogeneous = FptNormContactMap.sTK := by
  unfold sTH FptNormContactMap.sTK
  congr 1

/-! ### Dehomogenization, Homogenization, `IsRelPrime.dehomog`, and Euler Smoothness -/

/-- Dehomogenization `K[X₀, X₁, X₂, X₃] →ₐ[K] K[Y₀, Y₁, Y₂]` setting `X_k ↦ 1` and
`X_{k.succAbove j} ↦ Y_j`. -/
def dehomog (k : Fin 4) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval (Fin.insertNth k (1 : MvPolynomial (Fin 3) K) (fun j : Fin 3 => MvPolynomial.X j))

@[simp] lemma dehomog_X_self (k : Fin 4) : dehomog (K := K) k (MvPolynomial.X k) = 1 := by
  simp [dehomog]

@[simp] lemma dehomog_X_succAbove (k : Fin 4) (j : Fin 3) :
    dehomog (K := K) k (MvPolynomial.X (k.succAbove j)) = MvPolynomial.X j := by
  simp [dehomog]

/-- Degree-`d` homogenization of `p : MvPolynomial (Fin 3) K` with respect to variable `k : Fin 4`. -/
def homog (k : Fin 4) (d : ℕ) (p : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 4) K :=
  ∑ m ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove)
      (p.coeff m)

lemma fins_sum_mapDomain_succAbove (k : Fin 4) (m : Fin 3 →₀ ℕ) :
    (m.mapDomain k.succAbove).sum (fun _ e => e) = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

private lemma mapDomain_succAbove_apply (k : Fin 4) (m : Fin 3 →₀ ℕ) (j : Fin 3) :
    m.mapDomain k.succAbove (k.succAbove j) = m j :=
  Finsupp.mapDomain_apply' Set.univ m (fun _ _ => trivial) Fin.succAbove_right_injective.injOn trivial

lemma exp_split_succAbove (k : Fin 4) (n : Fin 4 →₀ ℕ) :
    Finsupp.single k (n k) + (n.comapDomain k.succAbove (Fin.succAbove_right_injective.injOn)).mapDomain
      k.succAbove = n := by
  ext i
  rw [Finsupp.add_apply, Finsupp.single_apply]
  refine Fin.succAboveCases k ?_ (fun j => ?_) i
  · simp only [↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range _ k
      (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k j hj), add_zero]
  · simp only [(Fin.succAbove_ne k j).symm, ↓reduceIte, zero_add,
      mapDomain_succAbove_apply, Finsupp.comapDomain_apply]

lemma fins_sum_eq_add_succAbove (k : Fin 4) (n : Fin 4 →₀ ℕ) :
    n.sum (fun _ e => e) = n k + ∑ j : Fin 3, n (k.succAbove j) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succAbove _ k]

lemma homog_isHomogeneous (k : Fin 4) {d : ℕ} {p : MvPolynomial (Fin 3) K}
    (hd : p.totalDegree ≤ d) : (homog k d p).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  intro n hn
  rw [MvPolynomial.coeff_monomial] at hn
  split_ifs at hn with hnm
  · subst hnm
    have hle : m.sum (fun _ e => e) ≤ d :=
      (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hm).trans hd
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  · exact (hn rfl).elim

lemma dehomog_monomial_succAbove (k : Fin 4) (e : ℕ) (m : Fin 3 →₀ ℕ) (c : K) :
    dehomog k (MvPolynomial.monomial (Finsupp.single k e + m.mapDomain k.succAbove) c) =
      MvPolynomial.monomial m c := by
  let f : Fin 4 → MvPolynomial (Fin 3) K :=
    Fin.insertNth k (1 : MvPolynomial (Fin 3) K) (fun j : Fin 3 => MvPolynomial.X j)
  rw [dehomog, MvPolynomial.aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  have h1 : (Finsupp.single k e).prod (fun x n => f x ^ n) = 1 := by
    rw [Finsupp.prod_single_index (h := fun x n => f x ^ n) (pow_zero (f k))]
    dsimp only [f]
    rw [Fin.insertNth_apply_same, one_pow]
  have h2 : (m.mapDomain k.succAbove).prod (fun x n => f x ^ n) =
      m.prod (fun j n => (MvPolynomial.X j : MvPolynomial (Fin 3) K) ^ n) := by
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [Fin.insertNth_apply_succAbove]
  change (MvPolynomial.C c) * ((Finsupp.single k e).prod (fun x n => f x ^ n) *
    (m.mapDomain k.succAbove).prod (fun x n => f x ^ n)) = _
  rw [h1, one_mul, h2, MvPolynomial.monomial_eq]

lemma dehomog_homog (k : Fin 4) {d : ℕ} {p : MvPolynomial (Fin 3) K} :
    dehomog k (homog k d p) = p := by
  classical
  unfold homog
  rw [map_sum]
  have hterm : ∀ m ∈ p.support,
      dehomog k (MvPolynomial.monomial (Finsupp.single k (d - m.sum fun _ e => e) +
        m.mapDomain k.succAbove) (p.coeff m)) = MvPolynomial.monomial m (p.coeff m) :=
    fun m _ => dehomog_monomial_succAbove k _ m (p.coeff m)
  rw [Finset.sum_congr rfl hterm]
  exact p.as_sum.symm

lemma homog_dehomog_of_isHomogeneous (k : Fin 4) {d : ℕ} {F : MvPolynomial (Fin 4) K}
    (hF : F.IsHomogeneous d) : homog k d (dehomog k F) = F := by
  classical
  have hde : ∀ n ∈ F.support,
      dehomog k (MvPolynomial.monomial n (F.coeff n)) =
        MvPolynomial.monomial (n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn)
          (F.coeff n) := fun n _ => by
    have hsplit := exp_split_succAbove k n
    have h0 := dehomog_monomial_succAbove (K := K) k (n k)
      (n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) (F.coeff n)
    rwa [hsplit] at h0
  have hdeF : dehomog k F =
      ∑ n ∈ F.support, MvPolynomial.monomial
        (n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) (F.coeff n) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl hde
  have hcoeff : ∀ m : Fin 3 →₀ ℕ,
      (dehomog k F).coeff m =
        if m.sum (fun _ e => e) ≤ d then
          F.coeff (Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove)
        else 0 := fun m => by
    rw [hdeF, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hle : m.sum (fun _ e => e) ≤ d
    · simp only [hle, ↓reduceIte]
      let n₀ : Fin 4 →₀ ℕ := Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove
      have huniq : ∀ n ∈ F.support,
          n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn = m ↔ n = n₀ := fun n hn => by
        constructor
        · intro hcom
          have hdeg := hF (MvPolynomial.mem_support_iff.mp hn)
          rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
          have hsum_n : n.sum (fun _ e => e) = d := by
            rw [Finsupp.sum]; exact hdeg
          have hnk : n k = d - m.sum (fun _ e => e) := by
            have h1 := fins_sum_eq_add_succAbove k n
            have h2 : ∑ j : Fin 3, n (k.succAbove j) = m.sum (fun _ e => e) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              refine Finset.sum_congr rfl fun j _ => ?_
              have := DFunLike.congr_fun hcom j
              simpa [Finsupp.comapDomain_apply] using this
            omega
          rw [← exp_split_succAbove k n, hcom, hnk]
        · rintro rfl
          ext j
          rw [Finsupp.comapDomain_apply]
          simp only [n₀, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succAbove_ne k j),
            zero_add, mapDomain_succAbove_apply]
      rw [Finset.sum_congr rfl fun n hn => by rw [if_congr (huniq n hn) rfl rfl]]
      rw [Finset.sum_ite_eq' F.support n₀]
      by_cases hn₀ : n₀ ∈ F.support
      · simp only [hn₀, ↓reduceIte]; rfl
      · simp only [hn₀, ↓reduceIte]; exact (MvPolynomial.notMem_support_iff.mp hn₀).symm
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn ≠ m := by
        intro hcom
        have hdeg := hF (MvPolynomial.mem_support_iff.mp hn)
        rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        have hsum_n : n.sum (fun _ e => e) = d := by rw [Finsupp.sum]; exact hdeg
        have h1 := fins_sum_eq_add_succAbove k n
        have h2 : ∑ j : Fin 3, n (k.succAbove j) = m.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := DFunLike.congr_fun hcom j
          simpa [Finsupp.comapDomain_apply] using this
        omega
      simp only [hne, ↓reduceIte]
  ext n
  unfold homog
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  let m₀ : Fin 3 →₀ ℕ := n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn
  by_cases hn : n ∈ F.support
  · have hdeg := hF (MvPolynomial.mem_support_iff.mp hn)
    rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum_n : n.sum (fun _ e => e) = d := by rw [Finsupp.sum]; exact hdeg
    have hm₀_sum : m₀.sum (fun _ e => e) = ∑ j : Fin 3, n (k.succAbove j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rfl
    have h1 := fins_sum_eq_add_succAbove k n
    have hm₀_le : m₀.sum (fun _ e => e) ≤ d := by omega
    have hnk : d - m₀.sum (fun _ e => e) = n k := by omega
    have hm₀_eq : Finsupp.single k (d - m₀.sum fun _ e => e) + m₀.mapDomain k.succAbove = n := by
      rw [hnk]; exact exp_split_succAbove k n
    have hm₀_coeff : (dehomog k F).coeff m₀ = F.coeff n := by
      rw [hcoeff m₀]; simp only [hm₀_le, ↓reduceIte, hm₀_eq]
    have hm₀_supp : m₀ ∈ (dehomog k F).support := by
      rw [MvPolynomial.mem_support_iff, hm₀_coeff]
      exact MvPolynomial.mem_support_iff.mp hn
    have huniq : ∀ m ∈ (dehomog k F).support,
        Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove = n ↔ m = m₀ := fun m _ => by
      constructor
      · intro heq
        ext j
        have := DFunLike.congr_fun heq (k.succAbove j)
        simp only [Finsupp.add_apply, Finsupp.single_apply, (Fin.succAbove_ne k j).symm,
          ↓reduceIte, zero_add, mapDomain_succAbove_apply] at this
        exact this
      · rintro rfl; exact hm₀_eq
    rw [Finset.sum_congr rfl fun m hm => by rw [if_congr (huniq m hm) rfl rfl]]
    rw [Finset.sum_ite_eq' (dehomog k F).support m₀]
    simp only [hm₀_supp, ↓reduceIte, hm₀_coeff]
  · have hF0 : F.coeff n = 0 := MvPolynomial.notMem_support_iff.mp hn
    rw [hF0]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove ≠ n := by
      intro heq
      have hm_ne : (dehomog k F).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [hcoeff m] at hm_ne
      split_ifs at hm_ne with hle
      · rw [heq, hF0] at hm_ne; exact hm_ne rfl
      · exact hm_ne rfl
    simp only [hne, ↓reduceIte]

lemma prime_mvX (k : Fin 4) : Prime (MvPolynomial.X k : MvPolynomial (Fin 4) K) := by
  refine ⟨MvPolynomial.X_ne_zero k, ?_, fun a b hab => ?_⟩
  · intro hu
    have h0 := hu.map (MvPolynomial.eval (fun _ : Fin 4 => (0 : K)))
    simp at h0
  · let π : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
      MvPolynomial.aeval (fun i => if i = k then 0 else MvPolynomial.X i)
    have hker : ∀ p : MvPolynomial (Fin 4) K, π p = 0 ↔ MvPolynomial.X k ∣ p := fun p => by
      constructor
      · intro hp0
        have hmk : ∀ m ∈ p.support, m k ≠ 0 := fun m hm hk0 => by
          have hcoeff_π : ∀ n : Fin 4 →₀ ℕ,
              (π p).coeff n = if n k = 0 then p.coeff n else 0 := fun n => by
            conv_lhs => rw [p.as_sum]
            rw [map_sum, MvPolynomial.coeff_sum]
            have hmon : ∀ s : Fin 4 →₀ ℕ,
                π (MvPolynomial.monomial s (p.coeff s)) =
                  if s k = 0 then MvPolynomial.monomial s (p.coeff s) else 0 := fun s => by
              dsimp only [π]
              rw [MvPolynomial.aeval_monomial]
              by_cases hsk : s k = 0
              · simp only [hsk, ↓reduceIte]
                have hprod : s.prod (fun i e => (if i = k then (0 : MvPolynomial (Fin 4) K) else MvPolynomial.X i) ^ e) =
                    s.prod (fun i e => (MvPolynomial.X i : MvPolynomial (Fin 4) K) ^ e) := by
                  refine Finset.prod_congr rfl fun i hi => ?_
                  have hik : i ≠ k := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hsk
                  simp [hik]
                rw [hprod, MvPolynomial.monomial_eq, Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]
              · simp only [hsk, ↓reduceIte]
                have hmem : k ∈ s.support := Finsupp.mem_support_iff.mpr hsk
                have hprod0 : s.prod (fun i e => (if i = k then (0 : MvPolynomial (Fin 4) K) else MvPolynomial.X i) ^ e) = 0 := by
                  rw [Finsupp.prod, Finset.prod_eq_zero hmem]
                  simp [zero_pow hsk]
                rw [hprod0, mul_zero]
            simp_rw [hmon]
            by_cases hnk : n k = 0
            · simp only [hnk, ↓reduceIte]
              have hterm : ∀ s ∈ p.support,
                  (if s k = 0 then MvPolynomial.monomial s (p.coeff s) else 0).coeff n =
                    if s = n then p.coeff n else 0 := fun s _ => by
                by_cases hsn : s = n
                · subst hsn; simp [hnk, MvPolynomial.coeff_monomial]
                · by_cases hsk : s k = 0 <;> simp [hsn, hsk, MvPolynomial.coeff_monomial]
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support n]
              by_cases hns : n ∈ p.support
              · simp [hns]
              · simp [hns, MvPolynomial.notMem_support_iff.mp hns]
            · simp only [hnk, ↓reduceIte]
              refine Finset.sum_eq_zero fun s _ => ?_
              by_cases hsk : s k = 0
              · simp only [hsk, ↓reduceIte, MvPolynomial.coeff_monomial]
                have hsn : s ≠ n := by rintro rfl; exact hnk hsk
                simp only [hsn, ↓reduceIte]
              · simp [hsk]
          have h1 := hcoeff_π m
          rw [hp0] at h1
          simp only [hk0, ↓reduceIte] at h1
          have h0 : (0 : MvPolynomial (Fin 4) K).coeff m = 0 := by simp
          rw [h0] at h1
          exact MvPolynomial.mem_support_iff.mp hm h1.symm
        refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - Finsupp.single k 1) (p.coeff m), ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hpos : m k ≠ 0 := hmk m hm
        have hadd : Finsupp.single k 1 + (m - Finsupp.single k 1) = m := by
          ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hik : k = i
          · subst hik; simp only [↓reduceIte]; omega
          · simp [hik]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
      · rintro ⟨q, rfl⟩
        rw [map_mul]; simp [π]
    have hab0 : π a * π b = 0 := by rw [← map_mul]; exact (hker _).mpr hab
    rcases mul_eq_zero.mp hab0 with ha | hb
    · exact Or.inl ((hker a).mp ha)
    · exact Or.inr ((hker b).mp hb)

lemma not_X_dvd_homog_totalDegree (k : Fin 4) {p : MvPolynomial (Fin 3) K} (hp : p ≠ 0) :
    ¬(MvPolynomial.X k ∣ homog k p.totalDegree p) := by
  classical
  rintro ⟨q, hq⟩
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hne
  have hm_deg : m.sum (fun _ e => e) = p.totalDegree := by
    refine le_antisymm (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hm) ?_
    exact Finset.sup_le fun t ht => hmax t ht
  let n : Fin 4 →₀ ℕ := m.mapDomain k.succAbove
  have hnk : n k = 0 :=
    Finsupp.mapDomain_of_notMem_range m k (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k j hj)
  have hq_coeff : (MvPolynomial.X k * q).coeff n = 0 := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬(Finsupp.single k 1 ≤ n) := by
      intro hle; have h1 := hle k; simp [hnk] at h1
    simp only [hnot, ↓reduceIte]
  have hhom_coeff : (homog k p.totalDegree p).coeff n = p.coeff m := by
    unfold homog
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    have huniq : ∀ t ∈ p.support,
        Finsupp.single k (p.totalDegree - t.sum fun _ e => e) + t.mapDomain k.succAbove = n ↔ t = m :=
      fun t _ => by
      constructor
      · intro heq
        ext j
        have := DFunLike.congr_fun heq (k.succAbove j)
        simp only [n, Finsupp.add_apply, Finsupp.single_apply, (Fin.succAbove_ne k j).symm,
          ↓reduceIte, zero_add, mapDomain_succAbove_apply] at this
        exact this
      · rintro rfl; simp [n, hm_deg]
    rw [Finset.sum_congr rfl fun t ht => by rw [if_congr (huniq t ht) rfl rfl]]
    rw [Finset.sum_ite_eq' p.support m]; simp only [hm, ↓reduceIte]
  rw [hq, hq_coeff] at hhom_coeff
  exact MvPolynomial.mem_support_iff.mp hm hhom_coeff.symm

/-- **Dehomogenization preserves relative primality** for homogeneous polynomials `F, G`. -/
theorem isRelPrime_dehomog {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG) (hFG : IsRelPrime F G) (k : Fin 4) :
    IsRelPrime (dehomog k F) (dehomog k G) := by
  intro d hdF hdG
  by_cases hd0 : d = 0
  · subst hd0
    have hF0 : F = 0 := by
      rw [← homog_dehomog_of_isHomogeneous k hF, zero_dvd_iff.mp hdF]
      simp [homog]
    have hG0 : G = 0 := by
      rw [← homog_dehomog_of_isHomogeneous k hG, zero_dvd_iff.mp hdG]
      simp [homog]
    rw [hF0, hG0] at hFG
    simpa using (hFG dvd_rfl dvd_rfl).map (dehomog k).toRingHom
  obtain ⟨q₁, hq₁⟩ := hdF
  obtain ⟨q₂, hq₂⟩ := hdG
  let e := d.totalDegree
  let e₁ := q₁.totalDegree
  let e₂ := q₂.totalDegree
  have hrelF : MvPolynomial.X k ^ (e + e₁) * F =
      MvPolynomial.X k ^ dF * (homog k e d * homog k e₁ q₁) := by
    have hL : (MvPolynomial.X k ^ (e + e₁) * F).IsHomogeneous (e + e₁ + dF) := by
      simpa using ((MvPolynomial.isHomogeneous_X K k).pow (e + e₁)).mul hF
    have hR : (MvPolynomial.X k ^ dF * (homog k e d * homog k e₁ q₁)).IsHomogeneous (e + e₁ + dF) := by
      have h : (MvPolynomial.X k ^ dF * (homog k e d * homog k e₁ q₁)).IsHomogeneous
          (1 * dF + (e + e₁)) :=
        ((MvPolynomial.isHomogeneous_X K k).pow dF).mul
          ((homog_isHomogeneous (p := d) k le_rfl).mul (homog_isHomogeneous (p := q₁) k le_rfl))
      rwa [one_mul, add_comm dF (e + e₁)] at h
    rw [← homog_dehomog_of_isHomogeneous k hL, ← homog_dehomog_of_isHomogeneous k hR]
    congr 1
    simp only [map_mul, map_pow, dehomog_X_self, one_pow, one_mul, dehomog_homog, hq₁]
  have hrelG : MvPolynomial.X k ^ (e + e₂) * G =
      MvPolynomial.X k ^ dG * (homog k e d * homog k e₂ q₂) := by
    have hL : (MvPolynomial.X k ^ (e + e₂) * G).IsHomogeneous (e + e₂ + dG) := by
      simpa using ((MvPolynomial.isHomogeneous_X K k).pow (e + e₂)).mul hG
    have hR : (MvPolynomial.X k ^ dG * (homog k e d * homog k e₂ q₂)).IsHomogeneous (e + e₂ + dG) := by
      have h : (MvPolynomial.X k ^ dG * (homog k e d * homog k e₂ q₂)).IsHomogeneous
          (1 * dG + (e + e₂)) :=
        ((MvPolynomial.isHomogeneous_X K k).pow dG).mul
          ((homog_isHomogeneous (p := d) k le_rfl).mul (homog_isHomogeneous (p := q₂) k le_rfl))
      rwa [one_mul, add_comm dG (e + e₂)] at h
    rw [← homog_dehomog_of_isHomogeneous k hL, ← homog_dehomog_of_isHomogeneous k hR]
    congr 1
    simp only [map_mul, map_pow, dehomog_X_self, one_pow, one_mul, dehomog_homog, hq₂]
  have hrel_Xk : IsRelPrime (homog k e d) (MvPolynomial.X k) :=
    (isRelPrime_of_prime_not_dvd (prime_mvX k) (not_X_dvd_homog_totalDegree k hd0)).symm
  have hdvdF : homog k e d ∣ F :=
    (hrel_Xk.pow_right (n := e + e₁)).dvd_of_dvd_mul_left
      ⟨MvPolynomial.X k ^ dF * homog k e₁ q₁, by rw [hrelF]; ring⟩
  have hdvdG : homog k e d ∣ G :=
    (hrel_Xk.pow_right (n := e + e₂)).dvd_of_dvd_mul_left
      ⟨MvPolynomial.X k ^ dG * homog k e₂ q₂, by rw [hrelG]; ring⟩
  have hu := (hFG hdvdF hdvdG).map (dehomog k).toRingHom
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dehomog_homog] at hu

/-- Euler's homogeneous function identity: `∑ i, X i * ∂_i P = d • P`. -/
lemma euler_homog {n d : ℕ} {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous d) :
    ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i P = d • P := by
  classical
  conv_lhs => arg 2; ext i; rw [P.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [P.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  simp_rw [MvPolynomial.X_mul_pderiv_monomial]
  rw [← Finset.sum_smul, hdeg]

/-- Partial derivatives commute with dehomogenization on the non-`k` variables. -/
lemma pderiv_dehomog (k : Fin 4) (j : Fin 3) (P : MvPolynomial (Fin 4) K) :
    MvPolynomial.pderiv j (dehomog k P) = dehomog k (MvPolynomial.pderiv (k.succAbove j) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.pderiv_mul, map_add, hp]
    refine Fin.succAboveCases k ?_ (fun l => ?_) i
    · simp [(Fin.succAbove_ne k j).symm]
    · simp only [dehomog_X_succAbove, MvPolynomial.pderiv_X, Pi.single_apply,
        Fin.succAbove_right_injective.eq_iff]
      split_ifs <;> simp

/-- Smoothness of a homogeneous sextic `H` implies `1 ∈ (u, ∂₀ H_k, ∂₁ H_k, ∂₂ H_k)` in the
`k`-th affine chart `CyclicAffine3 K (mvPoly3Equiv K (dehomog k H))`. -/
lemma smooth_dehomog_cyclicAffine3 {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) (k : Fin 4) :
    let Hk := dehomog k H
    (1 : CyclicAffine3 K (mvPoly3Equiv K Hk)) ∈
      Ideal.span (Set.range
        ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 Hk)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 Hk)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 Hk))]) := by
  dsimp only
  let Hk := dehomog k H
  let C := CyclicAffine3 K (mvPoly3Equiv K Hk)
  let I : Ideal C := Ideal.span (Set.range
    ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 Hk)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 Hk)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 Hk))])
  obtain ⟨N, hN⟩ := hSmooth k
  rw [Ideal.mem_span_range_iff_exists_fun] at hN
  obtain ⟨A, hA⟩ := hN
  have h1_de : ∑ i : Fin 4, dehomog k (A i) * dehomog k (MvPolynomial.pderiv i H) = 1 := by
    have h0 := congrArg (dehomog k) hA
    simpa only [map_sum, map_mul, map_pow, dehomog_X_self, one_pow] using h0
  have heuler_de : dehomog k (MvPolynomial.pderiv k H) =
      (6 : ℕ) • Hk - ∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j Hk := by
    have h0 := congrArg (dehomog k) (euler_homog hH)
    rw [Fin.sum_univ_succAbove _ k, map_add, map_mul, dehomog_X_self, one_mul, map_sum, map_nsmul] at h0
    have hsum : ∑ j : Fin 3, dehomog k (MvPolynomial.X (k.succAbove j) *
          MvPolynomial.pderiv (k.succAbove j) H) =
        ∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j Hk := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, dehomog_X_succAbove, ← pderiv_dehomog]
    rw [hsum] at h0
    exact eq_sub_of_add_eq h0
  let φ : MvPolynomial (Fin 3) K →ₐ[K] C := CyclicAffine3.ofBase.comp (mvPoly3Equiv K).toAlgHom
  have hHk_mem : φ Hk ∈ I := by
    have hcube : φ Hk = -(CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk)) ^ 3 := by
      change CyclicAffine3.ofBase (mvPoly3Equiv K Hk) = _
      rw [CyclicAffine3.uGen_cube, neg_neg]
    rw [hcube]
    exact I.neg_mem (I.pow_mem_of_mem (Ideal.subset_span ⟨0, rfl⟩) 3 (by norm_num))
  have hpj_mem : ∀ j : Fin 3, φ (MvPolynomial.pderiv j Hk) ∈ I := fun j => by
    fin_cases j
    · exact Ideal.subset_span ⟨1, rfl⟩
    · exact Ideal.subset_span ⟨2, rfl⟩
    · exact Ideal.subset_span ⟨3, rfl⟩
  have hpk_mem : φ (dehomog k (MvPolynomial.pderiv k H)) ∈ I := by
    rw [heuler_de, map_sub, map_nsmul, map_sum]
    exact I.sub_mem (I.nsmul_mem hHk_mem 6)
      (I.sum_mem fun j _ => by rw [map_mul]; exact I.mul_mem_left _ (hpj_mem j))
  have h1_C : (1 : C) = ∑ i : Fin 4, φ (dehomog k (A i)) * φ (dehomog k (MvPolynomial.pderiv i H)) := by
    have h0 := congrArg φ h1_de
    simpa only [map_sum, map_mul, map_one] using h0.symm
  rw [h1_C, Fin.sum_univ_succAbove _ k]
  exact I.add_mem (I.mul_mem_left _ hpk_mem)
    (I.sum_mem fun j _ => I.mul_mem_left _ (by rw [← pderiv_dehomog]; exact hpj_mem j))

/-! ### Affine Chart Isomorphism `CyclicAffine3 K H_k ≃ₐ[K] (grade K H)_{(X_k)}` -/

section ChartEquiv

variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (k : Fin 4)

private lemma ofBase_homog_mem_grade {d : ℕ} {P : MvPolynomial (Fin 4) K} (hP : P.IsHomogeneous d) :
    CyclicGradRing.ofBase (H := H) P ∈ CyclicGradRing.grade K H d := by
  refine ⟨hP, ?_, ?_⟩
  · change (if 2 ≤ d then (0 : MvPolynomial (Fin 4) K).IsHomogeneous (d - 2) else (0 : MvPolynomial (Fin 4) K) = 0)
    split_ifs
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · rfl
  · change (if 4 ≤ d then (0 : MvPolynomial (Fin 4) K).IsHomogeneous (d - 4) else (0 : MvPolynomial (Fin 4) K) = 0)
    split_ifs
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · rfl

private lemma uGen_mem_grade2 :
    (CyclicGradRing.uGen (K := K) (H := H)) ∈ CyclicGradRing.grade K H 2 := by
  refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · change (if 2 ≤ 2 then (1 : MvPolynomial (Fin 4) K).IsHomogeneous (2 - 2) else _)
    simp only [le_refl, ↓reduceIte, tsub_self]
    simpa using MvPolynomial.isHomogeneous_C (Fin 4) (1 : K)
  · change (if 4 ≤ 2 then _ else (0 : MvPolynomial (Fin 4) K) = 0)
    simp

private lemma mk_mul_algebraMap_pow {A : Type u} [CommRing A] (f : A) (n : ℕ) (z : A)
    (hmem : f ^ n ∈ Submonoid.powers f) :
    Localization.mk z (⟨f ^ n, hmem⟩ : Submonoid.powers f) *
      algebraMap A (Localization.Away f) (f ^ n) =
      algebraMap A (Localization.Away f) z := by
  change Localization.mk z ⟨f ^ n, hmem⟩ * Localization.mk (f ^ n) 1 = Localization.mk z 1
  rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by change 1 * (1 * (z * f ^ n)) = 1 * (f ^ n * z); ring⟩

/-- `K`-algebra structure on `HomogeneousLocalization.Away (CyclicGradRing.grade K H) x_k` matching
`sTH` via `cyclicZeroEquiv K hH`. -/
@[instance_reducible]
def awayChartAlgebra :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  ((HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H) _).comp
    (cyclicZeroEquiv K hH).toRingHom).toAlgebra

private def homLocValHom {ι A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜] (x : Submonoid A) :
    HomogeneousLocalization 𝒜 x →+* Localization x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

private def chartYHom :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    MvPolynomial (Fin 3) K →ₐ[K]
      HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  MvPolynomial.aeval fun j : Fin 3 =>
    HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) 1
      (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)))
      (by simpa using ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K (k.succAbove j)))

private lemma chartYHom_dehomog {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    chartYHom hH k (dehomog k P) =
      HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) d
        (CyclicGradRing.ofBase P)
        (by simpa using ofBase_homog_mem_grade (H := H) hP) := by
  classical
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  let yj : Fin 3 → A_loc := fun j =>
    HomogeneousLocalization.Away.mk 𝒜 hxk 1
      (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)))
      (by simpa using ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K (k.succAbove j)))
  have hval_C : ∀ c : K, (algebraMap K A_loc c).val =
      Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C c)) (1 : Submonoid.powers xk) := fun _ => rfl
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk]
  have hmul_eq : ∀ z : Localization.Away xk,
      z * algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ d) =
        algebraMap (CyclicGradRing K H) (Localization.Away xk) (CyclicGradRing.ofBase P) →
      z = Localization.mk (CyclicGradRing.ofBase P) (⟨xk ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers xk) := fun z hz => by
    have hu : IsUnit (algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ d)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit xk).pow d
    exact hu.mul_right_cancel (hz.trans (mk_mul_algebraMap_pow xk d _ _).symm)
  apply hmul_eq
  change (homLocValHom 𝒜 (Submonoid.powers xk)) (chartYHom hH k (dehomog k P)) *
      algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ d) = _
  conv_lhs => rw [P.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  have hsplit : m k + ∑ j : Fin 3, m (k.succAbove j) = d := by
    rw [← Fin.sum_univ_succAbove _ k]; exact hdeg
  have hde_m : dehomog k (MvPolynomial.monomial m (P.coeff m)) =
      MvPolynomial.C (P.coeff m) * ∏ j : Fin 3, MvPolynomial.X j ^ m (k.succAbove j) := by
    rw [dehomog, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ k]
    simp [MvPolynomial.C_eq_smul_one]
  rw [hde_m, map_mul, map_prod, map_mul, map_prod]
  have hyC : (homLocValHom 𝒜 (Submonoid.powers xk)) (chartYHom hH k (MvPolynomial.C (P.coeff m))) =
      algebraMap (CyclicGradRing K H) (Localization.Away xk)
        (CyclicGradRing.ofBase (MvPolynomial.C (P.coeff m))) := by
    change (chartYHom hH k (MvPolynomial.C (P.coeff m))).val = _
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_C]
    exact (hval_C _).trans (Localization.mk_one_eq_algebraMap _)
  have hyPow : ∀ j : Fin 3,
      (homLocValHom 𝒜 (Submonoid.powers xk)) (chartYHom hH k (MvPolynomial.X j ^ m (k.succAbove j))) =
      Localization.mk (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j))
        (⟨xk ^ m (k.succAbove j), (CyclicAffine3.powEl xk (m (k.succAbove j))).2⟩ :
          Submonoid.powers xk) := fun j => by
    change (chartYHom hH k (MvPolynomial.X j ^ m (k.succAbove j))).val = _
    rw [map_pow, HomogeneousLocalization.val_pow]
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_X]
    change (yj j).val ^ _ = _
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
    exact congrArg (Localization.mk _)
      (Subtype.ext (by change (xk ^ 1) ^ _ = _; rw [pow_one]))
  rw [hyC]
  simp_rw [hyPow]
  rw [← hsplit, pow_add, map_mul, ← Finset.prod_pow_eq_pow_sum, map_prod]
  rw [mul_assoc, mul_left_comm (∏ j : Fin 3, _), ← Finset.prod_mul_distrib]
  have hcancel : ∀ j : Fin 3,
      Localization.mk (CyclicGradRing.ofBase (H := H) (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j))
        (⟨xk ^ m (k.succAbove j), (CyclicAffine3.powEl xk (m (k.succAbove j))).2⟩ :
          Submonoid.powers xk) *
        algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ m (k.succAbove j)) =
      algebraMap (CyclicGradRing K H) (Localization.Away xk)
        (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j)) := fun j =>
    mk_mul_algebraMap_pow xk (m (k.succAbove j)) _ _
  simp_rw [hcancel]
  rw [← map_prod, ← map_mul, ← map_mul]
  refine congrArg (algebraMap (CyclicGradRing K H) (Localization.Away xk)) ?_
  rw [mul_comm (xk ^ m k), ← mul_assoc]
  have hmon_eq : CyclicGradRing.ofBase (H := H) (MvPolynomial.C (P.coeff m)) *
      (∏ j : Fin 3, CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j)) *
      xk ^ m k = CyclicGradRing.ofBase (MvPolynomial.monomial m (P.coeff m)) := by
    simp only [xk, ← map_pow, ← map_prod, ← map_mul]
    refine congrArg CyclicGradRing.ofBase ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ k]
    ring
  rw [hmon_eq]

private def chartEvalRingHom :
    CyclicGradRing K H →+* CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) where
  toFun z :=
    ⟨mvPoly3Equiv K (dehomog k z.p0), mvPoly3Equiv K (dehomog k z.p1),
     mvPoly3Equiv K (dehomog k z.p2)⟩
  map_one' := by apply CyclicAffine3.ext <;> simp
  map_zero' := by apply CyclicAffine3.ext <;> simp
  map_add' a b := by apply CyclicAffine3.ext <;> simp
  map_mul' a b := by
    apply CyclicAffine3.ext <;>
      simp [CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2,
        CyclicAffine3.mul_p0, CyclicAffine3.mul_p1, CyclicAffine3.mul_p2,
        map_sub, map_add, map_mul]

private lemma cyclic_alg_mul_eq {S : Type*} [CommRing S] (x0 x1 x2 y0 y1 y2 h u : S)
    (hu : u ^ 3 = -h) :
    (x0 * y0 - h * (x1 * y2 + x2 * y1)) +
      (x0 * y1 + x1 * y0 - h * (x2 * y2)) * u +
      (x0 * y2 + x1 * y1 + x2 * y0) * u ^ 2 =
    (x0 + x1 * u + x2 * u ^ 2) * (y0 + y1 * u + y2 * u ^ 2) := by
  linear_combination (-(x1 * y2 + x2 * y1) - x2 * y2 * u) * hu

private lemma chartEvalRingHom_xk_eq_one :
    chartEvalRingHom (H := H) k (CyclicGradRing.ofBase (MvPolynomial.X k)) = 1 := by
  apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.ofBase]

private def chartInvFun :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) →+*
      CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  let heval_xk : IsUnit (chartEvalRingHom (H := H) k xk) :=
    chartEvalRingHom_xk_eq_one (H := H) k ▸ isUnit_one
  (IsLocalization.Away.lift xk heval_xk).comp
    (homLocValHom (CyclicGradRing.grade K H) (Submonoid.powers xk))

private lemma chartInvFun_mk (n : ℕ) (z : CyclicGradRing K H)
    (hz : z ∈ CyclicGradRing.grade K H (n • 1)) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    chartInvFun hH k (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) n z hz) =
      chartEvalRingHom (H := H) k z := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have heval_xk1 : chartEvalRingHom (H := H) k xk = 1 := chartEvalRingHom_xk_eq_one (H := H) k
  have heval_xk : IsUnit (chartEvalRingHom (H := H) k xk) := heval_xk1 ▸ isUnit_one
  let liftLoc : Localization.Away xk →+* CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) :=
    IsLocalization.Away.lift xk heval_xk
  change liftLoc (Localization.mk z (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk)) =
    chartEvalRingHom (H := H) k z
  have hxk1 : liftLoc (algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ n)) = 1 := by
    rw [IsLocalization.Away.lift_eq xk heval_xk, map_pow, heval_xk1, one_pow]
  have hmul := mk_mul_algebraMap_pow xk n z ⟨n, rfl⟩
  have h0 := congrArg liftLoc hmul
  rw [map_mul, hxk1, mul_one, IsLocalization.Away.lift_eq xk heval_xk] at h0
  exact h0

private lemma chartInvFun_chartYHom (p : MvPolynomial (Fin 3) K) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    chartInvFun hH k (chartYHom hH k p) = CyclicAffine3.ofBase (mvPoly3Equiv K p) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  induction p using MvPolynomial.induction_on with
  | C c =>
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_C]
    have hC : algebraMap K A_loc c =
        HomogeneousLocalization.Away.mk 𝒜 hxk 0 (CyclicGradRing.ofBase (MvPolynomial.C c))
          (by simpa using ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_C (Fin 4) c)) := rfl
    rw [hC, chartInvFun_mk]
    apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.ofBase]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]
    refine congrArg (CyclicAffine3.ofBase (mvPoly3Equiv K a) * ·) ?_
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_X, chartInvFun_mk]
    apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.ofBase]

private lemma chartRightInv :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    let uk : HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) :=
      HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) 2 CyclicGradRing.uGen
        (by simpa using uGen_mem_grade2 (K := K) (H := H))
    ∀ w : HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)),
      let x := chartInvFun hH k w
      chartYHom hH k ((mvPoly3Equiv K).symm x.p0) +
        chartYHom hH k ((mvPoly3Equiv K).symm x.p1) * uk +
        chartYHom hH k ((mvPoly3Equiv K).symm x.p2) * uk ^ 2 = w := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  let uk : A_loc :=
    HomogeneousLocalization.Away.mk 𝒜 hxk 2 CyclicGradRing.uGen
      (by simpa using uGen_mem_grade2 (K := K) (H := H))
  dsimp only
  intro w
  obtain ⟨n, z, hz, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hxk w
  rw [chartInvFun_mk]
  change chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k z.p0))) +
      chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k z.p1))) * uk +
      chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k z.p2))) * uk ^ 2 =
    HomogeneousLocalization.Away.mk 𝒜 hxk n z hz
  simp only [(mvPoly3Equiv K).symm_apply_apply]
  have hz_mem : z ∈ 𝒜 n := by simpa using hz
  have hp0 : chartYHom hH k (dehomog k z.p0) =
      HomogeneousLocalization.Away.mk 𝒜 hxk n (CyclicGradRing.ofBase z.p0)
        (by simpa using ofBase_homog_mem_grade hz_mem.1) :=
    chartYHom_dehomog hH k z.p0 hz_mem.1
  have hp1 : (chartYHom hH k (dehomog k z.p1) * uk).val =
      Localization.mk (CyclicGradRing.ofBase z.p1 * CyclicGradRing.uGen)
        (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk) := by
    by_cases h2 : 2 ≤ n
    · have h1m : z.p1.IsHomogeneous (n - 2) := by simpa [h2] using hz_mem.2.1
      rw [HomogeneousLocalization.val_mul, chartYHom_dehomog hH k z.p1 h1m,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul]
      exact congrArg (Localization.mk _)
        (Subtype.ext (by
          change xk ^ (n - 2) * xk ^ 2 = xk ^ n
          rw [← pow_add, show n - 2 + 2 = n by omega]))
    · have h1z : z.p1 = 0 := by simpa [h2] using hz_mem.2.1
      rw [h1z, map_zero, map_zero, zero_mul, HomogeneousLocalization.val_zero,
        map_zero, zero_mul]
      exact (Localization.mk_zero _).symm
  have hp2 : (chartYHom hH k (dehomog k z.p2) * uk ^ 2).val =
      Localization.mk (CyclicGradRing.ofBase z.p2 * CyclicGradRing.uGen ^ 2)
        (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk) := by
    by_cases h4 : 4 ≤ n
    · have h2m : z.p2.IsHomogeneous (n - 4) := by simpa [h4] using hz_mem.2.2
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        chartYHom_dehomog hH k z.p2 h2m, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul]
      exact congrArg (Localization.mk _)
        (Subtype.ext (by
          change xk ^ (n - 4) * (xk ^ 2) ^ 2 = xk ^ n
          rw [← pow_mul, ← pow_add, show n - 4 + 2 * 2 = n by omega]))
    · have h2z : z.p2 = 0 := by simpa [h4] using hz_mem.2.2
      rw [h2z, map_zero, map_zero, zero_mul, HomogeneousLocalization.val_zero,
        map_zero, zero_mul]
      exact (Localization.mk_zero _).symm
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_add, hp0,
    HomogeneousLocalization.Away.val_mk, hp1, hp2, Localization.add_mk_self,
    Localization.add_mk_self, HomogeneousLocalization.Away.val_mk]
  refine congrArg (fun a => Localization.mk a (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk)) ?_
  apply CyclicGradRing.ext <;>
    simp [CyclicGradRing.ofBase, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]

/-- Explicit `K`-algebra equivalence between `CyclicAffine3 K (mvPoly3Equiv K (dehomog k H))` and
the degree-0 homogeneous localization `(CyclicGradRing.grade K H)_{(ofBase (X k))}`. -/
def chartEquiv :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) ≃ₐ[K]
      HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) := by
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  let uk : A_loc :=
    HomogeneousLocalization.Away.mk 𝒜 hxk 2 CyclicGradRing.uGen
      (by simpa using uGen_mem_grade2 (K := K) (H := H))
  let yHom : MvPolynomial (Fin 3) K →ₐ[K] A_loc := chartYHom hH k
  let bHom : Poly3 K →ₐ[K] A_loc := yHom.comp (mvPoly3Equiv K).symm.toAlgHom
  have huk_cube : uk ^ 3 = -(bHom (mvPoly3Equiv K (dehomog k H))) := by
    have hH_eq : bHom (mvPoly3Equiv K (dehomog k H)) =
        HomogeneousLocalization.Away.mk 𝒜 hxk 6 (CyclicGradRing.ofBase H)
          (by simpa using ofBase_homog_mem_grade hH) := by
      change yHom ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k H))) = _
      rw [(mvPoly3Equiv K).symm_apply_apply]
      exact chartYHom_dehomog hH k H hH
    rw [hH_eq]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.val_neg,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_pow, Localization.neg_mk, CyclicGradRing.uGen_cube]
    exact congrArg (Localization.mk _)
      (Subtype.ext (by change (xk ^ 2) ^ 3 = xk ^ 6; ring))
  let toFun : CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) → A_loc := fun x =>
    bHom x.p0 + bHom x.p1 * uk + bHom x.p2 * uk ^ 2
  have hinv_bHom : ∀ q : Poly3 K, chartInvFun hH k (bHom q) = CyclicAffine3.ofBase q := fun q => by
    obtain ⟨p, rfl⟩ := (mvPoly3Equiv K).surjective q
    change chartInvFun hH k (chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K p))) = _
    rw [(mvPoly3Equiv K).symm_apply_apply]
    exact chartInvFun_chartYHom hH k p
  have hinv_uk : chartInvFun hH k uk = CyclicAffine3.uGen := by
    rw [chartInvFun_mk]
    apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.uGen]
  have hleft : ∀ x : CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)),
      chartInvFun hH k (toFun x) = x := fun x => by
    dsimp only [toFun]
    rw [map_add, map_add, map_mul, map_mul, map_pow, hinv_bHom, hinv_bHom, hinv_bHom, hinv_uk,
      ← x.eq_decomp]
  exact
    { toFun := toFun
      invFun := chartInvFun hH k
      left_inv := hleft
      right_inv := chartRightInv hH k
      map_add' := fun x y => by dsimp only [toFun]; simp only [CyclicAffine3.add_p0,
        CyclicAffine3.add_p1, CyclicAffine3.add_p2, map_add]; ring
      map_mul' := fun x y => by
        dsimp only [toFun]
        simp only [CyclicAffine3.mul_p0, CyclicAffine3.mul_p1, CyclicAffine3.mul_p2,
          map_sub, map_add, map_mul]
        exact cyclic_alg_mul_eq _ _ _ _ _ _ _ _ huk_cube
      commutes' := fun c => by
        dsimp only [toFun]
        have h0 : bHom (algebraMap K (Poly3 K) c) = algebraMap K A_loc c := bHom.commutes c
        change bHom (algebraMap K (Poly3 K) c) + bHom 0 * uk + bHom 0 * uk ^ 2 = _
        rw [h0, map_zero, zero_mul, zero_mul, add_zero, add_zero] }

lemma chartEquiv_dehomog_homog {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    chartEquiv hH k (CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k P))) =
      HomogeneousLocalization.Away.isLocalizationElem
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k))
        (ofBase_homog_mem_grade (H := H) hP) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  have hto : chartEquiv hH k (CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k P))) =
      chartYHom hH k (dehomog k P) := by
    change chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k P))) +
        chartYHom hH k ((mvPoly3Equiv K).symm 0) * _ +
        chartYHom hH k ((mvPoly3Equiv K).symm 0) * _ ^ 2 = _
    rw [(mvPoly3Equiv K).symm_apply_apply, map_zero, map_zero, zero_mul, zero_mul, add_zero, add_zero]
  rw [hto, chartYHom_dehomog hH k P hP]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, pow_one]

end ChartEquiv

/-! ### 4-Open Affine Cover of `T_H` & Global Assembly Theorem -/

private lemma ofBase_homog_mem_of_X_mem_gen {H : MvPolynomial (Fin 4) K}
    (I : Ideal (CyclicGradRing K H))
    (hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X i) ∈ I)
    {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    CyclicGradRing.ofBase (H := H) p ∈ I := by
  classical
  rw [p.as_sum, map_sum]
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
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; omega
    · simp [hij]
  have hm_split : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
  rw [hm_split, map_mul]
  exact Ideal.mul_mem_left I _ (hX i)

private lemma iSup_cyclicOpen4_eq_top {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    ⨆ k : Fin 4, Proj.basicOpen (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) = ⊤ := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  classical
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    have h := hnot i
    simp only [Proj.mem_basicOpen, not_not] at h
    exact h
  have hH_mem : CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal :=
    ofBase_homog_mem_of_X_mem_gen x.asHomogeneousIdeal.toIdeal hX (by omega) H hH
  have hu3 : (CyclicGradRing.uGen (K := K) (H := H)) ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [CyclicGradRing.uGen_cube]; exact neg_mem hH_mem
  have hu : (CyclicGradRing.uGen (K := K) (H := H)) ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 3 hu3
  refine x.not_irrelevant_le fun z hz => ?_
  have h0 : (DirectSum.decompose (CyclicGradRing.grade K H) z 0 : CyclicGradRing K H) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff (CyclicGradRing.grade K H) z).mp hz
    simpa [GradedRing.proj_apply] using this
  have hz_sum : z = ∑ d ∈ (DirectSum.decompose (CyclicGradRing.grade K H) z).support,
      (DirectSum.decompose (CyclicGradRing.grade K H) z d : CyclicGradRing K H) :=
    (DirectSum.sum_support_decompose (CyclicGradRing.grade K H) z).symm
  rw [hz_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext h0)
  let y : CyclicGradRing K H := (DirectSum.decompose (CyclicGradRing.grade K H) z d : CyclicGradRing K H)
  have hy_mem : y ∈ CyclicGradRing.grade K H d := (DirectSum.decompose (CyclicGradRing.grade K H) z d).2
  have hy_decomp : y = CyclicGradRing.ofBase y.p0 +
      CyclicGradRing.ofBase y.p1 * CyclicGradRing.uGen +
      CyclicGradRing.ofBase y.p2 * CyclicGradRing.uGen ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  change y ∈ x.asHomogeneousIdeal.toIdeal
  rw [hy_decomp]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · exact ofBase_homog_mem_of_X_mem_gen x.asHomogeneousIdeal.toIdeal hX hd_pos y.p0 hy_mem.1
  · exact Ideal.mul_mem_left _ _ hu
  · rw [pow_two, ← mul_assoc]; exact Ideal.mul_mem_left _ _ hu

private lemma specOpen_fin2 {R : Type u} [CommRing R] (f : Fin 2 → R) :
    specOpen f = PrimeSpectrum.basicOpen (f 0) ⊔ PrimeSpectrum.basicOpen (f 1) := by
  refine le_antisymm (iSup_le fun i => ?_)
    (sup_le (le_iSup (fun i : Fin 2 => PrimeSpectrum.basicOpen (f i)) 0)
            (le_iSup (fun i : Fin 2 => PrimeSpectrum.basicOpen (f i)) 1))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

/-- **Main Theorem (Codimension-2 Algebraic de Rham Purity on Smooth Cyclic Triple Covers):**
For ANY smooth homogeneous sextic `H ∈ K[X₀, X₁, X₂, X₃]₆` over a char-0 field `K` and ANY
positive-degree homogeneous `F, G` with `IsRelPrime F G` and `IsRelPrime H G`, the supported
algebraic de Rham cohomology `H^q_{T_H \ U_{F,G}}(T_H)` vanishes for all `q < 4`, where
`T_H = Proj (CyclicGradRing.grade K H)` and `U_{F,G} = D_+(H * F) ∪ D_+(G)`. -/
theorem H_dR_support_vanish_cyclicThreefold [CharZero K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG)
    (_hdF : 0 < dF) (hdG : 0 < dG)
    (hFG : IsRelPrime F G) (hHG : IsRelPrime H G) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    let U_FG : (Proj (CyclicGradRing.grade K H)).Opens :=
      Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) (H * F)) ⊔
      Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) G)
    ∀ (hTH : Nonempty (FinAffineCover (Proj (CyclicGradRing.grade K H))))
      (hUFG : Nonempty (FinAffineCover U_FG.toScheme)) (q : ℤ), q < 4 →
      Subsingleton (H_dR_support (j := U_FG.ι) (sX := sTH hH) rfl hTH hUFG q) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  dsimp only
  intro hTH hUFG q hq
  let 𝒜 := CyclicGradRing.grade K H
  let U_FG : (Proj 𝒜).Opens :=
    Proj.basicOpen 𝒜 (CyclicGradRing.ofBase (H := H) (H * F)) ⊔
    Proj.basicOpen 𝒜 (CyclicGradRing.ofBase (H := H) G)
  have hloc : SupportVanishesLocally (sTH hH) U_FG 4 := by
    let V : Fin 4 → (Proj 𝒜).Opens := fun k =>
      Proj.basicOpen 𝒜 (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))
    have hVaff : ∀ k : Fin 4, IsAffineOpen (V k) := fun k =>
      Proj.isAffineOpen_basicOpen 𝒜 _
        (ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)) Nat.zero_lt_one
    have hVcov : U_FG ⊔ ⨆ k : Fin 4, V k = ⊤ := by
      rw [iSup_cyclicOpen4_eq_top hH, sup_top_eq]
    refine SupportVanishesLocally.of_affine_cover V hVaff hVcov fun k => ?_
    let _ : Algebra K (HomogeneousLocalization.Away 𝒜
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    have hxk : CyclicGradRing.ofBase (H := H) (MvPolynomial.X k) ∈ 𝒜 1 :=
      ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
    let isoV : (V k).toScheme ≅ Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)))) :=
      Proj.basicOpenIsoSpec 𝒜 (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) hxk Nat.zero_lt_one
    have hiso_s : isoV.hom ≫ specHom K (HomogeneousLocalization.Away 𝒜
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) = (V k).ι ≫ sTH hH := by
      rw [← Iso.eq_inv_comp]
      change specHom K (HomogeneousLocalization.Away 𝒜
          (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) =
        Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ≫ sTH hH
      symm
      unfold sTH
      rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
      rfl
    -- Affine purity on `CyclicAffine3 K (mvPoly3Equiv K (dehomog k H))`, transported via `chartEquiv`.
    have hAff := specSupportVanishes_cyclicAffine3_of_smooth
      (isRelPrime_dehomog hF hG hFG k) (isRelPrime_dehomog hH hG hHG k)
      (smooth_dehomog_cyclicAffine3 hH hSmooth k)
    have hAway := SpecSupportVanishes.algEquiv (chartEquiv hH k) hAff
    have hpre : isoV.hom ⁻¹ᵁ specOpen (⇑(chartEquiv hH k) ∘
        ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) = (V k).ι ⁻¹ᵁ U_FG := by
      have hinv : isoV.inv ≫ (V k).ι = Proj.awayι 𝒜 _ hxk Nat.zero_lt_one := rfl
      have hspec_eq : specOpen (⇑(chartEquiv hH k) ∘
          ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
            CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) =
          Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ⁻¹ᵁ U_FG := by
        have hHF_deg : CyclicGradRing.ofBase (H := H) (H * F) ∈ 𝒜 (6 + dF) :=
          ofBase_homog_mem_grade (hH.mul hF)
        have hG_deg : CyclicGradRing.ofBase (H := H) G ∈ 𝒜 dG :=
          ofBase_homog_mem_grade hG
        have hpreU : Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ⁻¹ᵁ U_FG =
            PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hxk hHF_deg) ⊔
            PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hxk hG_deg) := by
          change Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ⁻¹ᵁ
            (Proj.basicOpen 𝒜 _ ⊔ Proj.basicOpen 𝒜 _) = _
          rw [Scheme.Hom.preimage_sup,
            Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hxk Nat.zero_lt_one hHF_deg (by omega),
            Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hxk Nat.zero_lt_one hG_deg hdG]
          rfl
        rw [hpreU]
        have h0 : (⇑(chartEquiv hH k) ∘
            ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
              CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) 0 =
            HomogeneousLocalization.Away.isLocalizationElem hxk hHF_deg := by
          change chartEquiv hH k (CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F))) = _
          rw [← map_mul (dehomog k)]
          exact chartEquiv_dehomog_homog hH k (H * F) (hH.mul hF)
        have h1 : (⇑(chartEquiv hH k) ∘
            ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
              CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) 1 =
            HomogeneousLocalization.Away.isLocalizationElem hxk hG_deg :=
          chartEquiv_dehomog_homog hH k G hG
        rw [specOpen_fin2, h0, h1]
      rw [hspec_eq, ← hinv, Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        Iso.hom_inv_id, Scheme.Hom.id_preimage]
    exact SupportVanishesLocally.congr hpre (SupportVanishesLocally.of_iso isoV hiso_s hAway)
  exact hloc.global hTH hUFG q hq

end GlobalThreefold

end FptCech
