import HodgeComputer.Constructions.CechDeRham.Core
import Proposal.FptCyclicHomotopy
import Proposal.FptResidueLaw
import Proposal.FptMonomials
import Proposal.FptSymbols
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# FptGriffithsSurj: Algebraic Griffiths–Dwork Cohomology Vanishing, Surjectivity & Symbol Bridge

Parameterized over any characteristic-zero field `K` and any smooth degree-6 homogeneous
polynomial `H ∈ K[x₀, x₁, x₂, x₃]`, with `σ`-parity theorems whenever `σ(H) = H`.

Contains:
1. **Polynomial de Rham–Koszul Equivalence (`PolyKoszulDeRham`):**
   - Free basis `dx₀, dx₁, dx₂, dx₃` of `Ω¹_{S/K}` (`S = K[x₀, x₁, x₂, x₃]`), Euler contraction
     `ι_E`, Euler Lie derivative `L_E`, constant-coefficient exterior subalgebra `constDeRhamAlg K`,
     and homogeneous weight submodules `polyFormWeight K w p`.
   - Recursive isomorphism `(deRhamModule K S q, dH ∧ -) ≃ (KoszulObj [∂₀H, ∂₁H, ∂₂H, ∂₃H] S q, koszulD)`.
   - Homogeneous Koszul exactness in degrees `0, 1, 2, 3` via `FptResidueLaw.koszul_exact_of_powers_mem`
     and `FptResidueLaw.koszulGradeProj`.
2. **Euler Twisted Complex (`EulerTwistedComplex`):**
   - Localized weight-`-2` twisted complex `C• = (Ω•_{S_H/K, wt=-2}, ∇_{1/3})` and its horizontal
     Euler subcomplex `E• = (Ω•_{S_H/K, wt=-2, ι_E=0}, ∇_{1/3})`.
   - Explicit homotopy operator `κ(α) = (1/(6H)) dH ∧ α` satisfying `ι_E ∘ κ + κ ∘ ι_E = id` and
     `∇_{1/3} ∘ κ = - κ ∘ ∇_{1/3}`, yielding the direct-sum complex splitting `C• ≅ E• ⊕ E•[-1]`
     and canonical isomorphism `H³(E•) ≃ₗ[K] H⁴(C•)`.
3. **Griffiths–Dwork Vanishing & Surjectivity (`GriffithsDworkSurj`):**
   - Unconditional vanishing `H^q(E•) = 0` for every `q ≠ 3` (by pole-order induction on `C•`
     in degrees `0, 1, 2` and `E^q = 0` for `q ≥ 4`).
   - Canonical symbol map `griffithsSymbolMap : FptSymbols.Symbols K H →ₗ[K] H³(E•)` sending
     `⟨P, k⟩ ↦ [(2/3)_k P_{6k} / H^{k+1} · Ω_{ℙ³}]`.
   - `σ`-action on `E•` when `σ(H) = H`, surjectivity from `S_6⁻ ⊕ S_{12}⁻` onto `H³(E•)⁻`
     via `FptResidueLaw.homogeneous_mem_ideal_of_gt_socle` (socle degree `16 < 18`), and
     surjectivity of `griffithsSymbolMap ∘ FptSymbols.vectorRealize H` under Jacobian
     spanning hypotheses for `B6` and `B12`.
4. **Exact Bridge to `FptSymbols.rationalRealize` (`RationalRealizeBridge`):**
   - Canonical map `eulerH3ToRationalQuot : H³(E•) →ₗ[K] FptSymbols.RationalQuotient H` sending
     `[F Ω_{ℙ³}] ↦ [H² F]`, proved well-defined via `W_i = -H² V_i` giving `H² F = twistedDiv H W`
     with exact constant `+1`.
   - Exact triangle `eulerH3ToRationalQuot ∘ griffithsSymbolMap ∘ vectorRealize = rationalRealize ∘ vectorRealize`
     and kernel inclusion `ker (griffithsSymbolMap ∘ vectorRealize) ≤ FptSymbols.frameKernel H hH`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

/-! ## Part 1: 4-Variable Polynomial de Rham–Koszul Equivalence & Euler Homogeneity -/

section PolyKoszulDeRham

variable {K : Type u} [Field K] [CharZero K]

/-- 4-variable polynomial ring `K[x₀, x₁, x₂, x₃]`. -/
abbrev Poly4 (K : Type u) [CommRing K] := MvPolynomial (Fin 4) K

/-- Canonical free `S`-basis `{dx₀, dx₁, dx₂, dx₃}` of `Ω¹_{S/K}`. -/
def polyBasis : Module.Basis (Fin 4) (Poly4 K) (KaehlerDifferential K (Poly4 K)) :=
  KaehlerDifferential.mvPolynomialBasis K (Fin 4)

@[simp] lemma polyBasis_apply (i : Fin 4) :
    polyBasis (K := K) i = KaehlerDifferential.D K (Poly4 K) (MvPolynomial.X i) :=
  KaehlerDifferential.mvPolynomialBasis_apply K (Fin 4) i

@[simp] lemma polyBasis_repr_D (P : Poly4 K) (i : Fin 4) :
    (polyBasis (K := K)).repr (KaehlerDifferential.D K (Poly4 K) P) i = MvPolynomial.pderiv i P :=
  KaehlerDifferential.mvPolynomialBasis_repr_apply K (Fin 4) P i

lemma poly_D_eq_sum_pderiv (P : Poly4 K) :
    KaehlerDifferential.D K (Poly4 K) P =
      ∑ i : Fin 4, MvPolynomial.pderiv i P • polyBasis (K := K) i := by
  conv_lhs => rw [← (polyBasis (K := K)).sum_repr (KaehlerDifferential.D K (Poly4 K) P)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyBasis_repr_D]

/-- Euler 1-form functional `φ_E : Ω¹_{S/K} →ₗ[S] S` sending `dx_i ↦ x_i`. -/
def eulerCoordS : KaehlerDifferential K (Poly4 K) →ₗ[Poly4 K] Poly4 K :=
  (polyBasis (K := K)).constr (Poly4 K) (fun i => MvPolynomial.X i)

@[simp] lemma eulerCoordS_polyBasis (i : Fin 4) :
    eulerCoordS (K := K) (polyBasis (K := K) i) = MvPolynomial.X i := by
  rw [eulerCoordS, Module.Basis.constr_basis]

lemma eulerCoordS_D (P : Poly4 K) :
    eulerCoordS (K := K) (KaehlerDifferential.D K (Poly4 K) P) =
      ∑ i : Fin 4, MvPolynomial.X i * MvPolynomial.pderiv i P := by
  rw [poly_D_eq_sum_pderiv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, eulerCoordS_polyBasis, smul_eq_mul, mul_comm]

/-- Euler interior contraction `ι_E` on `DeRhamAlg K (Poly4 K)`. -/
def eulerContrS : DeRhamAlg K (Poly4 K) →ₗ[Poly4 K] DeRhamAlg K (Poly4 K) :=
  interiorContraction (eulerCoordS (K := K))

/-- Euler Cartan Lie derivative `L_E = ι_E ∘ d + d ∘ ι_E` on `DeRhamAlg K (Poly4 K)`. -/
def eulerLieS : DeRhamAlg K (Poly4 K) →ₗ[K] DeRhamAlg K (Poly4 K) :=
  lieDeriv (eulerCoordS (K := K))

/-- Classical Euler identity: for homogeneous `P` of degree `n`, `∑ x_i ∂_i P = n • P`. -/
lemma euler_identity_poly {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    ∑ i : Fin 4, MvPolynomial.X i * MvPolynomial.pderiv i P = (n : K) • P := by
  rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : Finsupp.weight (1 : Fin 4 → ℕ) m = n := hP (MvPolynomial.mem_support_iff.mp hm)
  have hsum_m : (∑ i : Fin 4, m i) = n := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simpa using hdeg
  have hterm : ∀ i : Fin 4,
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial m (P.coeff m)) =
        (m i : K) • MvPolynomial.monomial m (P.coeff m) := fun i => by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmi : m i = 0
    · simp [hmi]
    · have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hji : i = j
        · subst hji; simp only [↓reduceIte]; omega
        · simp only [hji, ↓reduceIte, tsub_zero, zero_add]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Nat.cast_sum, hsum_m]

lemma eulerCoordS_D_homog {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    eulerCoordS (K := K) (KaehlerDifferential.D K (Poly4 K) P) = (n : K) • P := by
  rw [eulerCoordS_D, euler_identity_poly hP]

lemma pderiv_isHomogeneous_poly {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous (n + 1)) (i : Fin 4) :
    (MvPolynomial.pderiv i P).IsHomogeneous n := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => by simp [h0] at hm
  have hdeg := hP hne
  rw [Finsupp.weight_apply, Finsupp.sum] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  have hfin : ∀ s : Fin 4 →₀ ℕ, ∑ k ∈ s.support, s k = ∑ k : Fin 4, s k := fun s =>
    Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => Finsupp.notMem_support_iff.mp hk)
  rw [hfin] at hdeg
  rw [hfin]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hdeg
  omega

lemma pderiv_isHomogeneous_zero {P : Poly4 K} (hP : P.IsHomogeneous 0) (i : Fin 4) :
    MvPolynomial.pderiv i P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg : Finsupp.weight (1 : Fin 4 → ℕ) m = 0 := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
  have hmi : m i = 0 := by
    have hle : m i ≤ ∑ j : Fin 4, m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    omega
  rw [MvPolynomial.pderiv_monomial, hmi, Nat.cast_zero, mul_zero, map_zero]

lemma pderiv_mem_homogSubZ {m : ℤ} {P : Poly4 K} (hP : P ∈ homogSubZ K m) (i : Fin 4) :
    MvPolynomial.pderiv i P ∈ homogSubZ K (m - 1) := by
  unfold homogSubZ at hP ⊢
  by_cases hm1 : 0 ≤ m - 1
  · have hm : 0 ≤ m := by omega
    simp only [hm, hm1, ↓reduceIte] at hP ⊢
    have hto : m.toNat = (m - 1).toNat + 1 := by omega
    rw [hto] at hP
    exact pderiv_isHomogeneous_poly hP i
  · simp only [hm1, ↓reduceIte, Submodule.mem_bot]
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte] at hP
      have hto : m.toNat = 0 := by omega
      rw [hto] at hP
      exact pderiv_isHomogeneous_zero hP i
    · simp only [hm, ↓reduceIte, Submodule.mem_bot] at hP
      rw [hP, map_zero]

lemma mul_mem_homogSubZ {m₁ m₂ : ℤ} {P Q : Poly4 K}
    (hP : P ∈ homogSubZ K m₁) (hQ : Q ∈ homogSubZ K m₂) :
    P * Q ∈ homogSubZ K (m₁ + m₂) := by
  unfold homogSubZ at hP hQ ⊢
  by_cases h1 : 0 ≤ m₁
  · by_cases h2 : 0 ≤ m₂
    · have h12 : 0 ≤ m₁ + m₂ := by omega
      simp only [h1, h2, h12, ↓reduceIte] at hP hQ ⊢
      have hto : (m₁ + m₂).toNat = m₁.toNat + m₂.toNat := by omega
      rw [hto]
      exact hP.mul hQ
    · simp only [h2, ↓reduceIte, Submodule.mem_bot] at hQ
      rw [hQ, mul_zero]; exact Submodule.zero_mem _
  · simp only [h1, ↓reduceIte, Submodule.mem_bot] at hP
    rw [hP, zero_mul]; exact Submodule.zero_mem _

lemma homogProjZ_pderiv (m : ℤ) (i : Fin 4) (P : Poly4 K) :
    homogProjZ K m (MvPolynomial.pderiv i P) =
      MvPolynomial.pderiv i (homogProjZ K (m + 1) P) := by
  unfold homogProjZ
  by_cases hm : 0 ≤ m
  · have hm1 : 0 ≤ m + 1 := by omega
    simp only [hm, hm1, ↓reduceIte]
    have hto : (m + 1).toNat = m.toNat + 1 := by omega
    rw [hto]
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv,
        MvPolynomial.coeff_pderiv, MvPolynomial.coeff_homogeneousComponent]
    have hw : (e + Finsupp.single i 1).degree = e.degree + 1 := by
      rw [map_add, Finsupp.degree_single]
    rw [hw]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · simp
  · simp only [hm, ↓reduceIte]
    by_cases hm1 : 0 ≤ m + 1
    · simp only [hm1, ↓reduceIte]
      have hto : (m + 1).toNat = 0 := by omega
      rw [hto]
      exact (pderiv_isHomogeneous_zero (MvPolynomial.homogeneousComponent_isHomogeneous 0 P) i).symm
    · simp only [hm1, ↓reduceIte, LinearMap.zero_apply, map_zero]

lemma smooth_H_ne_zero {H : Poly4 K} (hH : H.IsHomogeneous 6) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) :
    H ≠ 0 := by
  intro h0
  subst h0
  have hp0 := hpow 0
  have hspan0 : Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i (0 : Poly4 K)) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩; exact map_zero _
  rw [hspan0, Submodule.mem_bot] at hp0
  exact pow_ne_zero D (MvPolynomial.X_ne_zero 0) hp0

/-! ### Recursive Equivalence Between `DeRhamAlg K (Poly4 K)` and `KoszulObj` -/

/-- Augmentation `DeRhamAlg K S →ₐ[S] S` sending all 1-forms to `0`. -/
def deRhamAugS : DeRhamAlg K (Poly4 K) →ₐ[Poly4 K] Poly4 K :=
  ExteriorAlgebra.lift (Poly4 K) ⟨0, fun _ => by simp⟩

@[simp] lemma deRhamAugS_algebraMap (a : Poly4 K) :
    deRhamAugS (K := K) (algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) a) = a :=
  AlgHom.commutes _ a

@[simp] lemma deRhamAugS_ι (ω : KaehlerDifferential K (Poly4 K)) :
    deRhamAugS (K := K) (ExteriorAlgebra.ι (Poly4 K) ω) = 0 := by
  simp [deRhamAugS]

/-- Constant-coefficient exterior `K`-subalgebra `⋀_K (K⁴) ⊆ DeRhamAlg K S` generated by `dx₀..dx₃`. -/
def constDeRhamAlg (K : Type u) [Field K] [CharZero K] :
    Subalgebra K (DeRhamAlg K (Poly4 K)) :=
  Algebra.adjoin K (Set.range fun i : Fin 4 => ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i))

lemma ι_polyBasis_mem_constDeRhamAlg (i : Fin 4) :
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈ constDeRhamAlg K :=
  Algebra.subset_adjoin ⟨i, rfl⟩

lemma ιMulti_polyBasis_mem_constDeRhamAlg {q : ℕ} (idx : Fin q → Fin 4) :
    ExteriorAlgebra.ιMulti (Poly4 K) q (polyBasis (K := K) ∘ idx) ∈ constDeRhamAlg K := by
  rw [ExteriorAlgebra.ιMulti_apply]
  refine list_prod_mem fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact ι_polyBasis_mem_constDeRhamAlg (idx k)

lemma deRhamParity_mem_constDeRhamAlg {z : DeRhamAlg K (Poly4 K)} (hz : z ∈ constDeRhamAlg K) :
    deRhamParity K (Poly4 K) z ∈ constDeRhamAlg K := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    rw [deRhamParity_ι]
    exact neg_mem (ι_polyBasis_mem_constDeRhamAlg i)
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

lemma deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    deRhamTotalDiff K (Poly4 K) z = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [polyBasis_apply, deRhamTotalDiff_ι_D]
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (algebraMap K (Poly4 K) c) := rfl
    rw [hc, deRhamTotalDiff_algebraMap, Derivation.map_algebraMap, map_zero]
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro x y _ _ hx hy; rw [deRhamTotalDiff_mul, hx, hy, zero_mul, mul_zero, add_zero]

lemma projKer_mem_constDeRhamAlg (i : Fin 4) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z ∈ constDeRhamAlg K := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    rw [projKer_ι]
    by_cases hji : j = i
    · subst hji
      have hb : (polyBasis (K := K)).coord j (polyBasis (K := K) j) = 1 := by
        simp [Module.Basis.coord_apply]
      rw [hb, one_smul, sub_self, map_zero]; exact zero_mem _
    · have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, Ne.symm hji]
      rw [hb, zero_smul, sub_zero]; exact ι_polyBasis_mem_constDeRhamAlg j
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

lemma interiorContraction_mem_constDeRhamAlg (i : Fin 4) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    interiorContraction ((polyBasis (K := K)).coord i) z ∈ constDeRhamAlg K := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    rw [interiorContraction_ι]
    by_cases hji : j = i
    · subst hji
      have hb : (polyBasis (K := K)).coord j (polyBasis (K := K) j) = 1 := by
        simp [Module.Basis.coord_apply]
      rw [hb, map_one]; exact one_mem _
    · have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, Ne.symm hji]
      rw [hb, map_zero]; exact zero_mem _
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, interiorContraction_algebraMap]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y hx_m _ hx hy
    rw [interiorContraction_mul]
    exact add_mem (mul_mem hx (by assumption)) (mul_mem (deRhamParity_mem_constDeRhamAlg hx_m) hy)

lemma deRhamAugS_mem_homogSubZ_zero {z : DeRhamAlg K (Poly4 K)} (hz : z ∈ constDeRhamAlg K) :
    deRhamAugS (K := K) z ∈ homogSubZ K 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩; rw [deRhamAugS_ι]; exact Submodule.zero_mem _
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, deRhamAugS_algebraMap]
    change (MvPolynomial.C c : Poly4 K).IsHomogeneous 0
    exact MvPolynomial.isHomogeneous_C (Fin 4) c
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    have hmul := mul_mem_homogSubZ hx hy
    simpa using hmul

/-- Recursive map `DeRhamAlg K S →ₗ[S] KoszulObj (l.map f) S q` splitting off `dx_i` for `i ∈ l`. -/
def extToKoszul (f : Fin 4 → Poly4 K) :
    (l : List (Fin 4)) → (q : ℕ) → DeRhamAlg K (Poly4 K) →ₗ[Poly4 K] KoszulObj (l.map f) (Poly4 K) q
  | [], 0 => (deRhamAugS (K := K)).toLinearMap
  | [], _ + 1 => 0
  | i :: tl, 0 =>
    (extToKoszul f tl 0).comp
      (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)).toLinearMap
  | i :: tl, q + 1 =>
    LinearMap.prod
      ((extToKoszul f tl (q + 1)).comp
        (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)).toLinearMap)
      ((extToKoszul f tl q).comp (interiorContraction ((polyBasis (K := K)).coord i)))

/-- Recursive inverse `KoszulObj (l.map f) S q →ₗ[S] DeRhamAlg K S`. -/
def koszulToExt (f : Fin 4 → Poly4 K) :
    (l : List (Fin 4)) → (q : ℕ) → KoszulObj (l.map f) (Poly4 K) q →ₗ[Poly4 K] DeRhamAlg K (Poly4 K)
  | [], 0 => Algebra.linearMap (Poly4 K) (DeRhamAlg K (Poly4 K))
  | [], _ + 1 => 0
  | _ :: tl, 0 => koszulToExt f tl 0
  | i :: tl, q + 1 =>
    { toFun := fun xy =>
        koszulToExt f tl (q + 1) xy.1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q xy.2
      map_add' := fun x y => by
        change koszulToExt f tl (q + 1) (x.1 + y.1) +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q (x.2 + y.2) = _
        rw [map_add, map_add, mul_add]; abel
      map_smul' := fun s x => by
        change koszulToExt f tl (q + 1) (s • x.1) +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q (s • x.2) = _
        rw [map_smul, map_smul, mul_smul_comm, smul_add]; rfl }

lemma koszulToExt_mem_exteriorPower (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    koszulToExt (K := K) f l q x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
  induction l generalizing q with
  | nil =>
    cases q with
    | zero =>
      let x0 : Poly4 K := x
      exact ⟨x0, by change x0 • (1 : DeRhamAlg K (Poly4 K)) = algebraMap (Poly4 K) _ x0; rw [Algebra.smul_def, mul_one]⟩
    | succ _ => exact Submodule.zero_mem _
  | cons i tl ih =>
    cases q with
    | zero => exact ih 0 x
    | succ q' =>
      refine Submodule.add_mem _ (ih (q' + 1) x.1) ?_
      have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈
          ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have hmul := (deRhamWedge K (Poly4 K) 1 q' ⟨_, h1⟩ ⟨_, ih q' x.2⟩).2
      rw [deRhamWedge_coe, Nat.add_comm 1 q'] at hmul
      exact hmul

lemma projSubset_comp_of_subset {T₁ T₂ : Finset (Fin 4)} (hle : T₁ ⊆ T₂)
    (z : DeRhamAlg K (Poly4 K)) :
    projSubset (polyBasis (K := K)) T₂ (projSubset (polyBasis (K := K)) T₁ z) =
      projSubset (polyBasis (K := K)) T₁ z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, AlgHom.commutes]
  | ι ω =>
    rw [projSubset_ι, map_sum (ExteriorAlgebra.ι (Poly4 K)), map_sum (projSubset (polyBasis (K := K)) T₂)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, map_smul, projSubset_ι, Finset.sum_eq_single j]
    · have hb : (polyBasis (K := K)).coord j (polyBasis (K := K) j) = 1 := by
        simp [Module.Basis.coord_apply]
      rw [hb, one_smul]
    · intro k _ hkj
      have hb : (polyBasis (K := K)).coord k (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, hkj]
      rw [hb, zero_smul]
    · intro hnot; exact absurd (hle hj) hnot
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv]

lemma projSubset_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    projSubset (polyBasis (K := K)) l.toFinset (koszulToExt (K := K) f l q x) =
      koszulToExt (K := K) f l q x := by
  induction l generalizing q with
  | nil =>
    cases q with
    | zero =>
      let x0 : Poly4 K := x
      change projSubset (polyBasis (K := K)) ∅ (algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0) = _
      exact AlgHom.commutes _ x0
    | succ _ => exact map_zero _
  | cons i tl ih =>
    have hle : tl.toFinset ⊆ (i :: tl).toFinset := by
      intro j hj; simp [List.mem_toFinset] at hj ⊢; exact Or.inr hj
    have hsub : ∀ z, projSubset (polyBasis (K := K)) tl.toFinset z = z →
        projSubset (polyBasis (K := K)) (i :: tl).toFinset z = z := fun z hz => by
      rw [← hz, projSubset_comp_of_subset hle z]
    cases q with
    | zero => exact hsub _ (ih 0 x)
    | succ q' =>
      change projSubset (polyBasis (K := K)) (i :: tl).toFinset
          (koszulToExt f tl (q' + 1) x.1 +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x.2) = _
      rw [map_add, map_mul, hsub _ (ih (q' + 1) x.1), hsub _ (ih q' x.2)]
      congr 2
      rw [projSubset_ι, Finset.sum_eq_single i]
      · have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) i) = 1 := by
          simp [Module.Basis.coord_apply]
        rw [hb, one_smul]
      · intro k _ hki
        have hb : (polyBasis (K := K)).coord k (polyBasis (K := K) i) = 0 := by
          simp [Module.Basis.coord_apply, hki]
        rw [hb, zero_smul]
      · intro hnot; exfalso; exact hnot (by simp)

lemma interiorContraction_of_not_mem_projSubset {i : Fin 4} {T : Finset (Fin 4)} (hi : i ∉ T)
    (z : DeRhamAlg K (Poly4 K)) (hz : projSubset (polyBasis (K := K)) T z = z) :
    interiorContraction ((polyBasis (K := K)).coord i) z = 0 := by
  have hall : ∀ y : DeRhamAlg K (Poly4 K),
      interiorContraction ((polyBasis (K := K)).coord i) (projSubset (polyBasis (K := K)) T y) = 0 := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap a => rw [AlgHom.commutes, interiorContraction_algebraMap]
    | ι ω =>
      rw [projSubset_ι, map_sum (ExteriorAlgebra.ι (Poly4 K)),
          map_sum (interiorContraction ((polyBasis (K := K)).coord i))]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [map_smul, map_smul, interiorContraction_ι]
      have hji : i ≠ j := fun heq => hi (heq ▸ hj)
      have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, hji]
      rw [hb, map_zero, smul_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | mul u v hu hv =>
      rw [map_mul, interiorContraction_mul, hu, hv, zero_mul, mul_zero, add_zero]
  rw [← hz]
  exact hall z

lemma projKer_of_not_mem_projSubset {i : Fin 4} {T : Finset (Fin 4)} (hi : i ∉ T)
    (z : DeRhamAlg K (Poly4 K)) (hz : projSubset (polyBasis (K := K)) T z = z) :
    projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z = z := by
  have h1 := projKer_add_wedge_contraction ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z
  rw [interiorContraction_of_not_mem_projSubset hi z hz, mul_zero, add_zero] at h1
  exact h1

lemma extToKoszul_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    extToKoszul (K := K) f l q (koszulToExt (K := K) f l q x) = x := by
  induction l generalizing q with
  | nil =>
    cases q with
    | zero => exact deRhamAugS_algebraMap x
    | succ _ => exact Subsingleton.elim (α := PUnit) _ _
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ tl.toFinset := by simpa using hl.1
    cases q with
    | zero =>
      change extToKoszul f tl 0
          (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) (koszulToExt f tl 0 x)) = x
      rw [projKer_of_not_mem_projSubset hi _ (projSubset_koszulToExt f tl 0 x)]
      exact ih hl.2 0 x
    | succ q' =>
      refine Prod.ext ?_ ?_
      · change extToKoszul f tl (q' + 1)
            (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)
              (koszulToExt f tl (q' + 1) x.1 +
                ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x.2)) = x.1
        have hker_i : projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)
            (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) = 0 := by
          rw [projKer_ι]
          have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) i) = 1 := by
            simp [Module.Basis.coord_apply]
          rw [hb, one_smul, sub_self, map_zero]
        rw [map_add, map_mul, hker_i, zero_mul, add_zero,
            projKer_of_not_mem_projSubset hi _ (projSubset_koszulToExt f tl (q' + 1) x.1)]
        exact ih hl.2 (q' + 1) x.1
      · change extToKoszul f tl q'
            (interiorContraction ((polyBasis (K := K)).coord i)
              (koszulToExt f tl (q' + 1) x.1 +
                ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x.2)) = x.2
        rw [map_add, interiorContraction_of_not_mem_projSubset hi _
              (projSubset_koszulToExt f tl (q' + 1) x.1), zero_add,
            interiorContraction_mul, interiorContraction_ι,
            interiorContraction_of_not_mem_projSubset hi _
              (projSubset_koszulToExt f tl q' x.2), mul_zero, add_zero]
        have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) i) = 1 := by
          simp [Module.Basis.coord_apply]
        rw [hb, map_one, one_mul]
        exact ih hl.2 q' x.2

lemma koszulToExt_extToKoszul (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    {ω : DeRhamAlg K (Poly4 K)}
    (hω : ω ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)))
    (hsub : projSubset (polyBasis (K := K)) l.toFinset ω = ω) :
    koszulToExt (K := K) f l q (extToKoszul (K := K) f l q ω) = ω := by
  induction l generalizing q ω with
  | nil =>
    have h0 : projSubset (polyBasis (K := K)) ∅ ω = ω := by simpa using hsub
    obtain ⟨a, ha⟩ := projSubset_empty (polyBasis (K := K)) ω
    rw [h0] at ha
    cases q with
    | zero =>
      change algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (deRhamAugS ω) = ω
      rw [ha, deRhamAugS_algebraMap]
    | succ q' =>
      have ha0 : a = 0 := by
        have hmem : algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) a ∈
            ⋀[Poly4 K]^(q' + 1) (KaehlerDifferential K (Poly4 K)) := ha ▸ hω
        have hε : deRhamAugS (K := K) (algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) a) = 0 := by
          refine exteriorPower_basis_add_induction (polyBasis (K := K)) (q' + 1)
            (fun t => deRhamAugS (K := K) t = 0) (map_zero _)
            (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
            (fun c idx => ?_) hmem
          rw [map_smul, ExteriorAlgebra.ιMulti_apply]
          simp only [List.ofFn_succ, List.prod_cons, map_mul, Function.comp_apply, deRhamAugS_ι,
            zero_mul, smul_zero]
        rwa [deRhamAugS_algebraMap] at hε
      rw [ha, ha0, map_zero]; rfl
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ tl.toFinset := by simpa using hl.1
    have hsub' : projSubset (polyBasis (K := K)) (insert i tl.toFinset) ω = ω := by
      simpa using hsub
    have hsplit := projKer_add_wedge_contraction ((polyBasis (K := K)).coord i)
      (polyBasis (K := K) i) ω
    have hker_sub : projSubset (polyBasis (K := K)) tl.toFinset
        (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω) =
        projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω := by
      have h1 : projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω =
          projSubset (polyBasis (K := K)) tl.toFinset ω := by
        conv_lhs => rw [← hsub']
        exact projKer_comp_projSubset_insert (polyBasis (K := K)) hi ω
      rw [h1]
      exact projSubset_comp_of_subset Finset.Subset.rfl ω
    have hker_mem : projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω ∈
        ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
      refine exteriorPower_basis_add_induction (polyBasis (K := K)) q
        (fun t => projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) t ∈
          ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun c idx => ?_) hω
      rw [map_smul]
      refine Submodule.smul_mem _ c ?_
      have hιm : ∀ (k : ℕ) (g : Fin k → KaehlerDifferential K (Poly4 K)),
          projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)
              (ExteriorAlgebra.ιMulti (Poly4 K) k g) ∈
            ⋀[Poly4 K]^k (KaehlerDifferential K (Poly4 K)) := by
        intro k; induction k with
        | zero =>
          intro g
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 g = 1 := by simp [ExteriorAlgebra.ιMulti_apply]
          rw [h1, map_one]
          exact ⟨1, by rw [LinearMap.toSpanSingleton_apply, one_smul]⟩
        | succ k' ihk =>
          intro g
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) (k' + 1) g =
              ExteriorAlgebra.ι (Poly4 K) (g 0) * ExteriorAlgebra.ιMulti (Poly4 K) k' (Fin.tail g) := by
            simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
          rw [h1, map_mul, projKer_ι]
          have hdeg1 : ExteriorAlgebra.ι (Poly4 K)
              (g 0 - ((polyBasis (K := K)).coord i (g 0)) • polyBasis (K := K) i) ∈
              ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by
            rw [show (⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K))) =
                LinearMap.range (ExteriorAlgebra.ι (Poly4 K)) from pow_one _]
            exact ⟨g 0 - ((polyBasis (K := K)).coord i (g 0)) • polyBasis (K := K) i, rfl⟩
          have hmul := (deRhamWedge K (Poly4 K) 1 k' ⟨_, hdeg1⟩ ⟨_, ihk (Fin.tail g)⟩).2
          rw [deRhamWedge_coe, Nat.add_comm 1 k'] at hmul
          exact hmul
      exact hιm q (polyBasis (K := K) ∘ idx)
    cases q with
    | zero =>
      have hi0 : interiorContraction ((polyBasis (K := K)).coord i) ω = 0 :=
        interiorContraction_mem_exteriorPower_zero _ hω
      rw [hi0, mul_zero, add_zero] at hsplit
      change koszulToExt f tl 0
          (extToKoszul f tl 0 (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω)) = ω
      rw [ih hl.2 0 hker_mem hker_sub, hsplit]
    | succ q' =>
      have hint_sub : projSubset (polyBasis (K := K)) tl.toFinset
          (interiorContraction ((polyBasis (K := K)).coord i) ω) =
          interiorContraction ((polyBasis (K := K)).coord i) ω := by
        rw [← hsub']
        exact projSubset_interiorContraction_insert (polyBasis (K := K)) hi ω
      have hint_mem : interiorContraction ((polyBasis (K := K)).coord i) ω ∈
          ⋀[Poly4 K]^q' (KaehlerDifferential K (Poly4 K)) :=
        interiorContraction_mem_exteriorPower _ hω
      change koszulToExt f tl (q' + 1)
            (extToKoszul f tl (q' + 1)
              (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω)) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) *
            koszulToExt f tl q'
              (extToKoszul f tl q' (interiorContraction ((polyBasis (K := K)).coord i) ω)) = ω
      rw [ih hl.2 (q' + 1) hker_mem hker_sub, ih hl.2 q' hint_mem hint_sub, hsplit]

/-- **Exact Intertwining of Wedge Product with `koszulD`:**
`(∑ j ∈ l, f j • dx_j) ∧ koszulToExt f l q x = koszulToExt f l (q + 1) (koszulD (l.map f) S q x)`! -/
lemma wedge_mul_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    (∑ j ∈ l.toFinset, f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)) *
        koszulToExt (K := K) f l q x =
      koszulToExt (K := K) f l (q + 1) (koszulD (l.map f) (Poly4 K) q x) := by
  induction l generalizing q with
  | nil =>
    cases q <;> simp [koszulToExt]
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ tl.toFinset := by simpa using hl.1
    set α := ∑ j ∈ tl.toFinset, f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)
    have hsum : (∑ j ∈ (i :: tl).toFinset,
        f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)) =
        f i • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) + α := by
      simpa [α] using Finset.sum_insert hi
    have hα_anti : α * ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) =
        -(ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * α) := by
      have hp : deRhamParity K (Poly4 K) α = -α := by
        dsimp only [α]
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, deRhamParity_ι, smul_neg]
      have hcomm := deRhamParity_mul_ι_comm K (Poly4 K) α (polyBasis (K := K) i)
      rw [hp, neg_mul] at hcomm
      exact neg_eq_iff_eq_neg.mp hcomm
    rw [hsum]
    cases q with
    | zero =>
      let x0 : KoszulObj (tl.map f) (Poly4 K) 0 := x
      change (f i • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) + α) *
          koszulToExt f tl 0 x0 =
        koszulToExt f tl 1 (koszulD (tl.map f) (Poly4 K) 0 x0) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) *
            koszulToExt f tl 0 (f i • x0)
      rw [add_mul, ih hl.2 0 x0, map_smul (koszulToExt f tl 0), smul_mul_assoc, mul_smul_comm, add_comm]
    | succ q' =>
      let x1 : KoszulObj (tl.map f) (Poly4 K) (q' + 1) := x.1
      let x2 : KoszulObj (tl.map f) (Poly4 K) q' := x.2
      change (f i • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) + α) *
          (koszulToExt f tl (q' + 1) x1 +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x2) =
        koszulToExt f tl (q' + 2) (koszulD (tl.map f) (Poly4 K) (q' + 1) x1) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) *
            koszulToExt f tl (q' + 1) (f i • x1 - koszulD (tl.map f) (Poly4 K) q' x2)
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
          ← mul_assoc (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)),
          ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero, add_zero, ← mul_assoc, hα_anti,
          neg_mul, mul_assoc, ih hl.2 (q' + 1) x1, ih hl.2 q' x2, map_sub,
          map_smul (koszulToExt f tl (q' + 1)), mul_sub, mul_smul_comm]
      abel

/-- The ordered list `[0, 1, 2, 3]` of all four coordinate indices. -/
def allIdx4 : List (Fin 4) := [0, 1, 2, 3]

lemma allIdx4_nodup : allIdx4.Nodup := by decide

lemma allIdx4_toFinset : allIdx4.toFinset = Finset.univ := by decide

/-- Full `S`-linear equivalence `deRhamModule K (Poly4 K) q ≃ₗ[Poly4 K] KoszulObj (allIdx4.map f) S q`. -/
def polyDeRhamEquivKoszul (f : Fin 4 → Poly4 K) (q : ℕ) :
    deRhamModule K (Poly4 K) q ≃ₗ[Poly4 K] KoszulObj (allIdx4.map f) (Poly4 K) q where
  toFun ω := extToKoszul f allIdx4 q ω.1
  invFun x := ⟨koszulToExt f allIdx4 q x, koszulToExt_mem_exteriorPower f allIdx4 q x⟩
  left_inv ω := Subtype.ext (koszulToExt_extToKoszul f allIdx4 allIdx4_nodup q ω.2
    (by rw [allIdx4_toFinset]; exact projSubset_univ (polyBasis (K := K)) ω.1))
  right_inv x := extToKoszul_koszulToExt f allIdx4 allIdx4_nodup q x
  map_add' x y := map_add (extToKoszul f allIdx4 q) x.1 y.1
  map_smul' s x := map_smul (extToKoszul f allIdx4 q) s x.1

lemma exteriorPower_poly_eq_zero_of_gt_four {q : ℕ} (hq : 4 < q)
    (ω : deRhamModule K (Poly4 K) q) : ω = 0 := by
  apply (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).injective
  have hsub := koszulObj_subsingleton_of_gt (L := K) (allIdx4.map (fun _ => (0 : Poly4 K))) q
    (by simp [allIdx4]; omega)
  exact hsub.elim _ _

/-- For `H ∈ Poly4 K`, `ι(D H)` matches the Koszul 1-form `∑_i ∂_i H • dx_i`. -/
lemma ι_D_eq_sum_pderiv (H : Poly4 K) :
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) =
      ∑ j ∈ allIdx4.toFinset,
        MvPolynomial.pderiv j H • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j) := by
  rw [allIdx4_toFinset, poly_D_eq_sum_pderiv, map_sum]
  refine Finset.sum_congr rfl fun j _ => map_smul _ _ _

lemma dH_wedge_eq_koszulD (H : Poly4 K) (q : ℕ) (ω : deRhamModule K (Poly4 K) q) :
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 =
      koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 (q + 1)
        (koszulD (allIdx4.map (fun i => MvPolynomial.pderiv i H)) (Poly4 K) q
          (polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q ω)) := by
  rw [ι_D_eq_sum_pderiv,
      ← wedge_mul_koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 allIdx4_nodup q,
      show koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 q
          (polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q ω) = ω.1 from
        congrArg Subtype.val ((polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q).left_inv ω)]

/-- Uniform homogeneity predicate on `KoszulObj fs (Poly4 K) q`: every polynomial leaf lies in
`homogSubZ K m`. Works uniformly on any list `fs` without `List.map Prod.fst` mismatches. -/
def koszulAllInHomog (m : ℤ) : (fs : List (Poly4 K)) → (q : ℕ) → KoszulObj fs (Poly4 K) q → Prop
  | [], 0, x => x ∈ homogSubZ K m
  | [], _ + 1, _ => True
  | _ :: fs, 0, x => koszulAllInHomog m fs 0 x
  | _ :: fs, q + 1, x => koszulAllInHomog m fs (q + 1) x.1 ∧ koszulAllInHomog m fs q x.2

lemma koszulAllInHomog_zero (m : ℤ) (fs : List (Poly4 K)) (q : ℕ) :
    koszulAllInHomog (K := K) m fs q 0 := by
  induction fs generalizing q with
  | nil => cases q <;> [exact Submodule.zero_mem _; trivial]
  | cons _ tl ih => cases q <;> [exact ih 0; exact ⟨ih _, ih _⟩]

lemma koszulAllInHomog_add (m : ℤ) (fs : List (Poly4 K)) (q : ℕ)
    {x y : KoszulObj fs (Poly4 K) q}
    (hx : koszulAllInHomog (K := K) m fs q x) (hy : koszulAllInHomog (K := K) m fs q y) :
    koszulAllInHomog (K := K) m fs q (x + y) := by
  induction fs generalizing q with
  | nil => cases q <;> [exact Submodule.add_mem _ hx hy; trivial]
  | cons _ tl ih => cases q <;> [exact ih 0 hx hy; exact ⟨ih _ hx.1 hy.1, ih _ hx.2 hy.2⟩]

lemma koszulAllInHomog_smul_poly {m₁ m₂ : ℤ} {p : Poly4 K} (hp : p ∈ homogSubZ K m₁)
    (fs : List (Poly4 K)) (q : ℕ) {x : KoszulObj fs (Poly4 K) q}
    (hx : koszulAllInHomog (K := K) m₂ fs q x) :
    koszulAllInHomog (K := K) (m₁ + m₂) fs q (p • x) := by
  induction fs generalizing q with
  | nil => cases q <;> [exact mul_mem_homogSubZ hp hx; trivial]
  | cons _ tl ih => cases q <;> [exact ih 0 hx; exact ⟨ih _ hx.1, ih _ hx.2⟩]

lemma koszulAllInHomog_smul_K (m : ℤ) (fs : List (Poly4 K)) (q : ℕ) (c : K)
    {x : KoszulObj fs (Poly4 K) q} (hx : koszulAllInHomog (K := K) m fs q x) :
    koszulAllInHomog (K := K) m fs q ((MvPolynomial.C c : Poly4 K) • x) := by
  have hc : (MvPolynomial.C c : Poly4 K) ∈ homogSubZ K 0 := by
    unfold homogSubZ; simp only [le_refl, ↓reduceIte, Int.toNat_zero]
    exact MvPolynomial.isHomogeneous_C (Fin 4) c
  simpa [zero_add] using koszulAllInHomog_smul_poly hc fs q hx

/-- Homogeneous total-weight `w : ℤ` submodule of `deRhamModule K (Poly4 K) q`:
a `q`-form has total weight `w` iff every polynomial coefficient in the `dx_I` basis is
homogeneous of degree `w - q` (`0` if `w < q`). -/
def polyFormWeight (K : Type u) [Field K] [CharZero K] (w : ℤ) (q : ℕ) :
    Submodule K (deRhamModule K (Poly4 K) q) where
  carrier := { ω | koszulAllInHomog (K := K) (w - q) (allIdx4.map (fun _ => (0 : Poly4 K))) q
    (extToKoszul (K := K) (fun _ => 0) allIdx4 q ω.1) }
  zero_mem' := by
    change koszulAllInHomog (w - q) _ q (extToKoszul (fun _ => 0) allIdx4 q 0)
    rw [map_zero]; exact koszulAllInHomog_zero _ _ _
  add_mem' {x y} hx hy := by
    change koszulAllInHomog (w - q) _ q (extToKoszul (fun _ => 0) allIdx4 q (x.1 + y.1))
    rw [map_add]; exact koszulAllInHomog_add _ _ _ hx hy
  smul_mem' c {x} hx := by
    change koszulAllInHomog (w - q) _ q (extToKoszul (fun _ => 0) allIdx4 q (c • x.1))
    rw [← algebraMap_smul (Poly4 K) c x.1, map_smul]
    exact koszulAllInHomog_smul_K _ _ _ c hx

/-- Helper: `koszulGradeSub` with uniform degree `d` equals `koszulAllInHomog` shifted by
`-d * (ds.length - q)`. -/
lemma mem_koszulGradeSub_uniform (ds : List (Poly4 K × ℕ)) (d : ℕ)
    (hd : ∀ p ∈ ds, p.2 = d) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (Poly4 K) q) :
    x ∈ koszulGradeSub (L := K) ds m q ↔
      koszulAllInHomog (K := K) (m - (d : ℤ) * ((ds.length : ℤ) - q)) (ds.map Prod.fst) q x := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero =>
      change x ∈ homogSubZ K m ↔ x ∈ homogSubZ K (m - (d : ℤ) * ((0 : ℤ) - 0))
      simp
    | succ n =>
      exact ⟨fun _ => trivial, fun _ => trivial⟩
  | cons gd tl ih =>
    rcases gd with ⟨g, d'⟩
    have hd' : d' = d := hd (g, d') (by simp)
    have htl : ∀ p ∈ tl, p.2 = d := fun p hp => hd p (by simp [hp])
    subst hd'
    cases q with
    | zero =>
      let x0 : KoszulObj (tl.map Prod.fst) (Poly4 K) 0 := x
      change x0 ∈ koszulGradeSub (L := K) tl (m - d') 0 ↔
        koszulAllInHomog (m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (0 : ℕ))) (tl.map Prod.fst) 0 x0
      rw [ih htl (m - d') 0 x0]
      have heq : (m - (d' : ℤ)) - (d' : ℤ) * ((tl.length : ℤ) - (0 : ℕ)) =
          m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (0 : ℕ)) := by
        push_cast; ring
      rw [heq]
    | succ q' =>
      change (x.1 ∈ koszulGradeSub (L := K) tl (m - d') (q' + 1) ∧
              x.2 ∈ koszulGradeSub (L := K) tl m q') ↔
        (koszulAllInHomog (m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)))
            (tl.map Prod.fst) (q' + 1) x.1 ∧
         koszulAllInHomog (m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)))
            (tl.map Prod.fst) q' x.2)
      rw [ih htl (m - d') (q' + 1) x.1, ih htl m q' x.2]
      have h1 : (m - (d' : ℤ)) - (d' : ℤ) * ((tl.length : ℤ) - (q' + 1 : ℕ)) =
          m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)) := by
        push_cast; ring
      have h2 : m - (d' : ℤ) * ((tl.length : ℤ) - (q' : ℕ)) =
          m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)) := by
        push_cast; ring
      rw [h1, h2]

/-- On the concrete 4-element list `allIdx4`, `koszulAllInHomog` of `extToKoszul f allIdx4 q ω`
is independent of `f`! -/
lemma mem_polyFormWeight_iff_any (f : Fin 4 → Poly4 K) (w : ℤ) (q : ℕ)
    (ω : deRhamModule K (Poly4 K) q) :
    ω ∈ polyFormWeight K w q ↔
      koszulAllInHomog (K := K) (w - q) (allIdx4.map f) q (extToKoszul (K := K) f allIdx4 q ω.1) := by
  have hall : ∀ (l : List (Fin 4)) (r : ℕ) (z : DeRhamAlg K (Poly4 K)),
      koszulAllInHomog (K := K) (w - q) (l.map (fun _ => (0 : Poly4 K))) r
        (extToKoszul (K := K) (fun _ => 0) l r z) ↔
      koszulAllInHomog (K := K) (w - q) (l.map f) r (extToKoszul (K := K) f l r z) := by
    intro l
    induction l with
    | nil =>
      intro r z; cases r <;> rfl
    | cons i tl ih =>
      intro r z
      cases r with
      | zero => exact ih 0 _
      | succ r' =>
        change (koszulAllInHomog (w - q) (tl.map fun _ => 0) (r' + 1)
                  (extToKoszul (fun _ => 0) tl (r' + 1) (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z)) ∧
                koszulAllInHomog (w - q) (tl.map fun _ => 0) r'
                  (extToKoszul (fun _ => 0) tl r' (interiorContraction ((polyBasis (K := K)).coord i) z))) ↔
          (koszulAllInHomog (w - q) (tl.map f) (r' + 1)
              (extToKoszul f tl (r' + 1) (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z)) ∧
           koszulAllInHomog (w - q) (tl.map f) r'
              (extToKoszul f tl r' (interiorContraction ((polyBasis (K := K)).coord i) z)))
        rw [ih (r' + 1), ih r']
  exact hall allIdx4 q ω.1

/-- **Vanishing Below Exterior Degree:** if `w < q`, then `polyFormWeight K w q = ⊥`! -/
lemma polyFormWeight_eq_bot_of_lt {w : ℤ} {q : ℕ} (hw : w < q) :
    polyFormWeight K w q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ω hω
  apply (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).injective
  rw [map_zero]
  have hmem : ∀ (fs : List (Poly4 K)) (m : ℤ) (r : ℕ)
      (x : KoszulObj fs (Poly4 K) r),
      m < 0 → koszulAllInHomog (K := K) m fs r x → x = 0 := by
    intro fs; induction fs with
    | nil =>
      intro m r x hm hx
      cases r with
      | zero =>
        change x ∈ homogSubZ K m at hx
        unfold homogSubZ at hx
        simp only [not_le.mpr hm, ↓reduceIte] at hx
        exact hx
      | succ _ => exact Subsingleton.elim (α := PUnit) _ _
    | cons g tl ih =>
      intro m r x hm hx
      cases r with
      | zero => exact ih m 0 x hm hx
      | succ r' =>
        exact Prod.ext (ih m (r' + 1) x.1 hm hx.1) (ih m r' x.2 hm hx.2)
  exact hmem (allIdx4.map (fun _ => (0 : Poly4 K))) (w - q) q
    (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q ω) (by omega) hω

/-- **Homogeneous Koszul Exactness on Polynomial Forms (`dH ∧ -`):**
For any smooth degree-6 `H` (`X_j^D ∈ (∂_0 H, ∂_1 H, ∂_2 H, ∂_3 H)`):
1. `q = 0`: `ι(D H) * ω = 0 → ω = 0`.
2. `q ∈ {1, 2, 3}`: every `ω ∈ polyFormWeight K w q` with `ι(D H) * ω = 0` is `ι(D H) * η` for some
   `η ∈ polyFormWeight K (w - 6) (q - 1)`! -/
theorem dH_wedge_exact_homog (H : Poly4 K) (hH : H.IsHomogeneous 6)
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) :
    (∀ ω : deRhamModule K (Poly4 K) 0,
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 → ω = 0) ∧
    (∀ (q : ℕ) (hq : q < 3) (w : ℤ) (ω : deRhamModule K (Poly4 K) (q + 1)),
      ω ∈ polyFormWeight K w (q + 1) →
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 →
      ∃ η : deRhamModule K (Poly4 K) q,
        η ∈ polyFormWeight K (w - 6) q ∧
        ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * η.1 = ω.1) := by
  let f : Fin 4 → Poly4 K := fun i => MvPolynomial.pderiv i H
  let ds : List (Poly4 K × ℕ) := allIdx4.map fun i => (f i, 5)
  have hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2 := by
    intro gd hgd
    simp only [ds, List.mem_map] at hgd
    obtain ⟨i, _, rfl⟩ := hgd
    exact pderiv_isHomogeneous_poly hH i
  have hds5 : ∀ gd ∈ ds, gd.2 = 5 := by
    intro gd hgd; simp only [ds, List.mem_map] at hgd; obtain ⟨_, _, rfl⟩ := hgd; rfl
  obtain ⟨hex0, hex1, hex2, hex3⟩ := koszul_exact_of_powers_mem f D hpow
  constructor
  · intro ω h0
    have hkd : koszulD (allIdx4.map f) (Poly4 K) 0 (polyDeRhamEquivKoszul f 0 ω) = 0 := by
      have h1 := dH_wedge_eq_koszulD H 0 ω
      rw [h0] at h1
      have h2 := congrArg (extToKoszul f allIdx4 1) h1.symm
      rw [map_zero, extToKoszul_koszulToExt f allIdx4 allIdx4_nodup 1] at h2
      exact h2
    have h0' : polyDeRhamEquivKoszul f 0 ω = 0 := hex0 _ hkd
    exact (polyDeRhamEquivKoszul f 0).injective (h0'.trans (map_zero _).symm)
  · intro q hq w ω hω_wt h0
    have hkd : koszulD (allIdx4.map f) (Poly4 K) (q + 1) (polyDeRhamEquivKoszul f (q + 1) ω) = 0 := by
      have h1 := dH_wedge_eq_koszulD H (q + 1) ω
      rw [h0] at h1
      have h2 := congrArg (extToKoszul f allIdx4 (q + 2)) h1.symm
      rw [map_zero, extToKoszul_koszulToExt f allIdx4 allIdx4_nodup (q + 2)] at h2
      exact h2
    have hex : ∃ y : KoszulObj (allIdx4.map f) (Poly4 K) q,
        koszulD (allIdx4.map f) (Poly4 K) q y = polyDeRhamEquivKoszul f (q + 1) ω := by
      interval_cases q
      · exact hex1 _ hkd
      · exact hex2 _ hkd
      · exact hex3 _ hkd
    obtain ⟨y, hy⟩ := hex
    let m : ℤ := (w - ((q + 1 : ℕ) : ℤ)) + 5 * ((4 : ℤ) - ((q + 1 : ℕ) : ℤ))
    have hω_mem : polyDeRhamEquivKoszul f (q + 1) ω ∈ koszulGradeSub (L := K) ds m (q + 1) := by
      have h1 := (mem_polyFormWeight_iff_any f w (q + 1) ω).mp hω_wt
      have h2 := (mem_koszulGradeSub_uniform ds 5 hds5 m (q + 1)
        (polyDeRhamEquivKoszul f (q + 1) ω)).mpr
      have hm_eq : m - ((5 : ℕ) : ℤ) * ((ds.length : ℤ) - ((q + 1 : ℕ) : ℤ)) = w - ((q + 1 : ℕ) : ℤ) := by
        have hlen : ds.length = 4 := rfl
        rw [hlen]; dsimp only [m]; push_cast; ring
      rw [hm_eq] at h2
      exact h2 h1
    let y' : KoszulObj (allIdx4.map f) (Poly4 K) q := koszulGradeProj (L := K) ds m q y
    have hy'_mem : y' ∈ koszulGradeSub (L := K) ds m q := koszulGradeProj_mem ds m q y
    have hy'_d : koszulD (allIdx4.map f) (Poly4 K) q y' = polyDeRhamEquivKoszul f (q + 1) ω := by
      change koszulD (ds.map Prod.fst) (Poly4 K) q (koszulGradeProj ds m q y) = _
      rw [← koszulGradeProj_comm ds hds m q y]
      change koszulGradeProj ds m (q + 1) (koszulD (allIdx4.map f) (Poly4 K) q y) = _
      rw [hy, koszulGradeProj_of_mem ds m (q + 1) hω_mem]
    let η : deRhamModule K (Poly4 K) q := (polyDeRhamEquivKoszul f q).symm y'
    refine ⟨η, ?_, ?_⟩
    · rw [mem_polyFormWeight_iff_any f (w - 6) q η]
      have hηy : extToKoszul f allIdx4 q η.1 = y' :=
        (polyDeRhamEquivKoszul f q).apply_symm_apply y'
      rw [hηy]
      have h2 := (mem_koszulGradeSub_uniform ds 5 hds5 m q y').mp hy'_mem
      have hm_eq : m - ((5 : ℕ) : ℤ) * ((ds.length : ℤ) - (q : ℤ)) = (w - 6) - (q : ℤ) := by
        have hlen : ds.length = 4 := rfl
        rw [hlen]; dsimp only [m]; push_cast; ring
      rwa [hm_eq] at h2
    · rw [dH_wedge_eq_koszulD H q η]
      have hηy : polyDeRhamEquivKoszul f q η = y' :=
        (polyDeRhamEquivKoszul f q).apply_symm_apply y'
      rw [hηy, hy'_d]
      exact congrArg Subtype.val ((polyDeRhamEquivKoszul f (q + 1)).left_inv ω)

/-! ### Weight-Preservation of `d`, `ι_E`, `H • ·`, `dH ∧ ·`, and `L_E = w • id` -/

lemma extToKoszul_const_mem_zero (l : List (Fin 4)) (q : ℕ) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    koszulAllInHomog (K := K) 0 (l.map (fun _ => (0 : Poly4 K))) q
      (extToKoszul (K := K) (fun _ => 0) l q z) := by
  induction l generalizing q z with
  | nil =>
    cases q with
    | zero => exact deRhamAugS_mem_homogSubZ_zero hz
    | succ _ => trivial
  | cons i tl ih =>
    cases q with
    | zero => exact ih 0 (projKer_mem_constDeRhamAlg i hz)
    | succ q' =>
      exact ⟨ih (q' + 1) (projKer_mem_constDeRhamAlg i hz),
             ih q' (interiorContraction_mem_constDeRhamAlg i hz)⟩

/-- Any `p • z` with `p ∈ homogSubZ K (w - q)` and `z ∈ constDeRhamAlg K ∩ ⋀^q` lies in `polyFormWeight K w q`! -/
lemma smul_const_mem_polyFormWeight {w : ℤ} {q : ℕ} {p : Poly4 K}
    (hp : p ∈ homogSubZ K (w - q)) {z : DeRhamAlg K (Poly4 K)}
    (hz_const : z ∈ constDeRhamAlg K)
    (hz_deg : z ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K))) :
    (⟨p • z, Submodule.smul_mem _ p hz_deg⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q := by
  change koszulAllInHomog (w - q) (allIdx4.map fun _ => 0) q (extToKoszul (fun _ => 0) allIdx4 q (p • z))
  rw [map_smul]
  simpa [add_zero] using koszulAllInHomog_smul_poly hp (allIdx4.map fun _ => 0) q
    (extToKoszul_const_mem_zero allIdx4 q hz_const)

/-- Induction principle for elements of `polyFormWeight K w q`: they are finite sums of
`p • z` with `p ∈ homogSubZ K (w - q)` and `z ∈ constDeRhamAlg K ∩ ⋀^q`! -/
lemma polyFormWeight_induction (w : ℤ) (q : ℕ)
    (P : DeRhamAlg K (Poly4 K) → Prop)
    (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmon : ∀ (p : Poly4 K) (z : DeRhamAlg K (Poly4 K)),
      p ∈ homogSubZ K (w - q) → z ∈ constDeRhamAlg K →
      z ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) → P (p • z))
    {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    P ω.1 := by
  have hrev : ∀ (l : List (Fin 4)) (r : ℕ) (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r),
      koszulAllInHomog (K := K) (w - q) (l.map fun _ => (0 : Poly4 K)) r x →
      ∀ (k : ℕ) (hk : k + r = q) (u : DeRhamAlg K (Poly4 K)),
        u ∈ constDeRhamAlg K → u ∈ ⋀[Poly4 K]^k (KaehlerDifferential K (Poly4 K)) →
        P (u * koszulToExt (fun _ => 0) l r x) := by
    intro l
    induction l with
    | nil =>
      intro r x hx k hk u hu_c hu_d
      cases r with
      | zero =>
        have hk' : k = q := by omega
        subst hk'
        let x0 : Poly4 K := x
        change x0 ∈ homogSubZ K (w - k) at hx
        change P (u * algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0)
        rw [← Algebra.commutes x0 u, ← Algebra.smul_def]
        exact hmon x0 u hx hu_c hu_d
      | succ r' =>
        change P (u * 0); rw [mul_zero]; exact h0
    | cons i tl ih =>
      intro r x hx k hk u hu_c hu_d
      cases r with
      | zero => exact ih 0 x hx k hk u hu_c hu_d
      | succ r' =>
        change P (u * (koszulToExt (fun _ => 0) tl (r' + 1) x.1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x.2))
        rw [mul_add]
        refine hadd _ _ (ih (r' + 1) x.1 hx.1 k hk u hu_c hu_d) ?_
        rw [← mul_assoc]
        have hu1_c : u * ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈ constDeRhamAlg K :=
          mul_mem hu_c (ι_polyBasis_mem_constDeRhamAlg i)
        have hu1_d : u * ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈
            ⋀[Poly4 K]^(k + 1) (KaehlerDifferential K (Poly4 K)) :=
          (deRhamWedge K (Poly4 K) k 1 ⟨u, hu_d⟩
            ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i), by simp⟩).2
        exact ih r' x.2 hx.2 (k + 1) (by omega) _ hu1_c hu1_d
  have h1 := hrev allIdx4 q (polyDeRhamEquivKoszul (fun _ => 0) q ω) hω 0 (zero_add q) 1
    (one_mem _) ⟨1, by rw [LinearMap.toSpanSingleton_apply, one_smul]⟩
  have heq : koszulToExt (fun _ => 0) allIdx4 q (polyDeRhamEquivKoszul (fun _ => 0) q ω) = ω.1 :=
    congrArg Subtype.val ((polyDeRhamEquivKoszul (fun _ => 0) q).left_inv ω)
  rwa [one_mul, heq] at h1

lemma deRhamDiff_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) :
    deRhamDiff K (Poly4 K) q ω ∈ polyFormWeight K w (q + 1) := by
  suffices h : ∃ hmem : deRhamTotalDiff K (Poly4 K) ω.1 ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨deRhamTotalDiff K (Poly4 K) ω.1, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K w (q + 1) by
    exact h.2
  refine polyFormWeight_induction w q
    (fun x => ∃ hmem : deRhamTotalDiff K (Poly4 K) x ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨deRhamTotalDiff K (Poly4 K) x, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K w (q + 1))
    ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
      have hz0 : (⟨deRhamTotalDiff K (Poly4 K) 0, by rw [map_zero]; exact Submodule.zero_mem _⟩ :
          deRhamModule K (Poly4 K) (q + 1)) = 0 := Subtype.ext (map_zero _)
      rw [hz0]; exact Submodule.zero_mem _⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
      have hxy1 : deRhamTotalDiff K (Poly4 K) (x + y) ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [map_add]; exact Submodule.add_mem _ hx1 hy1
      refine ⟨hxy1, ?_⟩
      have hadd : (⟨deRhamTotalDiff K (Poly4 K) (x + y), hxy1⟩ : deRhamModule K (Poly4 K) (q + 1)) =
          ⟨deRhamTotalDiff K (Poly4 K) x, hx1⟩ + ⟨deRhamTotalDiff K (Poly4 K) y, hy1⟩ :=
        Subtype.ext (map_add _ x y)
      rw [hadd]; exact Submodule.add_mem _ hx2 hy2)
    (fun p z hp hz_c hz_d => by
      have hdz : deRhamTotalDiff K (Poly4 K) (p • z) =
          ∑ i : Fin 4, MvPolynomial.pderiv i p • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) := by
        rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg hz_c,
            mul_zero, add_zero, deRhamTotalDiff_algebraMap, poly_D_eq_sum_pderiv, map_sum,
            Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_mul_assoc]
      have hterm : ∀ i : Fin 4,
          ∃ hmi : MvPolynomial.pderiv i p • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) ∈
              ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
          (⟨_, hmi⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K w (q + 1) := fun i => by
        have hiz_c : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈ constDeRhamAlg K :=
          mul_mem (ι_polyBasis_mem_constDeRhamAlg i) hz_c
        have hiz_d : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈
            ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
          have hm := (deRhamWedge K (Poly4 K) 1 q
            ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i), by simp⟩
            ⟨z, hz_d⟩).2
          rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm
        refine ⟨Submodule.smul_mem _ _ hiz_d, ?_⟩
        have hpi : MvPolynomial.pderiv i p ∈ homogSubZ K (w - ((q + 1 : ℕ) : ℤ)) := by
          have h1 := pderiv_mem_homogSubZ hp i
          rwa [show (w - (q : ℤ)) - 1 = w - ((q + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        exact smul_const_mem_polyFormWeight hpi hiz_c hiz_d
      have hdz_mem : deRhamTotalDiff K (Poly4 K) (p • z) ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [hdz]; exact Submodule.sum_mem _ fun i _ => (hterm i).1
      refine ⟨hdz_mem, ?_⟩
      have hsum : (⟨deRhamTotalDiff K (Poly4 K) (p • z), hdz_mem⟩ : deRhamModule K (Poly4 K) (q + 1)) =
          ∑ i : Fin 4, ⟨_, (hterm i).1⟩ := by
        apply Subtype.ext; simp only [Submodule.coe_sum]; exact hdz
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => (hterm i).2) hω

lemma homog_smul_mem_polyFormWeight {d : ℕ} {g : Poly4 K} (hg : g.IsHomogeneous d)
    {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    g • ω ∈ polyFormWeight K (w + d) q := by
  change koszulAllInHomog ((w + d) - q) (allIdx4.map fun _ => 0) q
    (extToKoszul (fun _ => 0) allIdx4 q (g • ω.1))
  rw [map_smul]
  have hgd : g ∈ homogSubZ K (d : ℤ) := by
    unfold homogSubZ; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]; exact hg
  have h1 := koszulAllInHomog_smul_poly hgd (allIdx4.map fun _ => 0) q hω
  rwa [show (d : ℤ) + (w - q) = (w + d) - q by ring] at h1

lemma dH_wedge_mem_polyFormWeight {d : ℕ} {g : Poly4 K} (hg : g.IsHomogeneous (d + 1))
    {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    (⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * ω.1, by
      have hm := (deRhamWedge K (Poly4 K) 1 q
        ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g), by simp⟩
        ω).2
      rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm⟩ :
      deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1) := by
  suffices h : ∃ hmem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * ω.1 ∈
      ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1) by
    exact h.2
  refine polyFormWeight_induction w q
    (fun x => ∃ hmem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * x ∈
      ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1))
    ⟨by rw [mul_zero]; exact Submodule.zero_mem _, by
      have hz0 : (⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * 0,
          by rw [mul_zero]; exact Submodule.zero_mem _⟩ : deRhamModule K (Poly4 K) (q + 1)) = 0 :=
        Subtype.ext (mul_zero _)
      rw [hz0]; exact Submodule.zero_mem _⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
      have hxy1 : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * (x + y) ∈
          ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [mul_add]; exact Submodule.add_mem _ hx1 hy1
      refine ⟨hxy1, ?_⟩
      have hadd : (⟨_, hxy1⟩ : deRhamModule K (Poly4 K) (q + 1)) = ⟨_, hx1⟩ + ⟨_, hy1⟩ :=
        Subtype.ext (mul_add _ x y)
      rw [hadd]; exact Submodule.add_mem _ hx2 hy2)
    (fun p z hp hz_c hz_d => by
      have hmul_eq : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * (p • z) =
          ∑ i : Fin 4, (MvPolynomial.pderiv i g * p) • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) := by
        rw [poly_D_eq_sum_pderiv, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      have hterm : ∀ i : Fin 4,
          ∃ hmi : (MvPolynomial.pderiv i g * p) • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) ∈
              ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
          (⟨_, hmi⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1) := fun i => by
        have hiz_c : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈ constDeRhamAlg K :=
          mul_mem (ι_polyBasis_mem_constDeRhamAlg i) hz_c
        have hiz_d : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈
            ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
          have hm := (deRhamWedge K (Poly4 K) 1 q
            ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i), by simp⟩
            ⟨z, hz_d⟩).2
          rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm
        have hdg : MvPolynomial.pderiv i g ∈ homogSubZ K (d : ℤ) := by
          unfold homogSubZ; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
          exact pderiv_isHomogeneous_poly hg i
        have hprod : MvPolynomial.pderiv i g * p ∈ homogSubZ K ((w + (d + 1)) - ((q + 1 : ℕ) : ℤ)) := by
          have h1 := mul_mem_homogSubZ hdg hp
          rwa [show (d : ℤ) + (w - (q : ℤ)) = (w + (d + 1)) - ((q + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        exact ⟨Submodule.smul_mem _ _ hiz_d, smul_const_mem_polyFormWeight hprod hiz_c hiz_d⟩
      have hmul_mem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * (p • z) ∈
          ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [hmul_eq]; exact Submodule.sum_mem _ fun i _ => (hterm i).1
      refine ⟨hmul_mem, ?_⟩
      have hsum : (⟨_, hmul_mem⟩ : deRhamModule K (Poly4 K) (q + 1)) = ∑ i : Fin 4, ⟨_, (hterm i).1⟩ := by
        apply Subtype.ext; simp only [Submodule.coe_sum]; exact hmul_eq
      rw [hsum]; exact Submodule.sum_mem _ fun i _ => (hterm i).2) hω

lemma eulerContrS_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) (q + 1)}
    (hω : ω ∈ polyFormWeight K w (q + 1)) :
    (⟨eulerContrS ω.1, interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) ω.2⟩ :
      deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q := by
  -- Express `eulerContrS` as `∑ i : Fin 4, X i • interiorContraction (polyBasis.coord i)`!
  have heuler_decomp : ∀ x : DeRhamAlg K (Poly4 K),
      eulerContrS (K := K) x = ∑ i : Fin 4, (MvPolynomial.X i : Poly4 K) • interiorContraction ((polyBasis (K := K)).coord i) x := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      simp only [eulerContrS, interiorContraction_algebraMap, smul_zero, Finset.sum_const_zero]
    | ι v =>
      rw [eulerContrS, interiorContraction_ι]
      simp_rw [interiorContraction_ι]
      conv_lhs => rw [← (polyBasis (K := K)).sum_repr v]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, eulerCoordS_polyBasis, smul_eq_mul, mul_comm, map_mul, ← Algebra.smul_def,
          Module.Basis.coord_apply]
    | add u v hu hv =>
      simp only [map_add, smul_add, Finset.sum_add_distrib, hu, hv]
    | mul u v hu hv =>
      simp only [eulerContrS, interiorContraction_mul] at hu hv ⊢
      rw [hu, hv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
  suffices h : ∃ hmem : eulerContrS ω.1 ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q by
    exact h.2
  refine polyFormWeight_induction w (q + 1)
    (fun x => ∃ hmem : eulerContrS x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q)
    ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
      have hz0 : (⟨eulerContrS (0 : DeRhamAlg K (Poly4 K)), by rw [map_zero]; exact Submodule.zero_mem _⟩ :
          deRhamModule K (Poly4 K) q) = 0 := Subtype.ext (map_zero _)
      rw [hz0]; exact Submodule.zero_mem _⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
      have hxy1 : eulerContrS (x + y) ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
        rw [map_add]; exact Submodule.add_mem _ hx1 hy1
      refine ⟨hxy1, ?_⟩
      have hadd : (⟨eulerContrS (x + y), hxy1⟩ : deRhamModule K (Poly4 K) q) = ⟨_, hx1⟩ + ⟨_, hy1⟩ :=
        Subtype.ext (map_add _ x y)
      rw [hadd]; exact Submodule.add_mem _ hx2 hy2)
    (fun p z hp hz_c hz_d => by
      have hterm : ∀ i : Fin 4,
          ∃ hmi : (MvPolynomial.X i * p) • interiorContraction ((polyBasis (K := K)).coord i) z ∈
              ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
          (⟨_, hmi⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q := fun i => by
        have hiz_c := interiorContraction_mem_constDeRhamAlg i hz_c
        have hiz_d := interiorContraction_mem_exteriorPower ((polyBasis (K := K)).coord i) hz_d
        have hXi : (MvPolynomial.X i : Poly4 K) ∈ homogSubZ K 1 := by
          unfold homogSubZ; simp only [zero_le_one, ↓reduceIte, Int.toNat_one]
          exact MvPolynomial.isHomogeneous_X K i
        have hXp : MvPolynomial.X i * p ∈ homogSubZ K (w - q) := by
          have h1 := mul_mem_homogSubZ hXi hp
          rwa [show (1 : ℤ) + (w - ((q + 1 : ℕ) : ℤ)) = w - (q : ℤ) by push_cast; ring] at h1
        exact ⟨Submodule.smul_mem _ _ hiz_d, smul_const_mem_polyFormWeight hXp hiz_c hiz_d⟩
      have heq : eulerContrS (p • z) =
          ∑ i : Fin 4, (MvPolynomial.X i * p) • interiorContraction ((polyBasis (K := K)).coord i) z := by
        rw [heuler_decomp, Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_smul]]
      have heq_mem : eulerContrS (p • z) ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
        rw [heq]; exact Submodule.sum_mem _ fun i _ => (hterm i).1
      refine ⟨heq_mem, ?_⟩
      have hsum : (⟨eulerContrS (p • z), heq_mem⟩ : deRhamModule K (Poly4 K) q) =
          ∑ i : Fin 4, ⟨_, (hterm i).1⟩ := by
        apply Subtype.ext; simp only [Submodule.coe_sum]; exact heq
      rw [hsum]; exact Submodule.sum_mem _ fun i _ => (hterm i).2) hω

lemma eulerLieS_of_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) :
    eulerLieS (K := K) ω.1 = (w : K) • ω.1 := by
  refine polyFormWeight_induction w q (fun x => eulerLieS (K := K) x = (w : K) • x)
    (by rw [map_zero, smul_zero])
    (fun x y hx hy => by rw [map_add, hx, hy, smul_add])
    (fun p z hp hz_c hz_d => ?_) hω
  by_cases hw : (q : ℤ) ≤ w
  · have hdeg : p.IsHomogeneous (w - q).toNat := by
      unfold homogSubZ at hp
      have h0 : 0 ≤ w - q := by omega
      simp only [h0, ↓reduceIte] at hp; exact hp
    have hLz : eulerLieS (K := K) z = (q : K) • z := by
      -- For `z ∈ constDeRhamAlg K ∩ ⋀^q`, `L_E(z) = q • z` (check via `polyBasis` ιMulti)!
      -- Actually prove `∀ (r : ℕ) (t ∈ constDeRhamAlg K), t ∈ ⋀^r → eulerLieS t = (r : K) • t`:
      have hL_ιMulti : ∀ (r : ℕ) (idx : Fin r → Fin 4),
          eulerLieS (K := K) (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)) =
            (r : K) • ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx) := by
        intro r; induction r with
        | zero =>
          intro idx
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ idx) =
              algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) 1 := by
            simp [ExteriorAlgebra.ιMulti_apply]
          rw [h1, eulerLieS, lieDeriv_algebraMap, Derivation.map_one_eq_zero, map_zero, map_zero,
              Nat.cast_zero, zero_smul]
        | succ r' ihr =>
          intro idx
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) (r' + 1) (polyBasis (K := K) ∘ idx) =
              ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) *
                ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx) := by
            simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
          rw [h1, eulerLieS, lieDeriv_mul]
          have h0 : lieDeriv (eulerCoordS (K := K)) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0))) =
              ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) := by
            rw [polyBasis_apply, lieDeriv_ι_D, ← polyBasis_apply, eulerCoordS_polyBasis, ← polyBasis_apply]
          rw [h0, show lieDeriv (eulerCoordS (K := K)) _ = _ from ihr (Fin.tail idx),
              mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]
      -- Expand `z = koszulToExt (fun _ => 0) allIdx4 q (extToKoszul ... z)` where coeffs are constants!
      have hz0 : koszulAllInHomog (K := K) 0 (allIdx4.map (fun _ => (0 : Poly4 K))) q
          (extToKoszul (fun _ => 0) allIdx4 q z) :=
        extToKoszul_const_mem_zero allIdx4 q hz_c
      have hz_eq : z = koszulToExt (fun _ => 0) allIdx4 q (extToKoszul (fun _ => 0) allIdx4 q z) :=
        (koszulToExt_extToKoszul (fun _ => 0) allIdx4 allIdx4_nodup q hz_d
          (by rw [allIdx4_toFinset]; exact projSubset_univ (polyBasis (K := K)) z)).symm
      -- Any `koszulToExt` of degree-0 coeffs is a sum of `c • ιMulti (polyBasis ∘ idx)`:
      have hrev : ∀ (l : List (Fin 4)) (r : ℕ) (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r),
          koszulAllInHomog (K := K) 0 (l.map fun _ => (0 : Poly4 K)) r x →
          ∀ (k : ℕ) (pre : Fin k → Fin 4),
            eulerLieS (K := K) (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
              koszulToExt (fun _ => 0) l r x) =
            ((k + r : ℕ) : K) • (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
              koszulToExt (fun _ => 0) l r x) := by
        intro l; induction l with
        | nil =>
          intro r x hx k pre
          cases r with
          | zero =>
            let x0 : Poly4 K := x
            change x0 ∈ homogSubZ K 0 at hx
            have hx0 : x0.IsHomogeneous 0 := by
              unfold homogSubZ at hx; simp only [le_refl, ↓reduceIte, Int.toNat_zero] at hx; exact hx
            change eulerLieS (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
              algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0) =
              ((k + 0 : ℕ) : K) • (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
                algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0)
            rw [eulerLieS, lieDeriv_mul, lieDeriv_algebraMap, eulerCoordS_D_homog hx0,
                Nat.cast_zero, zero_smul, map_zero, mul_zero, add_zero,
                show lieDeriv (eulerCoordS (K := K)) _ = _ from hL_ιMulti k pre,
                smul_mul_assoc, Nat.add_zero]
          | succ r' =>
            have hkz : koszulToExt (K := K) (fun _ => 0) [] (r' + 1) x = 0 := rfl
            rw [hkz, mul_zero, map_zero, smul_zero]
        | cons i tl ih =>
          intro r x hx k pre
          cases r with
          | zero => exact ih 0 x hx k pre
          | succ r' =>
            let x1 : KoszulObj (tl.map fun _ => (0 : Poly4 K)) (Poly4 K) (r' + 1) := x.1
            let x2 : KoszulObj (tl.map fun _ => (0 : Poly4 K)) (Poly4 K) r' := x.2
            have hkz : koszulToExt (K := K) (fun _ => 0) (i :: tl) (r' + 1) x =
                koszulToExt (fun _ => 0) tl (r' + 1) x1 +
                  ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x2 := rfl
            rw [hkz, mul_add, map_add, smul_add, ih (r' + 1) x1 hx.1 k pre]
            congr 1
            have hsnoc : ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
                ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) =
                ExteriorAlgebra.ιMulti (Poly4 K) (k + 1) (polyBasis (K := K) ∘ Fin.snoc pre i) := by
              simp only [ExteriorAlgebra.ιMulti_apply]
              have hcomp : List.ofFn (fun j : Fin (k + 1) =>
                    ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ Fin.snoc pre i) j)) =
                  List.ofFn (fun j : Fin k => ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ pre) j)) ++
                    [ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)] := by
                refine List.ext_getElem (by simp) fun n h1 h2 => ?_
                simp only [List.length_ofFn] at h1
                by_cases hn : n < k
                · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hn]), List.getElem_ofFn]
                  simp [Function.comp_apply, Fin.snoc, hn]
                · have hnk : n = k := by omega
                  subst hnk
                  rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
                  simp [Function.comp_apply, Fin.snoc]
              rw [hcomp, List.prod_append, List.prod_singleton]
            rw [← mul_assoc, hsnoc, ih r' x2 hx.2 (k + 1) (Fin.snoc pre i),
                show k + 1 + r' = k + (r' + 1) by omega]
      have hres := hrev allIdx4 q (extToKoszul (fun _ => 0) allIdx4 q z) hz0 0 Fin.elim0
      have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ Fin.elim0) = 1 := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1, one_mul, zero_add, ← hz_eq] at hres
      exact hres
    rw [Algebra.smul_def, eulerLieS, lieDeriv_mul, lieDeriv_algebraMap, eulerCoordS_D_homog hdeg,
        show lieDeriv (eulerCoordS (K := K)) z = (q : K) • z from hLz,
        Algebra.smul_def ((w - q).toNat : K) p, map_mul, ← Algebra.smul_def,
        algebraMap_smul, smul_mul_assoc, mul_smul_comm, ← add_smul, ← Algebra.smul_def]
    congr 1
    have hcast : ((w - q).toNat : K) + (q : K) = (w : K) := by
      have hz : ((w - q).toNat : ℤ) + (q : ℤ) = w := by omega
      exact_mod_cast hz
    exact hcast
  · have hp0 : p = 0 := by
      unfold homogSubZ at hp
      have hneg : ¬ (0 ≤ w - q) := by omega
      simp only [hneg, ↓reduceIte, Submodule.mem_bot] at hp; exact hp
    rw [hp0, zero_smul, map_zero, smul_zero]

end PolyKoszulDeRham

/-! ## Part 2: Euler Twisted Complex `(Ω•_{S_H/K, wt=-2, ι_E=0}, ∇_{1/3})` & Direct-Sum Splitting -/

section EulerTwistedComplex

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

/-- Localized 4-variable polynomial ring `S_H = Localization.Away H`. -/
abbrev PolyLoc (H : Poly4 K) := Localization.Away H

/-- Canonical `K`-algebra hom `S →ₐ[K] S_H`. -/
def toPolyLoc : Poly4 K →ₐ[K] PolyLoc H :=
  IsScalarTower.toAlgHom K (Poly4 K) (PolyLoc H)

/-- `H` is a unit in `S_H`. -/
lemma isUnit_toPolyLoc_H : IsUnit (toPolyLoc H H) :=
  IsLocalization.Away.algebraMap_isUnit H

/-- Inverse `H⁻¹` in `S_H`. -/
def invH : PolyLoc H := (↑(isUnit_toPolyLoc_H H).unit⁻¹ : PolyLoc H)

@[simp] lemma toPolyLoc_H_mul_invH : toPolyLoc H H * invH H = 1 :=
  (isUnit_toPolyLoc_H H).unit.mul_inv

@[simp] lemma invH_mul_toPolyLoc_H : invH H * toPolyLoc H H = 1 :=
  (isUnit_toPolyLoc_H H).unit.inv_mul

private instance polyLoc_formallyEtale : Algebra.FormallyEtale (Poly4 K) (PolyLoc H) :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := PolyLoc H) (Submonoid.powers H)

/-- Free `S_H`-basis `{dx₀, dx₁, dx₂, dx₃}` of `Ω¹_{S_H/K}` obtained by base change from `polyBasis`. -/
def locBasis : Module.Basis (Fin 4) (PolyLoc H) (KaehlerDifferential K (PolyLoc H)) :=
  ((polyBasis (K := K)).baseChange (PolyLoc H)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Poly4 K) (PolyLoc H))

lemma locBasis_apply (i : Fin 4) :
    locBasis H i = KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H (MvPolynomial.X i)) := by
  unfold locBasis
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, polyBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  change KaehlerDifferential.map K K (Poly4 K) (PolyLoc H) (KaehlerDifferential.D K (Poly4 K) (MvPolynomial.X i)) = _
  rw [KaehlerDifferential.map_D]
  rfl

lemma kaehlerMap_toPolyLoc_polyBasis (i : Fin 4) :
    kaehlerMap (toPolyLoc H) (polyBasis (K := K) i) = locBasis H i := by
  rw [polyBasis_apply, kaehlerMap_D, locBasis_apply]

/-- Injectivity of `deRhamAlgMap (toPolyLoc H)` whenever `H ≠ 0` (since `Poly4 K` is a domain)! -/
lemma deRhamAlgMap_toPolyLoc_injective (hH_ne : H ≠ 0) :
    Function.Injective (deRhamAlgMap (toPolyLoc H)) := by
  have hM : Submonoid.powers H ≤ nonZeroDivisors (Poly4 K) := by
    rintro x ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n hH_ne
  exact deRhamAlgMap_injective_of_basis (polyBasis (K := K)) (locBasis H) (toPolyLoc H)
    (IsLocalization.injective (PolyLoc H) hM) (kaehlerMap_toPolyLoc_polyBasis H)

/-- Localized Euler 1-form functional `φ_E : Ω¹_{S_H/K} →ₗ[S_H] S_H` sending `dx_i ↦ x_i`. -/
def eulerCoordH : KaehlerDifferential K (PolyLoc H) →ₗ[PolyLoc H] PolyLoc H :=
  (locBasis H).constr (PolyLoc H) (fun i => toPolyLoc H (MvPolynomial.X i))

@[simp] lemma eulerCoordH_locBasis (i : Fin 4) :
    eulerCoordH H (locBasis H i) = toPolyLoc H (MvPolynomial.X i) := by
  rw [eulerCoordH, Module.Basis.constr_basis]

lemma eulerCoordH_kaehlerMap (ω : KaehlerDifferential K (Poly4 K)) :
    eulerCoordH H (kaehlerMap (toPolyLoc H) ω) = toPolyLoc H (eulerCoordS ω) := by
  conv_lhs => rw [← (polyBasis (K := K)).sum_repr ω]
  conv_rhs => rw [← (polyBasis (K := K)).sum_repr ω]
  simp only [map_sum, kaehlerMap_smul, map_smul, kaehlerMap_toPolyLoc_polyBasis,
    eulerCoordH_locBasis, eulerCoordS_polyBasis, smul_eq_mul, map_mul]

/-- Localized Euler contraction `ι_E` on `DeRhamAlg K (PolyLoc H)`. -/
def eulerContrH : DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] DeRhamAlg K (PolyLoc H) :=
  interiorContraction (eulerCoordH H)

/-- Localized Euler Lie derivative `L_E` on `DeRhamAlg K (PolyLoc H)`. -/
def eulerLieH : DeRhamAlg K (PolyLoc H) →ₗ[K] DeRhamAlg K (PolyLoc H) :=
  lieDeriv (eulerCoordH H)

lemma eulerContrH_deRhamAlgMap (x : DeRhamAlg K (Poly4 K)) :
    eulerContrH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerContrS x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, eulerContrH, eulerContrS, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, eulerContrH, eulerContrS, interiorContraction_ι, interiorContraction_ι,
        deRhamAlgMap_algebraMap, eulerCoordH_kaehlerMap]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, eulerContrH, eulerContrS, interiorContraction_mul, interiorContraction_mul,
        map_add, map_mul, map_mul, ← eulerContrH, ← eulerContrS, hx, hy, deRhamAlgMap_parity]

lemma eulerLieH_deRhamAlgMap (x : DeRhamAlg K (Poly4 K)) :
    eulerLieH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerLieS x) := by
  rw [eulerLieH, eulerLieS, lieDeriv_apply, lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
      show interiorContraction (eulerCoordH H) _ = eulerContrH H _ from rfl,
      show interiorContraction (eulerCoordH H) _ = eulerContrH H _ from rfl,
      eulerContrH_deRhamAlgMap, eulerContrH_deRhamAlgMap, deRhamAlgMap_totalDiff]
  rfl

include hH in
/-- `ι_E(dH) = 6 H` in `DeRhamAlg K (PolyLoc H)`. -/
lemma eulerContrH_D_H :
    eulerContrH H (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) =
      algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) ((6 : K) • toPolyLoc H H) := by
  rw [eulerContrH, interiorContraction_ι, ← kaehlerMap_D (toPolyLoc H), eulerCoordH_kaehlerMap,
      eulerCoordS_D_homog hH, map_smul]
  norm_cast

/-- Differential of `invH ^ k` in `DeRhamAlg K (PolyLoc H)`:
`d(H^{-k}) = -k H^{-(k+1)} dH`! -/
lemma deRhamTotalDiff_invH :
    deRhamTotalDiff K (PolyLoc H) (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H)) =
      -(invH H ^ 2) • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) := by
  have h1 := congrArg (deRhamTotalDiff K (PolyLoc H))
    (show algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (toPolyLoc H H) *
        algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H) = 1 by
      rw [← map_mul, toPolyLoc_H_mul_invH, map_one])
  rw [deRhamTotalDiff_mul, show deRhamTotalDiff K (PolyLoc H) 1 = 0 by
        rw [← map_one (algebraMap (PolyLoc H) _), deRhamTotalDiff_algebraMap,
            Derivation.map_one_eq_zero, map_zero],
      AlgHom.commutes] at h1
  have h2 := congrArg (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H) * ·) h1
  rw [mul_zero, mul_add, ← mul_assoc (algebraMap _ _ (invH H)) (algebraMap _ _ (toPolyLoc H H)),
      ← map_mul, invH_mul_toPolyLoc_H, map_one, one_mul] at h2
  have h3 := eq_neg_of_add_eq_zero_right h2
  rw [h3, deRhamTotalDiff_algebraMap, ← Algebra.commutes (invH H), ← mul_assoc, ← map_mul,
      ← sq, ← neg_mul, ← map_neg, ← Algebra.smul_def]

lemma deRhamTotalDiff_invH_pow (k : ℕ) :
    deRhamTotalDiff K (PolyLoc H) (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      -((k : K) • (invH H ^ (k + 1))) •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) := by
  induction k with
  | zero =>
    rw [pow_zero, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero,
        Nat.cast_zero, zero_smul, neg_zero, zero_smul]
  | succ m ih =>
    rw [pow_succ, map_mul, deRhamTotalDiff_mul, AlgHom.commutes, ih, deRhamTotalDiff_invH]
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc, ← Algebra.commutes (invH H),
        ← mul_assoc _ (algebraMap _ _ (invH H)), ← map_mul,
        Algebra.smul_def (-(invH H ^ 2)), ← mul_assoc (algebraMap _ _ (invH H ^ m)),
        ← map_mul, ← add_mul, ← map_add, ← Algebra.smul_def]
    congr 1
    rw [Algebra.smul_def, Nat.cast_succ, map_add, map_one]
    ring

include hH in
/-- Euler Lie derivative on `H^{-k}`: `L_E(H^{-k}) = (-6k) • H^{-k}`! -/
lemma eulerLieH_invH_pow (k : ℕ) :
    eulerLieH H (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      (-6 * (k : K)) • algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k) := by
  rw [eulerLieH, lieDeriv_apply, interiorContraction_algebraMap, map_zero, add_zero,
      deRhamTotalDiff_invH_pow, map_smul, show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
      Algebra.smul_def, ← map_mul, ← algebraMap_smul (PolyLoc H) (-6 * (k : K)),
      Algebra.smul_def (algebraMap K (PolyLoc H) (-6 * (k : K))), ← map_mul]
  congr 1
  rw [Algebra.smul_def (k : K), Algebra.smul_def (6 : K), map_mul, map_neg, map_ofNat]
  calc
    -(algebraMap K (PolyLoc H) k * invH H ^ (k + 1)) * ((6 : PolyLoc H) * toPolyLoc H H)
      = -((6 : PolyLoc H) * algebraMap K (PolyLoc H) k) *
          (invH H ^ k * (invH H * toPolyLoc H H)) := by rw [pow_succ]; ring
    _ = -((6 : PolyLoc H) * algebraMap K (PolyLoc H) k) * invH H ^ k := by
        rw [invH_mul_toPolyLoc_H, mul_one]
    _ = -(6 : PolyLoc H) * algebraMap K (PolyLoc H) k * invH H ^ k := by ring

/-- **Explicit Euler Homotopy Operator `κ(α) = (1/(6H)) dH ∧ α`** on `DeRhamAlg K (PolyLoc H)`! -/
def kappaH : DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] DeRhamAlg K (PolyLoc H) where
  toFun α :=
    ((6 : K)⁻¹ • invH H •
      ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α
  map_add' x y := mul_add _ x y
  map_smul' s x := by
    change _ * (s • x) = s • (_ * x)
    rw [mul_smul_comm]

lemma kappaH_mem_exteriorPower {p : ℕ} {α : DeRhamAlg K (PolyLoc H)}
    (hα : α ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H))) :
    kappaH H α ∈ ⋀[PolyLoc H]^(p + 1) (KaehlerDifferential K (PolyLoc H)) := by
  change ((6 : K)⁻¹ • invH H •
      ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α ∈ _
  have h1 : (6 : K)⁻¹ • invH H •
      ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) ∈
      ⋀[PolyLoc H]^1 (KaehlerDifferential K (PolyLoc H)) := by
    rw [← algebraMap_smul (PolyLoc H) (6 : K)⁻¹]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (by simp))
  have hm := (deRhamWedge K (PolyLoc H) 1 p ⟨_, h1⟩ ⟨α, hα⟩).2
  rw [deRhamWedge_coe, Nat.add_comm 1 p] at hm
  exact hm

include hH in
/-- **Key Splitting Identity 1:** `ι_E(κ(α)) + κ(ι_E(α)) = α` identically on `DeRhamAlg K S_H`! -/
lemma eulerContrH_kappaH_add (α : DeRhamAlg K (PolyLoc H)) :
    eulerContrH H (kappaH H α) + kappaH H (eulerContrH H α) = α := by
  dsimp only [kappaH, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eulerContrH, interiorContraction_mul]
  have hι1 : interiorContraction (eulerCoordH H)
      ((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) = 1 := by
    rw [← algebraMap_smul (PolyLoc H) (6 : K)⁻¹, map_smul, map_smul,
        show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
        Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul]
    have h1 : algebraMap K (PolyLoc H) (6 : K)⁻¹ * (invH H * (6 : K) • toPolyLoc H H) = 1 := by
      have h6ne : (6 : K) ≠ 0 := by norm_num
      rw [Algebra.smul_def]
      calc algebraMap K (PolyLoc H) (6 : K)⁻¹ * (invH H * (algebraMap K (PolyLoc H) 6 * toPolyLoc H H))
          = (algebraMap K (PolyLoc H) (6 : K)⁻¹ * algebraMap K (PolyLoc H) 6) *
              (invH H * toPolyLoc H H) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h6ne, map_one, invH_mul_toPolyLoc_H, mul_one]
    rw [h1, map_one]
  have hp1 : deRhamParity K (PolyLoc H)
      ((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) =
      -((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) := by
    rw [← algebraMap_smul (PolyLoc H) (6 : K)⁻¹, map_smul, map_smul, deRhamParity_ι,
        smul_neg, smul_neg, algebraMap_smul]
  rw [hι1, one_mul, hp1, neg_mul]
  abel

/-- **Key Splitting Identity 2:** `κ` anticommutes with `∇_{1/3}` on ALL forms! -/
lemma twistedDiff_kappaH_total (α : DeRhamAlg K (PolyLoc H)) :
    (deRhamTotalDiff K (PolyLoc H) (kappaH H α) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H α)) =
    -(kappaH H (deRhamTotalDiff K (PolyLoc H) α +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α))) := by
  let dH := ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))
  have hdH_sq : dH * dH = 0 := ExteriorAlgebra.ι_sq_zero _
  have hd_invHdH : deRhamTotalDiff K (PolyLoc H) (invH H • dH) = 0 := by
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_invH,
        show deRhamTotalDiff K (PolyLoc H) dH = 0 from deRhamTotalDiff_ι_D K (PolyLoc H) (toPolyLoc H H),
        mul_zero, add_zero, smul_mul_assoc, hdH_sq, smul_zero]
  have hp_invHdH : deRhamParity K (PolyLoc H) (invH H • dH) = -(invH H • dH) := by
    rw [map_smul, deRhamParity_ι, smul_neg]
  change deRhamTotalDiff K (PolyLoc H) ((6 : K)⁻¹ • (invH H • dH) * α) +
      (3 : K)⁻¹ • ((invH H • dH) * ((6 : K)⁻¹ • (invH H • dH) * α)) =
    -((6 : K)⁻¹ • (invH H • dH) * (deRhamTotalDiff K (PolyLoc H) α + (3 : K)⁻¹ • ((invH H • dH) * α)))
  have hsq1 : (invH H • dH) * ((invH H • dH) * α) = 0 := by
    rw [← mul_assoc, smul_mul_assoc, mul_smul_comm, hdH_sq, smul_zero, smul_zero, zero_mul]
  rw [smul_mul_assoc, map_smul, deRhamTotalDiff_mul, hd_invHdH, zero_mul, zero_add,
      hp_invHdH, neg_mul, smul_neg,
      smul_mul_assoc, mul_smul_comm, hsq1, smul_zero, smul_zero, add_zero,
      mul_add, mul_smul_comm, smul_mul_assoc (6 : K)⁻¹, smul_mul_assoc (6 : K)⁻¹, hsq1,
      smul_zero, smul_zero, add_zero, smul_mul_assoc (invH H)]

include hH in
/-- **Weight `-2` Submodule `C^p = Ω^p_{S_H/K, wt=-2}`:**
forms `invH^k • loc(β)` with `β ∈ polyFormWeight K (6k - 2) p`. -/
def wtNegTwoSub (p : ℕ) : Submodule K (deRhamModule K (PolyLoc H) p) where
  carrier := { ω | ∃ (k : ℕ) (β : deRhamModule K (Poly4 K) p),
    β ∈ polyFormWeight K (6 * (k : ℤ) - 2) p ∧
    ω.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1 }
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, by
    change (0 : DeRhamAlg K (PolyLoc H)) = _
    simp⟩
  add_mem' := by
    rintro ω₁ ω₂ ⟨k₁, β₁, hβ₁, h1⟩ ⟨k₂, β₂, hβ₂, h2⟩
    have hHpow : ∀ (m : ℕ) {w : ℤ} {γ : deRhamModule K (Poly4 K) p},
        γ ∈ polyFormWeight K w p → H ^ m • γ ∈ polyFormWeight K (w + 6 * m) p := by
      intro m; induction m with
      | zero => intro w γ hγ; simpa using hγ
      | succ m' ihm =>
        intro w γ hγ
        rw [pow_succ', mul_smul]
        have h1' := homog_smul_mem_polyFormWeight hH (ihm hγ)
        rwa [show (w + 6 * (m' : ℤ)) + ((6 : ℕ) : ℤ) = w + 6 * ((m' + 1 : ℕ) : ℤ) by push_cast; ring] at h1'
    refine ⟨k₁ + k₂, H ^ k₂ • β₁ + H ^ k₁ • β₂, ?_, ?_⟩
    · refine Submodule.add_mem _ ?_ ?_
      · have := hHpow k₂ hβ₁
        rwa [show (6 * (k₁ : ℤ) - 2) + 6 * (k₂ : ℤ) = 6 * ((k₁ + k₂ : ℕ) : ℤ) - 2 by push_cast; ring] at this
      · have := hHpow k₁ hβ₂
        rwa [show (6 * (k₂ : ℤ) - 2) + 6 * (k₁ : ℤ) = 6 * ((k₁ + k₂ : ℕ) : ℤ) - 2 by push_cast; ring] at this
    · have hcancel : ∀ (a b : ℕ) (z : DeRhamAlg K (Poly4 K)),
          (invH H) ^ (a + b) • deRhamAlgMap (toPolyLoc H) (H ^ b • z) =
          (invH H) ^ a • deRhamAlgMap (toPolyLoc H) z := fun a b z => by
        rw [Algebra.smul_def (H ^ b), map_mul, deRhamAlgMap_algebraMap, map_pow (toPolyLoc H),
            ← Algebra.smul_def, smul_smul, pow_add, mul_assoc, ← mul_pow, invH_mul_toPolyLoc_H,
            one_pow, mul_one]
      change ω₁.1 + ω₂.1 = (invH H) ^ (k₁ + k₂) • deRhamAlgMap (toPolyLoc H) (H ^ k₂ • β₁.1 + H ^ k₁ • β₂.1)
      rw [h1, h2, map_add, smul_add, hcancel k₁ k₂ β₁.1, add_comm k₁ k₂, hcancel k₂ k₁ β₂.1]
  smul_mem' := by
    rintro c ω ⟨k, β, hβ, h1⟩
    refine ⟨k, c • β, Submodule.smul_mem _ c hβ, ?_⟩
    change c • ω.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (c • β.1)
    rw [h1, map_smul, smul_comm]

instance instAddCommGroupWtNegTwoSub (p : ℕ) : AddCommGroup ↥(wtNegTwoSub H hH p) :=
  Submodule.addCommGroup (wtNegTwoSub H hH p)

instance instModuleWtNegTwoSub (p : ℕ) : Module K ↥(wtNegTwoSub H hH p) :=
  Submodule.module (wtNegTwoSub H hH p)

lemma eulerLieH_of_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    eulerLieH H ω.1 = (-2 : K) • ω.1 := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  rw [h1, Algebra.smul_def, eulerLieH, lieDeriv_mul,
      show lieDeriv (eulerCoordH H) (algebraMap _ _ ((invH H) ^ k)) = _ from eulerLieH_invH_pow H hH k,
      show lieDeriv (eulerCoordH H) (deRhamAlgMap (toPolyLoc H) β.1) = _ from eulerLieH_deRhamAlgMap H β.1,
      eulerLieS_of_mem_polyFormWeight hβ, map_smul, smul_mul_assoc, mul_smul_comm, ← add_smul]
  congr 1
  push_cast; ring

private lemma twistedDiff_wtNegTwo_rem {L : Type u} [CommRing L] [Algebra K L]
    (t : L) (k : ℕ) (dh x : DeRhamAlg K L) :
    (((-((k : K) • t ^ (k + 1))) • dh) * x) + (3 : K)⁻¹ • ((t • dh) * (t ^ k • x)) =
      t ^ (k + 1) • (((3 : K)⁻¹ - (k : K)) • (dh * x)) := by
  rw [neg_smul, sub_smul, smul_sub, neg_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← pow_succ', smul_comm (3 : K)⁻¹ (t ^ (k + 1)),
      smul_assoc (k : K), smul_comm (k : K) (t ^ (k + 1))]
  abel

lemma twistedDiff_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    twistedDiff (isUnit_toPolyLoc_H H) p ω ∈ wtNegTwoSub H hH (p + 1) := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  let dβ : deRhamModule K (Poly4 K) (p + 1) := deRhamDiff K (Poly4 K) p β
  let dHβ : deRhamModule K (Poly4 K) (p + 1) :=
    ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1, by
      have h1' : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) ∈
          ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have hm := (deRhamWedge K (Poly4 K) 1 p ⟨_, h1'⟩ β).2
      rw [deRhamWedge_coe, Nat.add_comm 1 p] at hm; exact hm⟩
  refine ⟨k + 1, H • dβ + ((3 : K)⁻¹ - (k : K)) • dHβ, ?_, ?_⟩
  · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · have := homog_smul_mem_polyFormWeight hH (deRhamDiff_mem_polyFormWeight hβ)
      rwa [show (6 * (k : ℤ) - 2) + ((6 : ℕ) : ℤ) = 6 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
    · have := dH_wedge_mem_polyFormWeight (d := 5) hH hβ
      rwa [show (6 * (k : ℤ) - 2) + (((5 : ℕ) : ℤ) + 1) = 6 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
  · change deRhamTotalDiff K (PolyLoc H) ω.1 +
        (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) =
      (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
        (H • deRhamTotalDiff K (Poly4 K) β.1 + ((3 : K)⁻¹ - (k : K)) •
          (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1))
    rw [h1, Algebra.smul_def, deRhamTotalDiff_mul, AlgHom.commutes, deRhamTotalDiff_invH_pow,
        ← deRhamAlgMap_totalDiff, map_add, smul_add]
    have hterm1 : (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (H • deRhamTotalDiff K (Poly4 K) β.1) =
        algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k) *
          deRhamAlgMap (toPolyLoc H) (deRhamTotalDiff K (Poly4 K) β.1) := by
      rw [Algebra.smul_def, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← mul_assoc,
          ← map_mul, pow_succ, mul_assoc, invH_mul_toPolyLoc_H, mul_one]
    rw [hterm1, add_comm _ (algebraMap _ _ _ * deRhamAlgMap _ (deRhamTotalDiff _ _ _)), add_assoc]
    congr 1
    rw [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D, ← Algebra.smul_def (invH H ^ k)]
    exact twistedDiff_wtNegTwo_rem (K := K) (invH H) k _ _

lemma eulerContrH_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}
    (hω : ω ∈ wtNegTwoSub H hH (p + 1)) :
    (⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩ :
      deRhamModule K (PolyLoc H) p) ∈ wtNegTwoSub H hH p := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  refine ⟨k, ⟨eulerContrS β.1, interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) β.2⟩,
    eulerContrS_mem_polyFormWeight hβ, ?_⟩
  change eulerContrH H ω.1 = _
  rw [h1, map_smul, eulerContrH_deRhamAlgMap]

lemma kappaH_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    (⟨kappaH H ω.1, kappaH_mem_exteriorPower H ω.2⟩ : deRhamModule K (PolyLoc H) (p + 1)) ∈
      wtNegTwoSub H hH (p + 1) := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  let dHβ : deRhamModule K (Poly4 K) (p + 1) :=
    ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1, by
      have h1' : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) ∈
          ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have hm := (deRhamWedge K (Poly4 K) 1 p ⟨_, h1'⟩ β).2
      rw [deRhamWedge_coe, Nat.add_comm 1 p] at hm; exact hm⟩
  refine ⟨k + 1, (6 : K)⁻¹ • dHβ, Submodule.smul_mem _ _ ?_, ?_⟩
  · have := dH_wedge_mem_polyFormWeight (d := 5) hH hβ
    rwa [show (6 * (k : ℤ) - 2) + (((5 : ℕ) : ℤ) + 1) = 6 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
  · change ((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1 =
      (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
        ((6 : K)⁻¹ • (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1))
    rw [h1, map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, smul_smul, ← pow_succ', smul_comm ((invH H) ^ (k + 1)) (6 : K)⁻¹]

/-- **Key Splitting Identity 3 (`∇_{1/3} ∘ ι_E = - ι_E ∘ ∇_{1/3}` on weight `-2`):**
On any `ω ∈ wtNegTwoSub H hH (p + 1)`, `ι_E(∇_{1/3} ω) + ∇_{1/3}(ι_E ω) = 0`! -/
lemma eulerContrH_twistedDiff_add {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}
    (hω : ω ∈ wtNegTwoSub H hH (p + 1)) :
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) (p + 1) ω).1 +
      (twistedDiff (isUnit_toPolyLoc_H H) p
        ⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩).1 = 0 := by
  change eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1 +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1)) +
    (deRhamTotalDiff K (PolyLoc H) (eulerContrH H ω.1) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * eulerContrH H ω.1)) = 0
  have h1 : eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1) +
      deRhamTotalDiff K (PolyLoc H) (eulerContrH H ω.1) = (-2 : K) • ω.1 :=
    eulerLieH_of_mem_wtNegTwoSub H hH hω
  have h2 : eulerContrH H ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) +
      (invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * eulerContrH H ω.1 =
      (6 : K) • ω.1 := by
    rw [eulerContrH, interiorContraction_mul, map_smul,
        show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
        Algebra.smul_def, ← map_mul, Algebra.smul_def (6 : K), ← mul_assoc, mul_comm (invH H),
        mul_assoc, invH_mul_toPolyLoc_H, mul_one, ← Algebra.smul_def, algebraMap_smul,
        map_smul, deRhamParity_ι, smul_neg, neg_mul]
    abel
  rw [map_add, ← algebraMap_smul (PolyLoc H) (3 : K)⁻¹, map_smul, algebraMap_smul]
  calc
    eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1) +
        (3 : K)⁻¹ • eulerContrH H ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) +
      (deRhamTotalDiff K (PolyLoc H) (eulerContrH H ω.1) +
        (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * eulerContrH H ω.1))
      = (eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1) + deRhamTotalDiff K (PolyLoc H) (eulerContrH H ω.1)) +
        (3 : K)⁻¹ • (eulerContrH H ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) +
          (invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * eulerContrH H ω.1) := by
          rw [smul_add]; abel
    _ = (-2 : K) • ω.1 + (3 : K)⁻¹ • ((6 : K) • ω.1) := by rw [h1, h2]
    _ = 0 := by rw [smul_smul, ← add_smul]; norm_num

/-- Also at `p = 0`: for `ω ∈ wtNegTwoSub H hH 0`, `ι_E(∇_{1/3} ω) = 0`! -/
lemma eulerContrH_twistedDiff_zero {ω : deRhamModule K (PolyLoc H) 0}
    (hω : ω ∈ wtNegTwoSub H hH 0) :
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) 0 ω).1 = 0 := by
  change eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1 +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1)) = 0
  have h1 : eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1) = (-2 : K) • ω.1 := by
    have hL := eulerLieH_of_mem_wtNegTwoSub H hH hω
    rw [eulerLieH, lieDeriv_apply, interiorContraction_mem_exteriorPower_zero _ ω.2, map_zero, add_zero] at hL
    exact hL
  have h2 : eulerContrH H ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) =
      (6 : K) • ω.1 := by
    rw [eulerContrH, interiorContraction_mul, map_smul,
        show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
        interiorContraction_mem_exteriorPower_zero _ ω.2, mul_zero, add_zero,
        Algebra.smul_def, ← map_mul, Algebra.smul_def (6 : K), ← mul_assoc, mul_comm (invH H),
        mul_assoc, invH_mul_toPolyLoc_H, mul_one, ← Algebra.smul_def, algebraMap_smul]
  rw [map_add, ← algebraMap_smul (PolyLoc H) (3 : K)⁻¹, map_smul, algebraMap_smul, h1, h2,
      smul_smul, ← add_smul]
  norm_num

/-- Differential on `wtNegTwoSub H hH`. -/
def twistedWtNegTwoDiff (p : ℕ) :
    ↥(wtNegTwoSub H hH p) →ₗ[K] ↥(wtNegTwoSub H hH (p + 1)) :=
  (twistedDiff (isUnit_toPolyLoc_H H) p).restrict
    (fun _ hx => twistedDiff_mem_wtNegTwoSub H hH hx)

lemma twistedWtNegTwoDiff_comp (p : ℕ) :
    (twistedWtNegTwoDiff H hH (p + 1)).comp (twistedWtNegTwoDiff H hH p) = 0 :=
  LinearMap.ext fun ω => Subtype.ext (by
    exact LinearMap.congr_fun (twistedDiff_comp_eq_zero (isUnit_toPolyLoc_H H) p) ω.1)

/-- **Full Weight `-2` Twisted Complex `C• = (Ω•_{S_H/K, wt=-2}, ∇_{1/3})`.** -/
abbrev twistedWtNegTwoComplex : KComplex.{u, u} K :=
  KComplex.ofNat
    (fun p => ↥(wtNegTwoSub H hH p))
    (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH)

/-- **Horizontal Euler Weight `-2` Submodule `E^p = { ω ∈ Ω^p_{S_H/K, wt=-2} | ι_E(ω) = 0 }`.** -/
def eulerSub (p : ℕ) : Submodule K (wtNegTwoSub H hH p) where
  carrier := { ω | eulerContrH H ω.1.1 = 0 }
  zero_mem' := map_zero _
  add_mem' hx hy := by
    change eulerContrH H (_ + _) = 0; rw [map_add, hx, hy, add_zero]
  smul_mem' c _ hx := by
    change eulerContrH H (c • _) = 0
    rw [← algebraMap_smul (PolyLoc H) c, map_smul, hx, smul_zero]

instance instAddCommGroupEulerSub (p : ℕ) : AddCommGroup ↥(eulerSub H hH p) :=
  Submodule.addCommGroup (eulerSub H hH p)

instance instModuleEulerSub (p : ℕ) : Module K ↥(eulerSub H hH p) :=
  Submodule.module (eulerSub H hH p)

lemma twistedDiff_mem_eulerSub {p : ℕ} {ω : wtNegTwoSub H hH p}
    (hω : ω ∈ eulerSub H hH p) :
    twistedWtNegTwoDiff H hH p ω ∈ eulerSub H hH (p + 1) := by
  cases p with
  | zero => exact eulerContrH_twistedDiff_zero H hH ω.2
  | succ p' =>
    have hadd := eulerContrH_twistedDiff_add H hH ω.2
    have h0 : (⟨eulerContrH H ω.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.1.2⟩ :
        deRhamModule K (PolyLoc H) p') = 0 := Subtype.ext hω
    rw [h0, map_zero] at hadd
    change eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) (p' + 1) ω.1).1 = 0
    simpa using hadd

/-- Differential on `eulerSub H hH`. -/
def eulerTwistedDiff (p : ℕ) :
    ↥(eulerSub H hH p) →ₗ[K] ↥(eulerSub H hH (p + 1)) where
  toFun ω :=
    ⟨⟨twistedDiff (isUnit_toPolyLoc_H H) p ω.1.1, twistedDiff_mem_wtNegTwoSub H hH ω.1.2⟩,
     twistedDiff_mem_eulerSub H hH ω.2⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add _ x.1.1 y.1.1))
  map_smul' c x := Subtype.ext (Subtype.ext (map_smul _ c x.1.1))

lemma eulerTwistedDiff_comp (p : ℕ) :
    (eulerTwistedDiff H hH (p + 1)).comp (eulerTwistedDiff H hH p) = 0 :=
  LinearMap.ext fun ω => Subtype.ext (Subtype.ext (by
    exact LinearMap.congr_fun (twistedDiff_comp_eq_zero (isUnit_toPolyLoc_H H) p) ω.1.1))

/-- **The Euler Twisted Complex `E• = (Ω•_{S_H/K, wt=-2, ι_E=0}, ∇_{1/3})`.** -/
abbrev eulerTwistedComplex : KComplex.{u, u} K :=
  KComplex.ofNat
    (fun p => ↥(eulerSub H hH p))
    (eulerTwistedDiff H hH)
    (eulerTwistedDiff_comp H hH)

/-- Canonical inclusion chain map `E• ↪ C•`. -/
def eulerInclChainMap : KChainMap (eulerTwistedComplex H hH) (twistedWtNegTwoComplex H hH) where
  f n := match n with
    | Int.ofNat p => (eulerSub H hH p).subtype
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat _ => LinearMap.ext fun _ => rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private def eulerProjFun : (p : ℕ) → ↥(wtNegTwoSub H hH p) →ₗ[K] ↥(eulerSub H hH p)
  | 0 =>
    { toFun := fun ω => ⟨ω, interiorContraction_mem_exteriorPower_zero (eulerCoordH H) ω.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | p + 1 =>
    { toFun := fun ω =>
        let iω : wtNegTwoSub H hH p :=
          ⟨⟨eulerContrH H ω.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.1.2⟩,
           eulerContrH_mem_wtNegTwoSub H hH ω.2⟩
        let kiω : wtNegTwoSub H hH (p + 1) :=
          ⟨⟨kappaH H iω.1.1, kappaH_mem_exteriorPower H iω.1.2⟩,
           kappaH_mem_wtNegTwoSub H hH iω.2⟩
        ⟨ω - kiω, by
          change eulerContrH H (ω.1.1 - kappaH H (eulerContrH H ω.1.1)) = 0
          have h1 := eulerContrH_kappaH_add H hH (eulerContrH H ω.1.1)
          rw [show eulerContrH H (eulerContrH H ω.1.1) = 0 from
                interiorContraction_comp_self (eulerCoordH H) ω.1.1,
              map_zero, add_zero] at h1
          rw [map_sub, h1, sub_self]⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (Subtype.ext (by
        change (x.1.1 + y.1.1) - kappaH H (eulerContrH H (x.1.1 + y.1.1)) =
          (x.1.1 - kappaH H (eulerContrH H x.1.1)) + (y.1.1 - kappaH H (eulerContrH H y.1.1))
        rw [map_add, map_add]; abel)))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (Subtype.ext (by
        change c • x.1.1 - kappaH H (eulerContrH H (c • x.1.1)) =
          c • (x.1.1 - kappaH H (eulerContrH H x.1.1))
        rw [← algebraMap_smul (PolyLoc H) c, map_smul, map_smul, smul_sub]
        simp only [algebraMap_smul]))) }

private lemma eulerProjFun_comm : (p : ℕ) →
    (eulerTwistedDiff H hH p).comp (eulerProjFun H hH p) =
      (eulerProjFun H hH (p + 1)).comp (twistedWtNegTwoDiff H hH p)
  | 0 => LinearMap.ext fun ω => Subtype.ext (Subtype.ext (Subtype.ext (by
      change (twistedDiff (isUnit_toPolyLoc_H H) 0 ω.1).1 =
        (twistedDiff (isUnit_toPolyLoc_H H) 0 ω.1).1 -
          kappaH H (eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) 0 ω.1).1)
      rw [eulerContrH_twistedDiff_zero H hH ω.2, map_zero, sub_zero])))
  | p + 1 => LinearMap.ext fun ω => Subtype.ext (Subtype.ext (Subtype.ext (by
      let dω := (twistedDiff (isUnit_toPolyLoc_H H) (p + 1) ω.1).1
      let iω : deRhamModule K (PolyLoc H) p :=
        ⟨eulerContrH H ω.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.1.2⟩
      let diω := (twistedDiff (isUnit_toPolyLoc_H H) p iω).1
      change (twistedDiff (isUnit_toPolyLoc_H H) (p + 1)
          (ω.1 - ⟨kappaH H iω.1, kappaH_mem_exteriorPower H iω.2⟩)).1 =
        dω - kappaH H (eulerContrH H dω)
      rw [map_sub]
      change dω - (deRhamTotalDiff K (PolyLoc H) (kappaH H iω.1) +
          (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H iω.1)) =
        dω - kappaH H (eulerContrH H dω)
      rw [twistedDiff_kappaH_total H iω.1]
      have hanti : eulerContrH H dω = -diω := eq_neg_of_add_eq_zero_left (eulerContrH_twistedDiff_add H hH ω.2)
      rw [hanti, map_neg]
      rfl)))

/-- Explicit chain retraction `π_E : C• → E•` defined by `γ ↦ γ - κ(ι_E γ)`! -/
def eulerProjChainMap : KChainMap (twistedWtNegTwoComplex H hH) (eulerTwistedComplex H hH) where
  f n := match n with
    | Int.ofNat p => eulerProjFun H hH p
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => eulerProjFun_comm H hH p
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma eulerProj_comp_eulerIncl :
    (eulerProjChainMap H hH).comp (eulerInclChainMap H hH) = KChainMap.id _ := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => ext _; rfl
  | ofNat p =>
    cases p with
    | zero => ext _; rfl
    | succ p' =>
      ext ω
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change ω.1.1.1 - kappaH H (eulerContrH H ω.1.1.1) = ω.1.1.1
      rw [ω.2, map_zero, sub_zero]

/-- `deRhamModule K (PolyLoc H) p` vanishes for all `p ≥ 5`! -/
lemma exteriorPower_loc_eq_zero_of_gt_four {p : ℕ} (hp : 4 < p)
    (ω : deRhamModule K (PolyLoc H) p) : ω = 0 := by
  apply Subtype.ext
  refine exteriorPower_basis_add_induction (locBasis H) p (fun t => t = 0) rfl
    (fun x y hx hy => by rw [hx, hy, add_zero]) (fun c idx => ?_) ω.2
  have hlt : Fintype.card (Fin 4) < Fintype.card (Fin p) := by simp; omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have h0 : ExteriorAlgebra.ιMulti (PolyLoc H) p (locBasis H ∘ idx) = 0 :=
    (ExteriorAlgebra.ιMulti (PolyLoc H) p).map_eq_zero_of_eq (locBasis H ∘ idx)
      (by simp [heq]) hne
  rw [h0, smul_zero]

/-- `eulerSub H hH p` is trivial for ALL `p ≥ 4` (at `p = 4` because `κ(ω) ∈ ⋀^5 = 0` gives `ω = ι_E(κ ω) = 0`)! -/
lemma eulerSub_subsingleton_of_ge_four {p : ℕ} (hp : 4 ≤ p) :
    Subsingleton (eulerSub H hH p) := by
  refine ⟨fun x y => Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
  suffices h0 : ∀ z : eulerSub H hH p, z.1.1.1 = 0 by rw [h0 x, h0 y]
  intro z
  have hk0 : kappaH H z.1.1.1 = 0 :=
    congrArg Subtype.val (exteriorPower_loc_eq_zero_of_gt_four H (by omega)
      ⟨kappaH H z.1.1.1, kappaH_mem_exteriorPower H z.1.1.2⟩)
  have hsplit := eulerContrH_kappaH_add H hH z.1.1.1
  rw [hk0, z.2, map_zero, map_zero, add_zero] at hsplit
  exact hsplit.symm

/-- **Top-Degree Isomorphism `κ : E³ ≃ₗ[K] C⁴`** with inverse `ι_E : C⁴ → E³`! -/
def kappaTopEquiv : eulerSub H hH 3 ≃ₗ[K] wtNegTwoSub H hH 4 where
  toFun α := ⟨⟨kappaH H α.1.1.1, kappaH_mem_exteriorPower H α.1.1.2⟩,
    kappaH_mem_wtNegTwoSub H hH α.1.2⟩
  invFun γ :=
    ⟨⟨⟨eulerContrH H γ.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) γ.1.2⟩,
      eulerContrH_mem_wtNegTwoSub H hH γ.2⟩,
     interiorContraction_comp_self (eulerCoordH H) γ.1.1⟩
  left_inv α := Subtype.ext (Subtype.ext (Subtype.ext (by
    change eulerContrH H (kappaH H α.1.1.1) = α.1.1.1
    have h1 := eulerContrH_kappaH_add H hH α.1.1.1
    rw [α.2, map_zero, add_zero] at h1
    exact h1)))
  right_inv γ := Subtype.ext (Subtype.ext (by
    change kappaH H (eulerContrH H γ.1.1) = γ.1.1
    have h1 := eulerContrH_kappaH_add H hH γ.1.1
    have hk0 : kappaH H γ.1.1 = 0 :=
      congrArg Subtype.val (exteriorPower_loc_eq_zero_of_gt_four H (by omega)
        ⟨kappaH H γ.1.1, kappaH_mem_exteriorPower H γ.1.2⟩)
    rw [hk0, map_zero, zero_add] at h1
    exact h1))
  map_add' x y := Subtype.ext (Subtype.ext (map_add (kappaH H) x.1.1.1 y.1.1.1))
  map_smul' c x := Subtype.ext (Subtype.ext (by
    change kappaH H (c • x.1.1.1) = c • kappaH H x.1.1.1
    rw [← algebraMap_smul (PolyLoc H) c, map_smul, algebraMap_smul]))

private lemma mem_boundaries_ofNat_succ_iff
    (F : ℕ → Type u) [∀ p, AddCommGroup (F p)] [∀ p, Module K (F p)]
    (d : ∀ p, F p →ₗ[K] F (p + 1)) (hd : ∀ p, (d (p + 1)).comp (d p) = 0)
    (p : ℕ) (x : F (p + 1)) :
    (x : (KComplex.ofNat F d hd).obj (Int.ofNat (p + 1))) ∈
      (KComplex.ofNat F d hd).boundaries (Int.ofNat (p + 1)) ↔
    ∃ y : F p, d p y = x :=
  KComplex.mem_boundaries_succ_iff (KComplex.ofNat F d hd) (Int.ofNat p) x

private lemma kappaTopEquiv_mem_boundaries (α : eulerSub H hH 3)
    (hα : (α : (eulerTwistedComplex H hH).obj 3) ∈ (eulerTwistedComplex H hH).boundaries 3) :
    ((kappaTopEquiv H hH α : wtNegTwoSub H hH 4) : (twistedWtNegTwoComplex H hH).obj 4) ∈
      (twistedWtNegTwoComplex H hH).boundaries 4 := by
  obtain ⟨η, hη⟩ := (mem_boundaries_ofNat_succ_iff (K := K) _ (eulerTwistedDiff H hH)
    (eulerTwistedDiff_comp H hH) 2 α).mp hα
  let kη : wtNegTwoSub H hH 3 :=
    ⟨⟨kappaH H η.1.1.1, kappaH_mem_exteriorPower H η.1.1.2⟩,
      kappaH_mem_wtNegTwoSub H hH η.1.2⟩
  refine (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 (kappaTopEquiv H hH α)).mpr ⟨-kη, ?_⟩
  refine ((twistedWtNegTwoDiff H hH 3).map_neg kη).trans ?_
  apply Subtype.ext; apply Subtype.ext
  change -(deRhamTotalDiff K (PolyLoc H) (kappaH H η.1.1.1) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H η.1.1.1)) =
    kappaH H α.1.1.1
  rw [twistedDiff_kappaH_total H η.1.1.1, neg_neg]
  exact congrArg (fun t : eulerSub H hH 3 => kappaH H t.1.1.1) hη

private lemma kappaTopEquiv_symm_mem_boundaries (γ : wtNegTwoSub H hH 4)
    (hγ : (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4) :
    (((kappaTopEquiv H hH).symm γ : eulerSub H hH 3) : (eulerTwistedComplex H hH).obj 3) ∈
      (eulerTwistedComplex H hH).boundaries 3 := by
  obtain ⟨μ, hμ⟩ := (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 γ).mp hγ
  let iμ : eulerSub H hH 2 :=
    ⟨⟨⟨eulerContrH H μ.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) μ.1.2⟩,
      eulerContrH_mem_wtNegTwoSub H hH μ.2⟩,
     interiorContraction_comp_self (eulerCoordH H) μ.1.1⟩
  refine (mem_boundaries_ofNat_succ_iff (K := K) _ (eulerTwistedDiff H hH)
    (eulerTwistedDiff_comp H hH) 2 ((kappaTopEquiv H hH).symm γ)).mpr ⟨-iμ, ?_⟩
  refine ((eulerTwistedDiff H hH 2).map_neg iμ).trans ?_
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  change -((twistedDiff (isUnit_toPolyLoc_H H) 2 iμ.1.1).1) = eulerContrH H γ.1.1
  have hanti := eq_neg_of_add_eq_zero_left (eulerContrH_twistedDiff_add H hH μ.2)
  have hγeq : γ.1.1 = (twistedDiff (isUnit_toPolyLoc_H H) 3 μ.1).1 :=
    (congrArg (fun t : wtNegTwoSub H hH 4 => t.1.1) hμ).symm
  rw [hγeq, hanti]

/-- **Top Cohomology Isomorphism `H³(E•) ≃ₗ[K] H⁴(C•)`** induced by `κ` (inverse `ι_E`)! -/
def eulerH3EquivTopH4 :
    (eulerTwistedComplex H hH).H 3 ≃ₗ[K] (twistedWtNegTwoComplex H hH).H 4 := by
  let eE3 : (eulerTwistedComplex H hH).obj 3 ≃ₗ[K] eulerSub H hH 3 :=
    LinearEquiv.refl K (eulerSub H hH 3)
  let eC4 : (twistedWtNegTwoComplex H hH).obj 4 ≃ₗ[K] wtNegTwoSub H hH 4 :=
    LinearEquiv.refl K (wtNegTwoSub H hH 4)
  have hE3_cyc : ∀ α : (eulerTwistedComplex H hH).obj 3, (eulerTwistedComplex H hH).d 3 α = 0 := fun α =>
    (eulerSub_subsingleton_of_ge_four H hH (le_refl 4)).elim _ _
  have hC4_cyc : ∀ γ : (twistedWtNegTwoComplex H hH).obj 4, (twistedWtNegTwoComplex H hH).d 4 γ = 0 := fun γ =>
    Subtype.ext (exteriorPower_loc_eq_zero_of_gt_four H (p := 5) (by omega) _)
  let mkE3 : eulerSub H hH 3 →ₗ[K] (eulerTwistedComplex H hH).H 3 :=
    { toFun := fun α => KComplex.mkH (eulerTwistedComplex H hH) 3 (eE3.symm α) (hE3_cyc (eE3.symm α))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let mkC4 : wtNegTwoSub H hH 4 →ₗ[K] (twistedWtNegTwoComplex H hH).H 4 :=
    { toFun := fun γ => KComplex.mkH (twistedWtNegTwoComplex H hH) 4 (eC4.symm γ) (hC4_cyc (eC4.symm γ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fwd : (eulerTwistedComplex H hH).H 3 →ₗ[K] (twistedWtNegTwoComplex H hH).H 4 :=
    Submodule.liftQ _ (mkC4.comp ((kappaTopEquiv H hH).toLinearMap.comp (eE3.toLinearMap.comp (Submodule.subtype _)))) (by
      rintro ⟨α, _⟩ hα
      exact (KComplex.mkH_eq_zero_iff (twistedWtNegTwoComplex H hH) 4
        (eC4.symm (kappaTopEquiv H hH (eE3 α))) (hC4_cyc _)).mpr
        (kappaTopEquiv_mem_boundaries H hH (eE3 α) hα))
  let bwd : (twistedWtNegTwoComplex H hH).H 4 →ₗ[K] (eulerTwistedComplex H hH).H 3 :=
    Submodule.liftQ _ (mkE3.comp ((kappaTopEquiv H hH).symm.toLinearMap.comp (eC4.toLinearMap.comp (Submodule.subtype _)))) (by
      rintro ⟨γ, _⟩ hγ
      exact (KComplex.mkH_eq_zero_iff (eulerTwistedComplex H hH) 3
        (eE3.symm ((kappaTopEquiv H hH).symm (eC4 γ))) (hE3_cyc _)).mpr
        (kappaTopEquiv_symm_mem_boundaries H hH (eC4 γ) hγ))
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun q => by
      induction q using Submodule.Quotient.induction_on with | H γ =>
      exact congrArg (Submodule.Quotient.mk (p := (twistedWtNegTwoComplex H hH).boundariesInCycles 4))
        (Subtype.ext (congrArg eC4.symm ((kappaTopEquiv H hH).apply_symm_apply (eC4 γ.1)))))
    (LinearMap.ext fun q => by
      induction q using Submodule.Quotient.induction_on with | H α =>
      exact congrArg (Submodule.Quotient.mk (p := (eulerTwistedComplex H hH).boundariesInCycles 3))
        (Subtype.ext (congrArg eE3.symm ((kappaTopEquiv H hH).symm_apply_apply (eE3 α.1)))))

end EulerTwistedComplex

/-! ## Part 3: Griffiths–Dwork Vanishing (`H^q(E•) = 0`, `q ≠ 3`) & Surjectivity -/

section GriffithsDworkSurj

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

private lemma twistedDiff_invH_pow_polyForm (m : ℕ) (β : DeRhamAlg K (Poly4 K)) :
    deRhamTotalDiff K (PolyLoc H) ((invH H) ^ (m + 1) • deRhamAlgMap (toPolyLoc H) β) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
        ((invH H) ^ (m + 1) • deRhamAlgMap (toPolyLoc H) β)) =
    (invH H) ^ (m + 2) • deRhamAlgMap (toPolyLoc H)
      (H • deRhamTotalDiff K (Poly4 K) β +
        ((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) •
          (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β)) := by
  rw [Algebra.smul_def, deRhamTotalDiff_mul, AlgHom.commutes (deRhamParity K (PolyLoc H)),
      deRhamTotalDiff_invH_pow, ← deRhamAlgMap_totalDiff, map_add, smul_add]
  have ht1 : (invH H) ^ (m + 2) • deRhamAlgMap (toPolyLoc H) (H • deRhamTotalDiff K (Poly4 K) β) =
      algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ (m + 1)) *
        deRhamAlgMap (toPolyLoc H) (deRhamTotalDiff K (Poly4 K) β) := by
    rw [Algebra.smul_def, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← mul_assoc,
        ← map_mul, pow_succ, mul_assoc, invH_mul_toPolyLoc_H, mul_one]
  rw [ht1, add_comm _ (algebraMap _ _ _ * deRhamAlgMap _ (deRhamTotalDiff _ _ _)), add_assoc]
  congr 1
  rw [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D, sub_smul, smul_sub,
      smul_mul_assoc, ← Algebra.smul_def (invH H ^ (m + 1)), smul_mul_assoc, mul_smul_comm,
      smul_smul, ← pow_succ', smul_comm (3 : K)⁻¹ ((invH H) ^ (m + 2)),
      neg_smul, smul_assoc ((m + 1 : ℕ) : K), smul_comm ((m + 1 : ℕ) : K) ((invH H) ^ (m + 2)),
      sub_eq_add_neg, add_comm]

private lemma twistedDiff_invH_pow_scaled (m' : ℕ) (lam : K)
    (hlam_mul : lam * ((3 : K)⁻¹ - ((m' + 1 : ℕ) : K)) = 1) (ν : DeRhamAlg K (Poly4 K)) :
    deRhamTotalDiff K (PolyLoc H) ((invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • ν)) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
        ((invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • ν))) =
    (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • deRhamTotalDiff K (Poly4 K) ν) +
      (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H)
        (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν) := by
  rw [twistedDiff_invH_pow_polyForm H m' (lam • ν), map_add, smul_add]
  congr 1
  · rw [Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def,
        smul_smul, pow_succ, mul_assoc, invH_mul_toPolyLoc_H, mul_one, map_smul]
  · rw [mul_smul_comm, smul_smul, mul_comm _ lam, hlam_mul, one_smul]

private lemma invH_smul_cancel_abstract {L : Type u} [CommRing L] [Algebra K L]
    (t h : L) (hth : t * h = 1) (n : ℕ) (c : K) (x : DeRhamAlg K L) :
    t ^ (n + 1) • (c • (h • x)) = t ^ n • (c • x) := by
  rw [smul_comm (t ^ (n + 1)) c, smul_smul, pow_succ, mul_assoc, hth, mul_one, smul_comm c]

private lemma twistedWtNegTwo_step_eq (m' q' : ℕ) (c lam : K)
    (ω : wtNegTwoSub H hH (q' + 1)) (β μ : deRhamModule K (Poly4 K) (q' + 1))
    (ν : deRhamModule K (Poly4 K) q')
    (h1 : ω.1.1 = (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H) β.1)
    (hν_eq : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1 =
      β.1 - c • (H • μ.1))
    (dη : wtNegTwoSub H hH (q' + 1))
    (hdη_eq : dη.1.1 = (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • deRhamTotalDiff K (Poly4 K) ν.1) +
      (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H)
        (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1)) :
    (ω - dη).1.1 = (invH H) ^ (m' + 1) •
      deRhamAlgMap (toPolyLoc H) (c • μ - lam • deRhamDiff K (Poly4 K) q' ν).1 := by
  have hβ_decomp : β.1 = c • (H • μ.1) +
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1 := by
    have hrem_def : β.1 - c • (H • μ.1) =
        ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1 := hν_eq.symm
    rw [← hrem_def]; abel
  have hω'_sub : (ω - dη).1.1 = ω.1.1 - dη.1.1 := rfl
  have hβ'_sub : (c • μ - lam • deRhamDiff K (Poly4 K) q' ν).1 =
      c • μ.1 - lam • deRhamTotalDiff K (Poly4 K) ν.1 := rfl
  have hcH : (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H) (c • (H • μ.1)) =
      (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (c • μ.1) := by
    rw [map_smul, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def,
        map_smul]
    exact invH_smul_cancel_abstract (invH H) (toPolyLoc H H) (invH_mul_toPolyLoc_H H) (m' + 1) c _
  rw [hω'_sub, hβ'_sub, h1, hβ_decomp, map_add, smul_add, hcH, hdη_eq, map_sub, smul_sub]
  abel

/-- **Vanishing of `H^q(C•)` for `q ∈ {0, 1, 2}`** by downward pole-order induction using
`dH_wedge_exact_homog`! -/
theorem twistedWtNegTwo_H_subsingleton (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    {q : ℕ} (hq : q < 3) :
    Subsingleton ((twistedWtNegTwoComplex H hH).H (Int.ofNat q)) := by
  have hH_ne : H ≠ 0 := smooth_H_ne_zero hH D hpow
  have hinj := deRhamAlgMap_toPolyLoc_injective H hH_ne
  obtain ⟨hex0, hexpos⟩ := dH_wedge_exact_homog H hH D hpow
  rw [KComplex.H_subsingleton_iff]
  intro ω hω_cyc
  obtain ⟨k, β, hβ, hω_eq⟩ := ω.2
  -- Prove by induction on `k` that any cocycle `ω` of pole order `≤ k` is a coboundary!
  suffices hind : ∀ (k : ℕ) (ω : wtNegTwoSub H hH q) (β : deRhamModule K (Poly4 K) q),
      (twistedWtNegTwoComplex H hH).d (Int.ofNat q) ω = 0 →
      β ∈ polyFormWeight K (6 * (k : ℤ) - 2) q →
      ω.1.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1 →
      ω ∈ (twistedWtNegTwoComplex H hH).boundaries (Int.ofNat q) by
    exact hind k ω β hω_cyc hβ hω_eq
  intro k
  induction k with
  | zero =>
    intro ω β _ hβ h1
    have hβ0 : β = 0 := by
      rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < q), Submodule.mem_bot] at hβ
      exact hβ
    have hω0 : ω = 0 := by
      apply Subtype.ext; apply Subtype.ext
      rw [h1, hβ0]; simp
    rw [hω0]; exact Submodule.zero_mem _
  | succ m ih =>
    intro ω β hcyc hβ h1
    -- From `∇_{1/3}(β / H^{m+1}) = 0`, extract `dH ∧ β = c_{m+1} H dβ` in `DeRhamAlg K (Poly4 K)`!
    have hd_val : deRhamTotalDiff K (PolyLoc H) ω.1.1 +
        (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1.1) = 0 :=
      congrArg (fun t : wtNegTwoSub H hH (q + 1) => t.1.1) hcyc
    have hpoly_eq : H • deRhamTotalDiff K (Poly4 K) β.1 +
        ((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) •
          (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1) = 0 := by
      apply hinj
      rw [map_zero]
      -- Multiply `hd_val = 0` by `toPolyLoc H H ^ (m + 2)`!
      have hmul := congrArg (fun z : DeRhamAlg K (PolyLoc H) => (toPolyLoc H H) ^ (m + 2) • z) hd_val
      rw [smul_zero] at hmul
      -- Rewrite `hd_val` using `twistedDiff_invH_pow_polyForm`:
      have hrew := twistedDiff_invH_pow_polyForm H m β.1
      rw [← h1] at hrew
      rw [hrew, smul_smul, ← mul_pow, toPolyLoc_H_mul_invH, one_pow, one_smul] at hmul
      exact hmul
    -- Let `c := (3 : K) / (3 * (m + 1) - 1)` so `((1/3) - (m + 1)) * c = -1`, giving `dH ∧ β = c • (H • dβ)`!
    have hden_ne : (3 * ((m + 1 : ℕ) : K) - 1) ≠ 0 := by
      have hpos : (0 : ℤ) < 3 * ((m + 1 : ℕ) : ℤ) - 1 := by omega
      have hne : (3 * ((m + 1 : ℕ) : ℤ) - 1 : ℤ) ≠ 0 := ne_of_gt hpos
      exact_mod_cast hne
    let c : K := 3 / (3 * ((m + 1 : ℕ) : K) - 1)
    have hc_ne : c ≠ 0 := div_ne_zero (by norm_num) hden_ne
    have hc_mul : c * ((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) = -1 := by
      dsimp only [c]; field_simp [hden_ne]; ring
    have hdH_β : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1 =
        c • (H • deRhamTotalDiff K (Poly4 K) β.1) := by
      have hsc := congrArg (c • ·) hpoly_eq
      rw [smul_zero, smul_add, smul_smul, hc_mul, neg_one_smul] at hsc
      have hneg := eq_neg_of_add_eq_zero_right hsc
      simpa using congrArg Neg.neg hneg
    -- Wedge with `dH` to obtain `dH ∧ dβ = 0`!
    have hdH_dβ : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
        (deRhamDiff K (Poly4 K) q β).1 = 0 := by
      have h0 : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
          (c • (H • deRhamTotalDiff K (Poly4 K) β.1)) = 0 := by
        rw [← hdH_β, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      rw [mul_smul_comm, mul_smul_comm] at h0
      have h1' : H • (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
          deRhamTotalDiff K (Poly4 K) β.1) = 0 := by
        have := congrArg (c⁻¹ • ·) h0
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_zero] at this
      -- Cancel `H ≠ 0` by applying `deRhamAlgMap (toPolyLoc H)` and multiplying by `invH H`!
      apply hinj
      rw [map_zero]
      have h2 := congrArg (fun z => invH H • deRhamAlgMap (toPolyLoc H) z) h1'
      rw [map_zero, smul_zero, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap,
          ← Algebra.smul_def, smul_smul, invH_mul_toPolyLoc_H, one_smul] at h2
      exact h2
    -- By homogeneous Koszul exactness at `q + 1 ∈ {1, 2, 3}`, `dβ = dH ∧ μ` with `μ ∈ polyFormWeight (6m - 2) q`!
    obtain ⟨μ, hμ_wt, hμ_eq⟩ := hexpos q hq (6 * ((m + 1 : ℕ) : ℤ) - 2) (deRhamDiff K (Poly4 K) q β)
      (deRhamDiff_mem_polyFormWeight hβ) hdH_dβ
    have hμ_wt' : μ ∈ polyFormWeight K (6 * (m : ℤ) - 2) q := by
      rwa [show (6 * ((m + 1 : ℕ) : ℤ) - 2) - 6 = 6 * (m : ℤ) - 2 by push_cast; ring] at hμ_wt
    -- Now `dH ∧ (β - c • (H • μ)) = 0`!
    let rem : deRhamModule K (Poly4 K) q := β - c • (H • μ)
    have hrem_wt : rem ∈ polyFormWeight K (6 * ((m + 1 : ℕ) : ℤ) - 2) q := by
      refine Submodule.sub_mem _ hβ (Submodule.smul_mem _ c ?_)
      have := homog_smul_mem_polyFormWeight hH hμ_wt'
      rwa [show (6 * (m : ℤ) - 2) + ((6 : ℕ) : ℤ) = 6 * ((m + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
    have hdH_rem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * rem.1 = 0 := by
      change ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * (β.1 - c • (H • μ.1)) = 0
      have hμ_eq' : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * μ.1 =
          deRhamTotalDiff K (Poly4 K) β.1 := hμ_eq
      rw [mul_sub, mul_smul_comm, mul_smul_comm, hμ_eq', hdH_β, sub_self]
    -- Split by `q = 0` vs `q = q' + 1`:
    cases q with
    | zero =>
      have hrem0 : rem = 0 := hex0 rem hdH_rem
      have hβ_eq : β = c • (H • μ) := sub_eq_zero.mp hrem0
      have h1' : ω.1.1 = (invH H) ^ m • deRhamAlgMap (toPolyLoc H) (c • μ).1 := by
        rw [h1, hβ_eq]
        change (invH H) ^ (m + 1) • deRhamAlgMap (toPolyLoc H) (c • (H • μ.1)) =
          (invH H) ^ m • deRhamAlgMap (toPolyLoc H) (c • μ.1)
        rw [map_smul, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap,
            ← Algebra.smul_def, smul_comm ((invH H) ^ (m + 1)) c, smul_smul, pow_succ, mul_assoc,
            invH_mul_toPolyLoc_H, mul_one, smul_comm c, map_smul]
      exact ih ω (c • μ) hcyc (Submodule.smul_mem _ c hμ_wt') h1'
    | succ q' =>
      obtain ⟨ν, hν_wt, hν_eq⟩ := hexpos q' (by omega) (6 * ((m + 1 : ℕ) : ℤ) - 2) rem hrem_wt hdH_rem
      have hν_wt' : ν ∈ polyFormWeight K (6 * (m : ℤ) - 2) q' := by
        rwa [show (6 * ((m + 1 : ℕ) : ℤ) - 2) - 6 = 6 * (m : ℤ) - 2 by push_cast; ring] at hν_wt
      cases m with
      | zero =>
        -- At `m = 0`: `6 * 0 - 2 = -2 < q'`, so `μ = 0` and `ν = 0`, hence `β = 0`!
        have hμ0 : μ = 0 := by
          rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < q' + 1), Submodule.mem_bot] at hμ_wt'
          exact hμ_wt'
        have hν0 : ν = 0 := by
          rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < q'), Submodule.mem_bot] at hν_wt'
          exact hν_wt'
        have hβ0 : β.1 = 0 := by
          have : rem.1 = 0 := by rw [← hν_eq, hν0]; simp
          have hsub : β.1 - c • (H • μ.1) = 0 := this
          rw [hμ0] at hsub; simpa using hsub
        have hω0 : ω = 0 := by
          apply Subtype.ext; apply Subtype.ext; rw [h1, hβ0, map_zero, smul_zero]; rfl
        rw [hω0]; exact Submodule.zero_mem _
      | succ m' =>
        -- `m = m' + 1 ≥ 1`: subtract `∇_{1/3}(λ • ν / H^m)` where `λ = 3 / (1 - 3m)`!
        have hlam_den : (1 - 3 * ((m' + 1 : ℕ) : K)) ≠ 0 := by
          have hneg : 1 - 3 * ((m' + 1 : ℕ) : ℤ) < 0 := by omega
          have hne : (1 - 3 * ((m' + 1 : ℕ) : ℤ) : ℤ) ≠ 0 := ne_of_lt hneg
          exact_mod_cast hne
        let lam : K := 3 / (1 - 3 * ((m' + 1 : ℕ) : K))
        have hlam_mul : lam * ((3 : K)⁻¹ - ((m' + 1 : ℕ) : K)) = 1 := by
          dsimp only [lam]; field_simp [hlam_den]
        let η : wtNegTwoSub H hH q' :=
          ⟨⟨(invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • ν).1,
            Submodule.smul_mem _ _ (deRhamAlgMap_mem_exteriorPower (toPolyLoc H) (lam • ν).2)⟩,
           ⟨m' + 1, lam • ν, Submodule.smul_mem _ lam hν_wt', rfl⟩⟩
        let dη : wtNegTwoSub H hH (q' + 1) := (twistedWtNegTwoComplex H hH).d (Int.ofNat q') η
        let ω' : wtNegTwoSub H hH (q' + 1) := ω - dη
        have hω'_cyc : (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) ω' = 0 := by
          have hd_sub : (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) ω' =
              (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) ω -
                (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) dη :=
            map_sub ((twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)))
              (ω : (twistedWtNegTwoComplex H hH).obj (Int.ofNat (q' + 1)))
              (dη : (twistedWtNegTwoComplex H hH).obj (Int.ofNat (q' + 1)))
          rw [hd_sub, hcyc, show (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) dη = 0 from
            (twistedWtNegTwoComplex H hH).d_d (Int.ofNat q') η, sub_self]
        let β' : deRhamModule K (Poly4 K) (q' + 1) := c • μ - lam • deRhamDiff K (Poly4 K) q' ν
        have hβ'_wt : β' ∈ polyFormWeight K (6 * ((m' + 1 : ℕ) : ℤ) - 2) (q' + 1) :=
          Submodule.sub_mem _ (Submodule.smul_mem _ c hμ_wt')
            (Submodule.smul_mem _ lam (deRhamDiff_mem_polyFormWeight hν_wt'))
        have hω'_eq : ω'.1.1 = (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) β'.1 :=
          twistedWtNegTwo_step_eq H hH m' q' c lam ω β μ ν h1 hν_eq dη
            (twistedDiff_invH_pow_scaled H m' lam hlam_mul ν.1)
        have hbd' := ih ω' β' hω'_cyc hβ'_wt hω'_eq
        obtain ⟨η'0, hη'0⟩ := (KComplex.mem_boundaries_succ_iff (twistedWtNegTwoComplex H hH) (Int.ofNat q') ω').mp hbd'
        let η' : wtNegTwoSub H hH q' := η'0
        refine (KComplex.mem_boundaries_succ_iff (twistedWtNegTwoComplex H hH) (Int.ofNat q') ω).mpr
          ⟨((η' + η : wtNegTwoSub H hH q') : (twistedWtNegTwoComplex H hH).obj (Int.ofNat q')), ?_⟩
        have hadd : (twistedWtNegTwoComplex H hH).d (Int.ofNat q') (η' + η) =
            (twistedWtNegTwoComplex H hH).d (Int.ofNat q') η' +
              (twistedWtNegTwoComplex H hH).d (Int.ofNat q') η :=
          map_add ((twistedWtNegTwoComplex H hH).d (Int.ofNat q'))
            (η' : (twistedWtNegTwoComplex H hH).obj (Int.ofNat q'))
            (η : (twistedWtNegTwoComplex H hH).obj (Int.ofNat q'))
        rw [hadd, hη'0]
        change (ω - dη) + dη = ω
        abel

include hH in
/-- **Unconditional Griffiths–Dwork Vanishing Theorem (`H^q(E•) = 0` for EVERY `q ≠ 3`):**
For any smooth degree-6 homogeneous `H ∈ K[x₀, x₁, x₂, x₃]`, the cohomology of the Euler twisted
complex `(Ω•_{S_H/K, wt=-2, ι_E=0}, ∇_{1/3})` vanishes identically in EVERY degree `n ≠ 3`! -/
theorem eulerTwisted_H_subsingleton_of_ne_three (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    {n : ℤ} (hn : n ≠ 3) :
    Subsingleton ((eulerTwistedComplex H hH).H n) := by
  cases n with
  | negSucc _ =>
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | H a =>
    induction b using Submodule.Quotient.induction_on with | H b =>
    congr 1; apply Subtype.ext
    change (a.1 : PUnit) = (b.1 : PUnit)
    rfl
  | ofNat q =>
    by_cases hq : q < 3
    · -- Embed `H^q(E•)` into `H^q(C•) = 0` via `eulerProj ∘ eulerIncl = id`!
      have hC0 := twistedWtNegTwo_H_subsingleton H hH D hpow hq
      have hcomp : (eulerProjChainMap H hH).mapH (Int.ofNat q) ∘
          (eulerInclChainMap H hH).mapH (Int.ofNat q) = id := by
        have := congrArg (fun φ => (φ.mapH (Int.ofNat q) : _ → _)) (eulerProj_comp_eulerIncl H hH)
        simpa [KChainMap.mapH_comp, KChainMap.mapH_id] using this
      have hinj : Function.Injective ((eulerInclChainMap H hH).mapH (Int.ofNat q)) :=
        Function.HasLeftInverse.injective ⟨_, congrFun hcomp⟩
      exact ⟨fun x y => hinj (hC0.elim _ _)⟩
    · -- `q ≥ 4`: `E^q` itself is a subsingleton!
      have hq_ne : q ≠ 3 := fun h => hn (by simp [h])
      have hge : 4 ≤ q := by omega
      have hsub := eulerSub_subsingleton_of_ge_four H hH hge
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | H a =>
      induction b using Submodule.Quotient.induction_on with | H b =>
      congr 1; exact Subtype.ext (hsub.elim a.1 b.1)

/-! ### Volume Forms `ω₄`, `Ω_{ℙ³}`, Canonical Symbol Map & Surjectivity -/

/-- Standard polynomial 4-form `ω₄ = dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃ ∈ Ω⁴_{S/K}`. -/
def omega4S : deRhamModule K (Poly4 K) 4 :=
  ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
      have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h01 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h1⟩).2
      have h012 := (deRhamWedge K (Poly4 K) 2 1 ⟨_, h01⟩ ⟨_, h2⟩).2
      exact (deRhamWedge K (Poly4 K) 3 1 ⟨_, h012⟩ ⟨_, h3⟩).2⟩

lemma omega4S_mem_const : (omega4S (K := K)).1 ∈ constDeRhamAlg K :=
  mul_mem (mul_mem (mul_mem (ι_polyBasis_mem_constDeRhamAlg 0) (ι_polyBasis_mem_constDeRhamAlg 1))
    (ι_polyBasis_mem_constDeRhamAlg 2)) (ι_polyBasis_mem_constDeRhamAlg 3)

lemma omega4S_mem_weight : omega4S (K := K) ∈ polyFormWeight K 4 4 := by
  have h1 : (1 : Poly4 K) ∈ homogSubZ K (4 - ((4 : ℕ) : ℤ)) := by
    have h0 : (4 : ℤ) - ((4 : ℕ) : ℤ) = 0 := by norm_num
    rw [h0]; unfold homogSubZ; simp only [le_refl, ↓reduceIte, Int.toNat_zero]
    exact MvPolynomial.isHomogeneous_one (Fin 4) K
  have hsm := smul_const_mem_polyFormWeight h1 (omega4S_mem_const (K := K)) (omega4S (K := K)).2
  simpa using hsm

/-- Standard Euler 3-form `Ω_{ℙ³} = ι_E(dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃) ∈ Ω³_{S/K}` (weight `4`, `ι_E(Ω_{ℙ³}) = 0`). -/
def omegaP3S : deRhamModule K (Poly4 K) 3 :=
  ⟨eulerContrS (omega4S (K := K)).1,
   interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) (omega4S (K := K)).2⟩

lemma omegaP3S_mem_weight : omegaP3S (K := K) ∈ polyFormWeight K 4 3 :=
  eulerContrS_mem_polyFormWeight (omega4S_mem_weight (K := K))

/-- Standard complementary 3-forms `dx_{\hat i}` (`0 ≤ i < 4`):
`dx_{123}`, `dx_{023}`, `dx_{013}`, `dx_{012}`. -/
def dxHatS : Fin 4 → deRhamModule K (Poly4 K) 3
  | ⟨0, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
        have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h12 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h1⟩ ⟨_, h2⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h12⟩ ⟨_, h3⟩).2⟩
  | ⟨1, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
        have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h02 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h2⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h02⟩ ⟨_, h3⟩).2⟩
  | ⟨2, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
        have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h01 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h1⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h01⟩ ⟨_, h3⟩).2⟩
  | ⟨3, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2), by
        have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h01 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h1⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h01⟩ ⟨_, h2⟩).2⟩

lemma dxHatS_mem_const (i : Fin 4) : (dxHatS (K := K) i).1 ∈ constDeRhamAlg K := by
  fin_cases i <;>
    exact mul_mem (mul_mem (ι_polyBasis_mem_constDeRhamAlg _) (ι_polyBasis_mem_constDeRhamAlg _))
      (ι_polyBasis_mem_constDeRhamAlg _)

/-- `dx_i ∧ ((-1)^i dx_{\hat j}) = δ_{ij} ω₄`! -/
lemma ι_polyBasis_mul_dxHatS (i j : Fin 4) :
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * ((-1 : ℤ) ^ j.1 • (dxHatS (K := K) j).1) =
      if i = j then (omega4S (K := K)).1 else 0 := by
  have hanti : ∀ a b : Fin 4,
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) *
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) b) =
      -(ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) b) *
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) := fun a b => by
    have h1 := deRhamParity_mul_ι_comm K (Poly4 K)
      (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) (polyBasis (K := K) b)
    rw [deRhamParity_ι, neg_mul] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hsq : ∀ a : Fin 4,
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) *
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) = 0 := fun a => ExteriorAlgebra.ι_sq_zero _
  have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  fin_cases i <;> fin_cases j <;>
    dsimp only [dxHatS, omega4S] <;>
    simp only [h0, h1, h2, h3, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num, mul_neg, ↓reduceIte] <;>
    (try rw [if_neg (by decide)])
  · simp [mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, hsq 0, zero_mul, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hsq 0, zero_mul, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hsq 0, zero_mul, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hsq 1, zero_mul, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hanti 1 0, neg_mul, neg_mul, neg_neg, mul_assoc, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, hanti 1 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hsq 1, mul_zero, neg_zero, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hanti 1 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hsq 1, mul_zero, neg_zero, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 1, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 1)),
        hsq 2, mul_zero, neg_zero, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hsq 2, mul_zero, neg_zero, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 2 1, mul_neg, neg_neg, ← mul_assoc, mul_assoc, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 2 1, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 2, mul_zero, mul_zero, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 1, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 1)),
        hanti 3 2, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 3, mul_zero, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 3 2, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 3, mul_zero, mul_zero, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 3 1, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 3, mul_zero, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 3 1, mul_neg, neg_neg, ← mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0) * ExteriorAlgebra.ι _ (polyBasis 1)),
        hanti 3 2, mul_neg, neg_neg, ← mul_assoc]

/-- Every element of `wtNegTwoSub H hH 4` has the form `invH^{k+1} • loc(P) • ω₄` (`P ∈ S_{6k}`),
with `k = 0` when `P = 0`. -/
lemma wtNegTwoSub_top_rep (γ : wtNegTwoSub H hH 4) :
    ∃ (k : ℕ) (P : Poly4 K), P.IsHomogeneous (6 * k) ∧
      γ.1.1 = (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (P • (omega4S (K := K)).1) := by
  obtain ⟨m, β, hβ, h1⟩ := γ.2
  cases m with
  | zero =>
    have hβ0 : β = 0 := by
      rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < 4), Submodule.mem_bot] at hβ
      exact hβ
    refine ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
    rw [h1, hβ0]; simp
  | succ k =>
    -- Every 4-form in `deRhamModule K (Poly4 K) 4` is `P • omega4S` where `P` is the unique scalar entry of `extToKoszul`!
    let x := polyDeRhamEquivKoszul (K := K) (fun _ => 0) 4 β
    let P : Poly4 K := x.2.2.2.2
    have hβ_eq : β.1 = P • (omega4S (K := K)).1 := by
      have hleft := congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) 4).left_inv β)
      rw [← hleft]
      change koszulToExt (fun _ => 0) [0, 1, 2, 3] 4 x = P • (omega4S (K := K)).1
      simp only [koszulToExt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        zero_add, add_zero, mul_zero]
      change ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
          (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
            (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
              (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) *
                algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) P))) =
        P • (omega4S (K := K)).1
      dsimp only [omega4S]
      rw [Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Algebra.commutes P]
    have hP_hom : P.IsHomogeneous (6 * k) := by
      have hx_mem : koszulAllInHomog (K := K) (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ))
          (allIdx4.map fun _ => (0 : Poly4 K)) 4 x := hβ
      have hP_sub : P ∈ homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ)) := hx_mem.2.2.2.2
      have hdeg_eq : (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ)) = ((6 * k : ℕ) : ℤ) := by push_cast; ring
      rw [hdeg_eq] at hP_sub
      unfold homogSubZ at hP_sub
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hP_sub
      exact hP_sub
    exact ⟨k, P, hP_hom, by rw [h1, hβ_eq]⟩

/-- Construct the top-degree form `P / H^{k+1} • ω₄ ∈ wtNegTwoSub H hH 4` from any `P ∈ Poly4 K`
(automatically projecting `P` to homogeneous degree `6k`!). -/
def topPoleForm (k : ℕ) (P : Poly4 K) : wtNegTwoSub H hH 4 :=
  let P' : Poly4 K := homogProjZ K (6 * k) P
  ⟨⟨(invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (P' • (omega4S (K := K)).1),
    Submodule.smul_mem _ _ (deRhamAlgMap_mem_exteriorPower (toPolyLoc H)
      (Submodule.smul_mem _ _ (omega4S (K := K)).2))⟩,
   ⟨k + 1, P' • omega4S (K := K), by
      have hP' : P' ∈ homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ)) := by
        rw [show 6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ) = (6 * k : ℤ) by push_cast; ring]
        exact homogProjZ_mem (6 * k) P
      exact smul_const_mem_polyFormWeight hP' (omega4S_mem_const (K := K)) (omega4S (K := K)).2,
    rfl⟩⟩

lemma topPoleForm_add (k : ℕ) (P Q : Poly4 K) :
    topPoleForm H hH k (P + Q) = topPoleForm H hH k P + topPoleForm H hH k Q := by
  apply Subtype.ext; apply Subtype.ext
  change (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) (P + Q) • (omega4S (K := K)).1) =
    (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) P • (omega4S (K := K)).1) +
    (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) Q • (omega4S (K := K)).1)
  rw [map_add, add_smul, map_add, smul_add]

lemma topPoleForm_smul (k : ℕ) (c : K) (P : Poly4 K) :
    topPoleForm H hH k (c • P) = c • topPoleForm H hH k P := by
  apply Subtype.ext; apply Subtype.ext
  change (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) (c • P) • (omega4S (K := K)).1) =
    c • ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) P • (omega4S (K := K)).1))
  rw [map_smul (homogProjZ K (6 * k)), smul_assoc, map_smul (deRhamAlgMap (toPolyLoc H)), smul_comm]

private lemma topPoleForm_relGen_hdγS (k : ℕ) (i : Fin 4) (Q' : Poly4 K) :
    deRhamTotalDiff K (Poly4 K) (((-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q') • (dxHatS (K := K) i).1) =
      -(pochhammer23 k : K) • (MvPolynomial.pderiv i Q' • (omega4S (K := K)).1) := by
  have hsign : ∀ z : DeRhamAlg K (Poly4 K), ((-1 : K) ^ i.1) • z = (-1 : ℤ) ^ i.1 • z := fun z => by
    rw [← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  rw [Algebra.smul_def, deRhamTotalDiff_mul,
      deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg (dxHatS_mem_const i), mul_zero, add_zero,
      deRhamTotalDiff_algebraMap, poly_D_eq_sum_pderiv, map_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [map_smul (ExteriorAlgebra.ι (Poly4 K)), Derivation.map_smul,
        smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_mul_assoc, smul_mul_assoc,
        smul_comm (-(pochhammer23 k : K) * (-1 : K) ^ i.1) (MvPolynomial.pderiv i Q'),
        mul_smul,
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS i i, if_pos rfl,
        smul_comm (MvPolynomial.pderiv i Q') (-(pochhammer23 k : K))]
  · intro j _ hji
    rw [map_smul (ExteriorAlgebra.ι (Poly4 K)), Derivation.map_smul,
        smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_mul_assoc, smul_mul_assoc,
        smul_comm (-(pochhammer23 k : K) * (-1 : K) ^ i.1) (MvPolynomial.pderiv j Q'),
        mul_smul,
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS j i, if_neg hji,
        smul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma topPoleForm_relGen_hdHγS (k : ℕ) (i : Fin 4) (Q' : Poly4 K) :
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
        (((-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q') • (dxHatS (K := K) i).1) =
      -(pochhammer23 k : K) • ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1) := by
  have hsign : ∀ z : DeRhamAlg K (Poly4 K), ((-1 : K) ^ i.1) • z = (-1 : ℤ) ^ i.1 • z := fun z => by
    rw [← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  rw [poly_D_eq_sum_pderiv, map_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_comm (MvPolynomial.pderiv i H) (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        mul_smul, smul_comm (-(pochhammer23 k : K)) ((-1 : K) ^ i.1),
        smul_comm ((-1 : K) ^ i.1) (-(pochhammer23 k : K)),
        smul_comm ((-1 : K) ^ i.1) (MvPolynomial.pderiv i H),
        smul_comm ((-1 : K) ^ i.1) Q',
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS i i, if_pos rfl,
        smul_smul, mul_comm (MvPolynomial.pderiv i H) Q']
  · intro j _ hji
    rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_comm (MvPolynomial.pderiv j H) (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        mul_smul, smul_comm (-(pochhammer23 k : K)) ((-1 : K) ^ i.1),
        smul_comm ((-1 : K) ^ i.1) (-(pochhammer23 k : K)),
        smul_comm ((-1 : K) ^ i.1) (MvPolynomial.pderiv j H),
        smul_comm ((-1 : K) ^ i.1) Q',
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS j i, if_neg hji,
        smul_zero, smul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma topPoleForm_relGen_hterm2 {L : Type u} [CommRing L] [Algebra K L]
    (t : L) (k : ℕ) (dh x y : DeRhamAlg K L)
    (hxy : dh * x = -(pochhammer23 k : K) • y) :
    (-((((k + 1 : ℕ) : K) • t ^ (k + 1 + 1)) • dh)) * x +
      (3 : K)⁻¹ • ((t • dh) * (t ^ (k + 1) • x)) =
      (pochhammer23 (k + 1) : K) • (t ^ (k + 2) • y) := by
  rw [neg_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ',
      show k + 1 + 1 = k + 2 by omega, hxy,
      smul_assoc ((k + 1 : ℕ) : K), smul_comm (t ^ (k + 2)) (-(pochhammer23 k : K)),
      smul_smul, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  have hpoch : (pochhammer23 (k + 1) : K) =
      (pochhammer23 k : K) * ((3 * (k : K) + 2) / 3) := by
    simp only [pochhammer23_succ, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast]
  rw [hpoch]
  have h3 : (3 : K) ≠ 0 := by norm_num
  push_cast; field_simp [h3]; ring

/-- **Griffiths–Dwork Pole-Reduction Identity in `C⁴`:**
`(2/3)_{k+1} • topPoleForm (k + 1) (Q * ∂_i H) - (2/3)_k • topPoleForm k (∂_i Q)` is a coboundary
in `(twistedWtNegTwoComplex H hH).boundaries 4`! -/
lemma topPoleForm_relGen_mem_boundaries (k : ℕ) (i : Fin 4) (Q : Poly4 K) :
    (pochhammer23 (k + 1) : K) • topPoleForm H hH (k + 1) (Q * MvPolynomial.pderiv i H) -
      (pochhammer23 k : K) • topPoleForm H hH k (MvPolynomial.pderiv i Q) ∈
    (twistedWtNegTwoComplex H hH).boundaries 4 := by
  let Q' : Poly4 K := homogProjZ K (6 * k + 1) Q
  have hQ'_mem : Q' ∈ homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (3 : ℕ)) := by
    rw [show 6 * ((k + 1 : ℕ) : ℤ) - 2 - (3 : ℕ) = (6 * k + 1 : ℤ) by push_cast; ring]
    exact homogProjZ_mem (6 * k + 1) Q
  have hQ'_mul : homogProjZ K (6 * (k + 1 : ℕ)) (Q * MvPolynomial.pderiv i H) =
      Q' * MvPolynomial.pderiv i H := by
    rw [mul_comm Q, homogProjZ_mul_homogeneous (pderiv_isHomogeneous_poly hH i), mul_comm (MvPolynomial.pderiv i H)]
    dsimp only [Q']; congr 2; push_cast; ring
  have hQ'_pderiv : homogProjZ K (6 * k) (MvPolynomial.pderiv i Q) = MvPolynomial.pderiv i Q' := by
    rw [homogProjZ_pderiv]
  let γS : deRhamModule K (Poly4 K) 3 :=
    ((-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q') • dxHatS (K := K) i
  have hγS_wt : γS ∈ polyFormWeight K (6 * ((k + 1 : ℕ) : ℤ) - 2) 3 := by
    have hcoeff : (-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q' ∈
        homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (3 : ℕ)) :=
      Submodule.smul_mem _ _ hQ'_mem
    exact smul_const_mem_polyFormWeight hcoeff (dxHatS_mem_const i) (dxHatS (K := K) i).2
  let γ : wtNegTwoSub H hH 3 :=
    ⟨⟨(invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) γS.1,
      Submodule.smul_mem _ _ (deRhamAlgMap_mem_exteriorPower (toPolyLoc H) γS.2)⟩,
     ⟨k + 1, γS, hγS_wt, rfl⟩⟩
  refine (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 _).mpr ⟨γ, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  have hdγS : deRhamTotalDiff K (Poly4 K) γS.1 =
      -(pochhammer23 k : K) • (MvPolynomial.pderiv i Q' • (omega4S (K := K)).1) :=
    topPoleForm_relGen_hdγS k i Q'
  have hdHγS : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * γS.1 =
      -(pochhammer23 k : K) • ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1) :=
    topPoleForm_relGen_hdHγS H k i Q'
  change deRhamTotalDiff K (PolyLoc H) ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) γS.1) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
        ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) γS.1)) =
    (pochhammer23 (k + 1) : K) • ((invH H) ^ (k + 2) • deRhamAlgMap (toPolyLoc H)
        (homogProjZ K (6 * (k + 1 : ℕ)) (Q * MvPolynomial.pderiv i H) • (omega4S (K := K)).1)) -
      (pochhammer23 k : K) • ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
        (homogProjZ K (6 * k) (MvPolynomial.pderiv i Q) • (omega4S (K := K)).1))
  rw [hQ'_mul, hQ'_pderiv, Algebra.smul_def, deRhamTotalDiff_mul,
      AlgHom.commutes (deRhamParity K (PolyLoc H)),
      deRhamTotalDiff_invH_pow, ← deRhamAlgMap_totalDiff, hdγS, map_smul,
      ← Algebra.smul_def, smul_comm ((invH H) ^ (k + 1)) (-(pochhammer23 k : K)), neg_smul]
  have hloc_dHγ : ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) *
      deRhamAlgMap (toPolyLoc H) γS.1 =
      -(pochhammer23 k : K) • deRhamAlgMap (toPolyLoc H) ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1) := by
    rw [← kaehlerMap_D (toPolyLoc H), ← deRhamAlgMap_ι, ← map_mul, hdHγS, map_smul]
  have hterm2 := topPoleForm_relGen_hterm2 (invH H) k
    (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)))
    (deRhamAlgMap (toPolyLoc H) γS.1)
    (deRhamAlgMap (toPolyLoc H) ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1)) hloc_dHγ
  rw [← Algebra.smul_def (invH H ^ (k + 1)), add_comm _ (-_ • _), add_assoc, neg_smul, hterm2, sub_eq_add_neg, add_comm]

/-- Raw symbol map `Poles K →ₗ[K] H⁴(C•)` sending `single k P ↦ [(2/3)_k • P_{6k} / H^{k+1} • ω₄]`. -/
def rawTopSymbolMap : Poles K →ₗ[K] (twistedWtNegTwoComplex H hH).H 4 :=
  let hC4_cyc : ∀ γ : wtNegTwoSub H hH 4, (twistedWtNegTwoComplex H hH).d 4 γ = 0 := fun γ =>
    Subtype.ext (exteriorPower_loc_eq_zero_of_gt_four H (p := 5) (by omega) _)
  Finsupp.lsum K fun k =>
    { toFun := fun P =>
        KComplex.mkH (twistedWtNegTwoComplex H hH) 4
          ((pochhammer23 k : K) • topPoleForm H hH k P) (hC4_cyc _)
      map_add' := fun P Q => by
        rw [topPoleForm_add, smul_add]; rfl
      map_smul' := fun c P => by
        rw [topPoleForm_smul, smul_comm]; rfl }

/-- **Canonical Griffiths–Dwork Symbol Map `Symbols K H →ₗ[K] H³(E•)`:**
sends `symbol K H k P` (`⟨P, k⟩`) to `[(2/3)_k • P_{6k} / H^{k+1} • Ω_{ℙ³}] ∈ H³(E•)`! -/
def griffithsSymbolMap : Symbols K H →ₗ[K] (eulerTwistedComplex H hH).H 3 :=
  (eulerH3EquivTopH4 H hH).symm.toLinearMap.comp
    (Submodule.liftQ (relations K H) (rawTopSymbolMap H hH) (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨k, i, Q, rfl⟩
      change rawTopSymbolMap H hH (Finsupp.single (k + 1) (Q * MvPolynomial.pderiv i H) -
        Finsupp.single k (MvPolynomial.pderiv i Q)) = 0
      rw [map_sub]
      simp only [rawTopSymbolMap, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
      let x : (twistedWtNegTwoComplex H hH).obj 4 :=
        (pochhammer23 (k + 1) : K) • topPoleForm H hH (k + 1) (Q * MvPolynomial.pderiv i H) -
        (pochhammer23 k : K) • topPoleForm H hH k (MvPolynomial.pderiv i Q)
      change KComplex.mkH (twistedWtNegTwoComplex H hH) 4 x _ = 0
      exact (KComplex.mkH_eq_zero_iff (twistedWtNegTwoComplex H hH) 4 x _).mpr
        (topPoleForm_relGen_mem_boundaries H hH k i Q)))

lemma eulerH3EquivTopH4_griffithsSymbolMap (k : ℕ) (P : Poly4 K) :
    eulerH3EquivTopH4 H hH (griffithsSymbolMap H hH (symbol K H k P)) =
      KComplex.mkH (twistedWtNegTwoComplex H hH) 4
        ((pochhammer23 k : K) • topPoleForm H hH k P)
        (Subtype.ext (exteriorPower_loc_eq_zero_of_gt_four H (p := 5) (by omega) _)) := by
  change (eulerH3EquivTopH4 H hH) ((eulerH3EquivTopH4 H hH).symm (rawTopSymbolMap H hH (Finsupp.single k P))) = _
  rw [(eulerH3EquivTopH4 H hH).apply_symm_apply]
  simp only [rawTopSymbolMap, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]

lemma pochhammer23_ne_zero (k : ℕ) : (pochhammer23 k : K) ≠ 0 := by
  induction k with
  | zero => simp [pochhammer23]
  | succ m ih =>
    rw [pochhammer23_succ, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
        Rat.cast_ofNat, Rat.cast_natCast]
    refine mul_ne_zero ih (div_ne_zero ?_ (by norm_num))
    have hpos : (0 : ℤ) < 3 * (m : ℤ) + 2 := by omega
    have hne : (3 * (m : ℤ) + 2 : ℤ) ≠ 0 := ne_of_gt hpos
    exact_mod_cast hne

/-- **Universal Griffiths–Dwork Pole-Order Reduction (`H³(E•)` is generated by `S_0 ⊕ S_6 ⊕ S_{12}`):**
For ANY smooth degree-6 homogeneous `H`, EVERY class in `H³(E•)` is of the form
`griffithsSymbolMap (symbol K H 0 P₀ + symbol K H 1 P₁ + symbol K H 2 P₂)`
with `P₀.IsHomogeneous 0`, `P₁.IsHomogeneous 6`, `P₂.IsHomogeneous 12`! -/
theorem griffiths_surj_S0_S6_S12 (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    (c : (eulerTwistedComplex H hH).H 3) :
    ∃ (P₀ P₁ P₂ : Poly4 K),
      P₀.IsHomogeneous 0 ∧ P₁.IsHomogeneous 6 ∧ P₂.IsHomogeneous 12 ∧
      c = griffithsSymbolMap H hH (symbol K H 0 P₀ + symbol K H 1 P₁ + symbol K H 2 P₂) := by
  -- Work in `H⁴(C•)` via `eulerH3EquivTopH4`!
  suffices htop : ∀ (k : ℕ) (P : Poly4 K), P.IsHomogeneous (6 * k) →
      ∃ (P₀ P₁ P₂ : Poly4 K),
        P₀.IsHomogeneous 0 ∧ P₁.IsHomogeneous 6 ∧ P₂.IsHomogeneous 12 ∧
        griffithsSymbolMap H hH (symbol K H k P) =
          griffithsSymbolMap H hH (symbol K H 0 P₀ + symbol K H 1 P₁ + symbol K H 2 P₂) by
    obtain ⟨γ, hγ_cls⟩ := Submodule.Quotient.mk_surjective _ (eulerH3EquivTopH4 H hH c)
    obtain ⟨k, P, hP, hγ_eq⟩ := wtNegTwoSub_top_rep H hH γ.1
    have htop_eq : γ.1 = (pochhammer23 k : K)⁻¹ • ((pochhammer23 k : K) • topPoleForm H hH k P) := by
      apply Subtype.ext; apply Subtype.ext
      rw [smul_smul, inv_mul_cancel₀ (pochhammer23_ne_zero (K := K) k), one_smul]
      change γ.1.1 = (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) P • (omega4S (K := K)).1)
      have hproj : homogProjZ K (6 * k) P = P :=
        homogProjZ_of_mem (by unfold homogSubZ; simpa [show (6 * (k : ℤ)).toNat = 6 * k by omega] using hP)
      rw [hproj]; exact hγ_eq
    have hc_eq : c = griffithsSymbolMap H hH (symbol K H k ((pochhammer23 k : K)⁻¹ • P)) := by
      apply (eulerH3EquivTopH4 H hH).injective
      rw [← hγ_cls, eulerH3EquivTopH4_griffithsSymbolMap, topPoleForm_smul, smul_comm]
      exact congrArg (Submodule.Quotient.mk (p := (twistedWtNegTwoComplex H hH).boundariesInCycles 4))
        (Subtype.ext htop_eq)
    have hP_sc : ((pochhammer23 k : K)⁻¹ • P).IsHomogeneous (6 * k) := by
      rw [MvPolynomial.smul_eq_C_mul]
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (pochhammer23 k : K)⁻¹).mul hP
    obtain ⟨P₀, P₁, P₂, h0, h1, h2, heq⟩ := htop k _ hP_sc
    exact ⟨P₀, P₁, P₂, h0, h1, h2, hc_eq.trans heq⟩
  -- Prove `htop` by strong induction on `k` using `homogeneous_mem_ideal_of_gt_socle` for `k ≥ 3`!
  intro k
  induction k with
  | zero =>
    intro P hP
    exact ⟨P, 0, 0, hP, MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _,
      by simp [symbol_zero]⟩
  | succ k1 ih =>
    intro P hP
    cases k1 with
    | zero =>
      exact ⟨0, P, 0, MvPolynomial.isHomogeneous_zero _ _ _, hP, MvPolynomial.isHomogeneous_zero _ _ _,
        by simp [symbol_zero]⟩
    | succ k2 =>
      cases k2 with
      | zero =>
        exact ⟨0, 0, P, MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _, hP,
          by simp [symbol_zero]⟩
      | succ k3 =>
        -- Here `k = k3 + 3`, so `6 * k ≥ 18 > 16 = 4 * (5 - 1)`!
        have hmem : P ∈ Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H) :=
          homogeneous_mem_ideal_of_gt_socle (fun i => MvPolynomial.pderiv i H) (fun _ => 5)
            (fun _ => by omega) (fun i => pderiv_isHomogeneous_poly hH i) D hpow (by omega) hP
        rw [Ideal.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨Q, hQ⟩ := hmem
        -- Replace `Q i` by homogeneous degree `6 * (k3 + 2) + 1`:
        let Q' : Fin 4 → Poly4 K := fun i => homogProjZ K ((6 * (k3 + 2) + 1 : ℕ) : ℤ) (Q i)
        have hP_eq : P = ∑ i : Fin 4, Q' i * MvPolynomial.pderiv i H := by
          have hproj := congrArg (homogProjZ K ((6 * (k3 + 3) : ℕ) : ℤ)) hQ
          rw [map_sum, homogProjZ_of_mem (by
            unfold homogSubZ; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]; exact hP)] at hproj
          rw [← hproj]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (Q i), homogProjZ_mul_homogeneous (pderiv_isHomogeneous_poly hH i), mul_comm]
          congr 1; dsimp only [Q']; push_cast; ring
        have hdiv : symbol K H (k3 + 3) P = symbol K H (k3 + 2) (∑ i : Fin 4, MvPolynomial.pderiv i (Q' i)) := by
          rw [hP_eq]
          have hsum_sym : ∀ (n : ℕ) (g : Fin 4 → Poly4 K),
              symbol K H n (∑ i : Fin 4, g i) = ∑ i : Fin 4, symbol K H n (g i) := fun n g => by
            simp only [Fin.sum_univ_four, symbol_add]
          rw [hsum_sym, hsum_sym]
          refine Finset.sum_congr rfl fun i _ => divergence K H (k3 + 2) i (Q' i)
        have hsum_hom : (∑ i : Fin 4, MvPolynomial.pderiv i (Q' i)).IsHomogeneous (6 * (k3 + 2)) := by
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
          have hQi : (Q' i).IsHomogeneous (6 * (k3 + 2) + 1) := by
            have := homogProjZ_mem (L := K) ((6 * (k3 + 2) + 1 : ℕ) : ℤ) (Q i)
            unfold homogSubZ at this
            simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at this
            exact this
          exact pderiv_isHomogeneous_poly hQi i
        obtain ⟨P₀, P₁, P₂, h0, h1, h2, heq⟩ := ih _ hsum_hom
        exact ⟨P₀, P₁, P₂, h0, h1, h2, by rw [hdiv]; exact heq⟩

/-! ### `σ`-Involution on `S`, `S_H`, `E•`, and Surjectivity onto `H³(E•)⁻` -/

/-- The `σ`-involution on `Poly4 K`: `(x₀, x₁, y₀, y₁) ↦ (x₀, x₁, -y₀, -y₁)`. -/
def sigmaPoly (K : Type u) [CommRing K] : Poly4 K ≃ₐ[K] Poly4 K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2, -MvPolynomial.X 3])
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2, -MvPolynomial.X 3])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

@[simp] lemma sigmaPoly_X (i : Fin 4) :
    sigmaPoly K (MvPolynomial.X i) =
      if i.1 < 2 then MvPolynomial.X i else -MvPolynomial.X i := by
  fin_cases i <;> simp [sigmaPoly]

lemma sigmaPoly_invol (P : Poly4 K) : sigmaPoly K (sigmaPoly K P) = P :=
  (sigmaPoly K).left_inv P

lemma sigmaPoly_monomial (a : Tuple) (c : K) :
    sigmaPoly K (MvPolynomial.monomial (toExp a) c) =
      ((-1 : K) ^ (a 2 + a 3)) • MvPolynomial.monomial (toExp a) c := by
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Finsupp.prod_fintype _ _ (fun _ => by simp), map_prod]
  simp only [Fin.prod_univ_four, toExp_apply, map_pow, sigmaPoly_X,
    show (0 : Fin 4).1 < 2 by decide, show (1 : Fin 4).1 < 2 by decide,
    show ¬ ((2 : Fin 4).1 < 2) by decide, show ¬ ((3 : Fin 4).1 < 2) by decide,
    ↓reduceIte, MvPolynomial.smul_eq_C_mul, MvPolynomial.algebraMap_eq,
    map_pow, map_neg, map_one, pow_add]
  rw [neg_pow, neg_pow]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

lemma sigmaPoly_mon_of_yParity (a : Tuple) :
    sigmaPoly K (mon K a) = if yParity a = 0 then mon K a else -mon K a := by
  unfold mon yParity
  rw [sigmaPoly_monomial]
  rcases Nat.mod_two_eq_zero_or_one (a 2 + a 3) with hev | hodd
  · rw [hev, if_pos rfl, Even.neg_one_pow (Nat.even_iff.mpr hev), one_smul]
  · rw [hodd, if_neg (by omega), Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_smul]

lemma sigmaPoly_coeff (P : Poly4 K) (d : Fin 4 →₀ ℕ) :
    (sigmaPoly K P).coeff d = ((-1 : K) ^ (d 2 + d 3)) * P.coeff d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · have hd_eq : d = toExp (fun i => d i) := by ext i; rfl
    conv_lhs => rw [hd_eq, sigmaPoly_monomial, MvPolynomial.coeff_smul, smul_eq_mul,
      ← hd_eq, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro e _ hed
    have he_eq : e = toExp (fun i => e i) := by ext i; rfl
    rw [he_eq, sigmaPoly_monomial, MvPolynomial.coeff_smul, smul_eq_mul,
        ← he_eq, MvPolynomial.coeff_monomial, if_neg hed, mul_zero]
  · intro hd_not
    rw [MvPolynomial.notMem_support_iff.mp hd_not, map_zero (MvPolynomial.monomial d), map_zero,
        AddMonoidAlgebra.coeff_zero]
    rfl

lemma sigmaPoly_isHomogeneous {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    (sigmaPoly K P).IsHomogeneous n := by
  intro d hd
  rw [sigmaPoly_coeff] at hd
  exact hP (right_ne_zero_of_mul hd)

lemma sigmaPoly_homogProjZ (m : ℤ) (P : Poly4 K) :
    sigmaPoly K (homogProjZ K m P) = homogProjZ K m (sigmaPoly K P) := by
  unfold homogProjZ
  by_cases hm : 0 ≤ m
  · simp only [hm, ↓reduceIte]
    ext d
    rw [sigmaPoly_coeff, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
        sigmaPoly_coeff]
    split_ifs <;> simp
  · simp only [hm, ↓reduceIte, LinearMap.zero_apply, map_zero]

lemma sigmaPoly_eq_of_isHomogeneous_zero {P : Poly4 K} (hP : P.IsHomogeneous 0) :
    sigmaPoly K P = P := by
  have hC : P = MvPolynomial.C (P.coeff 0) := by
    ext e
    by_cases he : e = 0
    · subst he; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
      by_contra hne
      have hd := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hd
      exact he (Finsupp.ext fun i => hd i (Finset.mem_univ i))
  rw [hC, ← MvPolynomial.algebraMap_eq]; exact (sigmaPoly K).commutes _

/-- Induced `σ`-involution on `PolyLoc H = Localization.Away H` when `sigmaPoly K H = H`. -/
def sigmaPolyLoc (hHeven : sigmaPoly K H = H) : PolyLoc H ≃ₐ[K] PolyLoc H :=
  let fwd : PolyLoc H →ₐ[K] PolyLoc H :=
    IsLocalization.liftAlgHom (M := Submonoid.powers H) (S := PolyLoc H)
      (f := (toPolyLoc H).comp (sigmaPoly K).toAlgHom)
      (by
        rintro ⟨_, n, rfl⟩
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_pow, hHeven]
        exact (isUnit_toPolyLoc_H H).pow n)
  AlgEquiv.ofAlgHom fwd fwd
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers H)
      apply AlgHom.ext; intro P
      change fwd (fwd (toPolyLoc H P)) = toPolyLoc H P
      have hf : ∀ Q, fwd (toPolyLoc H Q) = toPolyLoc H (sigmaPoly K Q) := fun Q => by
        rw [IsLocalization.liftAlgHom_apply]
        exact IsLocalization.lift_eq _ Q
      rw [hf, hf, sigmaPoly_invol])
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers H)
      apply AlgHom.ext; intro P
      change fwd (fwd (toPolyLoc H P)) = toPolyLoc H P
      have hf : ∀ Q, fwd (toPolyLoc H Q) = toPolyLoc H (sigmaPoly K Q) := fun Q => by
        rw [IsLocalization.liftAlgHom_apply]
        exact IsLocalization.lift_eq _ Q
      rw [hf, hf, sigmaPoly_invol])

@[simp] lemma sigmaPolyLoc_toPolyLoc (hHeven : sigmaPoly K H = H) (P : Poly4 K) :
    sigmaPolyLoc H hHeven (toPolyLoc H P) = toPolyLoc H (sigmaPoly K P) := by
  unfold sigmaPolyLoc
  rw [AlgEquiv.ofAlgHom_apply, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ P

@[simp] lemma sigmaPolyLoc_invH (hHeven : sigmaPoly K H = H) :
    sigmaPolyLoc H hHeven (invH H) = invH H := by
  have h1 := congrArg (sigmaPolyLoc H hHeven) (toPolyLoc_H_mul_invH H)
  rw [map_mul, map_one, sigmaPolyLoc_toPolyLoc, hHeven] at h1
  have h2 := congrArg (invH H * ·) h1
  rwa [← mul_assoc, invH_mul_toPolyLoc_H, one_mul, mul_one] at h2

/-- Induced `σ`-action on `DeRhamAlg K (Poly4 K)` fixing `omega4S` (`(-1)*(-1) = +1`)! -/
lemma deRhamAlgMap_sigmaPoly_omega4S :
    deRhamAlgMap (sigmaPoly K).toAlgHom (omega4S (K := K)).1 = (omega4S (K := K)).1 := by
  dsimp only [omega4S]
  simp only [map_mul, deRhamAlgMap_ι, polyBasis_apply, kaehlerMap_D, AlgEquiv.coe_toAlgHom,
    sigmaPoly_X, show (0 : Fin 4).1 < 2 by decide, show (1 : Fin 4).1 < 2 by decide,
    show ¬ ((2 : Fin 4).1 < 2) by decide, show ¬ ((3 : Fin 4).1 < 2) by decide,
    ↓reduceIte, map_neg, neg_mul, mul_neg, neg_neg]

lemma deRhamAlgMap_sigmaPoly_comm_eulerContrS (x : DeRhamAlg K (Poly4 K)) :
    eulerContrS (deRhamAlgMap (sigmaPoly K).toAlgHom x) =
      deRhamAlgMap (sigmaPoly K).toAlgHom (eulerContrS x) := by
  have hcoord : ∀ ω : KaehlerDifferential K (Poly4 K),
      eulerCoordS (kaehlerMap (sigmaPoly K).toAlgHom ω) = sigmaPoly K (eulerCoordS ω) := fun ω => by
    conv_lhs => rw [← (polyBasis (K := K)).sum_repr ω]
    conv_rhs => rw [← (polyBasis (K := K)).sum_repr ω]
    simp only [map_sum, kaehlerMap_smul, map_smul, smul_eq_mul, map_mul,
      AlgEquiv.coe_toAlgHom, polyBasis_apply, kaehlerMap_D]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    fin_cases i <;> simp [← polyBasis_apply, eulerCoordS_polyBasis]
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, eulerContrS, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, eulerContrS, interiorContraction_ι, interiorContraction_ι,
        deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, hcoord ω]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, eulerContrS, interiorContraction_mul, interiorContraction_mul, map_add,
        map_mul, map_mul, ← eulerContrS, hx, hy, deRhamAlgMap_parity]

lemma deRhamAlgMap_sigmaPoly_mem_weight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) :
    deRhamMap (sigmaPoly K).toAlgHom q ω ∈ polyFormWeight K w q := by
  suffices h : ∃ hm : deRhamAlgMap (sigmaPoly K).toAlgHom ω.1 ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hm⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q by exact h.2
  have hconst : ∀ z ∈ constDeRhamAlg K, deRhamAlgMap (sigmaPoly K).toAlgHom z ∈ constDeRhamAlg K := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      rw [deRhamAlgMap_ι, polyBasis_apply, kaehlerMap_D, AlgEquiv.coe_toAlgHom, sigmaPoly_X]
      split_ifs
      · rw [← polyBasis_apply]; exact ι_polyBasis_mem_constDeRhamAlg (K := K) i
      · rw [map_neg, map_neg, ← polyBasis_apply]; exact neg_mem (ι_polyBasis_mem_constDeRhamAlg (K := K) i)
    · intro c
      have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
          algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
      rw [hc, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ c
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
  refine polyFormWeight_induction w q
    (fun x => ∃ hm : deRhamAlgMap (sigmaPoly K).toAlgHom x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hm⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q)
    ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
      convert Submodule.zero_mem (polyFormWeight K w q) using 1
      exact Subtype.ext (map_zero _)⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
      ⟨by rw [map_add]; exact Submodule.add_mem _ hx1 hy1, by
        convert Submodule.add_mem _ hx2 hy2 using 1
        exact Subtype.ext (map_add _ x y)⟩)
    (fun p z hp hz_c hz_d => by
      have hsp : sigmaPoly K p ∈ homogSubZ K (w - q) := by
        unfold homogSubZ at hp ⊢
        split_ifs at hp ⊢
        · exact sigmaPoly_isHomogeneous hp
        · rw [Submodule.mem_bot] at hp ⊢; rw [hp, map_zero]
      have hsz_c := hconst z hz_c
      have hsz_d := deRhamAlgMap_mem_exteriorPower (sigmaPoly K).toAlgHom hz_d
      have hsm : deRhamAlgMap (sigmaPoly K).toAlgHom (p • z) =
          sigmaPoly K p • deRhamAlgMap (sigmaPoly K).toAlgHom z := by
        rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, ← Algebra.smul_def]
      refine ⟨by rw [hsm]; exact Submodule.smul_mem _ _ hsz_d, ?_⟩
      convert smul_const_mem_polyFormWeight hsp hsz_c hsz_d using 1
      exact Subtype.ext hsm) hω

private def sigmaWtNegTwoFun (hHeven : sigmaPoly K H = H) (p : ℕ) :
    ↥(wtNegTwoSub H hH p) →ₗ[K] ↥(wtNegTwoSub H hH p) where
  toFun ω :=
    ⟨deRhamMap (sigmaPolyLoc H hHeven).toAlgHom p ω.1, by
      obtain ⟨k, β, hβ, h1⟩ := ω.2
      refine ⟨k, deRhamMap (sigmaPoly K).toAlgHom p β,
        deRhamAlgMap_sigmaPoly_mem_weight hβ, ?_⟩
      change deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom ω.1.1 =
        (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (deRhamAlgMap (sigmaPoly K).toAlgHom β.1)
      rw [h1, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom,
          map_pow, sigmaPolyLoc_invH, ← Algebra.smul_def]
      congr 1
      change ((deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom).comp (deRhamAlgMap (toPolyLoc H))) β.1 =
        ((deRhamAlgMap (toPolyLoc H)).comp (deRhamAlgMap (sigmaPoly K).toAlgHom)) β.1
      rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp]
      exact congrArg (fun φ => deRhamAlgMap φ β.1) (AlgHom.ext fun P => sigmaPolyLoc_toPolyLoc H hHeven P)⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

private lemma deRhamAlgMap_twistedDiff_of_fix {L : Type u} [CommRing L] [Algebra K L]
    (φ : L →ₐ[K] L) (t h : L) (ht : φ t = t) (hh : φ h = h) (x : DeRhamAlg K L) :
    deRhamTotalDiff K L (deRhamAlgMap φ x) +
      (3 : K)⁻¹ • ((t • ExteriorAlgebra.ι L (KaehlerDifferential.D K L h)) * deRhamAlgMap φ x) =
    deRhamAlgMap φ (deRhamTotalDiff K L x +
      (3 : K)⁻¹ • ((t • ExteriorAlgebra.ι L (KaehlerDifferential.D K L h)) * x)) := by
  rw [map_add, map_smul, map_mul, deRhamAlgMap_totalDiff, Algebra.smul_def t,
      map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D, ht, hh, ← Algebra.smul_def]

private lemma sigmaWtNegTwoFun_comm (hHeven : sigmaPoly K H = H) (p : ℕ) :
    (twistedWtNegTwoDiff H hH p).comp (sigmaWtNegTwoFun H hH hHeven p) =
      (sigmaWtNegTwoFun H hH hHeven (p + 1)).comp (twistedWtNegTwoDiff H hH p) :=
  LinearMap.ext fun ω => Subtype.ext (Subtype.ext (
    deRhamAlgMap_twistedDiff_of_fix (sigmaPolyLoc H hHeven).toAlgHom (invH H) (toPolyLoc H H)
      (sigmaPolyLoc_invH H hHeven)
      ((sigmaPolyLoc_toPolyLoc H hHeven H).trans (congrArg (toPolyLoc H) hHeven)) ω.1.1))

/-- Induced `σ`-chain involution on `twistedWtNegTwoComplex H hH`. -/
def sigmaWtNegTwoChain (hHeven : sigmaPoly K H = H) :
    KChainMap (twistedWtNegTwoComplex H hH) (twistedWtNegTwoComplex H hH) where
  f n := match n with
    | Int.ofNat p => sigmaWtNegTwoFun H hH hHeven p
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => sigmaWtNegTwoFun_comm H hH hHeven p
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change 0 = _
        symm
        exact Subtype.ext (LinearMap.map_zero _)
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma eulerContrH_comm_sigmaPolyLoc (hHeven : sigmaPoly K H = H) (x : DeRhamAlg K (PolyLoc H)) :
    eulerContrH H (deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom x) =
      deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom (eulerContrH H x) := by
  have hcoord : ∀ ω : KaehlerDifferential K (PolyLoc H),
      eulerCoordH H (kaehlerMap (sigmaPolyLoc H hHeven).toAlgHom ω) =
        sigmaPolyLoc H hHeven (eulerCoordH H ω) := fun ω => by
    conv_lhs => rw [← (locBasis H).sum_repr ω]
    conv_rhs => rw [← (locBasis H).sum_repr ω]
    simp only [map_sum, kaehlerMap_smul, map_smul, smul_eq_mul, map_mul,
      AlgEquiv.coe_toAlgHom, locBasis_apply, kaehlerMap_D, sigmaPolyLoc_toPolyLoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    fin_cases i <;> simp [← locBasis_apply, eulerCoordH_locBasis]
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, eulerContrH, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, eulerContrH, interiorContraction_ι, interiorContraction_ι,
        deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, hcoord ω]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, eulerContrH, interiorContraction_mul, interiorContraction_mul,
        map_add, map_mul, map_mul, ← eulerContrH, hu, hv, deRhamAlgMap_parity]

/-- Induced `σ`-chain involution on `eulerTwistedComplex H hH`. -/
def sigmaEulerChain (hHeven : sigmaPoly K H = H) :
    KChainMap (eulerTwistedComplex H hH) (eulerTwistedComplex H hH) where
  f n := match n with
    | Int.ofNat p =>
      { toFun := fun α =>
          ⟨sigmaWtNegTwoFun H hH hHeven p α.1, by
            change eulerContrH H (deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom α.1.1.1) = 0
            rw [eulerContrH_comm_sigmaPolyLoc H hHeven, α.2, map_zero]⟩
        map_add' := fun x y => Subtype.ext (LinearMap.map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (LinearMap.map_smul _ c x.1) }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext fun α => Subtype.ext
        (LinearMap.congr_fun (sigmaWtNegTwoFun_comm H hH hHeven p) α.1)
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change 0 = _
        symm
        exact Subtype.ext (Subtype.ext (LinearMap.map_zero _))
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- The `σ`-odd (`-1`-eigenspace) submodule of `H³(E•)` when `σ(H) = H`. -/
def sigmaOddH3 (hHeven : sigmaPoly K H = H) :
    Submodule K ((eulerTwistedComplex H hH).H 3) :=
  LinearMap.ker ((sigmaEulerChain H hH hHeven).mapH 3 + LinearMap.id)

lemma mem_sigmaOddH3_iff (hHeven : sigmaPoly K H = H) (c : (eulerTwistedComplex H hH).H 3) :
    c ∈ sigmaOddH3 H hH hHeven ↔ (sigmaEulerChain H hH hHeven).mapH 3 c = -c := by
  rw [sigmaOddH3, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]

private lemma deRhamAlgMap_kappa_of_fix {L : Type u} [CommRing L] [Algebra K L]
    (φ : L →ₐ[K] L) (t h : L) (ht : φ t = t) (hh : φ h = h) (x : DeRhamAlg K L) :
    ((6 : K)⁻¹ • (t • ExteriorAlgebra.ι L (KaehlerDifferential.D K L h))) * deRhamAlgMap φ x =
      deRhamAlgMap φ (((6 : K)⁻¹ • (t • ExteriorAlgebra.ι L (KaehlerDifferential.D K L h))) * x) := by
  rw [map_mul, map_smul, Algebra.smul_def t, map_mul, deRhamAlgMap_algebraMap,
      deRhamAlgMap_ι, kaehlerMap_D, ht, hh, ← Algebra.smul_def]

private lemma deRhamAlgMap_smul_pow_of_fix {L : Type u} [CommRing L] [Algebra K L]
    (φ : L →ₐ[K] L) (c : K) (t : L) (ht : φ t = t) (m : ℕ) (x : DeRhamAlg K L) :
    deRhamAlgMap φ (c • (t ^ m • x)) = c • (t ^ m • deRhamAlgMap φ x) := by
  rw [map_smul, Algebra.smul_def (t ^ m), map_mul, deRhamAlgMap_algebraMap, map_pow, ht, ← Algebra.smul_def]

private lemma eulerH3EquivTopH4_sigmaEulerChain (hHeven : sigmaPoly K H = H)
    (c : (eulerTwistedComplex H hH).H 3) :
    eulerH3EquivTopH4 H hH ((sigmaEulerChain H hH hHeven).mapH 3 c) =
      (sigmaWtNegTwoChain H hH hHeven).mapH 4 (eulerH3EquivTopH4 H hH c) := by
  induction c using Submodule.Quotient.induction_on with | H α =>
  change KComplex.mkH (twistedWtNegTwoComplex H hH) 4 _ _ = KComplex.mkH (twistedWtNegTwoComplex H hH) 4 _ _
  congr 1; apply Subtype.ext; apply Subtype.ext
  exact deRhamAlgMap_kappa_of_fix (sigmaPolyLoc H hHeven).toAlgHom (invH H) (toPolyLoc H H)
    (sigmaPolyLoc_invH H hHeven)
    ((sigmaPolyLoc_toPolyLoc H hHeven H).trans (congrArg (toPolyLoc H) hHeven)) α.1.1.1.1

private lemma deRhamAlgMap_comm_of_algHom_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f₁ : B →ₐ[K] B) (f₂ : A →ₐ[K] B) (g₂ : A →ₐ[K] A)
    (h : f₁.comp f₂ = f₂.comp g₂) (x : DeRhamAlg K A) :
    deRhamAlgMap f₁ (deRhamAlgMap f₂ x) = deRhamAlgMap f₂ (deRhamAlgMap g₂ x) := by
  change ((deRhamAlgMap f₁).comp (deRhamAlgMap f₂)) x = ((deRhamAlgMap f₂).comp (deRhamAlgMap g₂)) x
  rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp, h]

private lemma deRhamAlgMap_smul_abstract {A : Type u} [CommRing A] [Algebra K A]
    (f : A →ₐ[K] A) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap f (a • x) = f a • deRhamAlgMap f x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

lemma sigmaEulerChain_griffithsSymbolMap (hHeven : sigmaPoly K H = H) (k : ℕ) (P : Poly4 K) :
    (sigmaEulerChain H hH hHeven).mapH 3 (griffithsSymbolMap H hH (symbol K H k P)) =
      griffithsSymbolMap H hH (symbol K H k (sigmaPoly K P)) := by
  apply (eulerH3EquivTopH4 H hH).injective
  rw [eulerH3EquivTopH4_sigmaEulerChain, eulerH3EquivTopH4_griffithsSymbolMap, eulerH3EquivTopH4_griffithsSymbolMap]
  change KComplex.mkH (twistedWtNegTwoComplex H hH) 4 _ _ = KComplex.mkH (twistedWtNegTwoComplex H hH) 4 _ _
  congr 1; apply Subtype.ext; apply Subtype.ext
  change deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom
      ((pochhammer23 k : K) • ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
        (homogProjZ K (6 * k) P • (omega4S (K := K)).1))) =
    (pochhammer23 k : K) • ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
      (homogProjZ K (6 * k) (sigmaPoly K P) • (omega4S (K := K)).1))
  rw [deRhamAlgMap_smul_pow_of_fix (sigmaPolyLoc H hHeven).toAlgHom (pochhammer23 k : K) (invH H)
      (sigmaPolyLoc_invH H hHeven) (k + 1)]
  refine congrArg ((pochhammer23 k : K) • ·) (congrArg ((invH H) ^ (k + 1) • ·) ?_)
  have hcomp := deRhamAlgMap_comm_of_algHom_eq (sigmaPolyLoc H hHeven).toAlgHom (toPolyLoc H)
    (sigmaPoly K).toAlgHom (AlgHom.ext fun Q => sigmaPolyLoc_toPolyLoc H hHeven Q)
    (homogProjZ K (6 * k) P • (omega4S (K := K)).1)
  have hpoly : deRhamAlgMap (sigmaPoly K).toAlgHom (homogProjZ K (6 * k) P • (omega4S (K := K)).1) =
      homogProjZ K (6 * k) (sigmaPoly K P) • (omega4S (K := K)).1 := by
    rw [deRhamAlgMap_smul_abstract, AlgEquiv.coe_toAlgHom,
        deRhamAlgMap_sigmaPoly_omega4S, sigmaPoly_homogProjZ]
  exact hcomp.trans (congrArg (deRhamAlgMap (toPolyLoc H)) hpoly)

/-- **Griffiths–Dwork `σ`-Odd Surjectivity Theorem (`S_6⁻ ⊕ S_{12}⁻ ↠ H³(E•)⁻`):**
For any smooth `σ`-even degree-6 `H`, every `σ`-odd class in `H³(E•)` is represented by
`griffithsSymbolMap (symbol K H 1 P₁ + symbol K H 2 P₂)` with `P₁ ∈ S_6⁻` and `P₂ ∈ S_{12}⁻`! -/
theorem griffiths_surj_S6_S12_odd (hHeven : sigmaPoly K H = H) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    {c : (eulerTwistedComplex H hH).H 3} (hc : c ∈ sigmaOddH3 H hH hHeven) :
    ∃ (P₁ P₂ : Poly4 K),
      P₁.IsHomogeneous 6 ∧ sigmaPoly K P₁ = -P₁ ∧
      P₂.IsHomogeneous 12 ∧ sigmaPoly K P₂ = -P₂ ∧
      c = griffithsSymbolMap H hH (symbol K H 1 P₁ + symbol K H 2 P₂) := by
  obtain ⟨P₀, P₁, P₂, h0, h1, h2, hceq⟩ := griffiths_surj_S0_S6_S12 H hH D hpow c
  -- Anti-symmetrize `P₀, P₁, P₂` by `(1/2)(P - σ P)`! Notice `(1/2)(P₀ - σ P₀) = 0` since `deg P₀ = 0`!
  let Q₁ : Poly4 K := (2 : K)⁻¹ • (P₁ - sigmaPoly K P₁)
  let Q₂ : Poly4 K := (2 : K)⁻¹ • (P₂ - sigmaPoly K P₂)
  have hQ1_hom : Q₁.IsHomogeneous 6 := by
    dsimp only [Q₁]
    rw [MvPolynomial.smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (2 : K)⁻¹).mul
      (h1.sub (sigmaPoly_isHomogeneous h1))
  have hQ2_hom : Q₂.IsHomogeneous 12 := by
    dsimp only [Q₂]
    rw [MvPolynomial.smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (2 : K)⁻¹).mul
      (h2.sub (sigmaPoly_isHomogeneous h2))
  have hQ1_odd : sigmaPoly K Q₁ = -Q₁ := by
    dsimp only [Q₁]; rw [map_smul, map_sub, sigmaPoly_invol, ← smul_neg, neg_sub]
  have hQ2_odd : sigmaPoly K Q₂ = -Q₂ := by
    dsimp only [Q₂]; rw [map_smul, map_sub, sigmaPoly_invol, ← smul_neg, neg_sub]
  refine ⟨Q₁, Q₂, hQ1_hom, hQ1_odd, hQ2_hom, hQ2_odd, ?_⟩
  have hσc : (sigmaEulerChain H hH hHeven).mapH 3 c = -c := (mem_sigmaOddH3_iff H hH hHeven c).mp hc
  have hc_half : c = (2 : K)⁻¹ • (c - (sigmaEulerChain H hH hHeven).mapH 3 c) := by
    rw [hσc, sub_neg_eq_add, ← two_smul K c, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]
  rw [hc_half, hceq]
  simp only [map_add, sigmaEulerChain_griffithsSymbolMap, sigmaPoly_eq_of_isHomogeneous_zero h0,
    Q₁, Q₂, symbol_smul, symbol_sub, map_smul, map_sub, smul_sub, smul_add]
  abel

/-- **Griffiths–Dwork Frame Surjectivity (`(Label → K) ↠ H³(E•)⁻`):**
Under spanning hypotheses that `B6` spans `S_6⁻ / (∂H)_6` and `B12` spans `S_{12}⁻ / (∂H)_{12}`,
the composite `griffithsSymbolMap ∘ FptSymbols.vectorRealize H` maps `Label → K` surjectively
onto `sigmaOddH3 H hH hHeven`. -/
theorem griffiths_surj_of_span_B6_B12 (hHeven : sigmaPoly K H = H) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    (hB6 : ∀ P : Poly4 K, P.IsHomogeneous 6 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun i : Fin 32 => mon K (B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    (hB12 : ∀ P : Poly4 K, P.IsHomogeneous 12 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun j : Fin 16 => mon K (B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    {c : (eulerTwistedComplex H hH).H 3} (hc : c ∈ sigmaOddH3 H hH hHeven) :
    ∃ v : Label → K,
      griffithsSymbolMap H hH (vectorRealize H v) = c := by
  -- Helper: any `P ∈ (∂H)` of degree `6` (`σ`-odd) has `griffithsSymbolMap (symbol K H 1 P) = 0`!
  have hjac6 : ∀ P : Poly4 K, P.IsHomogeneous 6 → sigmaPoly K P = -P →
      P ∈ Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H) →
      griffithsSymbolMap H hH (symbol K H 1 P) = 0 := by
    intro P hP hPodd hPmem
    rw [Ideal.mem_span_range_iff_exists_fun] at hPmem
    obtain ⟨Q, hQ⟩ := hPmem
    let Q' : Fin 4 → Poly4 K := fun i => homogProjZ K 1 (Q i)
    have hP_eq : P = ∑ i : Fin 4, Q' i * MvPolynomial.pderiv i H := by
      have hproj := congrArg (homogProjZ K 6) hQ
      rw [map_sum, homogProjZ_of_mem (by
        unfold homogSubZ; simp only [show (0 : ℤ) ≤ 6 by norm_num, ↓reduceIte]; exact hP)] at hproj
      rw [← hproj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (Q i), homogProjZ_mul_homogeneous (pderiv_isHomogeneous_poly hH i), mul_comm]
      rfl
    have hdiv : symbol K H 1 P = symbol K H 0 (∑ i : Fin 4, MvPolynomial.pderiv i (Q' i)) := by
      rw [hP_eq]
      simp only [Fin.sum_univ_four, symbol_add]
      rw [divergence K H 0 0 (Q' 0), divergence K H 0 1 (Q' 1),
          divergence K H 0 2 (Q' 2), divergence K H 0 3 (Q' 3)]
    let R₀ : Poly4 K := ∑ i : Fin 4, MvPolynomial.pderiv i (Q' i)
    have hR0_hom : R₀.IsHomogeneous 0 := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
      have hQi : (Q' i).IsHomogeneous 1 := by
        have := homogProjZ_mem (L := K) 1 (Q i)
        unfold homogSubZ at this; simpa using this
      exact pderiv_isHomogeneous_poly hQi i
    have hσ_eq : (sigmaEulerChain H hH hHeven).mapH 3 (griffithsSymbolMap H hH (symbol K H 1 P)) =
        -(griffithsSymbolMap H hH (symbol K H 1 P)) := by
      rw [sigmaEulerChain_griffithsSymbolMap, hPodd, symbol_neg, map_neg]
    have hσ_fix : (sigmaEulerChain H hH hHeven).mapH 3 (griffithsSymbolMap H hH (symbol K H 1 P)) =
        griffithsSymbolMap H hH (symbol K H 1 P) := by
      rw [hdiv, sigmaEulerChain_griffithsSymbolMap, sigmaPoly_eq_of_isHomogeneous_zero hR0_hom]
    have h2 : (2 : K) • griffithsSymbolMap H hH (symbol K H 1 P) = 0 := by
      rw [two_smul]
      have := hσ_fix.symm.trans hσ_eq
      exact add_eq_zero_iff_eq_neg.mpr this
    have := congrArg ((2 : K)⁻¹ • ·) h2
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul, smul_zero] at this
  -- Helper: any `P ∈ (∂H)` of degree `12` (`σ`-odd) reduces to some `R₁ ∈ S_6⁻`!
  have hjac12 : ∀ P : Poly4 K, P.IsHomogeneous 12 → sigmaPoly K P = -P →
      P ∈ Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H) →
      ∃ R₁ : Poly4 K, R₁.IsHomogeneous 6 ∧ sigmaPoly K R₁ = -R₁ ∧
        griffithsSymbolMap H hH (symbol K H 2 P) = griffithsSymbolMap H hH (symbol K H 1 R₁) := by
    intro P hP hPodd hPmem
    rw [Ideal.mem_span_range_iff_exists_fun] at hPmem
    obtain ⟨Q, hQ⟩ := hPmem
    let Q' : Fin 4 → Poly4 K := fun i => homogProjZ K 7 (Q i)
    have hP_eq : P = ∑ i : Fin 4, Q' i * MvPolynomial.pderiv i H := by
      have hproj := congrArg (homogProjZ K 12) hQ
      rw [map_sum, homogProjZ_of_mem (by
        unfold homogSubZ; simp only [show (0 : ℤ) ≤ 12 by norm_num, ↓reduceIte]; exact hP)] at hproj
      rw [← hproj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (Q i), homogProjZ_mul_homogeneous (pderiv_isHomogeneous_poly hH i), mul_comm]
      rfl
    let R₁raw : Poly4 K := ∑ i : Fin 4, MvPolynomial.pderiv i (Q' i)
    have hdiv : symbol K H 2 P = symbol K H 1 R₁raw := by
      rw [hP_eq]
      simp only [Fin.sum_univ_four, symbol_add, R₁raw]
      rw [divergence K H 1 0 (Q' 0), divergence K H 1 1 (Q' 1),
          divergence K H 1 2 (Q' 2), divergence K H 1 3 (Q' 3)]
    have hR1raw_hom : R₁raw.IsHomogeneous 6 := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
      have hQi : (Q' i).IsHomogeneous 7 := by
        have := homogProjZ_mem (L := K) 7 (Q i)
        unfold homogSubZ at this; simpa using this
      exact pderiv_isHomogeneous_poly hQi i
    let R₁ : Poly4 K := (2 : K)⁻¹ • (R₁raw - sigmaPoly K R₁raw)
    have hR1_hom : R₁.IsHomogeneous 6 := by
      dsimp only [R₁]
      rw [MvPolynomial.smul_eq_C_mul]
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (2 : K)⁻¹).mul
        (hR1raw_hom.sub (sigmaPoly_isHomogeneous hR1raw_hom))
    have hR1_odd : sigmaPoly K R₁ = -R₁ := by
      dsimp only [R₁]; rw [map_smul, map_sub, sigmaPoly_invol, ← smul_neg, neg_sub]
    refine ⟨R₁, hR1_hom, hR1_odd, ?_⟩
    have hσ_eq : (sigmaEulerChain H hH hHeven).mapH 3 (griffithsSymbolMap H hH (symbol K H 2 P)) =
        -(griffithsSymbolMap H hH (symbol K H 2 P)) := by
      rw [sigmaEulerChain_griffithsSymbolMap, hPodd, symbol_neg, map_neg]
    have hhalf : griffithsSymbolMap H hH (symbol K H 2 P) =
        (2 : K)⁻¹ • (griffithsSymbolMap H hH (symbol K H 2 P) -
          (sigmaEulerChain H hH hHeven).mapH 3 (griffithsSymbolMap H hH (symbol K H 2 P))) := by
      rw [hσ_eq, sub_neg_eq_add, ← two_smul K _, smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]
    rw [hhalf, hdiv, sigmaEulerChain_griffithsSymbolMap, ← map_sub, ← map_smul,
        ← symbol_sub, ← symbol_smul]
  -- Now reduce `c = [P₁, 1] + [P₂, 2]` to `span B6` and `span B12`!
  obtain ⟨P₁, P₂, hP1_hom, hP1_odd, hP2_hom, hP2_odd, hceq⟩ :=
    griffiths_surj_S6_S12_odd H hH hHeven D hpow hc
  -- Split `P₂ = ∑ v₂_j mon(B12 j) + J₂`!
  obtain ⟨S₂, hS₂, J₂, hJ₂, hP2_sum⟩ := Submodule.mem_sup.mp (hB12 P₂ hP2_hom hP2_odd)
  rw [Submodule.mem_span_range_iff_exists_fun] at hS₂
  obtain ⟨v₂, rfl⟩ := hS₂
  have hS2_hom : (∑ j : Fin 16, v₂ j • mon K (B12 j)).IsHomogeneous 12 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    have hmon : (mon K (B12 j)).IsHomogeneous 12 := by
      intro e he
      unfold mon at he
      rw [MvPolynomial.coeff_monomial] at he
      split_ifs at he with h
      · subst h
        have hd := B12_deg j
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simpa [totalDeg, Fin.sum_univ_four] using hd
      · exact absurd rfl he
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) _).mul hmon
  have hS2_odd : sigmaPoly K (∑ j : Fin 16, v₂ j • mon K (B12 j)) =
      -(∑ j : Fin 16, v₂ j • mon K (B12 j)) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, sigmaPoly_mon_of_yParity, B12_odd j, if_neg (by norm_num), smul_neg]
  have hJ2_eq : J₂ = P₂ - ∑ j : Fin 16, v₂ j • mon K (B12 j) := eq_sub_of_add_eq' hP2_sum
  have hJ2_hom : J₂.IsHomogeneous 12 := hJ2_eq ▸ hP2_hom.sub hS2_hom
  have hJ2_odd : sigmaPoly K J₂ = -J₂ := by
    rw [hJ2_eq, map_sub, hP2_odd, hS2_odd]; abel
  obtain ⟨R₁, hR1_hom, hR1_odd, hJ2_red⟩ := hjac12 J₂ hJ2_hom hJ2_odd hJ₂
  -- Now combine `P₁ + R₁ ∈ S_6⁻` and split `P₁ + R₁ = ∑ v₁_i mon(B6 i) + J₁`!
  have hPR_hom : (P₁ + R₁).IsHomogeneous 6 := hP1_hom.add hR1_hom
  have hPR_odd : sigmaPoly K (P₁ + R₁) = -(P₁ + R₁) := by
    rw [map_add, hP1_odd, hR1_odd, neg_add]
  obtain ⟨S₁, hS₁, J₁, hJ₁, hPR_sum⟩ := Submodule.mem_sup.mp (hB6 (P₁ + R₁) hPR_hom hPR_odd)
  rw [Submodule.mem_span_range_iff_exists_fun] at hS₁
  obtain ⟨v₁, rfl⟩ := hS₁
  have hS1_hom : (∑ i : Fin 32, v₁ i • mon K (B6 i)).IsHomogeneous 6 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    have hmon : (mon K (B6 i)).IsHomogeneous 6 := by
      intro e he
      unfold mon at he
      rw [MvPolynomial.coeff_monomial] at he
      split_ifs at he with h
      · subst h
        have hd := B6_deg i
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simpa [totalDeg, Fin.sum_univ_four] using hd
      · exact absurd rfl he
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) _).mul hmon
  have hS1_odd : sigmaPoly K (∑ i : Fin 32, v₁ i • mon K (B6 i)) =
      -(∑ i : Fin 32, v₁ i • mon K (B6 i)) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, sigmaPoly_mon_of_yParity, B6_odd i, if_neg (by norm_num), smul_neg]
  have hJ1_eq : J₁ = (P₁ + R₁) - ∑ i : Fin 32, v₁ i • mon K (B6 i) := eq_sub_of_add_eq' hPR_sum
  have hJ1_hom : J₁.IsHomogeneous 6 := hJ1_eq ▸ hPR_hom.sub hS1_hom
  have hJ1_odd : sigmaPoly K J₁ = -J₁ := by
    rw [hJ1_eq, map_sub, hPR_odd, hS1_odd]; abel
  have hJ1_zero : griffithsSymbolMap H hH (symbol K H 1 J₁) = 0 := hjac6 J₁ hJ1_hom hJ1_odd hJ₁
  -- Assemble `v : Label → K` from `(v₁, v₂)`!
  let v : Label → K := Sum.elim v₁ v₂
  refine ⟨v, ?_⟩
  rw [hceq]
  have hvec : vectorRealize H v =
      symbol K H 1 (∑ i : Fin 32, v₁ i • mon K (B6 i)) +
      symbol K H 2 (∑ j : Fin 16, v₂ j • mon K (B12 j)) := by
    change ∑ x : Label, v x • basisSymbol H x = _
    rw [Fintype.sum_sum_type]
    congr 1
    · simp only [v, Sum.elim_inl, basisSymbol, labelPole, labelTuple]
      induction (Finset.univ : Finset (Fin 32)) using Finset.induction_on with
      | empty => simp [symbol_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, symbol_add, symbol_smul, ih]
    · simp only [v, Sum.elim_inr, basisSymbol, labelPole, labelTuple]
      induction (Finset.univ : Finset (Fin 16)) using Finset.induction_on with
      | empty => simp [symbol_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, symbol_add, symbol_smul, ih]
  symm
  calc
    griffithsSymbolMap H hH (symbol K H 1 P₁ + symbol K H 2 P₂)
      = griffithsSymbolMap H hH (symbol K H 1 P₁) + griffithsSymbolMap H hH (symbol K H 2 P₂) :=
        map_add _ _ _
    _ = griffithsSymbolMap H hH (symbol K H 1 P₁) +
          (griffithsSymbolMap H hH (symbol K H 2 (∑ j : Fin 16, v₂ j • mon K (B12 j))) +
            griffithsSymbolMap H hH (symbol K H 1 R₁)) := by
        rw [← hP2_sum, symbol_add, map_add, hJ2_red]
    _ = griffithsSymbolMap H hH (symbol K H 1 (P₁ + R₁)) +
          griffithsSymbolMap H hH (symbol K H 2 (∑ j : Fin 16, v₂ j • mon K (B12 j))) := by
        rw [symbol_add, map_add]; abel
    _ = griffithsSymbolMap H hH (symbol K H 1 (∑ i : Fin 32, v₁ i • mon K (B6 i))) +
          griffithsSymbolMap H hH (symbol K H 2 (∑ j : Fin 16, v₂ j • mon K (B12 j))) := by
        rw [← hPR_sum, symbol_add, map_add, hJ1_zero, add_zero]
    _ = griffithsSymbolMap H hH (vectorRealize H v) := by
        rw [hvec, map_add]

end GriffithsDworkSurj

/-! ## Part 4: Exact Compatibility Bridge to `FptSymbols.rationalRealize` & `FptSymbols.frameKernel` -/

section RationalRealizeBridge

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

/-- Canonical `K`-algebra hom `S_H = Localization.Away H →ₐ[K] FractionRing (Poly4 K)` when `H ≠ 0`. -/
def locToFrac (hH_ne : H ≠ 0) : PolyLoc H →ₐ[K] FractionRing (Poly4 K) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers H) (S := PolyLoc H)
    (f := IsScalarTower.toAlgHom K (Poly4 K) (FractionRing (Poly4 K)))
    (by
      rintro ⟨_, n, rfl⟩
      simp only [IsScalarTower.coe_toAlgHom', map_pow]
      exact (IsUnit.mk0 _ (fun h0 => hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K))
        (h0.trans (map_zero _).symm)))).pow n)

@[simp] lemma locToFrac_toPolyLoc (hH_ne : H ≠ 0) (P : Poly4 K) :
    locToFrac H hH_ne (toPolyLoc H P) = algebraMap (Poly4 K) (FractionRing (Poly4 K)) P := by
  change IsLocalization.liftAlgHom (M := Submonoid.powers H) (S := PolyLoc H) _ (toPolyLoc H P) = _
  rw [IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ P

@[simp] lemma locToFrac_invH (hH_ne : H ≠ 0) :
    locToFrac H hH_ne (invH H) = (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H)⁻¹ := by
  have hH0 : algebraMap (Poly4 K) (FractionRing (Poly4 K)) H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K)) (h0.trans (map_zero _).symm))
  have h1 := congrArg (locToFrac H hH_ne) (toPolyLoc_H_mul_invH H)
  rw [map_mul, map_one, locToFrac_toPolyLoc] at h1
  exact inv_eq_of_mul_eq_one_right h1 |> Eq.symm

/-- Localized coordinate partial derivative `∂_i : PolyLoc H →ₗ[K] PolyLoc H`. -/
def locPderiv (i : Fin 4) : PolyLoc H →ₗ[K] PolyLoc H :=
  ((locBasis H).coord i).restrictScalars K |>.comp (KaehlerDifferential.D K (PolyLoc H)).toLinearMap

lemma locPderiv_toPolyLoc (i : Fin 4) (P : Poly4 K) :
    locPderiv H i (toPolyLoc H P) = toPolyLoc H (MvPolynomial.pderiv i P) := by
  change (locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H P)) = _
  rw [← kaehlerMap_D (toPolyLoc H), poly_D_eq_sum_pderiv, map_sum, map_sum,
      Finset.sum_eq_single i]
  · rw [kaehlerMap_smul, map_smul, kaehlerMap_toPolyLoc_polyBasis, Module.Basis.coord_apply,
        (locBasis H).repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [kaehlerMap_smul, map_smul, kaehlerMap_toPolyLoc_polyBasis, Module.Basis.coord_apply,
        (locBasis H).repr_self, Finsupp.single_eq_of_ne (Ne.symm hji), smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

lemma locPderiv_mul (i : Fin 4) (a b : PolyLoc H) :
    locPderiv H i (a * b) = a * locPderiv H i b + b * locPderiv H i a := by
  change (locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) (a * b)) = _
  rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma locPderiv_invH (i : Fin 4) :
    locPderiv H i (invH H) = -(invH H ^ 2 * toPolyLoc H (MvPolynomial.pderiv i H)) := by
  have h1 := congrArg (locPderiv H i) (toPolyLoc_H_mul_invH H)
  rw [locPderiv_mul, show locPderiv H i 1 = 0 from by
        change (locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) 1) = 0
        rw [Derivation.map_one_eq_zero, map_zero],
      locPderiv_toPolyLoc] at h1
  have h2 := congrArg (invH H * ·) h1
  rw [mul_zero, mul_add, ← mul_assoc, invH_mul_toPolyLoc_H, one_mul] at h2
  have h3 := eq_neg_of_add_eq_zero_left h2
  rw [h3, sq]; ring

lemma locToFrac_locPderiv (hH_ne : H ≠ 0) (i : Fin 4) (a : PolyLoc H) :
    locToFrac H hH_ne (locPderiv H i a) = spatialPartial K i (locToFrac H hH_ne a) := by
  obtain ⟨⟨P, ⟨_, ⟨k, rfl⟩⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers H) a
  have ha_eq : a = invH H ^ k * toPolyLoc H P := by
    have ha' : a * toPolyLoc H H ^ k = toPolyLoc H P := by
      simpa [toPolyLoc, map_pow] using ha
    calc
      a = a * (toPolyLoc H H ^ k * invH H ^ k) := by
        rw [← mul_pow, toPolyLoc_H_mul_invH, one_pow, mul_one]
      _ = (a * toPolyLoc H H ^ k) * invH H ^ k := by ring
      _ = invH H ^ k * toPolyLoc H P := by rw [ha', mul_comm]
  -- Prove by induction on `k` (using `locPderiv_mul`, `locPderiv_invH`, `locPderiv_toPolyLoc`)!
  have hinv_pow : ∀ m : ℕ,
      locToFrac H hH_ne (locPderiv H i (invH H ^ m)) =
        spatialPartial K i (locToFrac H hH_ne (invH H ^ m)) := by
    intro m; induction m with
    | zero =>
      rw [pow_zero, map_one (locToFrac H hH_ne), Derivation.map_one_eq_zero]
      change locToFrac H hH_ne ((locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) 1)) = 0
      rw [Derivation.map_one_eq_zero, map_zero, map_zero]
    | succ m' ihm =>
      rw [pow_succ, locPderiv_mul, map_add, map_mul, map_mul, ihm, map_mul,
          (spatialPartial K i).leibniz, smul_eq_mul, smul_eq_mul]
      congr 1; congr 1
      -- Show `locToFrac (locPderiv i (invH H)) = spatialPartial i (locToFrac (invH H))`:
      have hH0 : algebraMap (Poly4 K) (FractionRing (Poly4 K)) H ≠ 0 := fun h0 =>
        hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K)) (h0.trans (map_zero _).symm))
      rw [locPderiv_invH, locToFrac_invH, map_neg, map_mul, map_pow, locToFrac_invH,
          locToFrac_toPolyLoc, Derivation.leibniz_inv, spatialPartial_algebraMap, smul_eq_mul, sq]
      field_simp [hH0]
  rw [ha_eq, locPderiv_mul, map_add, map_mul, map_mul, locPderiv_toPolyLoc, locToFrac_toPolyLoc,
      hinv_pow k, map_mul, (spatialPartial K i).leibniz, smul_eq_mul, smul_eq_mul,
      locToFrac_toPolyLoc, spatialPartial_algebraMap]

/-- Augmentation `DeRhamAlg K (PolyLoc H) →ₐ[PolyLoc H] PolyLoc H`. -/
def deRhamAugH : DeRhamAlg K (PolyLoc H) →ₐ[PolyLoc H] PolyLoc H :=
  ExteriorAlgebra.lift (PolyLoc H) ⟨0, fun _ => by simp⟩

@[simp] lemma deRhamAugH_algebraMap (a : PolyLoc H) :
    deRhamAugH H (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) a) = a :=
  AlgHom.commutes _ a

@[simp] lemma deRhamAugH_ι (ω : KaehlerDifferential K (PolyLoc H)) :
    deRhamAugH H (ExteriorAlgebra.ι (PolyLoc H) ω) = 0 := by
  simp [deRhamAugH]

/-- Extract the scalar coefficient of `ω₄ = dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃` in `DeRhamAlg K (PolyLoc H)`! -/
def topCoeffH : DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] PolyLoc H :=
  (deRhamAugH H).toLinearMap.comp
    ((interiorContraction ((locBasis H).coord 3)).comp
      ((interiorContraction ((locBasis H).coord 2)).comp
        ((interiorContraction ((locBasis H).coord 1)).comp
          (interiorContraction ((locBasis H).coord 0)))))

/-- Extract the signed coefficient `V_i` of `(-1)^i dx_{\hat i}` from a 3-form in `DeRhamAlg K (PolyLoc H)`! -/
def hatCoeffH : Fin 4 → DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] PolyLoc H
  | ⟨0, _⟩ => (deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 3)).comp
        ((interiorContraction ((locBasis H).coord 2)).comp
          (interiorContraction ((locBasis H).coord 1))))
  | ⟨1, _⟩ => -((deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 3)).comp
        ((interiorContraction ((locBasis H).coord 2)).comp
          (interiorContraction ((locBasis H).coord 0)))))
  | ⟨2, _⟩ => (deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 3)).comp
        ((interiorContraction ((locBasis H).coord 1)).comp
          (interiorContraction ((locBasis H).coord 0))))
  | ⟨3, _⟩ => -((deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 2)).comp
        ((interiorContraction ((locBasis H).coord 1)).comp
          (interiorContraction ((locBasis H).coord 0)))))

lemma topCoeffH_omega4 :
    topCoeffH H (deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1) = 1 := by
  have hι : ∀ i : Fin 4,
      deRhamAlgMap (toPolyLoc H) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) =
        ExteriorAlgebra.ι (PolyLoc H) (locBasis H i) := fun i => by
    rw [deRhamAlgMap_ι, kaehlerMap_toPolyLoc_polyBasis]
  have hcontr : ∀ (i j : Fin 4),
      interiorContraction ((locBasis H).coord i) (ExteriorAlgebra.ι (PolyLoc H) (locBasis H j)) =
        if i = j then 1 else 0 := fun i j => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (locBasis H).repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
  dsimp only [topCoeffH, omega4S]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hι,
    interiorContraction_mul, hcontr, deRhamParity_ι, map_mul,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    ↓reduceIte, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, map_one]

private lemma loc_threeForm_decomp (x : DeRhamAlg K (PolyLoc H))
    (hx : x ∈ ⋀[PolyLoc H]^3 (KaehlerDifferential K (PolyLoc H))) :
    x = ∑ j : Fin 4, hatCoeffH H j x • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) := by
  have hι : ∀ a : Fin 4,
      deRhamAlgMap (toPolyLoc H) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) =
        ExteriorAlgebra.ι (PolyLoc H) (locBasis H a) := fun a => by
    rw [deRhamAlgMap_ι, kaehlerMap_toPolyLoc_polyBasis]
  have hcontr : ∀ (a b : Fin 4),
      interiorContraction ((locBasis H).coord a) (ExteriorAlgebra.ι (PolyLoc H) (locBasis H b)) =
        if a = b then 1 else 0 := fun a b => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (locBasis H).repr_self]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hhat_eval : ∀ (i j : Fin 4),
      hatCoeffH H i ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) =
        if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      dsimp only [hatCoeffH, dxHatS] <;>
      simp only [Fin.mk.injEq, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, ↓reduceIte, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_neg, map_mul, hι,
        interiorContraction_mul, hcontr, deRhamParity_ι,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
        neg_zero, map_zero, map_one]
  have hspan_eq : ∀ y : DeRhamAlg K (PolyLoc H),
      (∃ c : Fin 4 → PolyLoc H, y = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1)) →
      y = ∑ j : Fin 4, hatCoeffH H j y • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) := by
    rintro y ⟨c, rfl⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, hhat_eval j j, if_pos rfl, smul_eq_mul, mul_one]
    · intro k _ hkj; rw [map_smul, hhat_eval j k, if_neg (Ne.symm hkj), smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  apply hspan_eq
  refine exteriorPower_basis_add_induction (locBasis H) 3
    (fun t => ∃ c : Fin 4 → PolyLoc H, t = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1))
    ⟨0, by simp⟩
    (fun u v ⟨cu, hu⟩ ⟨cv, hv⟩ => ⟨cu + cv, by rw [hu, hv, ← Finset.sum_add_distrib]; simp [add_smul]⟩)
    (fun a idx => ?_) hx
  have h3 : ∃ c : Fin 4 → PolyLoc H,
      ExteriorAlgebra.ιMulti (PolyLoc H) 3 (locBasis H ∘ idx) =
        ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) := by
    let wS : deRhamModule K (Poly4 K) 3 :=
      ⟨ExteriorAlgebra.ιMulti (Poly4 K) 3 (polyBasis (K := K) ∘ idx),
       ExteriorAlgebra.ιMulti_range _ 3 (Set.mem_range_self _)⟩
    let xK := polyDeRhamEquivKoszul (K := K) (fun _ => 0) 3 wS
    let c0 : Poly4 K := xK.1.2.2.2
    let c1 : Poly4 K := xK.2.1.2.2
    let c2 : Poly4 K := xK.2.2.1.2
    let c3 : Poly4 K := xK.2.2.2
    have hwS_eq : wS.1 =
        c0 • (dxHatS (K := K) 0).1 +
        c1 • (dxHatS (K := K) 1).1 +
        c2 • (dxHatS (K := K) 2).1 +
        c3 • (dxHatS (K := K) 3).1 := by
      have hleft := congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) 3).left_inv wS)
      rw [← hleft]
      change koszulToExt (fun _ => 0) [0, 1, 2, 3] 3 xK = _
      have hmul_lin : ∀ (w : DeRhamAlg K (Poly4 K)) (r : Poly4 K),
          w * Algebra.linearMap (Poly4 K) (DeRhamAlg K (Poly4 K)) r = r • w := fun w r => by
        change w * algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) r = r • w
        rw [← Algebra.commutes, ← Algebra.smul_def]
      simp only [koszulToExt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        zero_add, add_zero, mul_zero, mul_add]
      dsimp only [dxHatS, c0, c1, c2, c3]
      simp only [← mul_assoc]
      conv_rhs => rw [add_assoc, add_assoc]
      exact congrArg₂ (· + ·) (hmul_lin _ _)
        (congrArg₂ (· + ·) (hmul_lin _ _) (congrArg₂ (· + ·) (hmul_lin _ _) (hmul_lin _ _)))
    have hloc_w : ExteriorAlgebra.ιMulti (PolyLoc H) 3 (locBasis H ∘ idx) =
        deRhamAlgMap (toPolyLoc H) wS.1 := by
      rw [deRhamAlgMap_ιMulti]; congr 1; funext k; exact (kaehlerMap_toPolyLoc_polyBasis H (idx k)).symm
    refine ⟨![toPolyLoc H c0, -toPolyLoc H c1, toPolyLoc H c2, -toPolyLoc H c3], ?_⟩
    rw [hloc_w, hwS_eq, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
      pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
      one_zsmul, smul_neg, neg_smul, neg_neg, map_add]
    simp only [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap]
  obtain ⟨c, hc⟩ := h3
  exact ⟨fun j => a * c j, by rw [hc, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]⟩

private lemma topCoeffH_twistedDiff_three_term (j : Fin 4) (V : PolyLoc H) :
    let dz := (-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1
    topCoeffH H (deRhamTotalDiff K (PolyLoc H) (V • dz) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * (V • dz))) =
    locPderiv H j V + (3 : K)⁻¹ • (invH H * toPolyLoc H (MvPolynomial.pderiv j H)) * V := by
  dsimp only
  have hι : ∀ a : Fin 4,
      deRhamAlgMap (toPolyLoc H) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) =
        ExteriorAlgebra.ι (PolyLoc H) (locBasis H a) := fun a => by
    rw [deRhamAlgMap_ι, kaehlerMap_toPolyLoc_polyBasis]
  have hD_loc : ∀ (b : PolyLoc H),
      KaehlerDifferential.D K (PolyLoc H) b = ∑ i : Fin 4, locPderiv H i b • locBasis H i := fun b => by
    conv_lhs => rw [← (locBasis H).sum_repr (KaehlerDifferential.D K (PolyLoc H) b)]
    rfl
  have hdz0 : deRhamTotalDiff K (PolyLoc H) ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) = 0 := by
    rw [map_zsmul, ← deRhamAlgMap_totalDiff, deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg (dxHatS_mem_const j),
        map_zero, smul_zero]
  have hmul_dx : ∀ i : Fin 4,
      ExteriorAlgebra.ι (PolyLoc H) (locBasis H i) *
        ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) =
      if i = j then deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1 else 0 := fun i => by
    rw [← hι i, ← map_zsmul, ← map_mul, ι_polyBasis_mul_dxHatS i j]
    split_ifs <;> simp
  have hd_part : deRhamTotalDiff K (PolyLoc H)
      (V • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1)) =
      locPderiv H j V • deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1 := by
    rw [Algebra.smul_def, deRhamTotalDiff_mul, hdz0, mul_zero, add_zero,
        deRhamTotalDiff_algebraMap, hD_loc, map_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [map_smul, smul_mul_assoc, hmul_dx j, if_pos rfl]
    · intro i _ hij; rw [map_smul, smul_mul_assoc, hmul_dx i, if_neg hij, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hw_part : (invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
      (V • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1)) =
      ((invH H * toPolyLoc H (MvPolynomial.pderiv j H)) * V) •
        deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1 := by
    rw [hD_loc, map_sum, Finset.smul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [map_smul, locPderiv_toPolyLoc, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          hmul_dx j, if_pos rfl]
    · intro i _ hij
      rw [map_smul, smul_smul, smul_mul_assoc, mul_smul_comm, hmul_dx i, if_neg hij,
          smul_zero, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [hd_part, hw_part, map_add, ← algebraMap_smul (PolyLoc H) (3 : K)⁻¹, map_smul, map_smul,
      map_smul, topCoeffH_omega4]
  simp only [smul_eq_mul, mul_one, smul_mul_assoc, ← Algebra.smul_def]

/-- Key Divergence Formula in `DeRhamAlg K (PolyLoc H)`:
for EVERY 3-form `η ∈ deRhamModule K (PolyLoc H) 3`,
`topCoeffH(∇_{1/3} η) = ∑ i : Fin 4, (∂_i V_i + (1/3) (H⁻¹ ∂_i H) V_i)` where `V_i = hatCoeffH i η`! -/
lemma topCoeffH_twistedDiff_three (η : deRhamModule K (PolyLoc H) 3) :
    topCoeffH H (twistedDiff (isUnit_toPolyLoc_H H) 3 η).1 =
      ∑ i : Fin 4,
        (locPderiv H i (hatCoeffH H i η.1) +
          (3 : K)⁻¹ • (invH H * toPolyLoc H (MvPolynomial.pderiv i H)) * hatCoeffH H i η.1) := by
  have hη_eq := loc_threeForm_decomp H η.1 η.2
  change topCoeffH H (deRhamTotalDiff K (PolyLoc H) η.1 +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * η.1)) = _
  conv_lhs => rw [hη_eq]
  rw [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun j _ => topCoeffH_twistedDiff_three_term H j (hatCoeffH H j η.1)

private lemma eulerH3ToRationalQuot_vanish_boundaries (hH_ne : H ≠ 0)
    (γ : wtNegTwoSub H hH 4)
    (hγ : (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4) :
    (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H) ^ 2 * locToFrac H hH_ne (topCoeffH H γ.1.1) ∈
      twistedDivRange H := by
  obtain ⟨η, hη⟩ := (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 γ).mp hγ
  have hγ_eq : γ.1 = twistedDiff (isUnit_toPolyLoc_H H) 3 η.1 :=
    (congrArg Subtype.val hη).symm
  let ιF := algebraMap (Poly4 K) (FractionRing (Poly4 K))
  have hH0 : ιF H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K)) (h0.trans (map_zero _).symm))
  let W : Fin 4 → FractionRing (Poly4 K) := fun i =>
    (ιF H) ^ 2 * locToFrac H hH_ne (hatCoeffH H i η.1.1)
  refine ⟨W, ?_⟩
  change twistedDiv H W = (ιF H) ^ 2 * locToFrac H hH_ne (topCoeffH H γ.1.1)
  rw [hγ_eq, topCoeffH_twistedDiff_three, map_sum, Finset.mul_sum]
  unfold twistedDiv
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [W]
  rw [(spatialPartial K i).leibniz, Derivation.leibniz_pow, spatialPartial_algebraMap,
      ← locToFrac_locPderiv H hH_ne i, map_add, map_mul, map_smul, map_mul,
      locToFrac_invH H hH_ne, locToFrac_toPolyLoc H hH_ne]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_one, Algebra.smul_def]
  have h3 : (3 : FractionRing (Poly4 K)) ≠ 0 := by norm_num
  have hcast3 : (algebraMap K (FractionRing (Poly4 K))) (3 : K)⁻¹ = (3 : FractionRing (Poly4 K))⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [hcast3]
  dsimp only [ιF] at hH0 ⊢
  field_simp [hH0, h3]
  ring

/-- **Canonical Map `H³(E•) →ₗ[K] FptSymbols.RationalQuotient H`:**
sends `[F • Ω_{ℙ³}] ↦ [H² F] ∈ Frac(K[x₀..x₃]) / im(twistedDiv H)`, well-defined via `W_i = -H² V_i`
giving `H² F = twistedDiv H W` with exact constant `+1`! -/
def eulerH3ToRationalQuot (hH_ne : H ≠ 0) :
    (eulerTwistedComplex H hH).H 3 →ₗ[K] RationalQuotient H :=
  let raw : wtNegTwoSub H hH 4 →ₗ[K] FractionRing (Poly4 K) :=
    { toFun := fun γ =>
        (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H) ^ 2 *
          locToFrac H hH_ne (topCoeffH H γ.1.1)
      map_add' := fun x y => by
        change _ * locToFrac H hH_ne (topCoeffH H (x.1.1 + y.1.1)) = _
        rw [map_add, map_add, mul_add]
      map_smul' := fun c x => by
        change _ * locToFrac H hH_ne (topCoeffH H (c • x.1.1)) =
          c • (_ * locToFrac H hH_ne (topCoeffH H x.1.1))
        rw [← algebraMap_smul (PolyLoc H) c, map_smul, algebraMap_smul, map_smul,
            Algebra.smul_def, Algebra.smul_def]
        ring }
  let onH4 : (twistedWtNegTwoComplex H hH).H 4 →ₗ[K] RationalQuotient H :=
    Submodule.liftQ _ ((twistedDivRange H).mkQ.comp (raw.comp (Submodule.subtype _))) (by
      rintro ⟨γ, _⟩ hγ
      change (twistedDivRange H).mkQ (raw γ) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact eulerH3ToRationalQuot_vanish_boundaries H hH hH_ne γ hγ)
  onH4.comp (eulerH3EquivTopH4 H hH).toLinearMap

private lemma frac_pow_rearrange {F : Type u} [Field F] (h p c : F) (hh : h ≠ 0) (k : ℕ) :
    h ^ 2 * (c * (h⁻¹ ^ (k + 1) * p)) = c * p * h ^ (1 - (k : ℤ)) := by
  have hz : h ^ 2 * h⁻¹ ^ (k + 1) = h ^ (1 - (k : ℤ)) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hh]
    congr 1; push_cast; ring
  calc h ^ 2 * (c * (h⁻¹ ^ (k + 1) * p))
      = c * p * (h ^ 2 * h⁻¹ ^ (k + 1)) := by ring
    _ = c * p * h ^ (1 - (k : ℤ)) := by rw [hz]

/-- **Exact Realization Triangle Theorem (with exact constant `+1`):**
For EVERY `k : ℕ` and homogeneous `P ∈ S_{6k}`,
`eulerH3ToRationalQuot (griffithsSymbolMap (symbol K H k P)) = rationalRealize H hH_ne (symbol K H k P)`! -/
theorem eulerH3ToRationalQuot_griffithsSymbolMap_homog (hH_ne : H ≠ 0)
    (k : ℕ) {P : Poly4 K} (hP : P.IsHomogeneous (6 * k)) :
    eulerH3ToRationalQuot H hH hH_ne (griffithsSymbolMap H hH (symbol K H k P)) =
      rationalRealize H hH_ne (symbol K H k P) := by
  dsimp only [eulerH3ToRationalQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [eulerH3EquivTopH4_griffithsSymbolMap, rationalRealize_symbol]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  have hproj : homogProjZ K (6 * k) P = P :=
    homogProjZ_of_mem (by unfold homogSubZ; simpa [show (6 * (k : ℤ)).toNat = 6 * k by omega] using hP)
  have htop : topCoeffH H (((pochhammer23 k : K) • topPoleForm H hH k P).1.1) =
      (pochhammer23 k : K) • ((invH H) ^ (k + 1) * toPolyLoc H P) := by
    change topCoeffH H ((pochhammer23 k : K) • ((invH H) ^ (k + 1) •
      deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) P • (omega4S (K := K)).1))) = _
    rw [hproj, Algebra.smul_def P, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def,
        smul_smul, ← algebraMap_smul (PolyLoc H) (pochhammer23 k : K), map_smul, map_smul,
        topCoeffH_omega4, smul_eq_mul, smul_eq_mul, mul_one, ← Algebra.smul_def]
  change (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H) ^ 2 *
      locToFrac H hH_ne (topCoeffH H (((pochhammer23 k : K) • topPoleForm H hH k P).1.1)) = _
  rw [htop, map_smul, map_mul, map_pow, locToFrac_invH H hH_ne, locToFrac_toPolyLoc H hH_ne,
      Algebra.smul_def]
  have hH0 : algebraMap (Poly4 K) (FractionRing (Poly4 K)) H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K)) (h0.trans (map_zero _).symm))
  have hrat : algebraMap K (FractionRing (Poly4 K)) (pochhammer23 k : K) =
      (pochhammer23 k : FractionRing (Poly4 K)) := by
    rw [map_ratCast]
  rw [hrat]
  exact frac_pow_rearrange (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H)
    (algebraMap (Poly4 K) (FractionRing (Poly4 K)) P) (pochhammer23 k : FractionRing (Poly4 K)) hH0 k

/-- **Exact Realization Compatibility on `Label → K`:**
`eulerH3ToRationalQuot ∘ griffithsSymbolMap ∘ vectorRealize H = rationalRealize H hH_ne ∘ vectorRealize H`! -/
theorem eulerH3ToRationalQuot_comp_vectorRealize (hH_ne : H ≠ 0) (v : Label → K) :
    eulerH3ToRationalQuot H hH hH_ne (griffithsSymbolMap H hH (vectorRealize H v)) =
      rationalRealize H hH_ne (vectorRealize H v) := by
  change eulerH3ToRationalQuot H hH hH_ne (griffithsSymbolMap H hH (∑ x : Label, v x • basisSymbol H x)) =
    rationalRealize H hH_ne (∑ x : Label, v x • basisSymbol H x)
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hhom : (mon K (labelTuple x)).IsHomogeneous (6 * labelPole x) := by
    intro e he
    unfold mon at he
    rw [MvPolynomial.coeff_monomial] at he
    split_ifs at he with h
    · subst h
      have hd := labelTuple_deg x
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simpa [totalDeg, Fin.sum_univ_four] using hd
    · exact absurd rfl he
  exact eulerH3ToRationalQuot_griffithsSymbolMap_homog H hH hH_ne (labelPole x) hhom

/-- **Kernel Inclusion Corollary:**
Every linear dependence among the 48 `Label` classes in `H³(E•)` lies in `FptSymbols.frameKernel H hH_ne`! -/
theorem ker_griffithsVector_le_frameKernel (hH_ne : H ≠ 0) :
    LinearMap.ker ((griffithsSymbolMap H hH).comp (vectorRealize H)) ≤ frameKernel H hH_ne := by
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv
  change rationalRealize H hH_ne (vectorRealize H v) = 0
  rw [← eulerH3ToRationalQuot_comp_vectorRealize H hH hH_ne v, hv, map_zero]

end RationalRealizeBridge

/-! ## Part 5: Global Bridge from `H^n_{dR}(T/K)[ζ]` to `H^n(E•)` -/

section GlobalGriffithsBridge

open CategoryTheory AlgebraicGeometry

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

private lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

private lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

private lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

private lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

/-- `sigmaPoly K` and `sigmaP3Poly K` are equal on every polynomial in `K[x₀,x₁,x₂,x₃]`. -/
lemma sigmaPoly_eq_sigmaP3Poly (P : Poly4 K) : sigmaPoly K P = sigmaP3Poly K P := by
  have heq : (sigmaPoly K).toAlgHom = (sigmaP3Poly K).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sigmaPoly, sigmaP3Poly]
  exact congrArg (fun φ => φ P) heq

/-- Any smooth sextic `H` is nonzero. -/
lemma smoothSextic_ne_zero (hS : SmoothSextic K H) : H ≠ 0 := by
  intro hH0
  obtain ⟨D, hD⟩ := hS.jac_irrel
  have hmem := hD 0
  have hbot : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H) = ⊥ := by
    rw [Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; simp [hH0]
  rw [hbot, Ideal.mem_bot] at hmem
  have hc := congrArg (fun p : Poly4 K => p.coeff (Finsupp.single 0 D)) hmem
  rw [MvPolynomial.coeff_X_pow, AddMonoidAlgebra.coeff_zero] at hc
  exact (one_ne_zero (α := K)) (by simpa using hc)

private lemma deRhamAlgMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (x : DeRhamAlg K A) :
    deRhamAlgMap f₁ (deRhamAlgMap f₂ x) = deRhamAlgMap g₁ (deRhamAlgMap g₂ x) := by
  change ((deRhamAlgMap f₁).comp (deRhamAlgMap f₂)) x = ((deRhamAlgMap g₁).comp (deRhamAlgMap g₂)) x
  rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp, h]

private lemma deRhamAlgMap_smul_alg {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap f (a • x) = f a • deRhamAlgMap f x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

private lemma deRhamAlgMap_u_smul_comm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B)
    (hu : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB))
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) =
      (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (x : DeRhamAlg K A) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) (deRhamAlgMap f x) := by
  rw [deRhamAlgMap_smul_alg, hu]
  exact congrArg (CubicExt.uElem (h := hB) • ·)
    (deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA))
      (CubicExt.ofBase (K := K) (h := hB)) f hcomp x)

private lemma deRhamMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f₁ p (deRhamMap f₂ p x) = deRhamMap g₁ p (deRhamMap g₂ p x) :=
  Subtype.ext (deRhamAlgMap_square f₁ f₂ g₁ g₂ h x.1)

private lemma interiorContraction_deRhamAlgMap_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (φA : KaehlerDifferential K A →ₗ[A] A) (φB : KaehlerDifferential K B →ₗ[B] B)
    (hφ : ∀ η : KaehlerDifferential K A, φB (kaehlerMap f η) = f (φA η))
    (x : DeRhamAlg K A) :
    interiorContraction φB (deRhamAlgMap f x) = deRhamAlgMap f (interiorContraction φA x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap, map_zero]
  | ι η =>
    rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap, hφ η]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul,
        map_add, map_mul, map_mul, deRhamAlgMap_parity, hu, hv]

private lemma lieDeriv_deRhamAlgMap_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (φA : KaehlerDifferential K A →ₗ[A] A) (φB : KaehlerDifferential K B →ₗ[B] B)
    (hφ : ∀ η : KaehlerDifferential K A, φB (kaehlerMap f η) = f (φA η))
    (x : DeRhamAlg K A) :
    lieDeriv φB (deRhamAlgMap f x) = deRhamAlgMap f (lieDeriv φA x) := by
  rw [lieDeriv_apply, lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
      interiorContraction_deRhamAlgMap_of_eq f φA φB hφ,
      interiorContraction_deRhamAlgMap_of_eq f φA φB hφ, deRhamAlgMap_totalDiff]

private lemma interiorContraction_lieDeriv_deRhamAlgMap_zero {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (j : A →ₐ[K] B)
    (φB : KaehlerDifferential K B →ₗ[B] B)
    (hD : ∀ a : A, φB (KaehlerDifferential.D K B (j a)) = 0)
    (y : DeRhamAlg K A) :
    interiorContraction φB (deRhamAlgMap j y) = 0 ∧ lieDeriv φB (deRhamAlgMap j y) = 0 := by
  have hcontr0 : ∀ z : DeRhamAlg K A, interiorContraction φB (deRhamAlgMap j z) = 0 := by
    intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap a => rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap]
    | ι η =>
      rw [deRhamAlgMap_ι, interiorContraction_ι]
      have hη0 : φB (kaehlerMap j η) = 0 := by
        letI : Algebra A B := j.toRingHom.toAlgebra
        let f : KaehlerDifferential K A →ₗ[A] B :=
          { toFun := fun w => φB (kaehlerMap j w)
            map_add' := fun u v => by rw [map_add, map_add]
            map_smul' := fun a w => by
              rw [kaehlerMap_smul, map_smul]; rfl }
        have hfD : ∀ a : A, f (KaehlerDifferential.D K A a) = 0 := fun a => by
          change φB (kaehlerMap j (KaehlerDifferential.D K A a)) = 0
          rw [kaehlerMap_D, hD a]
        have hspan : η ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction (p := fun w _ => f w = 0) ?_ ?_ ?_ ?_ hspan
        · rintro _ ⟨a, rfl⟩; exact hfD a
        · exact map_zero f
        · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
        · intro a u _ hu; rw [map_smul, hu, smul_zero]
      rw [hη0, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | mul u v hu hv => rw [map_mul, interiorContraction_mul, hu, hv, zero_mul, mul_zero, add_zero]
  refine ⟨hcontr0 y, ?_⟩
  rw [lieDeriv_apply, hcontr0 y, map_zero, add_zero, ← deRhamAlgMap_totalDiff, hcontr0]

/-- Canonical `K`-algebra isomorphism `ProjSecAway (tkZeroEquiv K H) (ofBase H) ≃ₐ[K] Sec (sT) (openTH)`. -/
def openTHAwayEquiv (hH : H.IsHomogeneous 6) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H H) ≃ₐ[K]
      Sec (sT K H hH) (openTH hH) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (projBasicOpenSecEquiv (tkZeroEquiv K H)
    ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) (by omega)).trans
    (secEquivOfEq (sT K H hH) (openTH_eq_basicOpen hH).symm)

/-- Canonical `K`-algebra inclusion `ProjSecAway (tkZeroEquiv K H) (ofBase H) →ₐ[K] CubicExt (toPolyLoc H H)`. -/
def valToCubicLoc (hH : H.IsHomogeneous 6) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H H) →ₐ[K]
      CubicExt (toPolyLoc H H) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let fBase : CubicExt H →ₐ[K] CubicExt (toPolyLoc H H) := CubicExt.map (toPolyLoc H)
  have hHu : IsUnit (fBase (ofBaseGraded K H H)) := by
    have h1 : fBase (ofBaseGraded K H H) = CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) := by
      apply CubicExt.ext <;> simp [fBase, CubicExt.map, ofBaseGraded, CubicExt.ofBase]
    rw [h1]
    exact (isUnit_toPolyLoc_H H).map (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
  let liftH : Localization.Away (ofBaseGraded K H H) →ₐ[K] CubicExt (toPolyLoc H H) :=
    { toRingHom := IsLocalization.Away.lift (ofBaseGraded K H H) hHu
      commutes' := fun c => by
        change IsLocalization.Away.lift (ofBaseGraded K H H) hHu
            (algebraMap (CubicExt H) _ (algebraMap K (CubicExt H) c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact fBase.commutes c }
  exact liftH.comp
    { toRingHom := ProjSecAway.valHom (tkZeroEquiv K H) (ofBaseGraded K H H)
      commutes' := fun _ => rfl }

lemma valToCubicLoc_mk (hH : H.IsHomogeneous 6) (n : ℕ) (x : CubicExt H)
    (hx : x ∈ cyclicGrading K H (n • 6)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    valToCubicLoc hH
        (HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx) =
      ⟨(invH H) ^ n * toPolyLoc H x.p0, (invH H) ^ n * toPolyLoc H x.p1, (invH H) ^ n * toPolyLoc H x.p2⟩ := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let fBase : CubicExt H →ₐ[K] CubicExt (toPolyLoc H H) := CubicExt.map (toPolyLoc H)
  have hu : IsUnit (CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H)) :=
    (isUnit_toPolyLoc_H H).map (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
  have hHu : IsUnit (fBase.toRingHom (ofBaseGraded K H H)) := by
    have h1 : fBase (ofBaseGraded K H H) = CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) := by
      apply CubicExt.ext <;> simp [fBase, CubicExt.map, ofBaseGraded, CubicExt.ofBase]
    change IsUnit (fBase (ofBaseGraded K H H))
    rw [h1]; exact hu
  apply (hu.pow n).mul_right_cancel
  have hlift_H : ∀ y : CubicExt H,
      IsLocalization.Away.lift (ofBaseGraded K H H) hHu
        (algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H H)) y) = fBase y :=
    fun y => IsLocalization.Away.lift_eq (ofBaseGraded K H H) hHu y
  have hofH : fBase (ofBaseGraded K H H ^ n) = CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) ^ n := by
    rw [map_pow]; congr 1
    apply CubicExt.ext <;> simp [fBase, CubicExt.map, ofBaseGraded, CubicExt.ofBase]
  change IsLocalization.Away.lift (ofBaseGraded K H H) hHu
      (HomogeneousLocalization.Away.mk (cyclicGrading K H)
        ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx).val *
      CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) ^ n = _
  have hcan : (HomogeneousLocalization.Away.mk (cyclicGrading K H)
        ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx).val *
      algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H H)) (ofBaseGraded K H H ^ n) =
      algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H H)) x := by
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; exact mul_comm x _⟩
  rw [← hofH, ← hlift_H (ofBaseGraded K H H ^ n), ← map_mul, hcan, hlift_H x, hlift_H, hofH, ← map_pow]
  have hcancel : ∀ a : PolyLoc H, (invH H) ^ n * a * (toPolyLoc H H) ^ n = a := fun a => by
    rw [mul_right_comm, ← mul_pow, invH_mul_toPolyLoc_H, one_pow, one_mul]
  apply CubicExt.ext <;>
    simp [fBase, CubicExt.map, CubicExt.ofBase, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hcancel]

/-- Canonical `K`-algebra hom `Sec (sT) (openTH) →ₐ[K] CubicExt (toPolyLoc H H)`. -/
def openTHToCubicLoc (hH : H.IsHomogeneous 6) :
    Sec (sT K H hH) (openTH hH) →ₐ[K] CubicExt (toPolyLoc H H) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (valToCubicLoc hH).comp (openTHAwayEquiv hH).symm.toAlgHom

lemma openTHToCubicLoc_omega (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (openTHToCubicLoc hS.isHomog).comp (omegaOpenTHAlg hS ζ hζ) =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp (openTHToCubicLoc hS.isHomog) := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  apply AlgHom.ext; intro s
  obtain ⟨z, rfl⟩ := (openTHAwayEquiv hS.isHomog).surjective s
  have hfix : omegaGraded K H ζ hζ (ofBaseGraded K H H) = ofBaseGraded K H H :=
    omegaGraded_ofBaseGraded K H ζ hζ H
  have hdeg := (ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog)
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge z
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z))
  have hcast_id : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix.symm)
      ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z := by
    have haux : ∀ {a b : CubicExt H} (hab : a = b) (w : HomogeneousLocalization.Away (cyclicGrading K H) a),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm)
          ((awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom w) = w := by
      intro a b hab; subst hab; intro w; rfl
    exact haux hfix _
  rw [hcast_id] at hcast
  have hω_sec : omegaOpenTHAlg hS ζ hζ (openTHAwayEquiv hS.isHomog z) =
      openTHAwayEquiv hS.isHomog
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z)) := by
    let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega) z
    let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z))
    have hle_ω : Proj.basicOpen (cyclicGrading K H) (omegaGraded K H ζ hζ (ofBaseGraded K H H)) ≤
        omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) :=
      (Proj.map_preimage_basicOpen _ _ _).ge
    have hcast' : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y1 =
        secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y2 :=
      hmap.trans hcast
    have h1 := congrArg (secRes (sT K H hS.isHomog)
      (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))) hcast'
    have hcomp_L : (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (by rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded])).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog))) =
        (secRes (sT K H hS.isHomog)
          (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) := by
      rw [secPullback_comp_secRes, secRes_comp_secPullback]
    have hcomp_R : (secRes (sT K H hS.isHomog)
        (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
        secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog)) :=
      secRes_comp _ _ _
    exact ((congrArg (fun φ => φ y1) hcomp_L).trans h1).trans (congrArg (fun φ => φ y2) hcomp_R)
  change valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (omegaOpenTHAlg hS ζ hζ (openTHAwayEquiv hS.isHomog z))) =
    CubicExt.deckAut ζ (zeta_cube hζ) (valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (openTHAwayEquiv hS.isHomog z)))
  rw [hω_sec]
  erw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) hdeg
  have hmk_ω : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx)) =
      HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n (omegaGraded K H ζ hζ x)
        ((omegaGraded K H ζ hζ).map_mem hx) := by
    apply HomogeneousLocalization.val_injective
    have hcast_mk : ∀ {a b : CubicExt H} (hab : a = b) (ha : a ∈ cyclicGrading K H 6)
        (hb : b ∈ cyclicGrading K H 6) (y : CubicExt H) (hy : y ∈ cyclicGrading K H (n • 6)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) ha n y hy) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H) hb n y hy := by
      intro a b hab; subst hab; intro _ _ _ _; rfl
    have hproj : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((omegaGraded K H ζ hζ).map_mem hdeg) n
          (omegaGraded K H ζ hζ x) ((omegaGraded K H ζ hζ).map_mem hx) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    rw [hproj, hcast_mk hfix ((omegaGraded K H ζ hζ).map_mem hdeg) hdeg]
  rw [hmk_ω, valToCubicLoc_mk, valToCubicLoc_mk]
  apply CubicExt.ext <;>
    simp [omegaGraded, CubicExt.deckAut, map_smul, mul_smul_comm]

/-- `K`-algebra endomorphism of `CubicExt (toPolyLoc H H)` induced by `sigmaPolyLoc H hσH` when `σ(H) = H`. -/
private def sigmaCubicLoc (hσH : sigmaPoly K H = H) :
    CubicExt (toPolyLoc H H) →ₐ[K] CubicExt (toPolyLoc H H) where
  toFun x := ⟨sigmaPolyLoc H hσH x.p0, sigmaPolyLoc H hσH x.p1, sigmaPolyLoc H hσH x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2]
  commutes' c := by
    apply CubicExt.ext
    · exact (sigmaPolyLoc H hσH).toAlgHom.commutes c
    · exact map_zero (sigmaPolyLoc H hσH)
    · exact map_zero (sigmaPolyLoc H hσH)
  map_mul' x y := by
    have hHfix : sigmaPolyLoc H hσH (toPolyLoc H H) = toPolyLoc H H :=
      (sigmaPolyLoc_toPolyLoc H hσH H).trans (congrArg (toPolyLoc H) hσH)
    apply CubicExt.ext <;>
      simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hHfix]

private lemma sigmaGraded_zeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)]
    (hσH : sigmaP3Poly K H = H) (c : K) :
    sigmaGraded K H hσH (tkZeroEquiv K H c : CubicExt H) = (tkZeroEquiv K H c : CubicExt H) := by
  apply CubicExt.ext
  · exact (sigmaP3Poly K).toAlgHom.commutes c
  · exact map_zero (sigmaP3Poly K)
  · exact map_zero (sigmaP3Poly K)

lemma openTHToCubicLoc_sigma (hS : SmoothSextic K H) (hσH : sigmaPoly K H = H) :
    let hσH' : sigmaP3Poly K H = H := by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH
    (openTHToCubicLoc hS.isHomog).comp (sigmaOpenTHAlg hS hσH') =
      (sigmaCubicLoc hσH).comp (openTHToCubicLoc hS.isHomog) := by
  intro hσH'
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  apply AlgHom.ext; intro s
  obtain ⟨z, rfl⟩ := (openTHAwayEquiv hS.isHomog).surjective s
  have hfix : sigmaGraded K H hσH' (ofBaseGraded K H H) = ofBaseGraded K H H := by
    apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH']
  have hdeg := (ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog)
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (sigmaGraded K H hσH')
    (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH') (sigmaGraded_bijective K H hσH'))
    (sigmaGraded_zeroEquiv hσH')
    (sigmaTK_comp_sT K H hS.isHomog hσH') hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge z
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((sigmaGraded K H hσH').map_mem hdeg) (by omega) hfix.symm
    ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z))
  have hcast_id : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix.symm)
      ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
          (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z := by
    have haux : ∀ {a b : CubicExt H} (hab : a = b) (w : HomogeneousLocalization.Away (cyclicGrading K H) a),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm)
          ((awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom w) = w := by
      intro a b hab; subst hab; intro w; rfl
    exact haux hfix _
  rw [hcast_id] at hcast
  have hσ_sec : sigmaOpenTHAlg hS hσH' (openTHAwayEquiv hS.isHomog z) =
      openTHAwayEquiv hS.isHomog
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
            (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z)) := by
    let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega) z
    let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
            (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z))
    have hle_σ : Proj.basicOpen (cyclicGrading K H) (sigmaGraded K H hσH' (ofBaseGraded K H H)) ≤
        sigmaTK K H hS.isHomog hσH' ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) :=
      (Proj.map_preimage_basicOpen _ _ _).ge
    have hcast' : secPullback (sigmaTK_comp_sT K H hS.isHomog hσH') hle_σ y1 =
        secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y2 :=
      hmap.trans hcast
    have h1 := congrArg (secRes (sT K H hS.isHomog)
      (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))) hcast'
    have hcomp_L : (secPullback (sigmaTK_comp_sT K H hS.isHomog hσH')
        (by rw [openTH_eq_basicOpen hS.isHomog, sigmaTK, Proj.map_preimage_basicOpen, hfix])).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog))) =
        (secRes (sT K H hS.isHomog)
          (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secPullback (sigmaTK_comp_sT K H hS.isHomog hσH') hle_σ) := by
      rw [secPullback_comp_secRes, secRes_comp_secPullback]
    have hcomp_R : (secRes (sT K H hS.isHomog)
        (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
        secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog)) :=
      secRes_comp _ _ _
    exact ((congrArg (fun φ => φ y1) hcomp_L).trans h1).trans (congrArg (fun φ => φ y2) hcomp_R)
  change valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (sigmaOpenTHAlg hS hσH' (openTHAwayEquiv hS.isHomog z))) =
    sigmaCubicLoc hσH (valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (openTHAwayEquiv hS.isHomog z)))
  rw [hσ_sec]
  erw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) hdeg
  have hmk_σ : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx)) =
      HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n (sigmaGraded K H hσH' x)
        ((sigmaGraded K H hσH').map_mem hx) := by
    apply HomogeneousLocalization.val_injective
    have hcast_mk : ∀ {a b : CubicExt H} (hab : a = b) (ha : a ∈ cyclicGrading K H 6)
        (hb : b ∈ cyclicGrading K H 6) (y : CubicExt H) (hy : y ∈ cyclicGrading K H (n • 6)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) ha n y hy) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H) hb n y hy := by
      intro a b hab; subst hab; intro _ _ _ _; rfl
    have hproj : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((sigmaGraded K H hσH').map_mem hdeg) n
          (sigmaGraded K H hσH' x) ((sigmaGraded K H hσH').map_mem hx) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    rw [hproj, hcast_mk hfix ((sigmaGraded K H hσH').map_mem hdeg) hdeg]
  rw [hmk_σ, valToCubicLoc_mk, valToCubicLoc_mk]
  apply CubicExt.ext <;>
    simp [sigmaGraded, sigmaCubicAut, sigmaCubicLoc, map_mul, map_pow, sigmaPolyLoc_invH,
      sigmaPolyLoc_toPolyLoc, sigmaPoly_eq_sigmaP3Poly]

/-- Euler `K`-derivation `E_H = ∑ x_i ∂/∂x_i` on `PolyLoc H`. -/
private def eulerDerivLoc (H : Poly4 K) : Derivation K (PolyLoc H) (PolyLoc H) where
  toFun a := eulerCoordH H (KaehlerDifferential.D K (PolyLoc H) a)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c a := by rw [Derivation.map_smul, LinearMap.map_smul_of_tower]; rfl
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.map_one_eq_zero, map_zero]
  leibniz' a b := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma eulerDerivLoc_toPolyLoc_homog {d : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous d) :
    eulerDerivLoc H (toPolyLoc H P) = (d : K) • toPolyLoc H P := by
  change eulerCoordH H (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H P)) = _
  rw [← kaehlerMap_D (toPolyLoc H), eulerCoordH_kaehlerMap, eulerCoordS_D_homog hP, map_smul]

private lemma eulerDerivLoc_invH (hH : H.IsHomogeneous 6) :
    eulerDerivLoc H (invH H) = (-6 : K) • invH H := by
  have h0 := congrArg (eulerDerivLoc H) (invH_mul_toPolyLoc_H H)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, eulerDerivLoc_toPolyLoc_homog hH] at h0
  have h1 := congrArg (invH H * ·) h0
  rw [mul_zero, mul_add, smul_eq_mul, smul_eq_mul] at h1
  have h2 : invH H * (invH H * (((6 : ℕ) : K) • toPolyLoc H H)) = ((6 : ℕ) : K) • invH H := by
    rw [mul_smul_comm, mul_smul_comm, invH_mul_toPolyLoc_H, mul_one]
  have h3 : invH H * (toPolyLoc H H * eulerDerivLoc H (invH H)) = eulerDerivLoc H (invH H) := by
    rw [← mul_assoc, invH_mul_toPolyLoc_H, one_mul]
  rw [h2, h3] at h1
  have h4 := eq_neg_of_add_eq_zero_right h1
  simpa using h4

private lemma eulerDerivLoc_invH_pow_mul (hH : H.IsHomogeneous 6) (n d : ℕ) {P : Poly4 K}
    (hP : P.IsHomogeneous d) :
    eulerDerivLoc H ((invH H) ^ n * toPolyLoc H P) =
      (((d : ℤ) - 6 * (n : ℤ) : ℤ) : K) • ((invH H) ^ n * toPolyLoc H P) := by
  have hpow : eulerDerivLoc H ((invH H) ^ n) = (-((6 * n : ℕ) : K)) • (invH H) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, eulerDerivLoc_invH hH, smul_eq_mul, smul_eq_mul,
          mul_smul_comm, mul_smul_comm, mul_comm (invH H) ((invH H) ^ m), ← add_smul, ← pow_succ]
      congr 1; push_cast; ring
  rw [Derivation.leibniz, hpow, eulerDerivLoc_toPolyLoc_homog hP, smul_eq_mul, smul_eq_mul,
      mul_smul_comm, mul_smul_comm, mul_comm (toPolyLoc H P), ← add_smul]
  congr 1; push_cast; ring

/-- Euler `K`-derivation `E_cub ⟨a₀, a₁, a₂⟩ = ⟨E_H a₀, E_H a₁ + 2 a₁, E_H a₂ + 4 a₂⟩` on `CubicExt (toPolyLoc H H)`. -/
private def eulerDerivCub (hH : H.IsHomogeneous 6) :
    Derivation K (CubicExt (toPolyLoc H H)) (CubicExt (toPolyLoc H H)) where
  toFun x := ⟨eulerDerivLoc H x.p0,
    eulerDerivLoc H x.p1 + (2 : K) • x.p1,
    eulerDerivLoc H x.p2 + (4 : K) • x.p2⟩
  map_add' x y := by
    apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, map_add, smul_add] <;> abel
  map_smul' c x := by
    apply CubicExt.ext <;>
      simp [CubicExt.smul_p0, CubicExt.smul_p1, CubicExt.smul_p2, map_smul, smul_add, smul_comm c]
  map_one_eq_zero' := by
    apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  leibniz' x y := by
    have hH6 : eulerDerivLoc H (toPolyLoc H H) = (6 : K) • toPolyLoc H H :=
      eulerDerivLoc_toPolyLoc_homog hH
    apply CubicExt.ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, CubicExt.mul_p0, CubicExt.add_p0,
        smul_eq_mul, map_add, map_sub, map_neg, Derivation.leibniz, hH6, Algebra.smul_def, map_ofNat]
      ring
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, CubicExt.mul_p1, CubicExt.add_p1,
        smul_eq_mul, map_add, map_sub, map_neg, Derivation.leibniz, hH6, Algebra.smul_def, map_ofNat]
      ring
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, CubicExt.mul_p2, CubicExt.add_p2,
        smul_eq_mul, map_add, map_sub, map_neg, Derivation.leibniz, hH6, Algebra.smul_def, map_ofNat]
      ring

private lemma eulerDerivCub_valToCubicLoc (hH : H.IsHomogeneous 6)
    (z : letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
         ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H H)) :
    eulerDerivCub hH (valToCubicLoc hH z) = 0 := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H)
    ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
  rw [valToCubicLoc_mk]
  obtain ⟨h0, h1, h2⟩ := hx
  apply CubicExt.ext
  · change eulerDerivLoc H ((invH H) ^ n * toPolyLoc H x.p0) = 0
    have h0' : x.p0.IsHomogeneous (6 * n) := by simpa [smul_eq_mul, mul_comm] using h0
    rw [eulerDerivLoc_invH_pow_mul hH n (6 * n) h0']
    simp
  · change eulerDerivLoc H ((invH H) ^ n * toPolyLoc H x.p1) + (2 : K) • ((invH H) ^ n * toPolyLoc H x.p1) = 0
    by_cases hn : 2 ≤ n • 6
    · simp only [hn, ↓reduceIte] at h1
      have h1' : x.p1.IsHomogeneous (6 * n - 2) := by simpa [smul_eq_mul, mul_comm] using h1
      rw [eulerDerivLoc_invH_pow_mul hH n (6 * n - 2) h1', ← add_smul]
      have hzero : (((((6 * n - 2 : ℕ) : ℤ) - 6 * (n : ℤ) : ℤ) : K) + (2 : K)) = 0 := by
        have hle : 2 ≤ 6 * n := by simpa [smul_eq_mul, mul_comm] using hn
        have hz : ((6 * n - 2 : ℕ) : ℤ) - 6 * (n : ℤ) + 2 = 0 := by omega
        exact_mod_cast hz
      rw [hzero, zero_smul]
    · simp only [hn, ↓reduceIte] at h1
      rw [h1, map_zero, mul_zero, map_zero, smul_zero, add_zero]
  · change eulerDerivLoc H ((invH H) ^ n * toPolyLoc H x.p2) + (4 : K) • ((invH H) ^ n * toPolyLoc H x.p2) = 0
    by_cases hn : 4 ≤ n • 6
    · simp only [hn, ↓reduceIte] at h2
      have h2' : x.p2.IsHomogeneous (6 * n - 4) := by simpa [smul_eq_mul, mul_comm] using h2
      rw [eulerDerivLoc_invH_pow_mul hH n (6 * n - 4) h2', ← add_smul]
      have hzero : (((((6 * n - 4 : ℕ) : ℤ) - 6 * (n : ℤ) : ℤ) : K) + (4 : K)) = 0 := by
        have hle : 4 ≤ 6 * n := by simpa [smul_eq_mul, mul_comm] using hn
        have hz : ((6 * n - 4 : ℕ) : ℤ) - 6 * (n : ℤ) + 4 = 0 := by omega
        exact_mod_cast hz
      rw [hzero, zero_smul]
    · simp only [hn, ↓reduceIte] at h2
      rw [h2, map_zero, mul_zero, map_zero, smul_zero, add_zero]

private def koszulApplyE : (l : List (Fin 4)) → (r : ℕ) →
    KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r →
    KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r
  | [], 0, p => eulerCoordS (KaehlerDifferential.D K (Poly4 K) p)
  | [], _ + 1, _ => PUnit.unit
  | _ :: tl, 0, x => koszulApplyE tl 0 x
  | _ :: tl, r' + 1, (x1, x2) => (koszulApplyE tl (r' + 1) x1, koszulApplyE tl r' x2)

private lemma eulerLieS_koszulToExt (l : List (Fin 4)) (r : ℕ)
    (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r) :
    eulerLieS (koszulToExt (K := K) (fun _ => 0) l r x) =
      koszulToExt (K := K) (fun _ => 0) l r (koszulApplyE l r x) +
        (r : K) • koszulToExt (K := K) (fun _ => 0) l r x := by
  induction l generalizing r with
  | nil =>
    cases r with
    | zero =>
      rw [Nat.cast_zero, zero_smul, add_zero]
      exact lieDeriv_algebraMap (eulerCoordS (K := K)) x
    | succ r' =>
      change eulerLieS (0 : DeRhamAlg K (Poly4 K)) = 0 + _ • 0
      simp
  | cons i tl ih =>
    cases r with
    | zero => exact ih 0 x
    | succ r' =>
      rcases x with ⟨x1, x2⟩
      change eulerLieS (koszulToExt (fun _ => 0) tl (r' + 1) x1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x2) =
        (koszulToExt (fun _ => 0) tl (r' + 1) (koszulApplyE tl (r' + 1) x1) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' (koszulApplyE tl r' x2)) +
        ((r' + 1 : ℕ) : K) • (koszulToExt (fun _ => 0) tl (r' + 1) x1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x2)
      have hLi : eulerLieS (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) =
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) := by
        rw [eulerLieS, lieDeriv_apply, polyBasis_apply, deRhamTotalDiff_ι_D, map_zero, zero_add,
            interiorContraction_ι, ← polyBasis_apply, eulerCoordS_polyBasis, deRhamTotalDiff_algebraMap,
            polyBasis_apply]
      rw [map_add, ih (r' + 1) x1, eulerLieS, lieDeriv_mul,
          show lieDeriv (eulerCoordS (K := K)) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) = _ from hLi,
          show lieDeriv (eulerCoordS (K := K)) (koszulToExt (fun _ => 0) tl r' x2) = _ from ih r' x2,
          mul_add, mul_smul_comm, smul_add]
      push_cast
      simp only [add_smul, one_smul]
      abel

/-- If `eulerLieS β.1 = (w : K) • β.1` for a polynomial `q`-form `β`, then `β ∈ polyFormWeight K w q`! -/
private lemma mem_polyFormWeight_of_eulerLieS_eq {w : ℤ} {q : ℕ} {β : deRhamModule K (Poly4 K) q}
    (hL : eulerLieS β.1 = (w : K) • β.1) : β ∈ polyFormWeight K w q := by
  let x := extToKoszul (K := K) (fun _ => 0) allIdx4 q β.1
  have hβ_eq : β.1 = koszulToExt (K := K) (fun _ => 0) allIdx4 q x :=
    (congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).left_inv β)).symm
  let c : K := ((w - (q : ℤ) : ℤ) : K)
  have hsub : (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).symm (koszulApplyE allIdx4 q x) =
      (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).symm ((MvPolynomial.C c : Poly4 K) • x) := by
    rw [map_smul]
    apply Subtype.ext
    change koszulToExt (fun _ => 0) allIdx4 q (koszulApplyE allIdx4 q x) =
      (MvPolynomial.C c : Poly4 K) • koszulToExt (fun _ => 0) allIdx4 q x
    have hsm : (MvPolynomial.C c : Poly4 K) • koszulToExt (fun _ => 0) allIdx4 q x =
        c • koszulToExt (fun _ => 0) allIdx4 q x :=
      algebraMap_smul (Poly4 K) c _
    rw [hsm]
    have h1 := eulerLieS_koszulToExt allIdx4 q x
    rw [← hβ_eq, hL] at h1
    dsimp only [c]
    push_cast
    rw [sub_smul, ← hβ_eq]
    exact eq_sub_of_add_eq h1.symm
  have hx_eq : koszulApplyE allIdx4 q x = (MvPolynomial.C c : Poly4 K) • x :=
    (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).symm.injective hsub
  have hall : ∀ (l : List (Fin 4)) (r : ℕ) (m : ℤ)
      (y : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r),
      koszulApplyE l r y = (MvPolynomial.C (m : K) : Poly4 K) • y →
      koszulAllInHomog (K := K) m (l.map fun _ => (0 : Poly4 K)) r y := by
    intro l
    induction l with
    | nil =>
      intro r m y hy
      cases r with
      | zero =>
        let y' : Poly4 K := y
        change y' ∈ homogSubZ K m
        have hcoeff : ∀ e : Fin 4 →₀ ℕ,
            ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : K) * y'.coeff e = (m : K) * y'.coeff e := fun e => by
          have h1 := congrArg (fun p : Poly4 K => p.coeff e) hy
          change (eulerCoordS (KaehlerDifferential.D K (Poly4 K) y')).coeff e =
            (MvPolynomial.C (m : K) * y').coeff e at h1
          rw [MvPolynomial.coeff_C_mul] at h1
          rw [← h1]
          conv_rhs => rw [y'.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
          conv_lhs => rw [y'.as_sum, MvPolynomial.coeff_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          have hhom : (MvPolynomial.monomial e' (y'.coeff e')).IsHomogeneous (Finsupp.weight (1 : Fin 4 → ℕ) e') := by
            intro d hd
            rw [MvPolynomial.coeff_monomial] at hd
            by_cases h : e' = d
            · subst h; rfl
            · simp [h] at hd
          rw [eulerCoordS_D_homog hhom, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
              smul_eq_mul]
          split_ifs with he
          · subst he; rfl
          · simp
        unfold homogSubZ
        by_cases hm : 0 ≤ m
        · rw [if_pos hm]
          intro e he
          have h2 := hcoeff e
          have hcast : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : K) = (m : K) :=
            mul_right_cancel₀ he h2
          have hint : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : ℤ) = m := by exact_mod_cast hcast
          omega
        · rw [if_neg hm, Submodule.mem_bot]
          ext e
          rw [AddMonoidAlgebra.coeff_zero]
          by_contra he
          have h2 := hcoeff e
          have hcast : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : K) = (m : K) :=
            mul_right_cancel₀ he h2
          have hint : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : ℤ) = m := by exact_mod_cast hcast
          omega
      | succ _ => trivial
    | cons _ tl ih =>
      intro r m y hy
      cases r with
      | zero => exact ih 0 m y hy
      | succ r' =>
        rcases y with ⟨y1, y2⟩
        exact ⟨ih (r' + 1) m y1 (congrArg Prod.fst hy), ih r' m y2 (congrArg Prod.snd hy)⟩
  exact hall allIdx4 q (w - (q : ℤ)) x hx_eq

/-- Every localized `p`-form on `PolyLoc H` clears denominators to `(invH H)^k • β` for some polynomial `p`-form `β`! -/
private lemma exists_clear_denom_polyLoc (p : ℕ) (α : deRhamModule K (PolyLoc H) p) :
    ∃ (k : ℕ) (β : deRhamModule K (Poly4 K) p),
      α.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1 := by
  refine exteriorPower_basis_add_induction (locBasis H) p
    (fun t => ∃ (k : ℕ) (β : deRhamModule K (Poly4 K) p), t = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1)
    ⟨0, 0, by simp⟩
    (fun u v ⟨ku, βu, hu⟩ ⟨kv, βv, hv⟩ => ?_)
    (fun a idx => ?_) α.2
  · refine ⟨ku + kv, H ^ kv • βu + H ^ ku • βv, ?_⟩
    rw [hu, hv, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, map_add,
        Algebra.smul_def (H ^ kv), Algebra.smul_def (H ^ ku), map_mul, map_mul,
        deRhamAlgMap_algebraMap, deRhamAlgMap_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def,
        smul_add, smul_smul, smul_smul, map_pow, map_pow]
    have h1 : (invH H) ^ (ku + kv) * (toPolyLoc H H) ^ kv = (invH H) ^ ku := by
      rw [pow_add, mul_assoc, ← mul_pow, invH_mul_toPolyLoc_H, one_pow, mul_one]
    have h2 : (invH H) ^ (ku + kv) * (toPolyLoc H H) ^ ku = (invH H) ^ kv := by
      rw [pow_add, mul_comm ((invH H) ^ ku), mul_assoc, ← mul_pow, invH_mul_toPolyLoc_H, one_pow, mul_one]
    rw [h1, h2]
  · obtain ⟨⟨P, _, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers H) a
    have ha_eq : a = (invH H) ^ k * toPolyLoc H P := by
      calc a = a * (toPolyLoc H H ^ k * (invH H) ^ k) := by
            rw [← mul_pow, toPolyLoc_H_mul_invH, one_pow, mul_one]
        _ = (a * algebraMap (Poly4 K) (PolyLoc H) (H ^ k)) * (invH H) ^ k := by
            rw [map_pow]; change _ = (a * (toPolyLoc H H) ^ k) * (invH H) ^ k; ring
        _ = (invH H) ^ k * toPolyLoc H P := by
            rw [ha]; change toPolyLoc H P * (invH H) ^ k = _; ring
    refine ⟨k, ⟨P • ExteriorAlgebra.ιMulti (Poly4 K) p (polyBasis (K := K) ∘ idx),
      Submodule.smul_mem _ P (ExteriorAlgebra.ιMulti_range _ p (Set.mem_range_self _))⟩, ?_⟩
    change a • ExteriorAlgebra.ιMulti (PolyLoc H) p (locBasis H ∘ idx) =
      (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (P • ExteriorAlgebra.ιMulti (Poly4 K) p (polyBasis (K := K) ∘ idx))
    rw [ha_eq, Algebra.smul_def P, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ιMulti,
        ← Algebra.smul_def, smul_smul]
    congr 2; funext r; exact (kaehlerMap_toPolyLoc_polyBasis H (idx r)).symm

private def openTHToCubEig (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) →ₗ[K]
    eigenSubmodule (deRhamComplex K (CubicExt (toPolyLoc H H))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) where
  toFun := fun ⟨ω, hω⟩ =>
    let ω' : deRhamModule K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)) p := ω
    ⟨deRhamMap (openTHToCubicLoc hS.isHomog) p ω', (mem_eigenSubmodule_iff _ _ ζ (Int.ofNat p) _).mpr (by
      have h1 : deRhamMap (omegaOpenTHAlg hS ζ hζ) p ω' = ζ • ω' :=
        (mem_eigenSubmodule_iff _ _ ζ (Int.ofNat p) ω).mp hω
      change deRhamMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom p
          (deRhamMap (openTHToCubicLoc hS.isHomog) p ω') =
        ζ • deRhamMap (openTHToCubicLoc hS.isHomog) p ω'
      rw [deRhamMap_square (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (openTHToCubicLoc hS.isHomog)
            (openTHToCubicLoc hS.isHomog) (omegaOpenTHAlg hS ζ hζ) (openTHToCubicLoc_omega hS ζ hζ).symm p ω',
          h1, map_smul])⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def eulerCoordCub (hH : H.IsHomogeneous 6) :
    KaehlerDifferential K (CubicExt (toPolyLoc H H)) →ₗ[CubicExt (toPolyLoc H H)]
      CubicExt (toPolyLoc H H) :=
  (eulerDerivCub hH).liftKaehlerDifferential

private lemma eulerCoordCub_D (hH : H.IsHomogeneous 6) (x : CubicExt (toPolyLoc H H)) :
    eulerCoordCub hH (KaehlerDifferential.D K (CubicExt (toPolyLoc H H)) x) = eulerDerivCub hH x :=
  Derivation.liftKaehlerDifferential_comp_D (eulerDerivCub hH) x

private lemma eulerCoordCub_ofBase (hH : H.IsHomogeneous 6) (a : PolyLoc H) :
    eulerCoordCub hH (kaehlerMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
        (KaehlerDifferential.D K (PolyLoc H) a)) =
      CubicExt.ofBase (K := K) (h := toPolyLoc H H) (eulerDerivLoc H a) := by
  rw [kaehlerMap_D, eulerCoordCub_D]
  apply CubicExt.ext <;> simp [eulerDerivCub, CubicExt.ofBase]

private lemma eulerCoordCub_kaehlerMap_ofBase (hH : H.IsHomogeneous 6)
    (η : KaehlerDifferential K (PolyLoc H)) :
    eulerCoordCub hH (kaehlerMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) η) =
      CubicExt.ofBase (K := K) (h := toPolyLoc H H) (eulerCoordH H η) := by
  conv_lhs => rw [← (locBasis H).sum_repr η]
  conv_rhs => rw [← (locBasis H).sum_repr η]
  simp only [map_sum, map_smul, kaehlerMap_smul, smul_eq_mul, locBasis_apply, eulerCoordCub_ofBase]
  refine Finset.sum_congr rfl fun r _ => by rw [map_mul]; rfl

private lemma eulerContr_cub_ofBase (hH : H.IsHomogeneous 6) (x : DeRhamAlg K (PolyLoc H)) :
    interiorContraction (eulerCoordCub hH) (deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x) =
      deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) (eulerContrH H x) :=
  interiorContraction_deRhamAlgMap_of_eq (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
    (eulerCoordH H) (eulerCoordCub hH) (eulerCoordCub_kaehlerMap_ofBase hH) x

private lemma eulerLie_cub_ofBase (hH : H.IsHomogeneous 6) (x : DeRhamAlg K (PolyLoc H)) :
    lieDeriv (eulerCoordCub hH) (deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x) =
      deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) (eulerLieH H x) :=
  lieDeriv_deRhamAlgMap_of_eq (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
    (eulerCoordH H) (eulerCoordCub hH) (eulerCoordCub_kaehlerMap_ofBase hH) x

private lemma eulerCub_vanish_openTH (hH : H.IsHomogeneous 6)
    (y : DeRhamAlg K (Sec (sT K H hH) (openTH hH))) :
    interiorContraction (eulerCoordCub hH) (deRhamAlgMap (openTHToCubicLoc hH) y) = 0 ∧
      lieDeriv (eulerCoordCub hH) (deRhamAlgMap (openTHToCubicLoc hH) y) = 0 := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  refine interiorContraction_lieDeriv_deRhamAlgMap_zero (openTHToCubicLoc hH) (eulerCoordCub hH) (fun s => ?_) y
  rw [eulerCoordCub_D]
  exact eulerDerivCub_valToCubicLoc hH ((openTHAwayEquiv hH).symm s)

private lemma lieDeriv_smul_eigen {C : Type u} [CommRing C] [Algebra K C]
    (φ : KaehlerDifferential K C →ₗ[C] C) (u : C) (c : K)
    (hu : φ (KaehlerDifferential.D K C u) = c • u) (x : DeRhamAlg K C) :
    lieDeriv φ (u • x) = u • (c • x + lieDeriv φ x) := by
  rw [Algebra.smul_def, lieDeriv_mul, lieDeriv_algebraMap, hu,
      ← Algebra.smul_def, ← Algebra.smul_def, smul_add, smul_assoc, smul_comm u c]

private lemma openTH_raw_eulerContr_zero (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    eulerContrH H ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
      (openTHToCubEig hS ζ hζ p ω)).1 = 0 := by
  let α := (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω)
  have hα_cub : (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 =
      CubicExt.uElem (h := toPolyLoc H H) • (deRhamMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) p α).1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  have hcontr_van : interiorContraction (eulerCoordCub hS.isHomog) (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 = 0 :=
    (eulerCub_vanish_openTH hS.isHomog ω.1.1).1
  cases p with
  | zero => exact interiorContraction_mem_exteriorPower_zero (eulerCoordH H) α.2
  | succ p' =>
    let β : deRhamModule K (PolyLoc H) p' :=
      ⟨eulerContrH H α.1, interiorContraction_mem_exteriorPower (eulerCoordH H) α.2⟩
    have hβ0 : etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p' β = 0 := by
      apply Subtype.ext; apply Subtype.ext
      change CubicExt.uElem (h := toPolyLoc H H) •
          deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) (eulerContrH H α.1) = 0
      rw [← eulerContr_cub_ofBase hS.isHomog, ← map_smul, ← deRhamMap_coe, ← hα_cub, hcontr_van]
    exact congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p').injective
      (hβ0.trans (map_zero _).symm))

private lemma openTH_raw_eulerLie_eq (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    eulerLieH H ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
      (openTHToCubEig hS ζ hζ p ω)).1 =
      (-2 : K) • ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
        (openTHToCubEig hS ζ hζ p ω)).1 := by
  let α := (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω)
  have hα_cub : (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 =
      CubicExt.uElem (h := toPolyLoc H H) • (deRhamMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) p α).1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  have hlie_van : lieDeriv (eulerCoordCub hS.isHomog) (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 = 0 :=
    (eulerCub_vanish_openTH hS.isHomog ω.1.1).2
  have heulerContr0 : eulerContrH H α.1 = 0 := openTH_raw_eulerContr_zero hS ζ hζ p ω
  have hEu : eulerCoordCub hS.isHomog (KaehlerDifferential.D K _ (CubicExt.uElem (h := toPolyLoc H H))) =
      (2 : K) • CubicExt.uElem (h := toPolyLoc H H) := by
    rw [eulerCoordCub_D]; apply CubicExt.ext <;> simp [eulerDerivCub, CubicExt.uElem]
  have hL_eq : CubicExt.uElem (h := toPolyLoc H H) •
      deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) ((2 : K) • α.1 + eulerLieH H α.1) = 0 := by
    rw [map_add, map_smul, ← eulerLie_cub_ofBase hS.isHomog,
        ← lieDeriv_smul_eigen (eulerCoordCub hS.isHomog) (CubicExt.uElem (h := toPolyLoc H H)) (2 : K) hEu,
        ← deRhamMap_coe, ← hα_cub]
    exact hlie_van
  have hmem_L : (2 : K) • α.1 + eulerLieH H α.1 ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H)) := by
    have hL_mem : eulerLieH H α.1 ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H)) := by
      rw [eulerLieH, lieDeriv_apply, show interiorContraction (eulerCoordH H) α.1 = 0 from heulerContr0,
          map_zero, add_zero]
      exact interiorContraction_mem_exteriorPower (eulerCoordH H) (deRhamDiff K (PolyLoc H) p α).2
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ α.2) hL_mem
  have h0 : etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p ⟨(2 : K) • α.1 + eulerLieH H α.1, hmem_L⟩ = 0 :=
    Subtype.ext (Subtype.ext hL_eq)
  have hsum0 : (2 : K) • α.1 + eulerLieH H α.1 = 0 :=
    congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).injective
      (h0.trans (map_zero _).symm))
  rw [eq_neg_of_add_eq_zero_right hsum0, neg_smul]

private lemma openTH_raw_mem_wtNegTwo (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω) ∈
      wtNegTwoSub H hS.isHomog p := by
  let α := (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω)
  have heulerLie : eulerLieH H α.1 = (-2 : K) • α.1 := openTH_raw_eulerLie_eq hS ζ hζ p ω
  obtain ⟨k, β, hβ⟩ := exists_clear_denom_polyLoc p α
  have hL_invH_pow : eulerLieH H ((invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1) =
      (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (eulerLieS β.1 - ((6 * k : ℕ) : K) • β.1) := by
    have hEpow : eulerCoordH H (KaehlerDifferential.D K (PolyLoc H) ((invH H) ^ k)) =
        (-((6 * k : ℕ) : K)) • (invH H) ^ k := by
      change eulerDerivLoc H ((invH H) ^ k) = (-((6 * k : ℕ) : K)) • (invH H) ^ k
      have h1 := eulerDerivLoc_invH_pow_mul hS.isHomog k 0 (MvPolynomial.isHomogeneous_one (Fin 4) K)
      rw [map_one, mul_one] at h1
      refine h1.trans (congrArg (· • (invH H) ^ k) ?_)
      push_cast; ring
    rw [eulerLieH, lieDeriv_smul_eigen (eulerCoordH H) ((invH H) ^ k) (-((6 * k : ℕ) : K)) hEpow]
    change (invH H) ^ k • ((-((6 * k : ℕ) : K)) • deRhamAlgMap (toPolyLoc H) β.1 +
        eulerLieH H (deRhamAlgMap (toPolyLoc H) β.1)) = _
    rw [eulerLieH_deRhamAlgMap, map_sub, map_smul, neg_smul, sub_eq_add_neg, add_comm]
  have hβ_L : eulerLieS β.1 = (((6 * (k : ℤ) - 2 : ℤ) : K)) • β.1 := by
    have h1 : (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (eulerLieS β.1 - ((6 * k : ℕ) : K) • β.1) =
        (invH H) ^ k • deRhamAlgMap (toPolyLoc H) ((-2 : K) • β.1) := by
      rw [← hL_invH_pow, ← hβ, heulerLie, hβ, map_smul, smul_comm ((invH H) ^ k) (-2 : K)]
    have h2 := congrArg ((toPolyLoc H H) ^ k • ·) h1
    rw [smul_smul, smul_smul, ← mul_pow, toPolyLoc_H_mul_invH, one_pow, one_smul, one_smul] at h2
    have h3 := deRhamAlgMap_toPolyLoc_injective H (smoothSextic_ne_zero hS) h2
    have h4 := eq_add_of_sub_eq h3
    rw [h4, ← add_smul]
    congr 1; push_cast; ring
  exact ⟨k, β, mem_polyFormWeight_of_eulerLieS_eq hβ_L, hβ⟩

/-- Forward map `Ω^p(openTH)[ζ] →ₗ[K] eulerSub H hS.isHomog p` induced by `openTHToCubicLoc`! -/
def openZetaToEulerFun (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) →ₗ[K]
      ↥(eulerSub H hS.isHomog p) where
  toFun ω :=
    ⟨⟨(etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω),
      openTH_raw_mem_wtNegTwo hS ζ hζ p ω⟩,
     openTH_raw_eulerContr_zero hS ζ hζ p ω⟩
  map_add' x y := Subtype.ext (Subtype.ext (by
    change (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p (x + y)) =
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p x) +
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p y)
    rw [map_add, map_add]))
  map_smul' c x := Subtype.ext (Subtype.ext (by
    change (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p (c • x)) =
      c • (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p x)
    rw [map_smul, map_smul]))

/-- Forward chain map `Ω•(openTH)[ζ] → eulerTwistedComplex H hS.isHomog`! -/
def openZetaToEulerChain (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    KChainMap
      (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ)
      (eulerTwistedComplex H hS.isHomog) where
  f n := match n with
    | Int.ofNat p => openZetaToEulerFun hS ζ hζ p
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext fun ω => by
        apply Subtype.ext; apply Subtype.ext
        apply (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1)).injective
        let ω' : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
            (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) := ω
        let dω' : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
            (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat (p + 1)) :=
          (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
            (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).d (Int.ofNat p) ω
        have hcomm := LinearMap.congr_fun
          ((etaleTwistedChainMap (K := K) (isUnit_toPolyLoc_H H) ζ hζ).comm (Int.ofNat p))
          (openZetaToEulerFun hS ζ hζ p ω').1.1
        have h1 : etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω').1.1 =
            openTHToCubEig hS ζ hζ p ω' :=
          (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply _
        have h2 : etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1)
              (openZetaToEulerFun hS ζ hζ (p + 1) dω').1.1 =
            openTHToCubEig hS ζ hζ (p + 1) dω' :=
          (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1)).apply_symm_apply _
        apply Subtype.ext
        change ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1))
            (twistedDiff (isUnit_toPolyLoc_H H) p (openZetaToEulerFun hS ζ hζ p ω').1.1)).1 =
          ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1))
            (openZetaToEulerFun hS ζ hζ (p + 1) dω').1.1).1
        have hcomm' : ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1))
            (twistedDiff (isUnit_toPolyLoc_H H) p (openZetaToEulerFun hS ζ hζ p ω').1.1)).1 =
          deRhamDiff K (CubicExt (toPolyLoc H H)) p
            (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω').1.1).1 :=
          congrArg Subtype.val hcomm.symm
        refine hcomm'.trans ?_
        rw [h1, h2]
        exact (deRhamMap_diff (openTHToCubicLoc hS.isHomog) p ω'.1).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (Subtype.ext (by
        change (0 : deRhamModule K (PolyLoc H) 0) = (openZetaToEulerFun hS ζ hζ 0 0).1.1
        rw [map_zero]; rfl))
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- `openZetaToEulerChain` intertwines `sigmaOpenTHAlg` with `sigmaEulerChain`! -/
lemma openZetaToEulerChain_sigma (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hσω : deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1 ∈
      eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    openZetaToEulerFun hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1, hσω⟩ =
      (sigmaEulerChain H hS.isHomog hσH).f (Int.ofNat p) (openZetaToEulerFun hS ζ hζ p ω) := by
  let hσH' : sigmaP3Poly K H = H := by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH
  apply Subtype.ext; apply Subtype.ext
  apply (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).injective
  let x := (openZetaToEulerFun hS ζ hζ p ω).1.1
  have hL : ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p
      (openZetaToEulerFun hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS hσH') p ω.1, hσω⟩).1.1).1 :
        deRhamModule K (CubicExt (toPolyLoc H H)) p).1 =
      deRhamAlgMap (openTHToCubicLoc hS.isHomog) (deRhamAlgMap (sigmaOpenTHAlg hS hσH') ω.1.1) :=
    congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS hσH') p ω.1, hσω⟩))
  have hbase : deRhamAlgMap (openTHToCubicLoc hS.isHomog) ω.1.1 =
      CubicExt.uElem (h := toPolyLoc H H) •
        deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x.1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  apply Subtype.ext; apply Subtype.ext
  refine hL.trans ?_
  refine (deRhamAlgMap_square (openTHToCubicLoc hS.isHomog) (sigmaOpenTHAlg hS hσH')
    (sigmaCubicLoc hσH) (openTHToCubicLoc hS.isHomog) (openTHToCubicLoc_sigma hS hσH) ω.1.1).trans ?_
  refine (congrArg (deRhamAlgMap (sigmaCubicLoc hσH)) hbase).trans ?_
  exact deRhamAlgMap_u_smul_comm (sigmaCubicLoc hσH) (sigmaPolyLoc H hσH).toAlgHom
    (by apply CubicExt.ext <;> simp [sigmaCubicLoc, CubicExt.uElem])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [sigmaCubicLoc, CubicExt.ofBase])
    x.1

private lemma deRhamAlgMap_u_scale_comm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B) (s : B)
    (hu : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB) * CubicExt.ofBase (K := K) (h := hB) s)
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) =
      (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (x : DeRhamAlg K A) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) (s • deRhamAlgMap f x) := by
  rw [deRhamAlgMap_smul_alg, hu,
      deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA)) (CubicExt.ofBase (K := K) (h := hB)) f hcomp x,
      deRhamAlgMap_smul_alg, smul_smul]

private lemma deRhamAlgMap_u_cancel_smul {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B) (t : B)
    (hu : φ (CubicExt.uElem (h := hA)) * CubicExt.ofBase (K := K) (h := hB) t = CubicExt.uElem (h := hB))
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) =
      (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (x : DeRhamAlg K A) (y : DeRhamAlg K B) (hxy : deRhamAlgMap f x = t • y) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) y := by
  rw [deRhamAlgMap_smul_alg,
      deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA)) (CubicExt.ofBase (K := K) (h := hB)) f hcomp x,
      hxy, deRhamAlgMap_smul_alg, smul_smul, hu]

private def cubicExtMapOfEq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (f : A →ₐ[K] B) (hf : f hA = hB) : CubicExt hA →ₐ[K] CubicExt hB where
  toFun x := ⟨f x.p0, f x.p1, f x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2]
  commutes' c := by
    apply CubicExt.ext
    · exact f.commutes c
    · exact map_zero f
    · exact map_zero f
  map_mul' x y := by
    apply CubicExt.ext <;> simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hf]

private lemma ofBaseGraded_mul_eq (P Q R : Poly4 K) (h : P = Q * R) :
    ofBaseGraded K H P = ofBaseGraded K H Q * ofBaseGraded K H R :=
  (congrArg (ofBaseGraded K H) h).trans (map_mul (ofBaseGraded K H) Q R)

private lemma smul_sq_cancel_module {R : Type u} {M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : R} (hab : a * b = 1) {x y : M} (h : a ^ 2 • x = a ^ 2 • y) : x = y := by
  have h2 := congrArg (b ^ 2 • ·) h
  simpa only [smul_smul, ← mul_pow, mul_comm b a, hab, one_pow, one_smul] using h2

private lemma smul_pow_cancel_zero {R : Type u} {M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : R} (hab : a * b = 1) (k : ℕ) {x : M} (h : b ^ k • x = 0) : x = 0 := by
  have h2 := congrArg (a ^ k • ·) h
  simpa only [smul_zero, smul_smul, ← mul_pow, hab, one_pow, one_smul] using h2

private lemma exterior_iota_mul_step {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (ξ x0 : R) (dxi dx0 Y EY : ExteriorAlgebra R M)
    (hsq : dxi * dxi = 0) (hac : dx0 * dxi = -(dxi * dx0)) :
    (dx0 - (x0 * ξ) • dxi) * (Y - (ξ • dxi) * EY) =
      dx0 * Y - (ξ • dxi) * (x0 • Y - dx0 * EY) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc,
    hsq, smul_zero, sub_zero, hac, neg_mul, smul_neg, mul_comm x0 ξ]
  abel

private lemma deRhamMap_algEquiv_injective {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) :
    Function.Injective (deRhamMap e.toAlgHom p) := by
  refine Function.LeftInverse.injective (g := deRhamMap e.symm.toAlgHom p) fun z => ?_
  rw [← LinearMap.comp_apply, ← deRhamMap_comp]
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by
    apply AlgHom.ext; intro a; exact e.symm_apply_apply a
  rw [hid, deRhamMap_id, LinearMap.id_apply]

private lemma deRhamMap_algEquiv_symm_apply {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (z : deRhamModule K A p) :
    deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p z) = z := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp]
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by
    apply AlgHom.ext; intro a; exact e.symm_apply_apply a
  rw [hid, deRhamMap_id, LinearMap.id_apply]

private lemma deRhamAlgMap_comp_apply_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (g : A →ₐ[K] B) (h : A →ₐ[K] C) (heq : f.comp g = h) (x : DeRhamAlg K A) :
    deRhamAlgMap f (deRhamAlgMap g x) = deRhamAlgMap h x := by
  change ((deRhamAlgMap f).comp (deRhamAlgMap g)) x = deRhamAlgMap h x
  rw [← deRhamAlgMap_comp, heq]

private lemma deRhamMap_comp_apply_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (g : A →ₐ[K] B) (h : A →ₐ[K] C) (heq : f.comp g = h) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f p (deRhamMap g p x) = deRhamMap h p x :=
  Subtype.ext (deRhamAlgMap_comp_apply_eq f g h heq x.1)

private lemma etale_twisted_scale_inj {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B} (hhA : IsUnit hA) (hhB : IsUnit hB)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ)
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B) (s t : B)
    (hst : s * t = 1)
    (hu : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB) * CubicExt.ofBase (K := K) (h := hB) (s ^ 2))
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) = (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (hf_inj : Function.Injective (deRhamMap f p))
    (y₁ y₂ : deRhamModule K A p)
    (heq : deRhamMap φ p (etale_twisted_equiv hhA ζ hζ p y₁).1 =
      deRhamMap φ p (etale_twisted_equiv hhA ζ hζ p y₂).1) :
    y₁ = y₂ := by
  have hL : ∀ y : deRhamModule K A p,
      (deRhamMap φ p (etale_twisted_equiv hhA ζ hζ p y).1).1 =
        (etale_twisted_equiv hhB ζ hζ p (s ^ 2 • deRhamMap f p y)).1.1 :=
    fun y => deRhamAlgMap_u_scale_comm φ f (s ^ 2) hu hcomp y.1
  have h1 : s ^ 2 • deRhamMap f p y₁ = s ^ 2 • deRhamMap f p y₂ :=
    (etale_twisted_equiv hhB ζ hζ p).injective (Subtype.ext (Subtype.ext
      ((hL y₁).symm.trans ((congrArg Subtype.val heq).trans (hL y₂)))))
  exact hf_inj (smul_sq_cancel_module hst h1)

private lemma deRhamMap_three_square {A B C D E : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D] [Algebra K E]
    (f1 : C →ₐ[K] D) (f2 : B →ₐ[K] C) (f3 : A →ₐ[K] B)
    (g1 : E →ₐ[K] D) (g2 : A →ₐ[K] E)
    (hsq : f1.comp (f2.comp f3) = g1.comp g2) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f1 p (deRhamMap f2 p (deRhamMap f3 p x)) =
      deRhamMap g1 p (deRhamMap g2 p x) := by
  rw [deRhamMap_comp_apply_eq f2 f3 (f2.comp f3) rfl p x,
      deRhamMap_square f1 (f2.comp f3) g1 g2 hsq p x]

private lemma deRhamMap_four_square {A B C D E F : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E] [CommRing F]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D] [Algebra K E] [Algebra K F]
    (f1 : D →ₐ[K] E) (f2 : C →ₐ[K] D) (f3 : B →ₐ[K] C) (f4 : A →ₐ[K] B)
    (g1 : F →ₐ[K] E) (g2 : A →ₐ[K] F)
    (hsq : f1.comp ((f2.comp f3).comp f4) = g1.comp g2) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f1 p (deRhamMap f2 p (deRhamMap f3 p (deRhamMap f4 p x))) =
      deRhamMap g1 p (deRhamMap g2 p x) := by
  rw [deRhamMap_comp_apply_eq f2 f3 (f2.comp f3) rfl p,
      deRhamMap_comp_apply_eq (f2.comp f3) f4 ((f2.comp f3).comp f4) rfl p x,
      deRhamMap_square f1 ((f2.comp f3).comp f4) g1 g2 hsq p x]

private lemma deRhamAlgMap_hside_chain {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    {hA : A} {hC : C} {hD : D}
    (φ : CubicExt hA →ₐ[K] CubicExt hC) (ψ : CubicExt hC →ₐ[K] CubicExt hD)
    (fAC : A →ₐ[K] C) (fCD : C →ₐ[K] D) (fBD : B →ₐ[K] D) (fBC : B →ₐ[K] C)
    (t : C)
    (hu1 : φ (CubicExt.uElem (h := hA)) * CubicExt.ofBase (K := K) (h := hC) t = CubicExt.uElem (h := hC))
    (hcomp1 : φ.comp (CubicExt.ofBase (K := K) (h := hA)) = (CubicExt.ofBase (K := K) (h := hC)).comp fAC)
    (hu2 : ψ (CubicExt.uElem (h := hC)) = CubicExt.uElem (h := hD))
    (hcomp2 : ψ.comp (CubicExt.ofBase (K := K) (h := hC)) = (CubicExt.ofBase (K := K) (h := hD)).comp fCD)
    (hlr : fCD.comp fBC = fBD)
    (xA : DeRhamAlg K A) (xB : DeRhamAlg K B)
    (hscale : deRhamAlgMap fAC xA = t • deRhamAlgMap fBC xB) :
    deRhamAlgMap ψ (deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) xA)) =
      CubicExt.uElem (h := hD) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hD)) (deRhamAlgMap fBD xB) := by
  rw [deRhamAlgMap_u_cancel_smul φ fAC t hu1 hcomp1 xA (deRhamAlgMap fBC xB) hscale,
      deRhamAlgMap_u_smul_comm ψ fCD hu2 hcomp2,
      deRhamAlgMap_comp_apply_eq fCD fBC fBD hlr]

private lemma eigenIncl_mapH_eigenChainMap {C D : KComplex K}
    (ωC : KChainMap C C) (ωD : KChainMap D D)
    (f : KChainMap C D) (hcomm : ωD.comp f = f.comp ωC) (ζ : K) (n : ℤ)
    (x : (eigenComplex C ωC ζ).H n) :
    (eigenIncl D ωD ζ).mapH n ((eigenChainMap f hcomm ζ).mapH n x) =
      f.mapH n ((eigenIncl C ωC ζ).mapH n x) := by
  have heq : (eigenIncl D ωD ζ).comp (eigenChainMap f hcomm ζ) = f.comp (eigenIncl C ωC ζ) :=
    KChainMap.ext fun _ => LinearMap.ext fun _ => rfl
  have h1 := LinearMap.congr_fun (KChainMap.mapH_comp (eigenIncl D ωD ζ) (eigenChainMap f hcomm ζ) n) x
  have h2 := LinearMap.congr_fun (KChainMap.mapH_comp f (eigenIncl C ωC ζ) n) x
  have h3 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) heq) x
  exact h1.symm.trans (h3.trans h2)

private lemma mapH_comm_of_chain_comm {C D : KComplex K}
    (f : KChainMap C D) (gC : KChainMap C C) (gD : KChainMap D D)
    (heq : f.comp gC = gD.comp f) (n : ℤ) (x : C.H n) :
    f.mapH n (gC.mapH n x) = gD.mapH n (f.mapH n x) := by
  have h1 := LinearMap.congr_fun (KChainMap.mapH_comp f gC n) x
  have h2 := LinearMap.congr_fun (KChainMap.mapH_comp gD f n) x
  have h3 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) heq) x
  exact h1.symm.trans (h3.trans h2)

private lemma deRhamMap_mem_eigenSubmodule {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (ωA : A →ₐ[K] A) (ωB : B →ₐ[K] B)
    (hcomm : f.comp ωA = ωB.comp f) (ζ : K) (p : ℕ)
    (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f p z ∈ eigenSubmodule (deRhamComplex K B) (deRhamComplexMap ωB) ζ (Int.ofNat p) := by
  refine (mem_eigenSubmodule_iff (deRhamComplex K B) (deRhamComplexMap ωB) ζ (Int.ofNat p) _).mpr ?_
  have h1 : deRhamMap ωA p z = ζ • z :=
    (mem_eigenSubmodule_iff (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p) z).mp hz
  change deRhamMap ωB p (deRhamMap f p z) = ζ • deRhamMap f p z
  rw [deRhamMap_square ωB f f ωA hcomm.symm p z, h1, map_smul]

private lemma deRhamMap_comp2_mem_eigenSubmodule {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (f1 : B →ₐ[K] C) (f2 : A →ₐ[K] B) (ωA : A →ₐ[K] A) (ωC : C →ₐ[K] C)
    (hcomm : (f1.comp f2).comp ωA = ωC.comp (f1.comp f2)) (ζ : K) (p : ℕ)
    (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f1 p (deRhamMap f2 p z) ∈
      eigenSubmodule (deRhamComplex K C) (deRhamComplexMap ωC) ζ (Int.ofNat p) := by
  rw [deRhamMap_comp_apply_eq f1 f2 (f1.comp f2) rfl p z]
  exact deRhamMap_mem_eigenSubmodule (f1.comp f2) ωA ωC hcomm ζ p z hz

private lemma deRhamMap_comp3_mem_eigenSubmodule {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f1 : C →ₐ[K] D) (f2 : B →ₐ[K] C) (f3 : A →ₐ[K] B)
    (ωA : A →ₐ[K] A) (ωD : D →ₐ[K] D)
    (hcomm : (f1.comp (f2.comp f3)).comp ωA = ωD.comp (f1.comp (f2.comp f3)))
    (ζ : K) (p : ℕ) (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f1 p (deRhamMap f2 p (deRhamMap f3 p z)) ∈
      eigenSubmodule (deRhamComplex K D) (deRhamComplexMap ωD) ζ (Int.ofNat p) := by
  rw [deRhamMap_comp_apply_eq f2 f3 (f2.comp f3) rfl p z,
      deRhamMap_comp_apply_eq f1 (f2.comp f3) (f1.comp (f2.comp f3)) rfl p z]
  exact deRhamMap_mem_eigenSubmodule (f1.comp (f2.comp f3)) ωA ωD hcomm ζ p z hz

private lemma secPullback_comm_of_hom_comm {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f g : X ⟶ X} (hf : f ≫ sX = sX) (hg : g ≫ sX = sX) (hcomm : f ≫ g = g ≫ f)
    {U : X.Opens} (hfU : U ≤ f ⁻¹ᵁ U) (hgU : U ≤ g ⁻¹ᵁ U) :
    (secPullback hf hfU).comp (secPullback hg hgU) =
      (secPullback hg hgU).comp (secPullback hf hfU) := by
  rw [secPullback_comp hf hg hfU hgU, secPullback_comp hg hf hgU hfU]
  have hcongr : ∀ {g₁ g₂ : X ⟶ X} (heq : g₁ = g₂) (h1 : g₁ ≫ sX = sX) (h2 : g₂ ≫ sX = sX)
      (hu1 : U ≤ g₁ ⁻¹ᵁ U) (hu2 : U ≤ g₂ ⁻¹ᵁ U),
      secPullback h1 hu1 = secPullback h2 hu2 := by
    intro g₁ g₂ heq; subst heq; intro _ _ _ _; rfl
  exact hcongr hcomm _ _ _ _

private lemma secPullback_pow_three_eq_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ X} (hf : f ≫ sX = sX) (hf3 : f ≫ f ≫ f = 𝟙 X)
    {U : X.Opens} (hle : U ≤ f ⁻¹ᵁ U) :
    (secPullback hf hle).comp ((secPullback hf hle).comp (secPullback hf hle)) =
      AlgHom.id K (Sec sX U) := by
  rw [secPullback_comp hf hf hle hle, secPullback_comp hf _ hle _]
  have hcongr : ∀ {g₁ g₂ : X ⟶ X} (hg : g₁ = g₂) (h1 : g₁ ≫ sX = sX) (h2 : g₂ ≫ sX = sX)
      (hu1 : U ≤ g₁ ⁻¹ᵁ U) (hu2 : U ≤ g₂ ⁻¹ᵁ U),
      secPullback h1 hu1 = secPullback h2 hu2 := by
    intro g₁ g₂ hg; subst hg; intro _ _ _ _; rfl
  exact (hcongr hf3 _ (Category.id_comp sX) _ (le_refl U)).trans (secPullback_id U (le_refl U))

private lemma deRhamComplexMap_comm_of_algHom_comm {A : Type u} [CommRing A] [Algebra K A]
    (f g : A →ₐ[K] A) (h : f.comp g = g.comp f) :
    (deRhamComplexMap g).comp (deRhamComplexMap f) =
      (deRhamComplexMap f).comp (deRhamComplexMap g) := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap g p).comp (deRhamMap f p) = (deRhamMap f p).comp (deRhamMap g p)
    rw [← deRhamMap_comp, ← deRhamMap_comp, h]

private lemma deRhamComplexMap_pow_three_eq_id {A : Type u} [CommRing A] [Algebra K A]
    (f : A →ₐ[K] A) (h : f.comp (f.comp f) = AlgHom.id K A) :
    (deRhamComplexMap f).comp ((deRhamComplexMap f).comp (deRhamComplexMap f)) =
      KChainMap.id (deRhamComplex K A) := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap f p).comp ((deRhamMap f p).comp (deRhamMap f p)) = LinearMap.id
    rw [← deRhamMap_comp, ← deRhamMap_comp, h, deRhamMap_id]

private lemma openTH_W_aff (hH : H.IsHomogeneous 6) : IsAffineOpen (openTH hH) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH]
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H H)
    ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) (by omega)

private def openTH_V (hH : H.IsHomogeneous 6) (i : Fin 4) : (CyclicThreefold K H hH).Opens :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))

private lemma openTH_V_aff (hH : H.IsHomogeneous 6) (i : Fin 4) : IsAffineOpen (openTH_V hH i) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))
    ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_of_isHomog K hH))) (by omega)

private lemma openTH_V_le (hH : H.IsHomogeneous 6) (i : Fin 4) : openTH_V hH i ≤ openTH hH := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH]
  exact Proj.basicOpen_mono (cyclicGrading K H) (ofBaseGraded K H H)
    (ofBaseGraded K H (MvPolynomial.X i * H)) ⟨ofBaseGraded K H (MvPolynomial.X i), by rw [← map_mul, mul_comm]⟩

private lemma openTH_V_cov (hH : H.IsHomogeneous 6) : ⨆ i : Fin 4, openTH_V hH i = openTH hH := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply le_antisymm (iSup_le (openTH_V_le hH))
  intro x hx
  have htop : (piTK K H hH).base x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
  have hxi : x ∈ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i)) := by
    rw [← piTK_preimage_basicOpen K H hH Nat.zero_lt_one (MvPolynomial.X i) (mem_P3Grad_X K i)]
    exact hi
  have hmul : openTH_V hH i = Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i)) ⊓ openTH hH := by
    rw [openTH_V, openTH_eq_basicOpen hH, ← Proj.basicOpen_mul, ← map_mul]
  rw [hmul]; exact ⟨hxi, hx⟩

private lemma openTH_hhu (hH : H.IsHomogeneous 6) (i : Fin 4) :
    IsUnit (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) := by
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  let inv : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
    HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
      1 (MvPolynomial.X i ^ 7) (by
        simpa [one_smul] using SetLike.pow_mem_graded 7 (mem_P3Grad_X K i))
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_one]
  dsimp only [hInAway, inv]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, Subtype.coe_mk, pow_one]; ring⟩

private lemma openTH_isUnit_H_away (H : Poly4 K) (i : Fin 4) :
    IsUnit (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) H) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (MvPolynomial.X i * H))
    (MvPolynomial.X i * H)
  rw [map_mul] at hu; exact isUnit_of_mul_isUnit_right hu

private def openTH_locHToXiH (H : Poly4 K) (i : Fin 4) :
    PolyLoc H →ₐ[K] Localization.Away (MvPolynomial.X i * H) where
  toRingHom := IsLocalization.Away.lift H (openTH_isUnit_H_away H i)
  commutes' c := by
    change IsLocalization.Away.lift H (openTH_isUnit_H_away H i)
      (algebraMap (Poly4 K) (PolyLoc H) (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]; rfl

private lemma openTH_locHToXiH_toPolyLoc (H : Poly4 K) (i : Fin 4) (P : Poly4 K) :
    openTH_locHToXiH H i (toPolyLoc H P) = algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) P :=
  IsLocalization.Away.lift_eq H (openTH_isUnit_H_away H i) P

private def openTH_rho (hH : H.IsHomogeneous 6) (i : Fin 4) :
    PolyLoc H →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
  (locAwayXiGToProjSec K i H (mem_P3Grad_of_isHomog K hH)).comp (openTH_locHToXiH H i)

private def openTH_eVi (hH : H.IsHomogeneous 6) (i : Fin 4) :
    CubicExt (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) ≃ₐ[K] Sec (sT K H hH) (openTH_V hH i) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (tkAwayXiGEquivCubicExt K H hH i H (mem_P3Grad_of_isHomog K hH)).trans
    (projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_of_isHomog K hH))) (by omega))

private def openTH_xi (H : Poly4 K) (i : Fin 4) : Localization.Away (MvPolynomial.X i * H) :=
  Localization.mk H (⟨MvPolynomial.X i * H, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * H))

private lemma openTH_xi_mul (H : Poly4 K) (i : Fin 4) :
    openTH_xi H i * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i) = 1 := by
  rw [← Localization.mk_one_eq_algebraMap]
  dsimp only [openTH_xi]
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩

private def openTH_iotaCub (hH : H.IsHomogeneous 6) (i : Fin 4) :
    CubicExt (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) →ₐ[K]
      CubicExt (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) H) where
  toFun x :=
    ⟨projSecToLocAway K (MvPolynomial.X i * H) x.p0,
     (openTH_xi H i) ^ 2 * projSecToLocAway K (MvPolynomial.X i * H) x.p1,
     (openTH_xi H i) ^ 4 * projSecToLocAway K (MvPolynomial.X i * H) x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by
    apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, mul_add]
  commutes' c := by
    apply CubicExt.ext
    · exact (projSecToLocAway K (MvPolynomial.X i * H)).commutes c
    · change (openTH_xi H i) ^ 2 * projSecToLocAway K (MvPolynomial.X i * H) 0 = 0
      rw [map_zero, mul_zero]
    · change (openTH_xi H i) ^ 4 * projSecToLocAway K (MvPolynomial.X i * H) 0 = 0
      rw [map_zero, mul_zero]
  map_mul' x y := by
    have hval_h : projSecToLocAway K (MvPolynomial.X i * H) (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) =
        (openTH_xi H i) ^ 6 * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) H := by
      change (HomogeneousLocalization.Away.mk (P3Grad K)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_of_isHomog K hH)) 6 (H * H ^ 6) _).val = _
      rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap]
      dsimp only [openTH_xi]
      rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, SubmonoidClass.coe_pow, Subtype.coe_mk, mul_pow]; ring⟩
    apply CubicExt.ext <;>
      simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_add, map_sub, map_mul, hval_h] <;> ring

private lemma cubicExt_decomp {A : Type u} [CommRing A] [Algebra K A] {h : A} (x : CubicExt h) :
    x = CubicExt.ofBase (K := K) x.p0 + CubicExt.ofBase (K := K) x.p1 * CubicExt.uElem +
      CubicExt.ofBase (K := K) x.p2 * CubicExt.uElem ^ 2 := by
  apply CubicExt.ext <;> simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
    CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]

private lemma locAway_mk_mul_pow {R : Type u} [CommRing R] (g : R) (N : ℕ)
    (y : R) (k : ℕ) (hk : k ≤ N) (s : Submonoid.powers g) (hs : (s : R) = g ^ k) :
    (Localization.mk y s : Localization.Away g) * algebraMap R (Localization.Away g) g ^ N =
      algebraMap R (Localization.Away g) (y * g ^ (N - k)) := by
  rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, hs]
  have hpow : g ^ k * g ^ (N - k) = g ^ N := by rw [← pow_add, Nat.add_sub_of_le hk]
  calc y * g ^ N = y * (g ^ k * g ^ (N - k)) := by rw [hpow]
    _ = g ^ k * (y * g ^ (N - k)) := by ring

private lemma openTH_hdiag_ring_eq (i : Fin 4) (n : ℕ) (x : CubicExt H) :
    let g := ofBaseGraded K H (MvPolynomial.X i * H)
    ofBaseGraded K H (x.p0 * MvPolynomial.X i ^ n) * g ^ (n + 4 - n) +
      ofBaseGraded K H (x.p1 * MvPolynomial.X i ^ (n + 2)) * (CubicExt.uElem * ofBaseGraded K H (H ^ 2)) *
        g ^ (n + 4 - (n + 2)) +
      ofBaseGraded K H (x.p2 * MvPolynomial.X i ^ (n + 4)) * (CubicExt.uElem * ofBaseGraded K H (H ^ 2)) ^ 2 *
        g ^ (n + 4 - (n + 4)) =
    x * ofBaseGraded K H (MvPolynomial.X i) ^ n * g ^ (n + 4 - n) := by
  intro g
  have hx_decomp : x = ofBaseGraded K H x.p0 + ofBaseGraded K H x.p1 * CubicExt.uElem +
      ofBaseGraded K H x.p2 * CubicExt.uElem ^ 2 := cubicExt_decomp (K := K) x
  have hg_eq : g = ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H H := map_mul _ _ _
  conv_rhs => rw [hx_decomp]
  rw [show n + 4 - n = 4 by omega, show n + 4 - (n + 2) = 2 by omega,
      show n + 4 - (n + 4) = 0 by omega, pow_zero, mul_one, hg_eq]
  simp only [map_mul, map_pow, pow_add]
  have hring : ∀ (R : Type u) [CommRing R] (a0 a1 a2 xi hH' u : R),
      a0 * xi ^ n * (xi * hH') ^ 4 +
        a1 * (xi ^ n * xi ^ 2) * (u * hH' ^ 2) * (xi * hH') ^ 2 +
        a2 * (xi ^ n * xi ^ 4) * (u * hH' ^ 2) ^ 2 =
      (a0 + a1 * u + a2 * u ^ 2) * xi ^ n * (xi * hH') ^ 4 := fun _ _ _ _ _ _ _ _ => by ring
  exact hring (CubicExt H) (ofBaseGraded K H x.p0) (ofBaseGraded K H x.p1) (ofBaseGraded K H x.p2)
    (ofBaseGraded K H (MvPolynomial.X i)) (ofBaseGraded K H H) (CubicExt.uElem (h := H))

private lemma openTH_hdiag_pre (hH : H.IsHomogeneous 6) (i : Fin 4) (n : ℕ) (x : CubicExt H)
    (hx : x ∈ cyclicGrading K H (n • 6)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    let a0 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
      HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p0 * MvPolynomial.X i ^ n) (by
          have h0 : x.p0 ∈ P3Grad K (n • 6) := hx.1
          have h1 := SetLike.mul_mem_graded h0 (SetLike.pow_mem_graded n (mem_P3Grad_X K i))
          have hdeg : n • 6 + n • 1 = n • (1 + 6) := by simp only [smul_eq_mul]; omega
          rwa [hdeg] at h1)
    let a1 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
      HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p1 * MvPolynomial.X i ^ (n + 2)) (by
          by_cases hn : 2 ≤ n • 6
          · have h1 := hx.2.1; simp only [hn, ↓reduceIte] at h1
            have hmul := SetLike.mul_mem_graded h1 (SetLike.pow_mem_graded (n + 2) (mem_P3Grad_X K i))
            have hdeg : n • 6 - 2 + (n + 2) • 1 = n • (1 + 6) := by simp only [smul_eq_mul] at hn ⊢; omega
            rwa [hdeg] at hmul
          · have h1 := hx.2.1; simp only [hn, ↓reduceIte] at h1
            rw [h1, zero_mul]; exact zero_mem _)
    let a2 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
      HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p2 * MvPolynomial.X i ^ (n + 4)) (by
          by_cases hn : 4 ≤ n • 6
          · have h2 := hx.2.2; simp only [hn, ↓reduceIte] at h2
            have hmul := SetLike.mul_mem_graded h2 (SetLike.pow_mem_graded (n + 4) (mem_P3Grad_X K i))
            have hdeg : n • 6 - 4 + (n + 4) • 1 = n • (1 + 6) := by simp only [smul_eq_mul] at hn ⊢; omega
            rwa [hdeg] at hmul
          · have h2 := hx.2.2; simp only [hn, ↓reduceIte] at h2
            rw [h2, zero_mul]; exact zero_mem _)
    tkAwayXiGEquivCubicExt K H hH i H hH6 ⟨a0, a1, a2⟩ =
      projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
        (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) ((ofBaseGraded K H).map_mem hH6) n x hx) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 a0 a1 a2
  apply HomogeneousLocalization.val_injective
  let g := ofBaseGraded K H (MvPolynomial.X i * H)
  have hL0 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (MvPolynomial.X i * H) a0).val =
      Localization.mk (ofBaseGraded K H (x.p0 * MvPolynomial.X i ^ n)) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6) n (x.p0 * MvPolynomial.X i ^ n) _
  have hL1 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (MvPolynomial.X i * H) a1).val =
      Localization.mk (ofBaseGraded K H (x.p1 * MvPolynomial.X i ^ (n + 2))) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6) n (x.p1 * MvPolynomial.X i ^ (n + 2)) _
  have hL2 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (MvPolynomial.X i * H) a2).val =
      Localization.mk (ofBaseGraded K H (x.p2 * MvPolynomial.X i ^ (n + 4))) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6) n (x.p2 * MvPolynomial.X i ^ (n + 4)) _
  have hR : (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
      (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _))
      (HomogeneousLocalization.Away.mk (cyclicGrading K H) ((ofBaseGraded K H).map_mem hH6) n x hx)).val =
      Localization.mk (x * ofBaseGraded K H (MvPolynomial.X i) ^ n) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6)
      ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
      (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) n x hx
  have hLHS : (tkAwayXiGEquivCubicExt K H hH i H hH6 ⟨a0, a1, a2⟩).val =
      (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a0).val +
      (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a1).val * (uInAway K H hH i H hH6).val +
      (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a2).val * (uInAway K H hH i H hH6).val ^ 2 := by
    change (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a1 * uInAway K H hH i H hH6 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a2 * uInAway K H hH i H hH6 ^ 2).val = _
    rw [ProjSecAway.val_add, ProjSecAway.val_add, ProjSecAway.val_mul, ProjSecAway.val_mul, ProjSecAway.val_pow]
  refine hLHS.trans (Eq.trans ?_ hR.symm)
  rw [hL0, hL1, hL2]
  dsimp only [uInAway]
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul]
  have hu : IsUnit (algebraMap (CubicExt H) (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  apply (hu.pow (n + 4)).mul_right_cancel
  rw [add_mul, add_mul,
      locAway_mk_mul_pow g (n + 4) _ n (by omega) _ rfl,
      locAway_mk_mul_pow g (n + 4) _ (n + 2) (by omega) _ (by
        simp only [Submonoid.coe_mul]; change g ^ n * g ^ 2 = g ^ (n + 2); rw [← pow_add]),
      locAway_mk_mul_pow g (n + 4) _ (n + 4) (by omega) _ (by
        simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, ← pow_mul]
        change g ^ n * g ^ 4 = g ^ (n + 4); rw [← pow_add]),
      locAway_mk_mul_pow g (n + 4) _ n (by omega) _ rfl,
      ← map_add, ← map_add]
  exact congrArg (algebraMap (CubicExt H) (Localization.Away g)) (openTH_hdiag_ring_eq i n x)

private lemma openTH_hdiag (hH : H.IsHomogeneous 6) (i : Fin 4) :
    (openTH_iotaCub hH i).comp ((openTH_eVi hH i).symm.toAlgHom.comp (secRes (sT K H hH) (openTH_V_le hH i))) =
      (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)).comp (openTHToCubicLoc hH) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  apply AlgHom.ext; intro s
  obtain ⟨z, rfl⟩ := (openTHAwayEquiv hH).surjective s
  have hres_away : (openTH_eVi hH i).symm (secRes (sT K H hH) (openTH_V_le hH i) (openTHAwayEquiv hH z)) =
      (tkAwayXiGEquivCubicExt K H hH i H hH6).symm
        (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
          (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) z) := by
    have hres := projBasicOpenSecEquiv_res (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6) (by omega)
      ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
      (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _))
      (Proj.basicOpen_mono (cyclicGrading K H) (ofBaseGraded K H H)
        (ofBaseGraded K H (MvPolynomial.X i * H)) ⟨ofBaseGraded K H (MvPolynomial.X i), by rw [← map_mul, mul_comm]⟩) z
    refine (openTH_eVi hH i).symm_apply_eq.mpr ?_
    have hL : secRes (sT K H hH) (openTH_V_le hH i) (openTHAwayEquiv hH z) =
        secRes (sProj (tkZeroEquiv K H))
          (Proj.basicOpen_mono (cyclicGrading K H) (ofBaseGraded K H H)
            (ofBaseGraded K H (MvPolynomial.X i * H)) ⟨ofBaseGraded K H (MvPolynomial.X i), by rw [← map_mul, mul_comm]⟩)
          (projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6) (by omega) z) :=
      congrArg (fun φ => φ (projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6) (by omega) z))
        (secRes_comp (sProj (tkZeroEquiv K H)) (openTH_V_le hH i) (le_of_eq (openTH_eq_basicOpen hH)))
    have hR : openTH_eVi hH i ((tkAwayXiGEquivCubicExt K H hH i H hH6).symm
        (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
          (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) z)) =
        projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)) (by omega)
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
            (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) z) :=
      congrArg (projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)) (by omega))
        ((tkAwayXiGEquivCubicExt K H hH i H hH6).apply_symm_apply _)
    exact hL.trans (hres.trans hR.symm)
  change openTH_iotaCub hH i ((openTH_eVi hH i).symm (secRes (sT K H hH) (openTH_V_le hH i) (openTHAwayEquiv hH z))) =
    cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)
      (valToCubicLoc hH ((openTHAwayEquiv hH).symm (openTHAwayEquiv hH z)))
  rw [hres_away]; erw [AlgEquiv.symm_apply_apply]
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) ((ofBaseGraded K H).map_mem hH6)
  rw [valToCubicLoc_mk, ← openTH_hdiag_pre hH i n x hx, AlgEquiv.symm_apply_apply]
  have hloc_invH : openTH_locHToXiH H i (invH H) =
      Localization.mk (MvPolynomial.X i) (⟨MvPolynomial.X i * H, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * H)) := by
    apply (openTH_isUnit_H_away H i).mul_right_cancel
    rw [← openTH_locHToXiH_toPolyLoc H i H, ← map_mul, invH_mul_toPolyLoc_H, map_one,
        openTH_locHToXiH_toPolyLoc H i H, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Subtype.coe_mk]⟩
  have hcomp_eq : ∀ (r : ℕ) (P : Poly4 K) (hP : P * MvPolynomial.X i ^ (n + r) ∈ P3Grad K (n • (1 + 6))),
      (openTH_xi H i) ^ r * (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (P * MvPolynomial.X i ^ (n + r)) hP).val =
      openTH_locHToXiH H i ((invH H) ^ n * toPolyLoc H P) := fun r P hP => by
    rw [HomogeneousLocalization.Away.val_mk, map_mul, map_pow, hloc_invH, openTH_locHToXiH_toPolyLoc H i P,
        ← Localization.mk_one_eq_algebraMap]
    dsimp only [openTH_xi]
    rw [Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, SubmonoidClass.coe_pow,
      Subtype.coe_mk, mul_pow, pow_add]
    ring
  apply CubicExt.ext
  · change (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p0 * MvPolynomial.X i ^ n) _).val = openTH_locHToXiH H i ((invH H) ^ n * toPolyLoc H x.p0)
    have h0 := hcomp_eq 0 x.p0 (by
      have h := hx.1; have h1 := SetLike.mul_mem_graded h (SetLike.pow_mem_graded n (mem_P3Grad_X K i))
      have hdeg : n • 6 + n • 1 = n • (1 + 6) := by simp only [smul_eq_mul]; omega
      rwa [hdeg] at h1)
    simpa using h0
  · exact hcomp_eq 2 x.p1 _
  · exact hcomp_eq 4 x.p2 _

private lemma openTH_iotaCub_inj (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i : Fin 4) (y₁ y₂ : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H)) p)
    (heq : deRhamMap (openTH_iotaCub hH i) p (etale_twisted_equiv (openTH_hhu hH i) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaCub hH i) p (etale_twisted_equiv (openTH_hhu hH i) ζ hζ p y₂).1) :
    y₁ = y₂ :=
  etale_twisted_scale_inj (openTH_hhu hH i) (openTH_isUnit_H_away H i) ζ hζ p
    (openTH_iotaCub hH i) (projSecToLocAway K (MvPolynomial.X i * H))
    (openTH_xi H i) (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i))
    (openTH_xi_mul H i)
    (by apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.ofBase])
    (deRhamMap_projSecToLocAway_XiG_injective K i H (mem_P3Grad_of_isHomog K hH) p) y₁ y₂ heq

private lemma openTH_iotaCub_u_mul_xi_sq (hH : H.IsHomogeneous 6) (r : Fin 4) :
    openTH_iotaCub hH r CubicExt.uElem *
        CubicExt.ofBase (K := K) (h := algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) H)
          ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2) =
      CubicExt.uElem := by
  apply CubicExt.ext
  · simp [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase, CubicExt.mul_p0]
  · simp only [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase, CubicExt.mul_p1,
      AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_zero, map_one, mul_zero, zero_mul, zero_add, mul_one]
    change (openTH_xi H r) ^ 2 * (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2 - 0 = 1
    rw [sub_zero, ← mul_pow, openTH_xi_mul H r, one_pow]
  · simp [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase, CubicExt.mul_p2]

private lemma locAwayXiGToProjSec_algebraMap (hH : H.IsHomogeneous 6) (i : Fin 4) (P : Poly4 K) :
    locAwayXiGToProjSec K i H (mem_P3Grad_of_isHomog K hH)
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) P) =
      projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) rfl
        ((p3AwayEquivPoly K i).symm (dehomogPoly K i P)) := by
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  let gAlg : Poly4 K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
    ((projAwayMapAlg (p3ZeroEquiv K) hH6 rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom).comp
      (dehomogPoly K i)
  have hu : IsUnit (gAlg.toRingHom (MvPolynomial.X i * H)) := by
    change IsUnit (gAlg (MvPolynomial.X i * H))
    rw [map_mul]
    have hXi : gAlg (MvPolynomial.X i) = 1 := by simp only [gAlg, AlgHom.comp_apply, dehomogPoly_X_self, map_one]
    have hGu : IsUnit (gAlg H) := by
      let f := (projAwayMapAlg (p3ZeroEquiv K) hH6 rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
      letI := f.toRingHom.toAlgebra
      have := isLocalization_away_p3XiG K i H hH6
      exact IsLocalization.Away.algebraMap_isUnit (S := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H))
        (dehomogPoly K i H)
    rw [hXi, one_mul]; exact hGu
  exact IsLocalization.Away.lift_eq (MvPolynomial.X i * H) hu P

private lemma openTH_sigma_X (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    ((projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)) (toPolyLoc H (MvPolynomial.X j)) =
      openTH_xi H i * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X j) := by
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  change (locAwayXiGToProjSec K i H hH6 (openTH_locHToXiH H i (toPolyLoc H (MvPolynomial.X j)))).val = _
  rw [openTH_locHToXiH_toPolyLoc H i (MvPolynomial.X j), locAwayXiGToProjSec_algebraMap hH i (MvPolynomial.X j),
      p3AwayEquivPoly_symm_dehomog K i (MvPolynomial.X j) (mem_P3Grad_X K j),
      ProjSecAway.mk, val_projAwayMapAlg, pow_one, ← Localization.mk_one_eq_algebraMap]
  dsimp only [openTH_xi]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one]; ring⟩

private lemma openTH_sigma_homog (hH : H.IsHomogeneous 6) (i : Fin 4) {d : ℕ} {P : Poly4 K}
    (hP : P.IsHomogeneous d) :
    ((projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)) (toPolyLoc H P) =
      (openTH_xi H i) ^ d * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) P := by
  let Li := Localization.Away (MvPolynomial.X i * H)
  let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
  change σi (toPolyLoc H P) = (openTH_xi H i) ^ d * algebraMap (Poly4 K) Li P
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ j : Fin 4, e j = d := by
    have h0 := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])] at h0
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using h0
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, map_prod]
  have hX : ∀ j : Fin 4, σi (toPolyLoc H (MvPolynomial.X j)) =
      openTH_xi H i * algebraMap (Poly4 K) Li (MvPolynomial.X j) := openTH_sigma_X hH i
  simp_rw [map_pow, hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  have hC : σi (toPolyLoc H (MvPolynomial.C (P.coeff e))) = algebraMap (Poly4 K) Li (MvPolynomial.C (P.coeff e)) := by
    change σi (algebraMap K (PolyLoc H) (P.coeff e)) = algebraMap K Li (P.coeff e)
    exact σi.commutes (P.coeff e)
  rw [hC]; ring

private lemma deRhamAlgMap_scale_ιMulti {L : Type u} [CommRing L] [Algebra K L]
    (f g : Poly4 K →ₐ[K] L) (ξ : L) (i : Fin 4)
    (hdx : ∀ j : Fin 4,
      ExteriorAlgebra.ι L (kaehlerMap f (polyBasis (K := K) j)) =
        ξ • (ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) j)) -
          (g (MvPolynomial.X j) * ξ) • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))))
    (r : ℕ) (idx : Fin r → Fin 4) :
    deRhamAlgMap f (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)) =
      ξ ^ r • (deRhamAlgMap g (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)) -
        (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
          deRhamAlgMap g (eulerContrS (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)))) := by
  induction r with
  | zero =>
    have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ idx) =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) 1 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1, eulerContrS, interiorContraction_algebraMap, map_zero, mul_zero, sub_zero, pow_zero, one_smul,
        map_one, map_one, map_one]
  | succ r' ih =>
    have hsplit : ExteriorAlgebra.ιMulti (Poly4 K) (r' + 1) (polyBasis (K := K) ∘ idx) =
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) *
          ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx) := by
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.prod_cons, Function.comp_apply, Fin.tail]
    rw [hsplit, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, hdx (idx 0),
        ih (Fin.tail idx), pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    let dxi := ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))
    let dx0 := ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) (idx 0)))
    let Y := deRhamAlgMap g (ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx))
    let EY := deRhamAlgMap g (eulerContrS (ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx)))
    have hEsplit : deRhamAlgMap g (eulerContrS (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) *
          ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx))) =
        g (MvPolynomial.X (idx 0)) • Y - dx0 * EY := by
      rw [eulerContrS, interiorContraction_mul, interiorContraction_ι, eulerCoordS_polyBasis,
          deRhamParity_ι, neg_mul, ← Algebra.smul_def, map_add, map_neg, map_mul,
          deRhamAlgMap_smul_alg, deRhamAlgMap_ι, ← sub_eq_add_neg]; rfl
    rw [hEsplit]
    have hac : dx0 * dxi = -(dxi * dx0) := by
      have hsq := ExteriorAlgebra.ι_sq_zero (R := L) (kaehlerMap g (polyBasis (K := K) (idx 0)) + kaehlerMap g (polyBasis (K := K) i))
      rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
      exact eq_neg_of_add_eq_zero_left hsq
    exact exterior_iota_mul_step ξ (g (MvPolynomial.X (idx 0))) dxi dx0 Y EY
      (ExteriorAlgebra.ι_sq_zero _) hac

private lemma deRhamAlgMap_scale_koszul {L : Type u} [CommRing L] [Algebra K L]
    (f g : Poly4 K →ₐ[K] L) (ξ : L) (i : Fin 4)
    (hdx : ∀ j : Fin 4,
      ExteriorAlgebra.ι L (kaehlerMap f (polyBasis (K := K) j)) =
        ξ • (ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) j)) -
          (g (MvPolynomial.X j) * ξ) • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))))
    (l : List (Fin 4)) (r : ℕ)
    (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r)
    (hx : koszulAllInHomog (K := K) 0 (l.map fun _ => (0 : Poly4 K)) r x)
    (m : ℕ) (pre : Fin m → Fin 4) :
    deRhamAlgMap f
        (ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) * koszulToExt (fun _ => 0) l r x) =
      ξ ^ (m + r) • (deRhamAlgMap g
          (ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) * koszulToExt (fun _ => 0) l r x) -
        (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
          deRhamAlgMap g (eulerContrS
            (ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) * koszulToExt (fun _ => 0) l r x))) := by
  induction l generalizing r m with
  | nil =>
    cases r with
    | zero =>
      let x' : Poly4 K := x
      have hx0 : x'.IsHomogeneous 0 := by
        have h1 : x' ∈ homogSubZ K 0 := hx
        unfold homogSubZ at h1
        have h2 : x' ∈ MvPolynomial.homogeneousSubmodule (Fin 4) K 0 := by simpa using h1
        exact h2
      have hxC : x' = MvPolynomial.C (x'.coeff 0) := by
        ext e
        rw [MvPolynomial.coeff_C]
        split_ifs with he
        · subst he; rfl
        · by_contra hne
          have hw := hx0 hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          apply he; ext j
          exact (Finset.sum_eq_zero_iff.mp hw j (Finset.mem_univ j)).symm
      let c := x'.coeff 0
      have hkx : koszulToExt (K := K) (fun _ => 0) [] 0 x =
          algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := by
        change algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x' = _
        rw [hxC]
      have hsm : ∀ z : DeRhamAlg K (Poly4 K),
          z * algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) = c • z := fun z => by
        rw [← Algebra.commutes, ← Algebra.smul_def, show MvPolynomial.C c = algebraMap K (Poly4 K) c from rfl,
            algebraMap_smul]
      rw [hkx, hsm, map_smul, map_smul, LinearMap.map_smul_of_tower, map_smul, mul_smul_comm, ← smul_sub,
          smul_comm (ξ ^ (m + 0)) c, add_zero, deRhamAlgMap_scale_ιMulti f g ξ i hdx m pre]
    | succ _ =>
      have hk0 : koszulToExt (K := K) (fun _ => 0) [] (_ + 1) x = 0 := rfl
      rw [hk0, mul_zero, map_zero, map_zero, map_zero, map_zero, mul_zero, sub_zero, smul_zero]
  | cons a tl ih =>
    cases r with
    | zero => exact ih 0 x hx m pre
    | succ r' =>
      rcases x with ⟨x1, x2⟩
      have hkz : koszulToExt (K := K) (fun _ => 0) (a :: tl) (r' + 1) (x1, x2) =
          koszulToExt (fun _ => 0) tl (r' + 1) x1 +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) * koszulToExt (fun _ => 0) tl r' x2 := rfl
      rw [hkz, mul_add, map_add, map_add, map_add, map_add, mul_add, ih (r' + 1) x1 hx.1 m pre]
      have hsnoc : ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) *
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) =
          ExteriorAlgebra.ιMulti (Poly4 K) (m + 1) (polyBasis (K := K) ∘ Fin.snoc pre a) := by
        simp only [ExteriorAlgebra.ιMulti_apply]
        have hcomp : List.ofFn (fun j : Fin (m + 1) =>
              ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ Fin.snoc pre a) j)) =
            List.ofFn (fun j : Fin m => ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ pre) j)) ++
              [ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)] := by
          refine List.ext_getElem (by simp) fun n h1 h2 => ?_
          simp only [List.length_ofFn] at h1
          by_cases hn : n < m
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hn]), List.getElem_ofFn]
            simp [Function.comp_apply, Fin.snoc, hn]
          · have hnm : n = m := by omega
            subst hnm; rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
            simp [Function.comp_apply, Fin.snoc]
        rw [hcomp, List.prod_append, List.prod_singleton]
      rw [← mul_assoc, hsnoc, ih r' x2 hx.2 (m + 1) (Fin.snoc pre a),
          show m + 1 + r' = m + (r' + 1) by omega, ← smul_add]
      congr 1; abel

private lemma deRhamAlgMap_scale_polyForm {L : Type u} [CommRing L] [Algebra K L]
    (f g : Poly4 K →ₐ[K] L) (ξ : L) (i : Fin 4)
    (hdx : ∀ j : Fin 4,
      ExteriorAlgebra.ι L (kaehlerMap f (polyBasis (K := K) j)) =
        ξ • (ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) j)) -
          (g (MvPolynomial.X j) * ξ) • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))))
    (hhom : ∀ (d : ℕ) (P : Poly4 K), P.IsHomogeneous d → f P = ξ ^ d * g P)
    (p k : ℕ) (β : deRhamModule K (Poly4 K) p) (hβ_wt : β ∈ polyFormWeight K (6 * (k : ℤ) - 2) p) :
    deRhamAlgMap f β.1 =
      ξ ^ (6 * k - 2) • (deRhamAlgMap g β.1 -
        (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
          deRhamAlgMap g (eulerContrS β.1)) := by
  by_cases hk : 6 * (k : ℤ) - 2 < p
  · have h0 : β = 0 := by rw [polyFormWeight_eq_bot_of_lt hk] at hβ_wt; exact hβ_wt
    rw [h0]; simp
  · push Not at hk
    refine polyFormWeight_induction (6 * (k : ℤ) - 2) p
      (fun x => deRhamAlgMap f x =
        ξ ^ (6 * k - 2) • (deRhamAlgMap g x -
          (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
            deRhamAlgMap g (eulerContrS x)))
      (by simp)
      (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, mul_add, hu, hv, ← smul_add]; congr 1; abel)
      (fun P z hP hz_c hz_d => ?_) hβ_wt
    have hP_deg : P.IsHomogeneous ((6 * (k : ℤ) - 2 - p).toNat) := by
      unfold homogSubZ at hP
      have hnn : 0 ≤ 6 * (k : ℤ) - 2 - p := by omega
      have hP' : P ∈ MvPolynomial.homogeneousSubmodule (Fin 4) K (6 * (k : ℤ) - 2 - p).toNat := by
        simpa only [hnn, ↓reduceIte] using hP
      exact hP'
    have hsum_deg : (6 * (k : ℤ) - 2 - p).toNat + p = 6 * k - 2 := by omega
    have hz_scale : deRhamAlgMap f z =
        ξ ^ p • (deRhamAlgMap g z -
          (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
            deRhamAlgMap g (eulerContrS z)) := by
      have hz_eq := congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) p).left_inv ⟨z, hz_d⟩)
      have hkz_c : koszulAllInHomog (K := K) 0 (allIdx4.map fun _ => (0 : Poly4 K)) p
          (extToKoszul (K := K) (fun _ => 0) allIdx4 p z) := by
        have h1mem : (1 : Poly4 K) ∈ homogSubZ K ((p : ℤ) - p) := by
          rw [sub_self]; simp only [homogSubZ, le_refl, ↓reduceIte]
          exact MvPolynomial.isHomogeneous_one (Fin 4) K
        have h1 : (⟨(1 : Poly4 K) • z, Submodule.smul_mem _ _ hz_d⟩ : deRhamModule K (Poly4 K) p) ∈ polyFormWeight K p p :=
          smul_const_mem_polyFormWeight (w := p) (q := p) h1mem hz_c hz_d
        have h2 : koszulAllInHomog (K := K) ((p : ℤ) - p) (allIdx4.map fun _ => (0 : Poly4 K)) p
            (extToKoszul (K := K) (fun _ => 0) allIdx4 p ((1 : Poly4 K) • z)) := h1
        simpa only [sub_self, one_smul] using h2
      have hres := deRhamAlgMap_scale_koszul f g ξ i hdx allIdx4 p
        (extToKoszul (fun _ => 0) allIdx4 p z) hkz_c 0 Fin.elim0
      have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ Fin.elim0) = 1 := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1, one_mul, zero_add] at hres
      change koszulToExt (fun _ => 0) allIdx4 p (extToKoszul (fun _ => 0) allIdx4 p z) = z at hz_eq
      rwa [hz_eq] at hres
    have hcoeff : ξ ^ ((6 * (k : ℤ) - 2 - p).toNat) * g P * ξ ^ p = ξ ^ (6 * k - 2) * g P := by
      rw [mul_right_comm, ← pow_add, hsum_deg]
    have hEsmul : eulerContrS (P • z) = P • eulerContrS z := map_smul (eulerContrS (K := K)) P z
    rw [deRhamAlgMap_smul_alg, hhom _ P hP_deg, hz_scale, smul_smul, hcoeff, mul_smul, smul_sub,
        hEsmul, deRhamAlgMap_smul_alg, deRhamAlgMap_smul_alg, ← mul_smul_comm]

private lemma deRhamAlgMap_rho_scale_step {L : Type u} [CommRing L] [Algebra K L]
    (σi lMap : PolyLoc H →ₐ[K] L) (toL : Poly4 K →ₐ[K] L)
    (hcomp_L : lMap.comp (toPolyLoc H) = toL)
    (xi_val x_val invH_L : L) (hinvH_L : lMap (invH H) = invH_L)
    (hσi_invH : σi (invH H) = x_val ^ 6 * invH_L)
    (hxi_mul : xi_val * x_val = 1)
    (p k : ℕ) (hk : 2 ≤ 6 * k) (β : deRhamModule K (Poly4 K) p)
    (α_val : DeRhamAlg K (PolyLoc H)) (hα : α_val = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1)
    (hscale : deRhamAlgMap (σi.comp (toPolyLoc H)) β.1 = xi_val ^ (6 * k - 2) • deRhamAlgMap toL β.1) :
    deRhamAlgMap σi α_val = x_val ^ 2 • deRhamAlgMap lMap α_val := by
  rw [hα, deRhamAlgMap_smul_alg, deRhamAlgMap_smul_alg, map_pow, map_pow, hσi_invH, hinvH_L,
      mul_pow, ← pow_mul, deRhamAlgMap_comp_apply_eq σi (toPolyLoc H) (σi.comp (toPolyLoc H)) rfl,
      hscale, smul_smul, smul_smul, deRhamAlgMap_comp_apply_eq lMap (toPolyLoc H) toL hcomp_L]
  refine congrArg (· • deRhamAlgMap toL β.1) ?_
  have hpow : x_val ^ (6 * k) * xi_val ^ (6 * k - 2) = x_val ^ 2 := by
    conv_lhs => arg 1; rw [show 6 * k = 2 + (6 * k - 2) by omega, pow_add]
    rw [mul_assoc, ← mul_pow, mul_comm x_val xi_val, hxi_mul, one_pow, mul_one]
  calc x_val ^ (6 * k) * invH_L ^ k * xi_val ^ (6 * k - 2)
      = (x_val ^ (6 * k) * xi_val ^ (6 * k - 2)) * invH_L ^ k := by ring
    _ = x_val ^ 2 * invH_L ^ k := by rw [hpow]

private lemma openTH_sigma_invH (hH : H.IsHomogeneous 6) (i : Fin 4) :
    ((projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)) (invH H) =
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i)) ^ 6 *
        openTH_locHToXiH H i (invH H) := by
  let Li := Localization.Away (MvPolynomial.X i * H)
  let toLi : Poly4 K →ₐ[K] Li := IsScalarTower.toAlgHom K (Poly4 K) Li
  let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
  change σi (invH H) = (toLi (MvPolynomial.X i)) ^ 6 * openTH_locHToXiH H i (invH H)
  have hxi_toLi : openTH_xi H i * toLi (MvPolynomial.X i) = 1 := openTH_xi_mul H i
  apply (openTH_isUnit_H_away H i).mul_right_cancel
  have h1 : σi (invH H) * toLi H = (toLi (MvPolynomial.X i)) ^ 6 := by
    have hH_eq : σi (toPolyLoc H H) = (openTH_xi H i) ^ 6 * toLi H := openTH_sigma_homog hH i hH
    have hxi6 : (toLi (MvPolynomial.X i)) ^ 6 * (openTH_xi H i) ^ 6 = 1 := by
      rw [← mul_pow, mul_comm (toLi (MvPolynomial.X i)), hxi_toLi, one_pow]
    calc σi (invH H) * toLi H
        = σi (invH H) * (((toLi (MvPolynomial.X i)) ^ 6 * (openTH_xi H i) ^ 6) * toLi H) := by
          rw [hxi6, one_mul]
      _ = (toLi (MvPolynomial.X i)) ^ 6 * (σi (invH H) * σi (toPolyLoc H H)) := by rw [hH_eq]; ring
      _ = (toLi (MvPolynomial.X i)) ^ 6 := by rw [← map_mul, invH_mul_toPolyLoc_H, map_one, mul_one]
  have h2 : ((toLi (MvPolynomial.X i)) ^ 6 * openTH_locHToXiH H i (invH H)) * toLi H = (toLi (MvPolynomial.X i)) ^ 6 := by
    have htoLi_H : toLi H = openTH_locHToXiH H i (toPolyLoc H H) := (openTH_locHToXiH_toPolyLoc H i H).symm
    rw [mul_assoc, htoLi_H, ← map_mul, invH_mul_toPolyLoc_H, map_one, mul_one]
  exact h1.trans h2.symm

private lemma openTH_sigma_dx (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    let Li := Localization.Away (MvPolynomial.X i * H)
    let toLi : Poly4 K →ₐ[K] Li := IsScalarTower.toAlgHom K (Poly4 K) Li
    let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
    ExteriorAlgebra.ι Li (kaehlerMap (σi.comp (toPolyLoc H)) (polyBasis (K := K) j)) =
      openTH_xi H i • (ExteriorAlgebra.ι Li (kaehlerMap toLi (polyBasis (K := K) j)) -
        (toLi (MvPolynomial.X j) * openTH_xi H i) •
          ExteriorAlgebra.ι Li (kaehlerMap toLi (polyBasis (K := K) i))) := by
  intro Li toLi σi
  have hxi_toLi : openTH_xi H i * toLi (MvPolynomial.X i) = 1 := openTH_xi_mul H i
  have hD_ξ : KaehlerDifferential.D K Li (openTH_xi H i) =
      -((openTH_xi H i) ^ 2) • KaehlerDifferential.D K Li (toLi (MvPolynomial.X i)) := by
    have h0 := congrArg (KaehlerDifferential.D K Li) hxi_toLi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    have h1 := congrArg (openTH_xi H i • ·) h0
    rw [smul_zero, smul_add, smul_smul, smul_smul, mul_comm (openTH_xi H i), hxi_toLi, one_smul, ← sq] at h1
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h1
  have hX : σi (toPolyLoc H (MvPolynomial.X j)) = openTH_xi H i * toLi (MvPolynomial.X j) :=
    openTH_sigma_X hH i j
  simp only [polyBasis_apply, kaehlerMap_D, AlgHom.comp_apply]
  rw [hX, Derivation.leibniz, hD_ξ,
      neg_smul, smul_neg, map_add, map_neg, map_smul, map_smul, map_smul, smul_sub, smul_smul, smul_smul,
      sub_eq_add_neg]
  have hcoeff : toLi (MvPolynomial.X j) * openTH_xi H i ^ 2 =
      openTH_xi H i * (toLi (MvPolynomial.X j) * openTH_xi H i) := by ring
  rw [hcoeff]

private lemma openTH_rho_scale (hH : H.IsHomogeneous 6) (p : ℕ) (i : Fin 4)
    (α : eulerSub H hH p) :
    deRhamMap (projSecToLocAway K (MvPolynomial.X i * H)) p (deRhamMap (openTH_rho hH i) p α.1.1) =
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i)) ^ 2 •
        deRhamMap (openTH_locHToXiH H i) p α.1.1 := by
  let Li := Localization.Away (MvPolynomial.X i * H)
  let toLi : Poly4 K →ₐ[K] Li := IsScalarTower.toAlgHom K (Poly4 K) Li
  let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
  obtain ⟨k, β, hβ_wt, hβ_eq⟩ := α.1.2
  have hcomp_L : (openTH_locHToXiH H i).comp (toPolyLoc H) = toLi := by
    apply AlgHom.ext; intro P; exact openTH_locHToXiH_toPolyLoc H i P
  have hE0 : deRhamAlgMap toLi (eulerContrS β.1) = 0 := by
    have h1 : deRhamAlgMap (openTH_locHToXiH H i) (eulerContrH H α.1.1) = 0 := by rw [α.2, map_zero]
    rw [hβ_eq, eulerContrH, map_smul, ← eulerContrH, eulerContrH_deRhamAlgMap,
        deRhamAlgMap_smul_alg, map_pow,
        deRhamAlgMap_comp_apply_eq (openTH_locHToXiH H i) (toPolyLoc H) toLi hcomp_L] at h1
    have hmul1 : toLi H * openTH_locHToXiH H i (invH H) = 1 := by
      have htoLi_H : toLi H = openTH_locHToXiH H i (toPolyLoc H H) := (openTH_locHToXiH_toPolyLoc H i H).symm
      rw [htoLi_H, ← map_mul, toPolyLoc_H_mul_invH, map_one]
    exact smul_pow_cancel_zero hmul1 k h1
  have hscale0 := deRhamAlgMap_scale_polyForm (σi.comp (toPolyLoc H)) toLi (openTH_xi H i) i
    (openTH_sigma_dx hH i) (fun _ _ hP => openTH_sigma_homog hH i hP) p k β hβ_wt
  rw [hE0, mul_zero, sub_zero] at hscale0
  apply Subtype.ext
  change deRhamAlgMap (projSecToLocAway K (MvPolynomial.X i * H)) (deRhamAlgMap (openTH_rho hH i) α.1.1) =
    (toLi (MvPolynomial.X i)) ^ 2 • deRhamAlgMap (openTH_locHToXiH H i) α.1.1
  rw [deRhamAlgMap_comp_apply_eq (projSecToLocAway K (MvPolynomial.X i * H)) (openTH_rho hH i) σi rfl]
  by_cases hk0 : k = 0
  · subst hk0
    have hβ0 : β = 0 := by
      rw [polyFormWeight_eq_bot_of_lt (by simp; omega : 6 * ((0 : ℕ) : ℤ) - 2 < p)] at hβ_wt
      exact hβ_wt
    have hα0 : α.1.1.1 = 0 := by rw [hβ_eq, hβ0]; simp
    rw [hα0, map_zero, map_zero, smul_zero]
  · exact deRhamAlgMap_rho_scale_step σi (openTH_locHToXiH H i) toLi hcomp_L
      (openTH_xi H i) (toLi (MvPolynomial.X i)) (openTH_locHToXiH H i (invH H))
      rfl (openTH_sigma_invH hH i) (openTH_xi_mul H i) p k (by omega) β α.1.1.1 hβ_eq hscale0

private lemma tkAwayXiGEquivCubicExt_deckAut' (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ}
    (G : Poly4 K) (hG : G ∈ P3Grad K e) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    awayEquivOfEq (𝒜 := cyclicGrading K H) (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)).symm
      (tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x)) =
    projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
      (omegaGraded_zeroEquiv K H ζ hζ)
      (ofBaseGraded K H (MvPolynomial.X i * G))
      (tkAwayXiGEquivCubicExt K H hH i G hG x) :=
  tkAwayXiGEquivCubicExt_deckAut K H hH i G hG ζ hζ x

private lemma openTH_V_le_preimage_omega (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4) :
    openTH_V hH i ≤ omegaTK K H hH ζ hζ ⁻¹ᵁ openTH_V hH i := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  change Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H)) ≤
    omegaTK K H hH ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))
  rw [omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

private lemma openTH_omega_comm_eVi (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4) :
    (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ) =
      (openTH_eVi hS.isHomog i).toAlgHom.comp ((CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)))) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hS.isHomog
  apply AlgHom.ext; intro s
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * H)
  have hdeg := (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H) hdeg
    ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    (tkAwayXiGEquivCubicExt K H hS.isHomog i H hH6
      (CubicExt.deckAut ζ (zeta_cube hζ) ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s))))
  rw [tkAwayXiGEquivCubicExt_deckAut'] at hcast
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge
    (tkAwayXiGEquivCubicExt K H hS.isHomog i H hH6 ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s)))
  let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))) :=
    openTH_eVi hS.isHomog i ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s))
  let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))) :=
    openTH_eVi hS.isHomog i (CubicExt.deckAut ζ (zeta_cube hζ) ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s)))
  have hle_ω : Proj.basicOpen (cyclicGrading K H) (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X i * H))) ≤
      omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H)) :=
    (Proj.map_preimage_basicOpen _ _ _).ge
  have h2 : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y1 =
      secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y2 :=
    hmap.trans hcast
  have h3 := congrArg (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm))) h2
  have hres_id : (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm))).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
      AlgHom.id K _ := by rw [secRes_comp, secRes_id]
  have hle_V := openTH_V_le_preimage_omega hS.isHomog ζ hζ i
  have hcomp_L : (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm))).comp
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) =
      secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_V :=
    secRes_comp_secPullback _ _ _
  have hstep : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_V
        (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s) = y2 := by
    have := ((congrArg (fun φ => φ y1) hcomp_L).symm.trans h3).trans (congrArg (fun φ => φ y2) hres_id)
    exact (congrArg (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) _) ((openTH_eVi hS.isHomog i).apply_symm_apply _)).symm.trans this
  have hcomm_res : (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ) =
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_V).comp
      (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)) := by
    dsimp only [omegaOpenTHAlg]
    rw [secRes_comp_secPullback, secPullback_comp_secRes]
  exact (congrArg (fun φ => φ s) hcomm_res).trans hstep

private lemma openTH_hdiag_apply (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i : Fin 4)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    let ω' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω.1
    deRhamMap (openTH_iotaCub hS.isHomog i) p
      (deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω')) =
    deRhamMap (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)) p
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 := by
  intro ω'
  have hα : deRhamMap (openTHToCubicLoc hS.isHomog) p ω' =
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 :=
    (congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  exact (deRhamMap_three_square (openTH_iotaCub hS.isHomog i) (openTH_eVi hS.isHomog i).symm.toAlgHom
    (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))
    (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H))
    (openTHToCubicLoc hS.isHomog) (openTH_hdiag hS.isHomog i) p ω').trans
      (congrArg (deRhamMap (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)) p) hα)

private lemma openTH_omega_comm_eVi_symm (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4) :
    ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp
        (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))).comp (omegaOpenTHAlg hS ζ hζ) =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))) := by
  apply AlgHom.ext; intro s
  change (openTH_eVi hS.isHomog i).symm
      (((secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ)) s) = _
  rw [openTH_omega_comm_eVi hS ζ hζ i]
  exact (openTH_eVi hS.isHomog i).symm_apply_apply _

private lemma openTH_res_eq_of_euler_eq (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i : Fin 4)
    (ω₁ ω₂ : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hω : openZetaToEulerFun hS ζ hζ p ω₁ = openZetaToEulerFun hS ζ hζ p ω₂) :
    let ω1' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₁.1
    let ω2' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₂.1
    deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω1' =
      deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω2' := by
  intro ω1' ω2'
  apply deRhamMap_algEquiv_injective (openTH_eVi hS.isHomog i).symm p
  have heig_i : ∀ ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p),
      let ω' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω.1
      deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω') ∈
        eigenSubmodule (deRhamComplex K (CubicExt (hInAway K H hS.isHomog i H (mem_P3Grad_of_isHomog K hS.isHomog))))
          (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) := fun ω =>
    deRhamMap_comp2_mem_eigenSubmodule (openTH_eVi hS.isHomog i).symm.toAlgHom
      (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))
      (omegaOpenTHAlg hS ζ hζ) (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
      (openTH_omega_comm_eVi_symm hS ζ hζ i) ζ p ω.1 ω.2
  obtain ⟨y₁, hy₁⟩ := (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p).surjective ⟨_, heig_i ω₁⟩
  obtain ⟨y₂, hy₂⟩ := (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p).surjective ⟨_, heig_i ω₂⟩
  have hy1' : deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
      (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω1') =
      (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₁).1 := (congrArg Subtype.val hy₁).symm
  have hy2' : deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
      (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω2') =
      (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₂).1 := (congrArg Subtype.val hy₂).symm
  have hdiag_eq : deRhamMap (openTH_iotaCub hS.isHomog i) p
        (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaCub hS.isHomog i) p
        (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₂).1 := by
    have hd1 := openTH_hdiag_apply hS ζ hζ p i ω₁
    rw [hω] at hd1
    exact (congrArg (deRhamMap (openTH_iotaCub hS.isHomog i) p) hy1').symm.trans
      (hd1.trans ((openTH_hdiag_apply hS ζ hζ p i ω₂).symm.trans
        (congrArg (deRhamMap (openTH_iotaCub hS.isHomog i) p) hy2')))
  have hy12 : y₁ = y₂ := openTH_iotaCub_inj hS.isHomog ζ hζ p i y₁ y₂ hdiag_eq
  exact hy1'.trans ((congrArg (fun y => (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y).1) hy12).trans hy2'.symm)

private lemma openZetaToEulerFun_injective (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Injective (openZetaToEulerFun hS ζ hζ p) := by
  intro ω₁ ω₂ hω
  let ω1' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₁.1
  let ω2' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₂.1
  apply Subtype.ext
  change ω1' = ω2'
  apply (cechAugExact_of_affine (sT K H hS.isHomog) (openTH_W_aff hS.isHomog)
    (openTH_V hS.isHomog) (openTH_V_aff hS.isHomog) (openTH_V_cov hS.isHomog) p).inj
  funext α0
  let i := α0 0
  have hα_eq : opensInter (openTH_V hS.isHomog) α0 = openTH_V hS.isHomog i := by
    apply le_antisymm (opensInter_le (openTH_V hS.isHomog) α0 0)
    exact le_iInf fun k => by rw [Fin.eq_zero k]
  have hres_eq := openTH_res_eq_of_euler_eq hS ζ hζ p i ω₁ ω₂ hω
  change deRhamSecRes (sT K H hS.isHomog) _ p ω1' = deRhamSecRes (sT K H hS.isHomog) _ p ω2'
  have hfac : ∀ η : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p,
      deRhamSecRes (sT K H hS.isHomog) (opensInter_le_of_le (fun j => by rw [← openTH_V_cov hS.isHomog]; exact le_iSup _ j) α0) p η =
      deRhamSecRes (sT K H hS.isHomog) (le_of_eq hα_eq) p (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p η) :=
    fun η => (deRhamSecRes_comp_apply (sT K H hS.isHomog) _ _ p η).symm
  rw [hfac ω1', hfac ω2', hres_eq]

private def openTH_omegaLoc (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (i : Fin 4) : deRhamSec (sT K H hH) (openTH_V hH i) p :=
  deRhamMap (openTH_eVi hH i).toAlgHom p
    (etale_twisted_equiv (openTH_hhu hH i) ζ hζ p (deRhamMap (openTH_rho hH i) p α.1.1)).1

private lemma openTH_opensInter_pair (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    opensInter (openTH_V hH) β =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hV : ∀ r : Fin 4, openTH_V hH r =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X r)) ⊓
        Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) := fun r => by
    rw [openTH_V, map_mul, Proj.basicOpen_mul]
  apply le_antisymm
  · rw [map_mul, map_mul, Proj.basicOpen_mul, Proj.basicOpen_mul]
    have h0 := opensInter_le (openTH_V hH) β 0
    have h1 := opensInter_le (openTH_V hH) β 1
    rw [hV] at h0 h1
    exact le_inf (h0.trans inf_le_left) (le_inf (h1.trans inf_le_left) (h0.trans inf_le_right))
  · rw [opensInter]
    refine le_iInf fun k => ?_
    rw [map_mul, map_mul, Proj.basicOpen_mul, Proj.basicOpen_mul, hV]
    fin_cases k
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)

private def openTH_eIJ (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) :
    CubicExt (hInAway K H hH (β 0) (MvPolynomial.X (β 1) * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) (mem_P3Grad_of_isHomog K hH))) ≃ₐ[K]
      Sec (sT K H hH) (opensInter (openTH_V hH) β) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 :=
    SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) (mem_P3Grad_of_isHomog K hH)
  (tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).trans
    ((projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)) (by omega)).trans
      (secEquivOfEq (sT K H hH) (openTH_opensInter_pair hH β).symm))

private lemma openTH_hhuIJ (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    IsUnit (hInAway K H hH i (MvPolynomial.X j * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH))) := by
  have hGij : MvPolynomial.X j * H ∈ P3Grad K 7 :=
    SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH)
  let inv : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H)) :=
    HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij)
      1 (MvPolynomial.X i ^ 7 * MvPolynomial.X j) (by
        have h1 := SetLike.mul_mem_graded (SetLike.pow_mem_graded 7 (mem_P3Grad_X K i)) (mem_P3Grad_X K j)
        simpa [one_smul] using h1)
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_one]
  dsimp only [hInAway, inv]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, Subtype.coe_mk, pow_one]; ring⟩

private def openTH_xiIJ (H : Poly4 K) (i j : Fin 4) :
    Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)) :=
  Localization.mk (MvPolynomial.X j * H)
    (⟨MvPolynomial.X i * (MvPolynomial.X j * H), ⟨1, pow_one _⟩⟩ :
      Submonoid.powers (MvPolynomial.X i * (MvPolynomial.X j * H)))

private lemma openTH_xiIJ_mul (H : Poly4 K) (i j : Fin 4) :
    openTH_xiIJ H i j * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i) = 1 := by
  rw [← Localization.mk_one_eq_algebraMap]; dsimp only [openTH_xiIJ]
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩

private def openTH_iotaIJ (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    CubicExt (hInAway K H hH i (MvPolynomial.X j * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH))) →ₐ[K]
      CubicExt (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) H) where
  toFun x :=
    ⟨projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) x.p0,
     (openTH_xiIJ H i j) ^ 2 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) x.p1,
     (openTH_xiIJ H i j) ^ 4 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by
    apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, mul_add]
  commutes' c := by
    apply CubicExt.ext
    · exact (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H))).commutes c
    · change (openTH_xiIJ H i j) ^ 2 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) 0 = 0
      rw [map_zero, mul_zero]
    · change (openTH_xiIJ H i j) ^ 4 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) 0 = 0
      rw [map_zero, mul_zero]
  map_mul' x y := by
    have hval_h : projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H))
        (hInAway K H hH i (MvPolynomial.X j * H)
          (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH))) =
        (openTH_xiIJ H i j) ^ 6 *
          algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) H := by
      change (HomogeneousLocalization.Away.mk (P3Grad K)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i)
          (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH)))
        6 (H * (MvPolynomial.X j * H) ^ 6) _).val = _
      rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap]
      dsimp only [openTH_xiIJ]
      rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, SubmonoidClass.coe_pow, Subtype.coe_mk, mul_pow]; ring⟩
    apply CubicExt.ext <;>
      simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_add, map_sub, map_mul, hval_h] <;> ring

private lemma openTH_isUnit_H_Lij (H : Poly4 K) (i j : Fin 4) :
    IsUnit (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) H) := by
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i * (MvPolynomial.X j * H))
  rw [map_mul, map_mul] at hu; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)

private def openTH_locHToLij (H : Poly4 K) (i j : Fin 4) :
    PolyLoc H →ₐ[K] Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)) where
  toRingHom := IsLocalization.Away.lift H (openTH_isUnit_H_Lij H i j)
  commutes' c := by
    change IsLocalization.Away.lift H (openTH_isUnit_H_Lij H i j)
      (algebraMap (Poly4 K) (PolyLoc H) (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]; rfl

private lemma openTH_isUnit_XrH_Lij (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    IsUnit (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)))
      (MvPolynomial.X r * H)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i * (MvPolynomial.X j * H))
  have heq := congrArg (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)))) hmul
  rw [heq, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private def openTH_locrToLij (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    Localization.Away (MvPolynomial.X r * H) →ₐ[K]
      Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)) where
  toRingHom := IsLocalization.Away.lift (MvPolynomial.X r * H) (openTH_isUnit_XrH_Lij H i j r q hmul)
  commutes' c := by
    change IsLocalization.Away.lift (MvPolynomial.X r * H) (openTH_isUnit_XrH_Lij H i j r q hmul)
      (algebraMap (Poly4 K) _ (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]; rfl

private lemma openTH_locrToLij_algebraMap (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) (P : Poly4 K) :
    openTH_locrToLij H i j r q hmul (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) P) =
      algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) P :=
  IsLocalization.Away.lift_eq (MvPolynomial.X r * H) (openTH_isUnit_XrH_Lij H i j r q hmul) P

private lemma openTH_hside_sq_base (hH : H.IsHomogeneous 6) (i j r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q)
    (a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X r * H)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    have hGij : MvPolynomial.X j * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K j) hH6
    openTH_iotaIJ hH i j ((tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij).symm
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
        (ofBaseGraded_mul_eq _ _ _ hmul)
        (tkAwayXiGEquivCubicExt K H hH r H hH6 (CubicExt.ofBase (K := K) a)))) =
      cubicExtMapOfEq (openTH_locrToLij H i j r q hmul) (openTH_locrToLij_algebraMap H i j r q hmul H)
        (openTH_iotaCub hH r (CubicExt.ofBase (K := K) a)) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 hGij
  let Lij := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))
  let locrToLij := openTH_locrToLij H i j r q hmul
  have h0 : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
      (ofBaseGraded_mul_eq _ _ _ hmul)
      (tkAwayXiGEquivCubicExt K H hH r H hH6 (CubicExt.ofBase (K := K) a)) =
      tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij
        (CubicExt.ofBase (K := K) (projAwayMapAlg (p3ZeroEquiv K) hq hmul a)) := by
    rw [tkAwayXiGEquivCubicExt_ofBase, tkAwayXiGEquivCubicExt_ofBase]
    obtain ⟨n, P, hP, rfl⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)
    apply HomogeneousLocalization.val_injective
    have h1 : projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X r * H)
        (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6) n P hP) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6))
          n (ofBaseGraded K H P) ((ofBaseGraded K H).map_mem hP) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    have h2 : projAwayMapAlg (p3ZeroEquiv K) hq hmul
        (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6) n P hP) =
        HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij) n (P * q ^ n) (by
          have h1 := SetLike.mul_mem_graded hP (SetLike.pow_mem_graded n hq)
          have hdeg : n • (1 + 6) + n • 1 = n • (1 + 7) := by simp only [smul_eq_mul]; omega
          rwa [hdeg] at h1) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    rw [h1, h2, val_projAwayMapAlg, val_projAwayMapGraded]
    have hnum : ofBaseGraded K H P * ofBaseGraded K H q ^ n = ofBaseGraded K H (P * q ^ n) := by
      rw [map_mul, map_pow]
    exact congrArg (fun num => Localization.mk num _) hnum
  rw [h0, AlgEquiv.symm_apply_apply]
  apply CubicExt.ext
  · change (projAwayMapAlg (p3ZeroEquiv K) hq hmul a).val = locrToLij a.val
    obtain ⟨n, P, hP, rfl⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    apply ((openTH_isUnit_XrH_Lij H i j r q hmul).pow n).mul_right_cancel
    have hlift_r : locrToLij (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) ((MvPolynomial.X r * H) ^ n)) =
        algebraMap (Poly4 K) Lij (MvPolynomial.X r * H) ^ n := by
      dsimp only [locrToLij]
      rw [map_pow, map_pow, openTH_locrToLij_algebraMap H i j r q hmul]
    have hcan : (Localization.mk P (⟨(MvPolynomial.X r * H) ^ n, ⟨n, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X r * H)) : Localization.Away (MvPolynomial.X r * H)) *
        algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) ((MvPolynomial.X r * H) ^ n) =
        algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) P := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
    have hR : locrToLij (Localization.mk P (⟨(MvPolynomial.X r * H) ^ n, ⟨n, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X r * H))) *
        algebraMap (Poly4 K) Lij (MvPolynomial.X r * H) ^ n = algebraMap (Poly4 K) Lij P := by
      rw [← hlift_r, ← map_mul, hcan]
      exact openTH_locrToLij_algebraMap H i j r q hmul P
    refine Eq.trans ?_ hR.symm
    rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap]
    erw [Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, mul_one]; rw [hmul, mul_pow]; ring
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase]
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase]

private lemma tkAwayXiGEquivCubicExt_uElem (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ}
    (G : Poly4 K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    tkAwayXiGEquivCubicExt K H hH i G hG CubicExt.uElem = uInAway K H hH i G hG := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  change projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) 0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) 1 * uInAway K H hH i G hG +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) 0 * uInAway K H hH i G hG ^ 2 = _
  simp

private lemma openTH_hside_sq_u (hH : H.IsHomogeneous 6) (i j r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    have hGij : MvPolynomial.X j * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K j) hH6
    openTH_iotaIJ hH i j ((tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij).symm
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
        (ofBaseGraded_mul_eq _ _ _ hmul)
        (tkAwayXiGEquivCubicExt K H hH r H hH6 CubicExt.uElem))) =
      cubicExtMapOfEq (openTH_locrToLij H i j r q hmul) (openTH_locrToLij_algebraMap H i j r q hmul H)
        (openTH_iotaCub hH r CubicExt.uElem) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 hGij
  let Lij := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))
  let locrToLij := openTH_locrToLij H i j r q hmul
  let ratio : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H)) :=
    HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij)
      2 (MvPolynomial.X i ^ 2 * q ^ 2 * H ^ 2) (by
        have h1 := SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 (mem_P3Grad_X K i))
          (SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 hq) (SetLike.pow_mem_graded 2 hH6))
        simpa [smul_eq_mul, mul_add, add_assoc, mul_assoc] using h1)
  have h0 : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
      (ofBaseGraded_mul_eq _ _ _ hmul)
      (tkAwayXiGEquivCubicExt K H hH r H hH6 CubicExt.uElem) =
      tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij
        (CubicExt.ofBase (K := K) ratio * CubicExt.uElem) := by
    apply HomogeneousLocalization.val_injective
    have hL1 := tkAwayXiGEquivCubicExt_uElem hH r H hH6
    have hR1 : tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij
        (CubicExt.ofBase (K := K) ratio * CubicExt.uElem) =
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio * uInAway K H hH i (MvPolynomial.X j * H) hGij := by
      rw [map_mul (tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij),
          tkAwayXiGEquivCubicExt_ofBase, tkAwayXiGEquivCubicExt_uElem hH i (MvPolynomial.X j * H) hGij]
    have hLv : (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
        (ofBaseGraded_mul_eq _ _ _ hmul) (uInAway K H hH r H hH6)).val =
        Localization.mk (CubicExt.uElem * ofBaseGraded K H (H ^ 2) * ofBaseGraded K H q ^ 2)
          (⟨ofBaseGraded K H (MvPolynomial.X i * (MvPolynomial.X j * H)) ^ 2, ⟨2, rfl⟩⟩ : Submonoid.powers _) :=
      val_projAwayMapAlg (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6))
        ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul) 2 _ _
    have hRv1 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio).val =
        Localization.mk (ofBaseGraded K H (MvPolynomial.X i ^ 2 * q ^ 2 * H ^ 2))
          (⟨ofBaseGraded K H (MvPolynomial.X i * (MvPolynomial.X j * H)) ^ 2, ⟨2, rfl⟩⟩ : Submonoid.powers _) :=
      val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij) 2 _ _
    have hRv : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio * uInAway K H hH i (MvPolynomial.X j * H) hGij).val =
        (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio).val * (uInAway K H hH i (MvPolynomial.X j * H) hGij).val :=
      ProjSecAway.val_mul (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * (MvPolynomial.X j * H))) _ _
    rw [hL1, hR1]
    refine hLv.trans (Eq.trans ?_ hRv.symm)
    rw [hRv1]
    dsimp only [uInAway]
    rw [HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, map_mul, map_pow]
    let xi : CubicExt H := ofBaseGraded K H (MvPolynomial.X i)
    let xj : CubicExt H := ofBaseGraded K H (MvPolynomial.X j)
    let hH' : CubicExt H := ofBaseGraded K H H
    let q' : CubicExt H := ofBaseGraded K H q
    let u : CubicExt H := CubicExt.uElem (h := H)
    change ((xi * (xj * hH')) ^ 2 * (xi * (xj * hH')) ^ 2) * (u * hH' ^ 2 * q' ^ 2) =
      (xi * (xj * hH')) ^ 2 * (xi ^ 2 * q' ^ 2 * hH' ^ 2 * (u * (xj * hH') ^ 2))
    ring
  rw [h0, AlgEquiv.symm_apply_apply]
  apply CubicExt.ext
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase, CubicExt.uElem, CubicExt.mul_p0]
  · simp only [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, CubicExt.mul_p1, CubicExt.ofBase, CubicExt.uElem,
      mul_zero, add_zero, map_one, mul_one, map_pow]
    change (openTH_xiIJ H i j) ^ 2 * (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) (ratio - 0)) =
      (locrToLij (openTH_xi H r)) ^ 2
    rw [sub_zero]
    change (openTH_xiIJ H i j) ^ 2 * ratio.val = (locrToLij (openTH_xi H r)) ^ 2
    have hξr : locrToLij (openTH_xi H r) =
        Localization.mk (H * q) (⟨MvPolynomial.X i * (MvPolynomial.X j * H), ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (MvPolynomial.X i * (MvPolynomial.X j * H))) := by
      apply (openTH_isUnit_XrH_Lij H i j r q hmul).mul_right_cancel
      have hcan : openTH_xi H r * algebraMap (Poly4 K) _ (MvPolynomial.X r * H) = algebraMap (Poly4 K) _ H := by
        rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap]
        dsimp only [openTH_xi]
        rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
      have hL : locrToLij (openTH_xi H r) * algebraMap (Poly4 K) Lij (MvPolynomial.X r * H) =
          algebraMap (Poly4 K) Lij H := by
        rw [← openTH_locrToLij_algebraMap H i j r q hmul (MvPolynomial.X r * H), ← map_mul, hcan]
        exact openTH_locrToLij_algebraMap H i j r q hmul H
      refine hL.trans ?_
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap]
      erw [Localization.mk_mul]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, mul_one]; rw [hmul]; ring
    rw [hξr]; dsimp only [openTH_xiIJ, ratio]
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_pow,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow]
    ring
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase, CubicExt.uElem, CubicExt.mul_p2]

private lemma openTH_eIJ_symm_res_eVi (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r)
    (x : CubicExt (hInAway K H hH r H (mem_P3Grad_of_isHomog K hH))) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    have hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) hH6
    (openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r x)) =
      (tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).symm
        (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
          (tkAwayXiGEquivCubicExt K H hH r H hH6 x)) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 hGij
  have hmono : Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))) ≤
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X r * H)) :=
    Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H q, ofBaseGraded_mul_eq _ _ _ hmul⟩
  have hres := projBasicOpenSecEquiv_res (tkZeroEquiv K H)
    ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)) (by omega)
    ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul) hmono
    (tkAwayXiGEquivCubicExt K H hH r H hH6 x)
  refine (openTH_eIJ hH β).symm_apply_eq.mpr ?_
  have hL : secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))
        (secRes (sProj (tkZeroEquiv K H)) hmono
          (projBasicOpenSecEquiv (tkZeroEquiv K H)
            ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)) (by omega)
            (tkAwayXiGEquivCubicExt K H hH r H hH6 x))) =
      secRes (sT K H hH) hle (openTH_eVi hH r x) :=
    congrArg (fun φ => φ (projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)) (by omega)
      (tkAwayXiGEquivCubicExt K H hH r H hH6 x)))
      (secRes_comp (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β)) hmono)
  have hres' := congrArg (secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))) hres
  have hR : openTH_eIJ hH β ((tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).symm
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
        (tkAwayXiGEquivCubicExt K H hH r H hH6 x))) =
      secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))
        (projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)) (by omega)
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
            (tkAwayXiGEquivCubicExt K H hH r H hH6 x))) :=
    congrArg (fun a => secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))
      (projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)) (by omega) a))
      ((tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).apply_symm_apply _)
  exact hL.symm.trans (hres'.trans hR.symm)

private lemma openTH_hside_sq (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    (openTH_iotaIJ hH (β 0) (β 1)).comp
        (((openTH_eIJ hH β).symm.toAlgHom.comp (secRes (sT K H hH) hle)).comp (openTH_eVi hH r).toAlgHom) =
      (cubicExtMapOfEq (openTH_locrToLij H (β 0) (β 1) r q hmul)
        (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H)).comp (openTH_iotaCub hH r) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  have hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) hH6
  apply AlgHom.ext; intro x
  change openTH_iotaIJ hH (β 0) (β 1) ((openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r x))) =
    cubicExtMapOfEq (openTH_locrToLij H (β 0) (β 1) r q hmul)
      (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H) (openTH_iotaCub hH r x)
  rw [openTH_eIJ_symm_res_eVi hH β r q hq hmul hle x]
  have hx_dec : x = CubicExt.ofBase (K := K) x.p0 + CubicExt.ofBase (K := K) x.p1 * CubicExt.uElem +
      CubicExt.ofBase (K := K) x.p2 * CubicExt.uElem ^ 2 := by
    apply CubicExt.ext <;> simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
      CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  let φL := (openTH_iotaIJ hH (β 0) (β 1)).comp
    ((tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).symm.toAlgHom.comp
      ((projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)).comp
        (tkAwayXiGEquivCubicExt K H hH r H hH6).toAlgHom))
  let φR := (cubicExtMapOfEq (openTH_locrToLij H (β 0) (β 1) r q hmul)
      (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H)).comp (openTH_iotaCub hH r)
  have hbase : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X r * H),
      φL (CubicExt.ofBase (K := K) a) = φR (CubicExt.ofBase (K := K) a) :=
    openTH_hside_sq_base hH (β 0) (β 1) r q hq hmul
  have hu : φL CubicExt.uElem = φR CubicExt.uElem :=
    openTH_hside_sq_u hH (β 0) (β 1) r q hq hmul
  change φL x = φR x
  rw [hx_dec, map_add, map_add, map_mul, map_mul, map_pow, map_add, map_add, map_mul, map_mul, map_pow,
      hbase x.p0, hbase x.p1, hbase x.p2, hu]

private lemma openTH_locrToLij_comp_locHToXiH (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    (openTH_locrToLij H i j r q hmul).comp (openTH_locHToXiH H r) = openTH_locHToLij H i j := by
  let Lij := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))
  let locrToLij := openTH_locrToLij H i j r q hmul
  apply AlgHom.ext; intro a
  obtain ⟨⟨P, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers H) a
  apply ((openTH_isUnit_H_Lij H i j).pow n).mul_right_cancel
  have h1' : locrToLij (openTH_locHToXiH H r (algebraMap (Poly4 K) (PolyLoc H) (H ^ n))) =
      algebraMap (Poly4 K) Lij H ^ n := by
    rw [map_pow, map_pow, map_pow]; congr 1
    change locrToLij (openTH_locHToXiH H r (toPolyLoc H H)) = _
    rw [openTH_locHToXiH_toPolyLoc H r H, openTH_locrToLij_algebraMap H i j r q hmul H]
  have h2' : openTH_locHToLij H i j (algebraMap (Poly4 K) (PolyLoc H) (H ^ n)) =
      algebraMap (Poly4 K) Lij H ^ n := by
    rw [map_pow, map_pow]; congr 1; exact IsLocalization.Away.lift_eq H (openTH_isUnit_H_Lij H i j) H
  change locrToLij (openTH_locHToXiH H r a) * _ = openTH_locHToLij H i j a * _
  conv_lhs => rw [← h1', ← map_mul, ← map_mul, ha]
  conv_rhs => rw [← h2', ← map_mul, ha]
  change locrToLij (openTH_locHToXiH H r (toPolyLoc H P)) =
    IsLocalization.Away.lift H (openTH_isUnit_H_Lij H i j) (algebraMap (Poly4 K) _ P)
  rw [openTH_locHToXiH_toPolyLoc H r P, openTH_locrToLij_algebraMap H i j r q hmul P,
      IsLocalization.Away.lift_eq]

private lemma openTH_hside (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    let Lij := Localization.Away (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))
    deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p
      (deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
        (deRhamSecRes (sT K H hH) hle p (openTH_omegaLoc hH ζ hζ p α r))) =
      ⟨CubicExt.uElem (h := algebraMap (Poly4 K) Lij H) •
        (deRhamMap (CubicExt.ofBase (K := K) (h := algebraMap (Poly4 K) Lij H)) p
          (deRhamMap (openTH_locHToLij H (β 0) (β 1)) p α.1.1)).1,
       Submodule.smul_mem _ _ (deRhamMap _ p _).2⟩ := by
  intro Lij
  let locrToLij := openTH_locrToLij H (β 0) (β 1) r q hmul
  let cMap := cubicExtMapOfEq locrToLij (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H)
  let z : deRhamModule K (CubicExt (hInAway K H hH r H (mem_P3Grad_of_isHomog K hH))) p :=
    (etale_twisted_equiv (openTH_hhu hH r) ζ hζ p (deRhamMap (openTH_rho hH r) p α.1.1)).1
  have h1 : deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p
      (deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
        (deRhamSecRes (sT K H hH) hle p (openTH_omegaLoc hH ζ hζ p α r))) =
      deRhamMap cMap p (deRhamMap (openTH_iotaCub hH r) p z) :=
    deRhamMap_four_square (openTH_iotaIJ hH (β 0) (β 1)) (openTH_eIJ hH β).symm.toAlgHom
      (secRes (sT K H hH) hle) (openTH_eVi hH r).toAlgHom cMap (openTH_iotaCub hH r)
      (openTH_hside_sq hH β r q hq hmul hle) p z
  refine h1.trans (Subtype.ext ?_)
  exact deRhamAlgMap_hside_chain (openTH_iotaCub hH r) cMap
    (projSecToLocAway K (MvPolynomial.X r * H)) locrToLij
    (openTH_locHToLij H (β 0) (β 1)) (openTH_locHToXiH H r)
    ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2)
    (openTH_iotaCub_u_mul_xi_sq hH r)
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.ofBase])
    (by apply CubicExt.ext <;> simp [cMap, cubicExtMapOfEq, CubicExt.uElem])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [cMap, cubicExtMapOfEq, CubicExt.ofBase])
    (openTH_locrToLij_comp_locHToXiH H (β 0) (β 1) r q hmul)
    (deRhamMap (openTH_rho hH r) p α.1.1).1 α.1.1.1
    (congrArg Subtype.val (openTH_rho_scale hH p r α))

private lemma openTH_iotaIJ_inj (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i j : Fin 4)
    (y₁ y₂ : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H))) p)
    (heq : deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₂).1) :
    y₁ = y₂ :=
  etale_twisted_scale_inj (openTH_hhuIJ hH i j) (openTH_isUnit_H_Lij H i j) ζ hζ p
    (openTH_iotaIJ hH i j) (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)))
    (openTH_xiIJ H i j)
    (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i))
    (openTH_xiIJ_mul H i j)
    (by apply CubicExt.ext <;> simp [openTH_iotaIJ, CubicExt.uElem, CubicExt.ofBase,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaIJ, CubicExt.ofBase])
    (deRhamMap_projSecToLocAway_XiG_injective K i (MvPolynomial.X j * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH)) p) y₁ y₂ heq

private lemma openTH_hres_eig_comm_deck (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K) (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    (((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom))).comp
        (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom)) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  have hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) hH6
  apply AlgHom.ext; intro x
  change (openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r (CubicExt.deckAut ζ (zeta_cube hζ) x))) =
    CubicExt.deckAut ζ (zeta_cube hζ) ((openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r x)))
  rw [openTH_eIJ_symm_res_eVi hH β r q hq hmul hle, openTH_eIJ_symm_res_eVi hH β r q hq hmul hle]
  apply (tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).injective
  rw [AlgEquiv.apply_symm_apply]
  have hfix1 := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X r * H)
  have hfix2 := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))
  have hd_eq : ∀ {e : ℕ} (G : Poly4 K) (hG : G ∈ P3Grad K e) (i0 : Fin 4)
      (y : CubicExt (hInAway K H hH i0 G hG)),
      (tkAwayXiGEquivCubicExt K H hH i0 G hG (CubicExt.deckAut ζ (zeta_cube hζ) y)).val =
        HomogeneousLocalization.val ((awayEquivOfEq (𝒜 := cyclicGrading K H)
          (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i0 * G))).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X i0 * G))
            (tkAwayXiGEquivCubicExt K H hH i0 G hG y))) := by
    intro e G hG i0 y
    have h := tkAwayXiGEquivCubicExt_deckAut' hH i0 G hG ζ hζ y
    have hinv : ∀ {a b : CubicExt H} (hab : a = b) (w : HomogeneousLocalization.Away (cyclicGrading K H) b),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm w) = w := by
      intro a b hab; subst hab; intro w; rfl
    have h2 := congrArg (fun u => ((awayEquivOfEq (𝒜 := cyclicGrading K H)
      (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i0 * G))).toRingHom u).val) h
    exact (congrArg HomogeneousLocalization.val
      (hinv (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i0 * G)) _)).symm.trans h2
  apply HomogeneousLocalization.val_injective
  rw [hd_eq (MvPolynomial.X (β 1) * H) hGij (β 0), AlgEquiv.apply_symm_apply]
  have hval_mk : ∀ (u : ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X r * H))),
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix1).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X r * H)) u))).val =
      ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix2).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H)))
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul) u))).val := by
    intro u
    obtain ⟨n, y, hy, rfl⟩ := u.mk_surjective (cyclicGrading K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6))
    have hcast : ∀ {a b : CubicExt H} (hab : a = b) {d : ℕ} (ha : a ∈ cyclicGrading K H d)
        (hb : b ∈ cyclicGrading K H d) (k : ℕ) (w : CubicExt H) (hw : w ∈ cyclicGrading K H (k • d)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) ha k w hw) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) hb k w hw := by
      intro a b hab; subst hab; intro _ _ _ _ _ _; rfl
    have hXrH_mem : ofBaseGraded K H (MvPolynomial.X r * H) ∈ cyclicGrading K H (1 + 6) :=
      (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)
    have hXijH_mem : ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H)) ∈ cyclicGrading K H (1 + 7) :=
      (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)
    have hp1 : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X r * H))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hXrH_mem n y hy) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((omegaGraded K H ζ hζ).map_mem hXrH_mem) n
          (omegaGraded K H ζ hζ y) ((omegaGraded K H ζ hζ).map_mem hy) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    have hyq_mem : y * ofBaseGraded K H q ^ n ∈ cyclicGrading K H (n • (1 + 7)) := by
      have h1 := SetLike.mul_mem_graded hy (SetLike.pow_mem_graded n ((ofBaseGraded K H).map_mem hq))
      have hdeg : n • (1 + 6) + n • 1 = n • (1 + 7) := by simp only [smul_eq_mul]; omega
      rwa [hdeg] at h1
    have ha1 : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hXrH_mem n y hy) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) hXijH_mem n (y * ofBaseGraded K H q ^ n) hyq_mem := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]; rfl
    have hp2 : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H)))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hXijH_mem n (y * ofBaseGraded K H q ^ n) hyq_mem) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((omegaGraded K H ζ hζ).map_mem hXijH_mem) n
          (omegaGraded K H ζ hζ (y * ofBaseGraded K H q ^ n)) ((omegaGraded K H ζ hζ).map_mem hyq_mem) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    rw [hp1, hcast hfix1 ((omegaGraded K H ζ hζ).map_mem hXrH_mem) hXrH_mem,
        val_projAwayMapAlg, ha1, hp2, hcast hfix2 ((omegaGraded K H ζ hζ).map_mem hXijH_mem) hXijH_mem,
        HomogeneousLocalization.Away.val_mk]
    have hnum : omegaGraded K H ζ hζ y * ofBaseGraded K H q ^ n =
        omegaGraded K H ζ hζ (y * ofBaseGraded K H q ^ n) := by
      rw [map_mul, map_pow, omegaGraded_ofBaseGraded]
    exact congrArg (fun num => Localization.mk num _) hnum
  have hlhs_eq : tkAwayXiGEquivCubicExt K H hH r H hH6 (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix1).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X r * H))
          (tkAwayXiGEquivCubicExt K H hH r H hH6 x)) := by
    apply HomogeneousLocalization.val_injective; exact hd_eq H hH6 r x
  rw [hlhs_eq, hval_mk]

private lemma openTH_hres_eig (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
      (deRhamSecRes (sT K H hH) hle p (openTH_omegaLoc hH ζ hζ p α r)) ∈
      eigenSubmodule (deRhamComplex K (CubicExt (hInAway K H hH (β 0) (MvPolynomial.X (β 1) * H)
        (SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) (mem_P3Grad_of_isHomog K hH)))))
        (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) :=
  let z := etale_twisted_equiv (openTH_hhu hH r) ζ hζ p (deRhamMap (openTH_rho hH r) p α.1.1)
  deRhamMap_comp3_mem_eigenSubmodule (openTH_eIJ hH β).symm.toAlgHom (secRes (sT K H hH) hle)
    (openTH_eVi hH r).toAlgHom (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
    (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
    (openTH_hres_eig_comm_deck hH ζ hζ β r q hq hmul hle) ζ p z.1 z.2

private lemma openZetaToEulerFun_glue_cocycle (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) :
    let c0 : cechObj (sT K H hH) (openTH_V hH) p 0 := fun β =>
      deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α (β 0))
    cechDiff (sT K H hH) (openTH_V hH) p 0 c0 = 0 := by
  intro c0
  funext β
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes (sT K H hH) (opensInter_le_face (openTH_V hH) β k) p
    (c0 (β ∘ k.succAbove)) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    add_neg_eq_zero, c0, deRhamSecRes_comp_apply]
  let i := β 0; let j := β 1
  change deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 1) p (openTH_omegaLoc hH ζ hζ p α j) =
    deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α i)
  apply deRhamMap_algEquiv_injective (openTH_eIJ hH β).symm p
  have hmul_j : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X j * H) * MvPolynomial.X i := by ring
  have hmul_i : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X i * H) * MvPolynomial.X j := by ring
  obtain ⟨y₁, hy₁⟩ := (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p).surjective
    ⟨_, openTH_hres_eig hH ζ hζ p α β j (MvPolynomial.X i) (mem_P3Grad_X K i) hmul_j
      (opensInter_le (openTH_V hH) β 1)⟩
  obtain ⟨y₂, hy₂⟩ := (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p).surjective
    ⟨_, openTH_hres_eig hH ζ hζ p α β i (MvPolynomial.X j) (mem_P3Grad_X K j) hmul_i
      (opensInter_le (openTH_V hH) β 0)⟩
  have hy1' : deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
      (deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 1) p (openTH_omegaLoc hH ζ hζ p α j)) =
      (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₁).1 := (congrArg Subtype.val hy₁).symm
  have hy2' : deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
      (deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α i)) =
      (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₂).1 := (congrArg Subtype.val hy₂).symm
  have hside_eq : deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₂).1 :=
    (congrArg (deRhamMap (openTH_iotaIJ hH i j) p) hy1').symm.trans
      ((openTH_hside hH ζ hζ p α β j (MvPolynomial.X i) (mem_P3Grad_X K i) hmul_j
          (opensInter_le (openTH_V hH) β 1)).trans
        ((openTH_hside hH ζ hζ p α β i (MvPolynomial.X j) (mem_P3Grad_X K j) hmul_i
            (opensInter_le (openTH_V hH) β 0)).symm.trans
          (congrArg (deRhamMap (openTH_iotaIJ hH i j) p) hy2')))
  have hy12 : y₁ = y₂ := openTH_iotaIJ_inj hH ζ hζ p i j y₁ y₂ hside_eq
  exact hy1'.trans ((congrArg (fun y => (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y).1) hy12).trans hy2'.symm)

private lemma openZetaToEulerFun_glue_eig (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hS.isHomog p)
    (ω : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p)
    (hω_res : ∀ i : Fin 4, deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω =
      openTH_omegaLoc hS.isHomog ζ hζ p α i) :
    ω ∈ eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) := by
  refine (mem_eigenSubmodule_iff (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
    (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) ω).mpr ?_
  change deRhamMap (omegaOpenTHAlg hS ζ hζ) p ω = ζ • ω
  apply (cechAugExact_of_affine (sT K H hS.isHomog) (openTH_W_aff hS.isHomog)
    (openTH_V hS.isHomog) (openTH_V_aff hS.isHomog) (openTH_V_cov hS.isHomog) p).inj
  funext α0
  let i := α0 0
  have hα_eq : opensInter (openTH_V hS.isHomog) α0 = openTH_V hS.isHomog i := by
    apply le_antisymm (opensInter_le (openTH_V hS.isHomog) α0 0)
    exact le_iInf fun k => by rw [Fin.eq_zero k]
  have hfac : ∀ η : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p,
      deRhamSecRes (sT K H hS.isHomog)
        (opensInter_le_of_le (fun j => by rw [← openTH_V_cov hS.isHomog]; exact le_iSup _ j) α0) p η =
      deRhamSecRes (sT K H hS.isHomog) (le_of_eq hα_eq) p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p η) :=
    fun η => (deRhamSecRes_comp_apply (sT K H hS.isHomog) _ _ p η).symm
  change deRhamSecRes (sT K H hS.isHomog) _ p (deRhamMap (omegaOpenTHAlg hS ζ hζ) p ω) =
    deRhamSecRes (sT K H hS.isHomog) _ p (ζ • ω)
  rw [hfac, hfac, map_smul, hω_res i]
  congr 1
  let z := etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p (deRhamMap (openTH_rho hS.isHomog i) p α.1.1)
  let z1 : deRhamModule K (CubicExt (hInAway K H hS.isHomog i H (mem_P3Grad_of_isHomog K hS.isHomog))) p := z.1
  have hevi_res : deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
      (deRhamMap (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)) p ω) = z1 := by
    change deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
      (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω) = _
    rw [hω_res i]
    exact deRhamMap_algEquiv_symm_apply (openTH_eVi hS.isHomog i) p z1
  have h1 : deRhamMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom p z1 = ζ • z1 :=
    (mem_eigenSubmodule_iff _ _ ζ (Int.ofNat p) z.1).mp z.2
  change deRhamMap (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)) p
      (deRhamMap (omegaOpenTHAlg hS ζ hζ) p ω) = ζ • deRhamMap (openTH_eVi hS.isHomog i).toAlgHom p z1
  rw [deRhamMap_square (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)) (omegaOpenTHAlg hS ζ hζ)
        (openTH_eVi hS.isHomog i).toAlgHom _ (openTH_omega_comm_eVi hS ζ hζ i) p ω,
      ← deRhamMap_comp_apply_eq (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom _ _ rfl p ω,
      ← deRhamMap_comp_apply_eq (openTH_eVi hS.isHomog i).symm.toAlgHom
        (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)) _ rfl p ω,
      hevi_res, h1, map_smul]

private lemma openTH_locHToXiH0_inj (hS : SmoothSextic K H) (p : ℕ) :
    Function.Injective (deRhamMap (openTH_locHToXiH H 0) p) := by
  have hH_ne : H ≠ 0 := smoothSextic_ne_zero hS
  have hring_inj : Function.Injective (openTH_locHToXiH H 0) := by
    intro x y hxy
    obtain ⟨⟨a, _, m, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers H) x
    obtain ⟨⟨b, _, n, rfl⟩, hy⟩ := IsLocalization.surj (Submonoid.powers H) y
    change x * toPolyLoc H (H ^ m) = toPolyLoc H a at hx
    change y * toPolyLoc H (H ^ n) = toPolyLoc H b at hy
    have hmul : openTH_locHToXiH H 0 (x * toPolyLoc H (H ^ (m + n))) =
        openTH_locHToXiH H 0 (y * toPolyLoc H (H ^ (m + n))) := by rw [map_mul, map_mul, hxy]
    have h1 : x * toPolyLoc H (H ^ (m + n)) = toPolyLoc H (a * H ^ n) := by
      rw [pow_add, map_mul, ← mul_assoc, hx, map_mul]
    have h2 : y * toPolyLoc H (H ^ (m + n)) = toPolyLoc H (b * H ^ m) := by
      rw [pow_add, mul_comm (H ^ m), map_mul, ← mul_assoc, hy, map_mul]
    rw [h1, h2, openTH_locHToXiH_toPolyLoc H 0, openTH_locHToXiH_toPolyLoc H 0] at hmul
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq
      (M := Submonoid.powers (MvPolynomial.X (0 : Fin 4) * H)) hmul
    have hne : (MvPolynomial.X (0 : Fin 4) * H) ^ k ≠ 0 :=
      pow_ne_zero k (mul_ne_zero (MvPolynomial.X_ne_zero 0) hH_ne)
    have hab : a * H ^ n = b * H ^ m := mul_left_cancel₀ hne hk
    have hu : IsUnit (toPolyLoc H (H ^ (m + n))) := by
      rw [map_pow]; exact (isUnit_toPolyLoc_H H).pow (m + n)
    exact hu.mul_right_cancel (h1.trans ((congrArg (toPolyLoc H) hab).trans h2.symm))
  let b0 : Module.Basis (Fin 4) (Localization.Away (MvPolynomial.X (0 : Fin 4) * H))
      (KaehlerDifferential K (Localization.Away (MvPolynomial.X (0 : Fin 4) * H))) :=
    ((polyBasis (K := K)).baseChange _).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Poly4 K) _)
  have hb0 : ∀ r : Fin 4, kaehlerMap (openTH_locHToXiH H 0) (locBasis H r) = b0 r := fun r => by
    rw [locBasis_apply, kaehlerMap_D, openTH_locHToXiH_toPolyLoc H 0]
    change _ = (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Poly4 K) _)
      (((polyBasis (K := K)).baseChange _) r)
    rw [Module.Basis.baseChange_apply, polyBasis_apply,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  intro u v huv
  exact Subtype.ext (deRhamAlgMap_injective_of_basis (locBasis H) b0 (openTH_locHToXiH H 0) hring_inj hb0
    (congrArg Subtype.val huv))

private lemma openZetaToEulerFun_glue_apply (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hS.isHomog p)
    (ω : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p)
    (hω_eig : ω ∈ eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hω_res0 : deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0) p ω =
      openTH_omegaLoc hS.isHomog ζ hζ p α 0) :
    openZetaToEulerFun hS ζ hζ p ⟨ω, hω_eig⟩ = α := by
  apply Subtype.ext; apply Subtype.ext
  apply openTH_locHToXiH0_inj hS p
  apply (etale_twisted_equiv (openTH_isUnit_H_away H 0) ζ hζ p).injective
  apply Subtype.ext; apply Subtype.ext
  let x := (openZetaToEulerFun hS ζ hζ p ⟨ω, hω_eig⟩).1.1
  let cMap0 := cubicExtMapOfEq (openTH_locHToXiH H 0) (openTH_locHToXiH_toPolyLoc H 0 H)
  have h0 : deRhamAlgMap (openTHToCubicLoc hS.isHomog) ω.1 =
      CubicExt.uElem (h := toPolyLoc H H) •
        deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x.1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ⟨ω, hω_eig⟩))).symm
  have hL : (etale_twisted_equiv (openTH_isUnit_H_away H 0) ζ hζ p (deRhamMap (openTH_locHToXiH H 0) p x)).1.1 =
      deRhamAlgMap cMap0 (deRhamAlgMap (openTHToCubicLoc hS.isHomog) ω.1) := by
    rw [h0]
    exact (deRhamAlgMap_u_smul_comm cMap0 (openTH_locHToXiH H 0)
      (by apply CubicExt.ext <;> simp [cMap0, cubicExtMapOfEq, CubicExt.uElem])
      (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [cMap0, cubicExtMapOfEq, CubicExt.ofBase]) x.1).symm
  have hsq := (deRhamAlgMap_square (openTH_iotaCub hS.isHomog 0)
    ((openTH_eVi hS.isHomog 0).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0)))
    cMap0 (openTHToCubicLoc hS.isHomog)
    (openTH_hdiag hS.isHomog 0) ω.1).symm
  have hres0' : deRhamAlgMap ((openTH_eVi hS.isHomog 0).symm.toAlgHom.comp
      (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0))) ω.1 =
      (etale_twisted_equiv (openTH_hhu hS.isHomog 0) ζ hζ p (deRhamMap (openTH_rho hS.isHomog 0) p α.1.1)).1.1 := by
    rw [← deRhamAlgMap_comp_apply_eq (openTH_eVi hS.isHomog 0).symm.toAlgHom
          (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0)) _ rfl ω.1]
    change (deRhamMap (openTH_eVi hS.isHomog 0).symm.toAlgHom p
      (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0) p ω)).1 = _
    rw [hω_res0]
    exact congrArg Subtype.val (deRhamMap_algEquiv_symm_apply (openTH_eVi hS.isHomog 0) p _)
  refine hL.trans (hsq.trans ((congrArg (deRhamAlgMap (openTH_iotaCub hS.isHomog 0)) hres0').trans ?_))
  exact deRhamAlgMap_u_cancel_smul (openTH_iotaCub hS.isHomog 0) (projSecToLocAway K (MvPolynomial.X 0 * H))
    ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X (0 : Fin 4) * H)) (MvPolynomial.X 0)) ^ 2)
    (openTH_iotaCub_u_mul_xi_sq hS.isHomog 0)
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.ofBase])
    (deRhamMap (openTH_rho hS.isHomog 0) p α.1.1).1 (deRhamAlgMap (openTH_locHToXiH H 0) α.1.1.1)
    (congrArg Subtype.val (openTH_rho_scale hS.isHomog p 0 α))

/-- **Bijectivity of `openZetaToEulerFun hS ζ hζ p` for EVERY `p : ℕ`**, proved via the 4-open
affine cover `{D_+(ofBase (X_i * H))}_{i=0}^3` of `openTH`! -/
theorem openZetaToEulerFun_bijective (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Bijective (openZetaToEulerFun hS ζ hζ p) := by
  refine ⟨openZetaToEulerFun_injective hS ζ hζ p, fun α => ?_⟩
  let c0 : cechObj (sT K H hS.isHomog) (openTH_V hS.isHomog) p 0 := fun β =>
    deRhamSecRes (sT K H hS.isHomog) (opensInter_le (openTH_V hS.isHomog) β 0) p
      (openTH_omegaLoc hS.isHomog ζ hζ p α (β 0))
  obtain ⟨ω, hω_spec⟩ := (cechAugExact_of_affine (sT K H hS.isHomog) (openTH_W_aff hS.isHomog)
    (openTH_V hS.isHomog) (openTH_V_aff hS.isHomog) (openTH_V_cov hS.isHomog) p).exact0 c0
    (openZetaToEulerFun_glue_cocycle hS.isHomog ζ hζ p α)
  have hω_res : ∀ i : Fin 4, deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω =
      openTH_omegaLoc hS.isHomog ζ hζ p α i := fun i => by
    have h0 := congrFun hω_spec (fun _ : Fin 1 => i)
    change deRhamSecRes (sT K H hS.isHomog)
        (opensInter_le_of_le (fun j => by rw [← openTH_V_cov hS.isHomog]; exact le_iSup _ j) (fun _ : Fin 1 => i)) p ω =
      c0 (fun _ : Fin 1 => i) at h0
    have hopen : opensInter (openTH_V hS.isHomog) (fun _ : Fin 1 => i) = openTH_V hS.isHomog i := by
      apply le_antisymm (opensInter_le (openTH_V hS.isHomog) _ 0); exact le_iInf fun _ => le_refl _
    have h1 := congrArg (deRhamSecRes (sT K H hS.isHomog) (le_of_eq hopen.symm) p) h0
    dsimp only [c0] at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id] at h1
    exact h1
  have hω_eig := openZetaToEulerFun_glue_eig hS ζ hζ p α ω hω_res
  exact ⟨⟨ω, hω_eig⟩, openZetaToEulerFun_glue_apply hS ζ hζ p α ω hω_eig (hω_res 0)⟩

private lemma isQuasiIso_of_bijective {C D : KComplex K} (f : KChainMap C D)
    (hf : ∀ n : ℤ, Function.Bijective (f.f n)) : f.IsQuasiIso := by
  let e : ∀ n : ℤ, C.obj n ≃ₗ[K] D.obj n := fun n => LinearEquiv.ofBijective (f.f n) (hf n)
  let g : KChainMap D C :=
    { f := fun n => (e n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => by
        apply (e (n + 1)).injective
        have hcomm := LinearMap.congr_fun (f.comm n) ((e n).symm y)
        change f.f (n + 1) (C.d n ((e n).symm y)) = e (n + 1) ((e (n + 1)).symm (D.d n y))
        rw [(e (n + 1)).apply_symm_apply]
        change (f.f (n + 1) ∘ₗ C.d n) ((e n).symm y) = D.d n y
        rw [← hcomm]
        exact congrArg (D.d n) ((e n).apply_symm_apply y) }
  have hfg : f.comp g = KChainMap.id D := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun y => (e n).apply_symm_apply y
  have hgf : g.comp f = KChainMap.id C := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun x => (e n).symm_apply_apply x
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨g.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp g f n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp g f n).symm y
    rw [hgf, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, LinearMap.comp_apply, LinearMap.comp_apply, hxy]
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp f g n).symm z
    rw [hfg, KChainMap.mapH_id, LinearMap.id_apply] at hz; exact hz

/-- `openZetaToEulerChain` is a quasi-isomorphism (in fact a degreewise isomorphism)! -/
theorem openZetaToEulerChain_isQuasiIso (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (openZetaToEulerChain hS ζ hζ).IsQuasiIso :=
  isQuasiIso_of_bijective (openZetaToEulerChain hS ζ hζ) fun n => by
    cases n with
    | ofNat p => exact openZetaToEulerFun_bijective hS ζ hζ p
    | negSucc _ =>
      exact ⟨fun x y _ => Subtype.ext rfl, fun y => ⟨0, by change (0 : PUnit) = (y : PUnit); rfl⟩⟩

/-- **MAIN GLOBAL ISOMORPHISM (`H^n_{dR}(T/K)[ζ] ≃ₗ[K] H^n(E•)`):**
Composes `H_dR_cyclic_zeta_equiv_open` with `(openZetaToEulerChain_isQuasiIso).equiv`! -/
def globalCyclicZetaEquivEuler (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ) :
    H_dR_cyclic_zeta hS.isHomog ζ hζ n ≃ₗ[K] (eulerTwistedComplex H hS.isHomog).H n :=
  (H_dR_cyclic_zeta_equiv_open hS ζ hζ n).trans ((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv n)

private lemma openTH_le_preimage_omega (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    openTH hH ≤ omegaTK K H hH ζ hζ ⁻¹ᵁ openTH hH := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

private lemma openTH_le_preimage_sigma (hH : H.IsHomogeneous 6) (hσH' : sigmaP3Poly K H = H) :
    openTH hH ≤ sigmaTK K H hH hσH' ⁻¹ᵁ openTH hH := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH, sigmaTK, Proj.map_preimage_basicOpen]
  have hfix : sigmaGraded K H hσH' (ofBaseGraded K H H) = ofBaseGraded K H H := by
    apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH']
  rw [hfix]

private lemma sigmaOpenTHAlg_comm_omega (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH' : sigmaP3Poly K H = H) :
    (sigmaOpenTHAlg hS hσH').comp (omegaOpenTHAlg hS ζ hζ) =
      (omegaOpenTHAlg hS ζ hζ).comp (sigmaOpenTHAlg hS hσH') := by
  dsimp only [sigmaOpenTHAlg, omegaOpenTHAlg]
  exact secPullback_comm_of_hom_comm
    (sigmaTK_comp_sT K H hS.isHomog hσH') (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH').symm
    (openTH_le_preimage_sigma hS.isHomog hσH') (openTH_le_preimage_omega hS.isHomog ζ hζ)

private lemma omegaOpenTHAlg_pow_three (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (omegaOpenTHAlg hS ζ hζ).comp ((omegaOpenTHAlg hS ζ hζ).comp (omegaOpenTHAlg hS ζ hζ)) =
      AlgHom.id K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)) := by
  dsimp only [omegaOpenTHAlg]
  exact secPullback_pow_three_eq_id (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (omegaTK_pow_three K H hS.isHomog ζ hζ) (openTH_le_preimage_omega hS.isHomog ζ hζ)

omit [CharZero K] in
private lemma mem_H_dR_eigen_of_comm {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω σ : X ⟶ X} (hωs : ω ≫ sX = sX) (hσs : σ ≫ sX = sX)
    (hcomm_hom : ω ≫ σ = σ ≫ ω) (μ : K) (n : ℤ)
    {v : H_dR sX hX n} (hv : v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id)) :
    H_dR_pullback hσs hX hX n v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hv' : H_dR_pullback hωs hX hX n v = μ • v := by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] using hv
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hωs hσs hX hX hX n) v
  have h2 := LinearMap.congr_fun (H_dR_pullback_comp hσs hωs hX hX hX n) v
  have hcongr : ∀ {f g : X ⟶ X} (hfg : f = g) (hsf : f ≫ sX = sX) (hsg : g ≫ sX = sX),
      H_dR_pullback hsf hX hX n v = H_dR_pullback hsg hX hX n v := by
    intro f g hfg; subst hfg; intro _ _; rfl
  have hcomm := h1.symm.trans ((hcongr hcomm_hom _ _).trans h2)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hv', map_smul]

omit [CharZero K] in
private lemma H_dR_pullback_comp_apply {X Y Z : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hfg : (f ≫ g) ≫ sZ = sX)
    (cX : Nonempty (FinAffineCover X)) (cY : Nonempty (FinAffineCover Y))
    (cZ : Nonempty (FinAffineCover Z)) (n : ℤ) (v : H_dR sZ cZ n) :
    H_dR_pullback hfg cX cZ n v =
      H_dR_pullback hf cX cY n (H_dR_pullback hg cY cZ n v) :=
  LinearMap.congr_fun (H_dR_pullback_comp hf hg cX cY cZ n) v

omit [CharZero K] in
private lemma eq_neg_iff_of_equiv {V U : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (W : Submodule K V) (T : V →ₗ[K] V) (S : U →ₗ[K] U)
    (e : W ≃ₗ[K] U) (x : W) (hTx : T x.1 ∈ W)
    (hcomm : e ⟨T x.1, hTx⟩ = S (e x)) :
    S (e x) = -(e x) ↔ T x.1 = -x.1 := by
  constructor
  · intro hx
    rw [← hcomm, ← map_neg] at hx
    exact congrArg Subtype.val (e.injective hx)
  · intro hx
    rw [← hcomm, ← map_neg]
    exact congrArg e (Subtype.ext hx)

private lemma sigmaP3Poly_eq_of_sigmaPoly {H : Poly4 K} (hσH : sigmaPoly K H = H) :
    sigmaP3Poly K H = H := by
  rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH

/-- `σ`-equivariance of `globalCyclicZetaEquivEuler`:
when `σ(H) = H`, `globalCyclicZetaEquivEuler` intertwines `σ_T^*` on `H^n_{dR}(T/K)[ζ]` with
`sigmaEulerChain.mapH n` on `H^n(E•)`. -/
theorem globalCyclicZetaEquivEuler_sigma (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    let hσH' : sigmaP3Poly K H = H := sigmaP3Poly_eq_of_sigmaPoly hσH
    let σT := H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH')
      (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n
    let hσx : σT x.1 ∈ H_dR_cyclic_zeta hS.isHomog ζ hζ n :=
      mem_H_dR_eigen_of_comm (tkHasFinAffineCover K H hS.isHomog)
        (omegaTK_comp_sT K H hS.isHomog ζ hζ) (sigmaTK_comp_sT K H hS.isHomog hσH')
        (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH') ζ n x.2
    globalCyclicZetaEquivEuler hS ζ hζ n ⟨σT x.1, hσx⟩ =
      (sigmaEulerChain H hS.isHomog hσH).mapH n (globalCyclicZetaEquivEuler hS ζ hζ n x) := by
  intro hσH' σT hσx
  have hσ_open := H_dR_cyclic_zeta_equiv_open_sigma hS ζ hζ hσH' n x
  have hσ_chain_comm := deRhamComplexMap_comm_of_algHom_comm (sigmaOpenTHAlg hS hσH') (omegaOpenTHAlg hS ζ hζ)
    (sigmaOpenTHAlg_comm_omega hS ζ hζ hσH')
  let σEig := eigenChainMap (ωC := deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))
    (ωD := deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))
    (deRhamComplexMap (sigmaOpenTHAlg hS hσH')) hσ_chain_comm ζ
  have hincl_inj : Function.Injective ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n) := by
    intro a b hab
    have hω3 := deRhamComplexMap_pow_three_eq_id (omegaOpenTHAlg hS ζ hζ) (omegaOpenTHAlg_pow_three hS ζ hζ)
    exact (eigenComplex_H_equiv_ker (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) hω3 ζ (zeta_cube hζ) n).injective
      (Subtype.ext hab)
  have hopen_eq : H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩ =
      σEig.mapH n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x) :=
    hincl_inj (hσ_open.trans (eigenIncl_mapH_eigenChainMap
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))
      (deRhamComplexMap (sigmaOpenTHAlg hS hσH')) hσ_chain_comm ζ n
      (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x)).symm)
  have hchain_eq : (openZetaToEulerChain hS ζ hζ).comp σEig =
      (sigmaEulerChain H hS.isHomog hσH).comp (openZetaToEulerChain hS ζ hζ) := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => by change (0 : PUnit) = (0 : PUnit); rfl
    | ofNat p => exact LinearMap.ext fun ω => openZetaToEulerChain_sigma hS ζ hζ hσH p ω _
  change (openZetaToEulerChain hS ζ hζ).mapH n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩) =
    (sigmaEulerChain H hS.isHomog hσH).mapH n
      ((openZetaToEulerChain hS ζ hζ).mapH n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x))
  exact (congrArg ((openZetaToEulerChain hS ζ hζ).mapH n) hopen_eq).trans
    (mapH_comm_of_chain_comm (openZetaToEulerChain hS ζ hζ) σEig (sigmaEulerChain H hS.isHomog hσH)
      hchain_eq n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x))

/-- Restriction compatibility to any separated open subscheme `A₀ ⟶ openTH`:
`globalCyclicZetaEquivEuler` is induced by `H_dR_pullback (openTH.ι)`, hence pulling back
`x ∈ H^n_{dR}(T/K)[ζ]` along `j₀ ≫ openTH.ι` agrees with pulling back the corresponding
class on `openTH`. -/
theorem globalCyclicZetaEquivEuler_res_open (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n)
    {A₀ : Scheme.{u}} [A₀.IsSeparated] {sA₀ : A₀ ⟶ Spec (CommRingCat.of K)}
    (cA₀ : Nonempty (FinAffineCover A₀))
    (j₀ : A₀ ⟶ (openTH hS.isHomog).toScheme) (hj₀ : j₀ ≫ sTH hS.isHomog = sA₀) :
    H_dR_pullback (f := j₀ ≫ (openTH hS.isHomog).ι) (by rw [Category.assoc]; exact hj₀)
        cA₀ (tkHasFinAffineCover K H hS.isHomog) n x.1 =
      H_dR_pullback hj₀ cA₀ (openTHHasFinAffineCover hS.isHomog) n
        (openTH_H_dR_equiv hS n
          ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
            (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
            (((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv n).symm
              (globalCyclicZetaEquivEuler hS ζ hζ n x)))) := by
  dsimp only [globalCyclicZetaEquivEuler]
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open hS ζ hζ n x]
  exact H_dR_pullback_comp_apply hj₀ rfl (by rw [Category.assoc]; exact hj₀)
    cA₀ (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1

/-- Global vanishing theorem (`H^n_{dR}(T/K)[ζ] = 0` for all `n ≠ 3`),
as a corollary of `globalCyclicZetaEquivEuler` and `eulerTwisted_H_subsingleton_of_ne_three`. -/
theorem global_H_dR_zeta_subsingleton_of_ne_three (hS : SmoothSextic K H)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ) (hn : n ≠ 3) :
    Subsingleton (H_dR_cyclic_zeta hS.isHomog ζ hζ n) := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  have : Subsingleton ((eulerTwistedComplex H hS.isHomog).H n) :=
    eulerTwisted_H_subsingleton_of_ne_three H hS.isHomog D hD hn
  exact (globalCyclicZetaEquivEuler hS ζ hζ n).toEquiv.subsingleton

/-- Global Griffiths symbol map `Symbols K H →ₗ[K] H^3_{dR}(T/K)[ζ]`. -/
def global_griffithsSymbolMap (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Symbols K H →ₗ[K] H_dR_cyclic_zeta hS.isHomog ζ hζ 3 :=
  (globalCyclicZetaEquivEuler hS ζ hζ 3).symm.toLinearMap.comp (griffithsSymbolMap H hS.isHomog)

/-- Global surjectivity from `S_0 ⊕ S_6 ⊕ S_{12}` onto `H^3_{dR}(T/K)[ζ]`. -/
theorem global_griffiths_surj_S0_S6_S12 (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :
    ∃ (P₀ P₁ P₂ : Poly4 K),
      P₀.IsHomogeneous 0 ∧ P₁.IsHomogeneous 6 ∧ P₂.IsHomogeneous 12 ∧
      x = global_griffithsSymbolMap hS ζ hζ (symbol K H 0 P₀ + symbol K H 1 P₁ + symbol K H 2 P₂) := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  obtain ⟨P₀, P₁, P₂, h0, h1, h2, heq⟩ :=
    griffiths_surj_S0_S6_S12 H hS.isHomog D hD (globalCyclicZetaEquivEuler hS ζ hζ 3 x)
  refine ⟨P₀, P₁, P₂, h0, h1, h2, ?_⟩
  apply (globalCyclicZetaEquivEuler hS ζ hζ 3).injective
  simpa only [global_griffithsSymbolMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using heq

/-- The `σ`-odd (`-1`-eigenspace) submodule of `H^3_{dR}(T/K)[ζ]` when `σ(H) = H`. -/
def global_sigmaOddH3 (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) : Submodule K (H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :=
  (sigmaOddH3 H hS.isHomog hσH).comap (globalCyclicZetaEquivEuler hS ζ hζ 3).toLinearMap

lemma mem_global_sigmaOddH3_iff_euler (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :
    x ∈ global_sigmaOddH3 hS ζ hζ hσH ↔
      globalCyclicZetaEquivEuler hS ζ hζ 3 x ∈ sigmaOddH3 H hS.isHomog hσH :=
  Submodule.mem_comap

private lemma global_sigma_eq_neg_iff (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    (sigmaEulerChain H hS.isHomog hσH).mapH n (globalCyclicZetaEquivEuler hS ζ hζ n x) =
        -(globalCyclicZetaEquivEuler hS ζ hζ n x) ↔
      H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1 = -x.1 :=
  eq_neg_iff_of_equiv (H_dR_cyclic_zeta hS.isHomog ζ hζ n)
    (H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
      (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
    ((sigmaEulerChain H hS.isHomog hσH).mapH n) (globalCyclicZetaEquivEuler hS ζ hζ n) x
    (mem_H_dR_eigen_of_comm (tkHasFinAffineCover K H hS.isHomog)
      (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
      (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ (sigmaP3Poly_eq_of_sigmaPoly hσH)) ζ n x.2)
    (globalCyclicZetaEquivEuler_sigma hS ζ hζ hσH n x)

/-- Membership in `global_sigmaOddH3` is equivalent to `σ_T^*(x) = -x` in `H^3_{dR}(T/K)`. -/
theorem mem_global_sigmaOddH3_iff (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :
    x ∈ global_sigmaOddH3 hS ζ hζ hσH ↔
      H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) 3 x.1 = -x.1 :=
  (mem_global_sigmaOddH3_iff_euler hS ζ hζ hσH x).trans
    ((mem_sigmaOddH3_iff H hS.isHomog hσH (globalCyclicZetaEquivEuler hS ζ hζ 3 x)).trans
      (global_sigma_eq_neg_iff hS ζ hζ hσH 3 x))

/-- Global `σ`-odd surjectivity (`S_6⁻ ⊕ S_{12}⁻ ↠ H^3_{dR}(T/K)[ζ, -]`). -/
theorem global_griffiths_surj_S6_S12_odd (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) {x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3}
    (hx : x ∈ global_sigmaOddH3 hS ζ hζ hσH) :
    ∃ (P₁ P₂ : Poly4 K),
      P₁.IsHomogeneous 6 ∧ sigmaPoly K P₁ = -P₁ ∧
      P₂.IsHomogeneous 12 ∧ sigmaPoly K P₂ = -P₂ ∧
      x = global_griffithsSymbolMap hS ζ hζ (symbol K H 1 P₁ + symbol K H 2 P₂) := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  obtain ⟨P₁, P₂, h1, h1o, h2, h2o, heq⟩ :=
    griffiths_surj_S6_S12_odd H hS.isHomog hσH D hD
      ((mem_global_sigmaOddH3_iff_euler hS ζ hζ hσH x).mp hx)
  refine ⟨P₁, P₂, h1, h1o, h2, h2o, ?_⟩
  apply (globalCyclicZetaEquivEuler hS ζ hζ 3).injective
  simpa only [global_griffithsSymbolMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using heq

/-- Global frame surjectivity (`(Label → K) ↠ H^3_{dR}(T/K)[ζ, -]`):
under Jacobian spanning hypotheses for `B6` and `B12`, `global_griffithsSymbolMap ∘ vectorRealize H`
surjects onto `global_sigmaOddH3`. -/
theorem global_griffiths_surj_of_span_B6_B12 (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H)
    (hB6 : ∀ P : Poly4 K, P.IsHomogeneous 6 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun i : Fin 32 => mon K (B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    (hB12 : ∀ P : Poly4 K, P.IsHomogeneous 12 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun j : Fin 16 => mon K (B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    {x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3} (hx : x ∈ global_sigmaOddH3 hS ζ hζ hσH) :
    ∃ v : Label → K, global_griffithsSymbolMap hS ζ hζ (vectorRealize H v) = x := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  obtain ⟨v, hv⟩ := griffiths_surj_of_span_B6_B12 H hS.isHomog hσH D hD hB6 hB12
    ((mem_global_sigmaOddH3_iff_euler hS ζ hζ hσH x).mp hx)
  refine ⟨v, ?_⟩
  apply (globalCyclicZetaEquivEuler hS ζ hζ 3).injective
  simpa only [global_griffithsSymbolMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using hv

/-- Global bridge to `FptSymbols.RationalQuotient H`. -/
def global_H3_to_rationalQuot (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    H_dR_cyclic_zeta hS.isHomog ζ hζ 3 →ₗ[K] RationalQuotient H :=
  (eulerH3ToRationalQuot H hS.isHomog (smoothSextic_ne_zero hS)).comp
    (globalCyclicZetaEquivEuler hS ζ hζ 3).toLinearMap

/-- Global realization triangle:
`global_H3_to_rationalQuot ∘ global_griffithsSymbolMap ∘ vectorRealize H = rationalRealize H ∘ vectorRealize H`. -/
theorem global_H3_to_rationalQuot_comp_vectorRealize (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (v : Label → K) :
    global_H3_to_rationalQuot hS ζ hζ (global_griffithsSymbolMap hS ζ hζ (vectorRealize H v)) =
      rationalRealize H (smoothSextic_ne_zero hS) (vectorRealize H v) := by
  simp only [global_H3_to_rationalQuot, global_griffithsSymbolMap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact eulerH3ToRationalQuot_comp_vectorRealize H hS.isHomog (smoothSextic_ne_zero hS) v

/-- Global kernel inclusion (`ker (global_griffithsSymbolMap ∘ vectorRealize H) ≤ frameKernel H`). -/
theorem ker_global_griffithsVector_le_frameKernel (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    LinearMap.ker ((global_griffithsSymbolMap hS ζ hζ).comp (vectorRealize H)) ≤
      frameKernel H (smoothSextic_ne_zero hS) := by
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv
  change rationalRealize H (smoothSextic_ne_zero hS) (vectorRealize H v) = 0
  rw [← global_H3_to_rationalQuot_comp_vectorRealize hS ζ hζ v, hv, map_zero]

end GlobalGriffithsBridge

end FptGriffithsSurj
