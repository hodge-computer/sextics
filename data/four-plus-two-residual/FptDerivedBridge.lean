import Proposal.FptJacobianFrame
import Proposal.FptCyclicHomotopy
import Proposal.FptGysinBindGlobal

/-!
# Bridging the Concrete Cyclic Threefold Model with the Generic Griffiths Framework

Constructs the canonical scheme isomorphism over `Spec K` and `ℙ³_K` between the concrete
generic cyclic threefold `FptNormContactMap.T_K` and the general model
`FptCyclicHomotopy.CyclicThreefold K genericH genericH_isHomogeneous`, together with:

1. `genericH_smoothSextic`, `genericH_sigmaP3`, `genericH_span_B6`, and `genericH_span_B12`:
   smoothness, `σ`-invariance, and Jacobian-ideal spanning for `FptSymbols.genericH`;
2. `tkToCyclic` / `cyclicToTK`: mutually inverse `K`-isomorphisms intertwining `π_T`, `ω_T`, `σ_T`,
   and the off-graph open `A₀ = D_+(H · F_Z) ⊆ π_T⁻¹(U_H)`;
3. `trFunTK_of_cyclic` and `exists_nonzero_biEigen_res_A0_cyclic_eq_zero`: transport of invariant
   top-degree traces and of the nonzero bi-eigenvector `w ∈ H³_{dR}(T / K)[ζ₃, -1]` vanishing on `A₀`;
4. `secA0CyclicToCubicFrac`: `K`-algebra homomorphism from `Sec sT A0_cyclic` into
   `CubicExt (algebraMap (Poly4 K) (FractionRing (Poly4 K)) genericH)` intertwining the deck action.
-/

set_option autoImplicit false

noncomputable section

namespace FptDerivedBridge

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptMonomials FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindGlobal

/-! ## Part 1: Smoothness, `σ`-Invariance, and Jacobian Frame Spanning for `genericH` -/

section SmoothAndJacobianSpan

/-- Smoothness of `FptSymbols.genericH` in the sense of `FptCyclicHomotopy.SmoothSextic`. -/
theorem genericH_smoothSextic :
    FptCyclicHomotopy.SmoothSextic K FptSymbols.genericH where
  isHomog := genericH_isHomogeneous
  jac_irrel := by
    let D : ℕ := Finset.univ.sup fun k : Fin 4 =>
      Classical.choose (FptCechOmegaLift.genericH_smooth k)
    refine ⟨D, fun k => ?_⟩
    have hk := Classical.choose_spec (FptCechOmegaLift.genericH_smooth k)
    have hle : Classical.choose (FptCechOmegaLift.genericH_smooth k) ≤ D :=
      Finset.le_sup (f := fun j : Fin 4 => Classical.choose (FptCechOmegaLift.genericH_smooth j))
        (Finset.mem_univ k)
    have hpow : (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ D =
        (MvPolynomial.X k) ^ (D - Classical.choose (FptCechOmegaLift.genericH_smooth k)) *
          (MvPolynomial.X k) ^ Classical.choose (FptCechOmegaLift.genericH_smooth k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    exact Ideal.mul_mem_left _ _ hk

/-- `FptCyclicHomotopy.sigmaP3Poly K` agrees pointwise with `CyclicGradRing.sigmaPoly K`. -/
theorem sigmaP3Poly_eq_cyclicSigmaPoly (p : MvPolynomial (Fin 4) K) :
    FptCyclicHomotopy.sigmaP3Poly K p = CyclicGradRing.sigmaPoly K p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change MvPolynomial.aeval _ (MvPolynomial.C c) = MvPolynomial.aeval _ (MvPolynomial.C c)
    simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha]
    congr 1

/-- `genericH` is invariant under `FptCyclicHomotopy.sigmaP3Poly K`. -/
theorem genericH_sigmaP3 :
    FptCyclicHomotopy.sigmaP3Poly K FptSymbols.genericH = FptSymbols.genericH :=
  (sigmaP3Poly_eq_cyclicSigmaPoly FptSymbols.genericH).trans genericH_sigma_even

private lemma sigmaP3Poly_monomial (e : Fin 4 →₀ ℕ) (c : K) :
    FptCyclicHomotopy.sigmaP3Poly K (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e ((-1 : K) ^ (e 2 + e 3) * c) := by
  change MvPolynomial.aeval _ (MvPolynomial.monomial e c) = _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
    show ¬ ((2 : Fin 4).val < 2) by decide, show ¬ ((3 : Fin 4).val < 2) by decide, ↓reduceIte]
  rw [neg_pow, neg_pow, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  simp only [map_mul, map_pow, map_neg, map_one, pow_add]
  ring

private lemma sigmaP3Poly_coeff_eq (P : MvPolynomial (Fin 4) K) (m : Fin 4 →₀ ℕ) :
    (FptCyclicHomotopy.sigmaP3Poly K P).coeff m =
      (-1 : K) ^ (m 2 + m 3) * P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [sigmaP3Poly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = m
    · subst h
      simp only [↓reduceIte]
    · simp [h]
  | add a b ha hb =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]

/-- Every homogeneous `σ`-odd polynomial in `K[x₀, x₁, x₂, x₃]` lies in `FptJacobianFrame.HG · n 1`. -/
theorem hg_of_isHomog_sigmaP3_odd {n : ℕ} {P : MvPolynomial (Fin 4) K}
    (hP : P.IsHomogeneous n) (hσ : FptCyclicHomotopy.sigmaP3Poly K P = -P) :
    FptJacobianFrame.HG P n 1 := by
  intro m hm
  have hdeg : ∑ i : Fin 4, m i = n := by
    have hd := hP hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hd
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin 4) K => Q.coeff m) hσ
  rw [sigmaP3Poly_coeff_eq, MvPolynomial.coeff_neg] at hcoeff
  have hsign : (-1 : K) ^ (m 2 + m 3) = -1 := by
    have hmul : ((-1 : K) ^ (m 2 + m 3) + 1) * P.coeff m = 0 := by
      linear_combination hcoeff
    have h0 := (mul_eq_zero.mp hmul).resolve_right hm
    linear_combination h0
  have hodd : (m 2 + m 3) % 2 = 1 := by
    by_contra hne
    have heven : (m 2 + m 3) % 2 = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero heven
    rw [hk, pow_mul, neg_one_sq, one_pow] at hsign
    have h20 : (2 : K) = 0 := by linear_combination hsign
    exact (by norm_num : (2 : K) ≠ 0) h20
  have hpar : ((m 2 + m 3 : ℕ) : ZMod 2) = 1 := by
    rw [← Nat.div_add_mod (m 2 + m 3) 2, hodd, Nat.cast_add, Nat.cast_mul]
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2z, zero_mul, zero_add, Nat.cast_one]
  change Finsupp.weight FptJacobianFrame.bidegreeWeight m = (n, (1 : ZMod 2))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  ext
  · change m 0 • 1 + m 1 • 1 + m 2 • 1 + m 3 • 1 = n
    rw [Fin.sum_univ_four] at hdeg
    simpa only [smul_eq_mul, mul_one] using hdeg
  · change m 0 • (0 : ZMod 2) + m 1 • (0 : ZMod 2) + m 2 • (1 : ZMod 2) + m 3 • (1 : ZMod 2) = 1
    simp only [smul_zero, zero_add, nsmul_eq_mul, mul_one, ← Nat.cast_add]
    exact hpar

private lemma map_column_mem_span_or_jac {n : ℕ} (j : FptJacobianFrame.Index n 1)
    {S : Submodule K (MvPolynomial (Fin 4) K)}
    (hstd : FptJacobianFrame.Standard j →
      MvPolynomial.monomial (FptJacobianFrame.exp j) (1 : K) ∈ S) :
    MvPolynomial.map (algebraMap ParamPoly GenericField) (FptJacobianFrame.column j) ∈
      S ⊔ (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)).restrictScalars K := by
  classical
  unfold FptJacobianFrame.column
  split_ifs with hj
  · rw [MvPolynomial.map_monomial, map_one]
    exact Submodule.mem_sup_left (hstd hj)
  · apply Submodule.mem_sup_right
    rw [map_mul, ← MvPolynomial.pderiv_map]
    change _ * MvPolynomial.pderiv (FptJacobianFrame.pivot hj) FptSymbols.genericH ∈
      Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨FptJacobianFrame.pivot hj, rfl⟩)

/-- Every homogeneous degree-6 `σ`-odd polynomial lies in `span B6 ⊔ J(genericH)`. -/
theorem genericH_span_B6 :
    ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous 6 →
      FptCyclicHomotopy.sigmaP3Poly K P = -P →
      P ∈ Submodule.span K (Set.range fun i : Fin 32 => FptMonomials.mon K (B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)).restrictScalars K := by
  intro P hP hσ
  obtain ⟨c, hc⟩ := FptJacobianFrame.exists_column_expansion
    (algebraMap ParamPoly GenericField) FptJacobianFrame.generic_frame_units.1 P
    (hg_of_isHomog_sigmaP3_odd hP hσ)
  rw [← hc]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) ?_
  refine map_column_mem_span_or_jac j fun hj => ?_
  obtain ⟨i, hi⟩ := FptJacobianFrame.upperIndex.surjective ⟨j, hj⟩
  have hexp : FptJacobianFrame.exp j = toExp (B6 i) := by
    have hval : j = (FptJacobianFrame.upperIndex i).val := congrArg Subtype.val hi.symm
    rw [hval, FptJacobianFrame.exp_upperIndex]
  rw [hexp]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Every homogeneous degree-12 `σ`-odd polynomial lies in `span B12 ⊔ J(genericH)`. -/
theorem genericH_span_B12 :
    ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous 12 →
      FptCyclicHomotopy.sigmaP3Poly K P = -P →
      P ∈ Submodule.span K (Set.range fun j : Fin 16 => FptMonomials.mon K (B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)).restrictScalars K := by
  intro P hP hσ
  obtain ⟨c, hc⟩ := FptJacobianFrame.exists_column_expansion
    (algebraMap ParamPoly GenericField) FptJacobianFrame.generic_frame_units.2.1 P
    (hg_of_isHomog_sigmaP3_odd hP hσ)
  rw [← hc]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) ?_
  refine map_column_mem_span_or_jac j fun hj => ?_
  obtain ⟨i, hi⟩ := FptJacobianFrame.lowerIndex.surjective ⟨j, hj⟩
  have hexp : FptJacobianFrame.exp j = toExp (B12 i) := by
    have hval : j = (FptJacobianFrame.lowerIndex i).val := congrArg Subtype.val hi.symm
    rw [hval, FptJacobianFrame.exp_lowerIndex]
  rw [hexp]
  exact Submodule.subset_span ⟨i, rfl⟩

end SmoothAndJacobianSpan

/-! ## Part 2: Canonical Isomorphism `T_K ≅ CyclicThreefold K genericH` -/

private abbrev T_cyc : Scheme.{0} :=
  FptCyclicHomotopy.CyclicThreefold K FptSymbols.genericH genericH_isHomogeneous

private abbrev sT_cyc : T_cyc ⟶ Spec (CommRingCat.of K) :=
  FptCyclicHomotopy.sT K FptSymbols.genericH genericH_isHomogeneous

private abbrev cycGrad : ℕ → AddSubgroup (FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) K) FptSymbols.genericH) :=
  FptCyclicHomotopy.cyclicGrading K FptSymbols.genericH

private local instance instGradedRingCycGrad : GradedRing cycGrad :=
  FptCyclicHomotopy.cyclicGradedRing K FptSymbols.genericH genericH_isHomogeneous

section SchemeBridge

/-- Tautological graded ring homomorphism `TKGrad →+*ᵍ cyclicGrading K genericH`. -/
def tkToCyclicGrad : TKGrad →+*ᵍ cycGrad where
  toFun x := ⟨x.p0, x.p1, x.p2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mem hx := hx

/-- Inverse graded ring homomorphism `cyclicGrading K genericH →+*ᵍ TKGrad`. -/
def cyclicToTKGrad : cycGrad →+*ᵍ TKGrad where
  toFun x := ⟨x.p0, x.p1, x.p2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mem hx := hx

private lemma tkToCyclicGrad_comp_cyclicToTKGrad :
    tkToCyclicGrad.comp cyclicToTKGrad = GradedRingHom.id cycGrad :=
  GradedRingHom.ext fun _ => rfl

private lemma cyclicToTKGrad_comp_tkToCyclicGrad :
    cyclicToTKGrad.comp tkToCyclicGrad = GradedRingHom.id TKGrad :=
  GradedRingHom.ext fun _ => rfl

private lemma irrelevant_le_map_of_bij {A B : Type} [CommRing A] [CommRing B]
    {σA σB : Type} [SetLike σA A] [SetLike σB B] [AddSubgroupClass σA A] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜) (hφψ : ∀ y, φ (ψ y) = y) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
  classical
  intro y hy
  have hψ : ψ y ∈ HomogeneousIdeal.irrelevant 𝒜 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hy ⊢
    have hcomp0 : GradedRing.proj 𝒜 0 (ψ y) = ψ (GradedRing.proj ℬ 0 y) := by
      have hsum : ψ y = ∑ d ∈ (DirectSum.decompose ℬ y).support, ψ (DirectSum.decompose ℬ y d).1 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose ℬ y]
        rw [map_sum]
      rw [hsum, map_sum]
      by_cases h0s : 0 ∈ (DirectSum.decompose ℬ y).support
      · rw [Finset.sum_eq_single 0]
        · exact DirectSum.decompose_of_mem_same 𝒜 (ψ.map_mem (DirectSum.decompose ℬ y 0).2)
        · intro i _ hi0
          exact DirectSum.decompose_of_mem_ne 𝒜 (ψ.map_mem (DirectSum.decompose ℬ y i).2) hi0
        · intro hnot; exact (hnot h0s).elim
      · have h0z : GradedRing.proj ℬ 0 y = 0 := by
          change (DirectSum.decompose ℬ y 0).1 = 0
          rw [DFinsupp.notMem_support_iff.mp h0s]; rfl
        rw [h0z, map_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        exact DirectSum.decompose_of_mem_ne 𝒜 (ψ.map_mem (DirectSum.decompose ℬ y i).2)
          (fun h => h0s (h ▸ hi))
    rw [hcomp0, hy, map_zero]
  rw [← hφψ y]
  exact Ideal.mem_map_of_mem φ.toRingHom hψ

private lemma irrel_tkToCyclic :
    HomogeneousIdeal.irrelevant cycGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map tkToCyclicGrad :=
  irrelevant_le_map_of_bij tkToCyclicGrad cyclicToTKGrad (fun _ => rfl)

private lemma irrel_cyclicToTK :
    HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant cycGrad).map cyclicToTKGrad :=
  irrelevant_le_map_of_bij cyclicToTKGrad tkToCyclicGrad (fun _ => rfl)

private lemma proj_map_congr_het {A B : Type} [CommRing A] [CommRing B]
    {σA σB : Type} [SetLike σA A] [SetLike σB B] [AddSubgroupClass σA A] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    {f g : 𝒜 →+*ᵍ ℬ} (h : f = g)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

/-- Canonical scheme isomorphism `T_K ⟶ CyclicThreefold K genericH genericH_isHomogeneous`. -/
def tkToCyclic : T_K ⟶ T_cyc :=
  Proj.map cyclicToTKGrad irrel_cyclicToTK

/-- Inverse scheme isomorphism `CyclicThreefold K genericH genericH_isHomogeneous ⟶ T_K`. -/
def cyclicToTK : T_cyc ⟶ T_K :=
  Proj.map tkToCyclicGrad irrel_tkToCyclic

theorem tkToCyclic_comp_cyclicToTK : tkToCyclic ≫ cyclicToTK = 𝟙 T_K := by
  rw [tkToCyclic, cyclicToTK, ← Proj.map_comp]
  exact (proj_map_congr_het cyclicToTKGrad_comp_tkToCyclicGrad _ _).trans Proj.map_id

theorem cyclicToTK_comp_tkToCyclic : cyclicToTK ≫ tkToCyclic = 𝟙 T_cyc := by
  rw [cyclicToTK, tkToCyclic, ← Proj.map_comp]
  exact (proj_map_congr_het tkToCyclicGrad_comp_cyclicToTKGrad _ _).trans Proj.map_id

/-- `tkToCyclic` commutes with the structure morphisms to `Spec K`. -/
theorem tkToCyclic_comp_sT : tkToCyclic ≫ sT_cyc = sTK := by
  apply tkOpen4Cover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ (tkToCyclic ≫ sT_cyc) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ sTK
  have hmap := Proj.awayι_comp_map cyclicToTKGrad irrel_cyclicToTK Nat.zero_lt_one
    (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i))
    (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
      (FptCyclicHomotopy.mem_P3Grad_X K i))
  rw [← Category.assoc, tkToCyclic]
  change (Proj.awayι TKGrad (cyclicToTKGrad (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i)))
      (cyclicToTKGrad.map_mem (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
        (FptCyclicHomotopy.mem_P3Grad_X K i))) Nat.zero_lt_one ≫
      Proj.map cyclicToTKGrad irrel_cyclicToTK) ≫ sT_cyc = _
  rw [hmap, Category.assoc, sT_cyc, FptCyclicHomotopy.sT, FptCyclicHomotopy.sProj, sTK,
    Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- `cyclicToTK` commutes with the structure morphisms to `Spec K`. -/
theorem cyclicToTK_comp_sTK : cyclicToTK ≫ sTK = sT_cyc := by
  rw [← tkToCyclic_comp_sT, ← Category.assoc, cyclicToTK_comp_tkToCyclic, Category.id_comp]

/-- The structure morphisms on `ℙ³_K` in `FptNormContactMap` and `FptCyclicHomotopy` coincide. -/
theorem sP3_eq_cyclic_sP3 : FptNormContactMap.sP3 = FptCyclicHomotopy.sP3 K := rfl

/-- `tkToCyclic` intertwines the two projections to `ℙ³_K`. -/
theorem tkToCyclic_comp_piTK :
    tkToCyclic ≫ FptCyclicHomotopy.piTK K FptSymbols.genericH genericH_isHomogeneous =
      FptNormContactMap.piTK := by
  apply tkOpen4Cover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫
      (tkToCyclic ≫ FptCyclicHomotopy.piTK K FptSymbols.genericH genericH_isHomogeneous) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ FptNormContactMap.piTK
  have hmap := Proj.awayι_comp_map cyclicToTKGrad irrel_cyclicToTK Nat.zero_lt_one
    (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i))
    (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
      (FptCyclicHomotopy.mem_P3Grad_X K i))
  rw [← Category.assoc, tkToCyclic]
  change (Proj.awayι TKGrad (cyclicToTKGrad (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i)))
      (cyclicToTKGrad.map_mem (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
        (FptCyclicHomotopy.mem_P3Grad_X K i))) Nat.zero_lt_one ≫
      Proj.map cyclicToTKGrad irrel_cyclicToTK) ≫
      FptCyclicHomotopy.piTK K FptSymbols.genericH genericH_isHomogeneous = _
  rw [hmap, Category.assoc, FptCyclicHomotopy.awayι_comp_piTK K FptSymbols.genericH genericH_isHomogeneous i,
    FptGysinBindP3.awayι_comp_piTK_P3 i, ← Spec.map_comp_assoc]
  congr 1; congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (FptCyclicHomotopy.P3Grad K) (FptCyclicHomotopy.mem_P3Grad_X K i)
  apply HomogeneousLocalization.val_injective
  dsimp only [FptGysinBindP3.ofBaseAwayP3]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.map,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  rfl

/-- `tkToCyclic` intertwines the deck automorphism `ω_T`. -/
theorem omegaTK_comp_tkToCyclic :
    FptNormContactMap.omegaTK ≫ tkToCyclic =
      tkToCyclic ≫ FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
        zeta3K zeta3K_sq_add_add_one := by
  have hcomp : cyclicToTKGrad.comp (FptCyclicHomotopy.omegaGraded K FptSymbols.genericH
      zeta3K zeta3K_sq_add_add_one) = omegaGraded.comp cyclicToTKGrad := by
    apply GradedRingHom.ext; intro x
    rfl
  rw [FptNormContactMap.omegaTK, tkToCyclic, FptCyclicHomotopy.omegaTK,
    ← Proj.map_comp, ← Proj.map_comp]
  exact proj_map_congr_het hcomp.symm _ _

/-- `cyclicToTK` intertwines the deck automorphism `ω_T`. -/
theorem cyclicToTK_comp_omegaTK :
    FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
        zeta3K zeta3K_sq_add_add_one ≫ cyclicToTK =
      cyclicToTK ≫ FptNormContactMap.omegaTK := by
  calc FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
          zeta3K zeta3K_sq_add_add_one ≫ cyclicToTK
      = (cyclicToTK ≫ tkToCyclic) ≫
          (FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
            zeta3K zeta3K_sq_add_add_one ≫ cyclicToTK) := by
        rw [cyclicToTK_comp_tkToCyclic, Category.id_comp]
    _ = cyclicToTK ≫ ((tkToCyclic ≫ FptCyclicHomotopy.omegaTK K FptSymbols.genericH
          genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one) ≫ cyclicToTK) := by
        simp only [Category.assoc]
    _ = cyclicToTK ≫ ((FptNormContactMap.omegaTK ≫ tkToCyclic) ≫ cyclicToTK) := by
        rw [← omegaTK_comp_tkToCyclic]
    _ = cyclicToTK ≫ FptNormContactMap.omegaTK := by
        rw [Category.assoc, tkToCyclic_comp_cyclicToTK, Category.comp_id]

/-- `tkToCyclic` intertwines the involution `σ_T`. -/
theorem sigmaTK_comp_tkToCyclic :
    FptNormContactMap.sigmaTK ≫ tkToCyclic =
      tkToCyclic ≫ FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
        genericH_sigmaP3 := by
  have hcomp : cyclicToTKGrad.comp (FptCyclicHomotopy.sigmaGraded K FptSymbols.genericH
      genericH_sigmaP3) = sigmaGraded.comp cyclicToTKGrad := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · exact sigmaP3Poly_eq_cyclicSigmaPoly x.p0
    · exact sigmaP3Poly_eq_cyclicSigmaPoly x.p1
    · exact sigmaP3Poly_eq_cyclicSigmaPoly x.p2
  rw [FptNormContactMap.sigmaTK, tkToCyclic, FptCyclicHomotopy.sigmaTK,
    ← Proj.map_comp, ← Proj.map_comp]
  exact proj_map_congr_het hcomp.symm _ _

/-- `cyclicToTK` intertwines the involution `σ_T`. -/
theorem cyclicToTK_comp_sigmaTK :
    FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
        genericH_sigmaP3 ≫ cyclicToTK =
      cyclicToTK ≫ FptNormContactMap.sigmaTK := by
  calc FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
          genericH_sigmaP3 ≫ cyclicToTK
      = (cyclicToTK ≫ tkToCyclic) ≫
          (FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
            genericH_sigmaP3 ≫ cyclicToTK) := by
        rw [cyclicToTK_comp_tkToCyclic, Category.id_comp]
    _ = cyclicToTK ≫ ((tkToCyclic ≫ FptCyclicHomotopy.sigmaTK K FptSymbols.genericH
          genericH_isHomogeneous genericH_sigmaP3) ≫ cyclicToTK) := by
        simp only [Category.assoc]
    _ = cyclicToTK ≫ ((FptNormContactMap.sigmaTK ≫ tkToCyclic) ≫ cyclicToTK) := by
        rw [← sigmaTK_comp_tkToCyclic]
    _ = cyclicToTK ≫ FptNormContactMap.sigmaTK := by
        rw [Category.assoc, tkToCyclic_comp_cyclicToTK, Category.comp_id]

/-- The off-graph basic open `A₀ = D_+(H · F_Z)` inside `CyclicThreefold K genericH`. -/
def A0_cyclic : T_cyc.Opens :=
  Proj.basicOpen cycGrad
    (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (FptSymbols.genericH * F_Z))

lemma genericH_mul_F_Z_mem_cycGrad :
    FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (FptSymbols.genericH * F_Z) ∈
      cycGrad (6 + F_Z_deg) :=
  (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH).map_mem
    (genericH_isHomogeneous.mul F_Z_isHomogeneous)

lemma isAffineOpen_A0_cyclic : IsAffineOpen A0_cyclic :=
  Proj.isAffineOpen_basicOpen cycGrad _ genericH_mul_F_Z_mem_cycGrad (by omega)

instance : IsAffine A0_cyclic.toScheme := isAffineOpen_A0_cyclic

/-- Single-chart finite affine cover of `A0_cyclic`. -/
theorem hA0_cyclic_cov : Nonempty (FinAffineCover A0_cyclic.toScheme) :=
  ⟨FinAffineCover.ofAffine A0_cyclic.toScheme⟩

/-- Inclusion `A₀ ⊆ π_T⁻¹(U_H)` inside `CyclicThreefold K genericH`. -/
theorem A0_cyclic_le_openTH :
    A0_cyclic ≤ FptCyclicHomotopy.openTH genericH_isHomogeneous := by
  rw [A0_cyclic, FptCyclicHomotopy.openTH_eq_basicOpen genericH_isHomogeneous,
    map_mul, Proj.basicOpen_mul]
  exact inf_le_left

/-- Open immersion `A0_cyclic ↪ openTH genericH_isHomogeneous`. -/
def jA0_cyclic_to_openTH :
    A0_cyclic.toScheme ⟶ (FptCyclicHomotopy.openTH genericH_isHomogeneous).toScheme :=
  T_cyc.homOfLE A0_cyclic_le_openTH

theorem jA0_cyclic_to_openTH_comp_ι :
    jA0_cyclic_to_openTH ≫ (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι =
      A0_cyclic.ι :=
  T_cyc.homOfLE_ι A0_cyclic_le_openTH

theorem jA0_cyclic_to_openTH_comp_sTH :
    jA0_cyclic_to_openTH ≫ FptCyclicHomotopy.sTH genericH_isHomogeneous =
      A0_cyclic.ι ≫ sT_cyc := by
  rw [FptCyclicHomotopy.sTH, ← Category.assoc, jA0_cyclic_to_openTH_comp_ι]

theorem cyclicToTK_preimage_A0 : cyclicToTK ⁻¹ᵁ A0_open = A0_cyclic := by
  rw [cyclicToTK, A0_open, A_0, Proj.map_preimage_basicOpen]
  rfl

/-- Restricted open-scheme isomorphism `A0_cyclic ⟶ A0_open` lying over `cyclicToTK`. -/
def jA0_cyclic_to_A0 : A0_cyclic.toScheme ⟶ A0_open.toScheme :=
  T_cyc.homOfLE cyclicToTK_preimage_A0.ge ≫ cyclicToTK ∣_ A0_open

theorem jA0_cyclic_to_A0_comp_ι :
    jA0_cyclic_to_A0 ≫ A0_open.ι = A0_cyclic.ι ≫ cyclicToTK := by
  rw [jA0_cyclic_to_A0, Category.assoc, morphismRestrict_ι, T_cyc.homOfLE_ι_assoc]

end SchemeBridge

/-! ## Part 3: Cohomological Transport Between `T_K` and `CyclicThreefold K genericH` -/

section CohomologyBridge

private lemma pullback_comp_apply_bridge {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hk : k ≫ sZ = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (x : H_dR sZ hZ n) :
    H_dR_pullback hf hX hY n (H_dR_pullback hg hY hZ n x) =
      H_dR_pullback hk hX hZ n x := by
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hf hg hX hY hZ n) x
  have hcongr : ∀ {a b : X ⟶ Z} (hab : a = b) (hsa : a ≫ sZ = sX) (hsb : b ≫ sZ = sX),
      H_dR_pullback hsa hX hZ n x = H_dR_pullback hsb hX hZ n x := by
    intro a b hab; subst hab; intro _ _; rfl
  exact h1.symm.trans (hcongr hfg _ hk)

private lemma pullback_iso_ne_zero {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    (hf : f ≫ sY = sX) (hg : g ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) {w : H_dR sX hX n} (hw : w ≠ 0) :
    H_dR_pullback hg hY hX n w ≠ 0 := by
  intro h0
  have h1 := pullback_comp_apply_bridge hfg hf hg (Category.id_comp sX) hX hY hX n w
  rw [h0, map_zero, H_dR_pullback_id, LinearMap.id_apply] at h1
  exact hw h1.symm

/-- Explicit addition helper on `H_dR` parameterized by the base `CommRing` instance `c`. -/
def addHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (x y : H_dR sX hX n) : H_dR sX hX n :=
  x + y

/-- Explicit scalar multiplication helper on `H_dR` parameterized by the base `CommRing` instance `c`. -/
def smulHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (a : L) (x : H_dR sX hX n) : H_dR sX hX n :=
  a • x

/-- Explicit negation helper on `H_dR` parameterized by the base `CommRing` instance `c`. -/
def negHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (x : H_dR sX hX n) : H_dR sX hX n :=
  -x

/-- Explicit zero helper on `H_dR` parameterized by the base `CommRing` instance `c`. -/
def zeroHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ} : H_dR sX hX n :=
  0

/-- Explicit pullback application helper parameterized by the base `CommRing` instance `c`. -/
def applyPullbackC {L : Type} [c : CommRing L]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) : H_dR sX hX n :=
  H_dR_pullback hf hX hY n x

private lemma smulHC_eq {L : Type} [CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (a : L) (x : H_dR sX hX n) : smulHC a x = a • x := rfl

private lemma negHC_eq {L : Type} [CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (x : H_dR sX hX n) : negHC x = -x := rfl

private lemma zeroHC_eq {L : Type} [CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ} :
    (zeroHC (sX := sX) (hX := hX) (n := n)) = 0 := rfl

private lemma applyPullbackC_eq {L : Type} [CommRing L]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) :
    applyPullbackC hf hX hY n x = H_dR_pullback hf hX hY n x := rfl

/-- Transport a cohomology class across equal base `CommRing` instances, structure maps, and covers. -/
def castH_dR {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {Z : Scheme.{0}}
    {sZ1 : Z ⟶ Spec (@CommRingCat.of L c1)} {sZ2 : Z ⟶ Spec (@CommRingCat.of L c2)}
    (hsZ : sZ2 = sZ1 ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    {hZ1 hZ2 : Nonempty (FinAffineCover Z)} (hZ_eq : hZ2 = hZ1) (n : ℤ)
    (x : @H_dR L c2 Z sZ2 hZ2 n) : @H_dR L c1 Z sZ1 hZ1 n := by
  subst hc
  subst hZ_eq
  have hsZ' : sZ2 = sZ1 := by simpa using hsZ
  subst hsZ'
  exact x

/-- Pullback across two definitionally equal `CommRing` instances on the base ring `L`. -/
def pullbackSwitch {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (y : @H_dR L c2 Y sY hY n) : @H_dR L c1 X sX hX n := by
  subst hc
  exact applyPullbackC (c := c1) (by simpa using hf) hX hY n y

private lemma pullbackSwitch_add {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (y₁ y₂ : @H_dR L c2 Y sY hY n) :
    pullbackSwitch hc hf hX hY n (addHC (c := c2) y₁ y₂) =
      addHC (c := c1) (pullbackSwitch hc hf hX hY n y₁) (pullbackSwitch hc hf hX hY n y₂) := by
  subst hc
  let _ : CommRing L := c1
  exact map_add _ y₁ y₂

private lemma pullbackSwitch_smul {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (a : L) (y : @H_dR L c2 Y sY hY n) :
    pullbackSwitch hc hf hX hY n (smulHC (c := c2) a y) =
      smulHC (c := c1) a (pullbackSwitch hc hf hX hY n y) := by
  subst hc
  let _ : CommRing L := c1
  exact map_smul _ a y

private lemma trFun_pullbackSwitch_invar {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {iso : X ⟶ Y} {eX : X ⟶ X} {eY : Y ⟶ Y}
    (hsq : iso ≫ eY = eX ≫ iso)
    (hiso : iso ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (heX : eX ≫ sX = sX) (heY : eY ≫ sY = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (trX : @H_dR L c1 X sX hX n → L)
    (hInvar : ∀ x, trX (applyPullbackC (c := c1) heX hX hX n x) = trX x)
    (y : @H_dR L c2 Y sY hY n) :
    trX (pullbackSwitch hc hiso hX hY n (applyPullbackC (c := c2) heY hY hY n y)) =
      trX (pullbackSwitch hc hiso hX hY n y) := by
  subst hc
  let _ : CommRing L := c1
  have hiso' : iso ≫ sY = sX := by simpa using hiso
  change trX (H_dR_pullback hiso' hX hY n (H_dR_pullback heY hY hY n y)) =
    trX (H_dR_pullback hiso' hX hY n y)
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hiso' heY hX hY hY n) y
  have h2 := LinearMap.congr_fun (H_dR_pullback_comp heX hiso' hX hX hY n) y
  have hcongr : ∀ {a b : X ⟶ Y} (hab : a = b) (ha : a ≫ sY = sX) (hb : b ≫ sY = sX),
      H_dR_pullback ha hX hY n y = H_dR_pullback hb hX hY n y := by
    intro a b hab; subst hab; intro _ _; rfl
  have hsq_ap : H_dR_pullback hiso' hX hY n (H_dR_pullback heY hY hY n y) =
      H_dR_pullback heX hX hX n (H_dR_pullback hiso' hX hY n y) :=
    h1.symm.trans ((hcongr hsq _ _).trans h2)
  rw [hsq_ap]
  exact hInvar _

private lemma trFun_pullbackSwitch_comp_cov {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y Z : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {sZ1 : Z ⟶ Spec (@CommRingCat.of L c1)} {sZ2 : Z ⟶ Spec (@CommRingCat.of L c2)}
    (hsZ : sZ2 = sZ1 ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hg : g ≫ sZ2 = sY) (hk : k ≫ sZ1 = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ1 hZ2 : Nonempty (FinAffineCover Z)) (hZ_eq : hZ2 = hZ1) (n : ℤ)
    (trX : @H_dR L c1 X sX hX n → L) (x : @H_dR L c2 Z sZ2 hZ2 n) :
    trX (pullbackSwitch hc hf hX hY n (applyPullbackC (c := c2) hg hY hZ2 n x)) =
      trX (applyPullbackC (c := c1) hk hX hZ1 n (castH_dR hc hsZ hZ_eq n x)) := by
  subst hc
  subst hZ_eq
  have hsZ' : sZ2 = sZ1 := by simpa using hsZ
  subst hsZ'
  let _ : CommRing L := c1
  have hf' : f ≫ sY = sX := by simpa using hf
  change trX (H_dR_pullback hf' hX hY n (H_dR_pullback hg hY hZ2 n x)) =
    trX (H_dR_pullback hk hX hZ2 n x)
  rw [pullback_comp_apply_bridge hfg hf' hg hk hX hY hZ2 n x]

private structure CommRingBox (L : Type) where
  ring : CommRing L

private lemma transport_biEigen_res_zero_field {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {c2 : CommRingBox L} (hc : @Field.toCommRing L _ = c2.ring)
    {Y U V : Scheme.{0}} [Y.IsSeparated] [U.IsSeparated] [V.IsSeparated]
    {sY : Y ⟶ Spec (@CommRingCat.of L c2.ring)}
    {sU : U ⟶ Spec (CommRingCat.of L)} {sV : V ⟶ Spec (@CommRingCat.of L c2.ring)}
    {iso : FptCyclicHomotopy.CyclicThreefold L H hH ⟶ Y}
    {inv : Y ⟶ FptCyclicHomotopy.CyclicThreefold L H hH} (hinv : inv ≫ iso = 𝟙 Y)
    (hiso : iso ≫ sY =
      FptCyclicHomotopy.sT L H hH ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hinv_s : inv ≫ FptCyclicHomotopy.sT L H hH =
      sY ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc.symm))
    {ωY : Y ⟶ Y}
    (hsq_ω : FptCyclicHomotopy.omegaTK L H hH ζ hζ ≫ iso = iso ≫ ωY)
    (hωY : ωY ≫ sY = sY)
    {σX : FptCyclicHomotopy.CyclicThreefold L H hH ⟶ FptCyclicHomotopy.CyclicThreefold L H hH}
    {σY : Y ⟶ Y} (hsq_σ : σX ≫ iso = iso ≫ σY)
    (hσX : σX ≫ FptCyclicHomotopy.sT L H hH = FptCyclicHomotopy.sT L H hH)
    (hσY : σY ≫ sY = sY)
    {jU : U ⟶ FptCyclicHomotopy.CyclicThreefold L H hH} {jV : V ⟶ Y} {k : U ⟶ V}
    (hsq_j : jU ≫ iso = k ≫ jV)
    (hjU : jU ≫ FptCyclicHomotopy.sT L H hH = sU) (hjV : jV ≫ sY = sV)
    (hk : k ≫ sV = sU ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hY : Nonempty (FinAffineCover Y))
    (hU : Nonempty (FinAffineCover U)) (hV : Nonempty (FinAffineCover V))
    (n : ℤ) (w0 : @H_dR L c2.ring Y sY hY n)
    (hw0_ne : w0 ≠ zeroHC (c := c2.ring))
    (hw0_ω : applyPullbackC (c := c2.ring) hωY hY hY n w0 = smulHC (c := c2.ring) ζ w0)
    (hw0_σ : applyPullbackC (c := c2.ring) hσY hY hY n w0 = negHC (c := c2.ring) w0)
    (hw0_V : applyPullbackC (c := c2.ring) hjV hV hY n w0 = zeroHC (c := c2.ring)) :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta hH ζ hζ n,
      w ≠ 0 ∧
      applyPullbackC (c := @Field.toCommRing L _) hσX
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH)
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n w.1 =
        negHC (c := @Field.toCommRing L _) w.1 ∧
      applyPullbackC (c := @Field.toCommRing L _) hjU hU
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n w.1 =
        zeroHC (c := @Field.toCommRing L _) := by
  rcases c2 with ⟨c2⟩
  dsimp only at hc sY sV hiso hinv_s hωY hσY hjV hk w0 hw0_ne hw0_ω hw0_σ hw0_V
  subst hc
  have hiso' : iso ≫ sY = FptCyclicHomotopy.sT L H hH := by simpa using hiso
  have hinv_s' : inv ≫ FptCyclicHomotopy.sT L H hH = sY := by simpa using hinv_s
  have hk' : k ≫ sV = sU := by simpa using hk
  have haux : ∀ {R : Type} [CommRing R] {A B C D : Scheme.{0}}
      [A.IsSeparated] [B.IsSeparated] [C.IsSeparated] [D.IsSeparated]
      {sA : A ⟶ Spec (CommRingCat.of R)} {sB : B ⟶ Spec (CommRingCat.of R)}
      {sC : C ⟶ Spec (CommRingCat.of R)} {sD : D ⟶ Spec (CommRingCat.of R)}
      {iso' : A ⟶ B} {inv' : B ⟶ A} (hinv' : inv' ≫ iso' = 𝟙 B)
      (hiso'' : iso' ≫ sB = sA) (hinv_s'' : inv' ≫ sA = sB)
      {ωA : A ⟶ A} {ωB : B ⟶ B} (hsq_ω' : ωA ≫ iso' = iso' ≫ ωB)
      (hωA : ωA ≫ sA = sA) (hωB : ωB ≫ sB = sB)
      {σA : A ⟶ A} {σB : B ⟶ B} (hsq_σ' : σA ≫ iso' = iso' ≫ σB)
      (hσA : σA ≫ sA = sA) (hσB : σB ≫ sB = sB)
      {jC : C ⟶ A} {jD : D ⟶ B} {k' : C ⟶ D} (hsq_j' : jC ≫ iso' = k' ≫ jD)
      (hjC : jC ≫ sA = sC) (hjD : jD ≫ sB = sD) (hk'' : k' ≫ sD = sC)
      (hA : Nonempty (FinAffineCover A)) (hB : Nonempty (FinAffineCover B))
      (hC : Nonempty (FinAffineCover C)) (hD : Nonempty (FinAffineCover D))
      (n : ℤ) (ζ : R) (w0' : H_dR sB hB n)
      (hw0_ne' : w0' ≠ zeroHC)
      (hw0_ω' : applyPullbackC hωB hB hB n w0' = smulHC ζ w0')
      (hw0_σ' : applyPullbackC hσB hB hB n w0' = negHC w0')
      (hw0_D' : applyPullbackC hjD hD hB n w0' = zeroHC),
      let w1' := H_dR_pullback hiso'' hA hB n w0'
      w1' ≠ 0 ∧
      H_dR_pullback hωA hA hA n w1' = ζ • w1' ∧
      applyPullbackC hσA hA hA n w1' = negHC w1' ∧
      applyPullbackC hjC hC hA n w1' = zeroHC := by
    intro R _ A B C D _ _ _ _ sA sB sC sD iso' inv' hinv' hiso'' hinv_s''
      ωA ωB hsq_ω' hωA hωB σA σB hsq_σ' hσA hσB jC jD k' hsq_j' hjC hjD hk''
      hA hB hC hD n ζ w0' hw0_ne' hw0_ω' hw0_σ' hw0_D'
    have hsq : ∀ {E F G M : Scheme.{0}} [E.IsSeparated] [F.IsSeparated] [G.IsSeparated] [M.IsSeparated]
        {sE : E ⟶ Spec (CommRingCat.of R)} {sF : F ⟶ Spec (CommRingCat.of R)}
        {sG : G ⟶ Spec (CommRingCat.of R)} {sM : M ⟶ Spec (CommRingCat.of R)}
        {f₁ : E ⟶ F} {g₁ : F ⟶ M} {f₂ : E ⟶ G} {g₂ : G ⟶ M}
        (heq : f₁ ≫ g₁ = f₂ ≫ g₂) (hf₁ : f₁ ≫ sF = sE) (hg₁ : g₁ ≫ sM = sF)
        (hf₂ : f₂ ≫ sG = sE) (hg₂ : g₂ ≫ sM = sG)
        (hE : Nonempty (FinAffineCover E)) (hF : Nonempty (FinAffineCover F))
        (hG : Nonempty (FinAffineCover G)) (hM : Nonempty (FinAffineCover M))
        (v : H_dR sM hM n),
        H_dR_pullback hf₁ hE hF n (H_dR_pullback hg₁ hF hM n v) =
          H_dR_pullback hf₂ hE hG n (H_dR_pullback hg₂ hG hM n v) := by
      intro E F G M _ _ _ _ sE sF sG sM f₁ g₁ f₂ g₂ heq hf₁ hg₁ hf₂ hg₂ hE hF hG hM v
      have hcomp_s : (f₁ ≫ g₁) ≫ sM = sE := by rw [Category.assoc, hg₁, hf₁]
      exact (pullback_comp_apply_bridge rfl hf₁ hg₁ hcomp_s hE hF hM n v).trans
        (pullback_comp_apply_bridge heq.symm hf₂ hg₂ hcomp_s hE hG hM n v).symm
    rw [zeroHC_eq] at hw0_ne'
    rw [applyPullbackC_eq, smulHC_eq] at hw0_ω'
    rw [applyPullbackC_eq, negHC_eq] at hw0_σ'
    rw [applyPullbackC_eq, zeroHC_eq] at hw0_D'
    refine ⟨pullback_iso_ne_zero hinv' hinv_s'' hiso'' hB hA n hw0_ne', ?_, ?_, ?_⟩
    · rw [hsq hsq_ω' hωA hiso'' hiso'' hωB hA hA hB hB w0', hw0_ω', map_smul]
    · rw [applyPullbackC_eq, negHC_eq, hsq hsq_σ' hσA hiso'' hiso'' hσB hA hA hB hB w0', hw0_σ', map_neg]
    · rw [applyPullbackC_eq, zeroHC_eq, hsq hsq_j' hjC hiso'' hk'' hjD hC hA hD hB w0', hw0_D', map_zero]
  obtain ⟨hw1_ne, hw1_ω, hw1_σ, hw1_U⟩ :=
    haux hinv hiso' hinv_s' hsq_ω (FptCyclicHomotopy.omegaTK_comp_sT L H hH ζ hζ) hωY
      hsq_σ hσX hσY hsq_j hjU hjV hk'
      (FptCyclicHomotopy.tkHasFinAffineCover L H hH) hY hU hV n ζ w0 hw0_ne hw0_ω hw0_σ hw0_V
  have hw1_mem : H_dR_pullback hiso' (FptCyclicHomotopy.tkHasFinAffineCover L H hH) hY n w0 ∈
      FptCyclicHomotopy.H_dR_cyclic_zeta hH ζ hζ n := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    exact hw1_ω
  exact ⟨⟨_, hw1_mem⟩, fun h0 => hw1_ne (congrArg Subtype.val h0), hw1_σ, hw1_U⟩

private lemma hcK : (@Field.toCommRing K _) = (inferInstance : CommRing K) := rfl

private lemma cyclicToTK_comp_sTK_switch :
    cyclicToTK ≫ sTK =
      sT_cyc ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of K c)) hcK) := by
  simpa using cyclicToTK_comp_sTK

/-- Transport of a top-degree trace functional from `CyclicThreefold K genericH` to `T_K`. -/
def trFunTK_of_cyclic
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (y : H_dR sTK ⟨tkCover4⟩ 6) : K :=
  trCyc (pullbackSwitch hcK cyclicToTK_comp_sTK_switch
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩ 6 y)

theorem trFunTK_of_cyclic_add
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hadd : ∀ x y, trCyc (addHC (c := @Field.toCommRing K _) x y) = trCyc x + trCyc y)
    (y₁ y₂ : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (y₁ + y₂) =
      trFunTK_of_cyclic trCyc y₁ + trFunTK_of_cyclic trCyc y₂ := by
  unfold trFunTK_of_cyclic
  rw [show y₁ + y₂ = addHC y₁ y₂ from rfl,
    pullbackSwitch_add hcK cyclicToTK_comp_sTK_switch _ _ 6 y₁ y₂, hadd]

theorem trFunTK_of_cyclic_smul
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hsmul : ∀ (a : K) x, trCyc (smulHC (c := @Field.toCommRing K _) a x) = a * trCyc x)
    (a : K) (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (a • y) = a * trFunTK_of_cyclic trCyc y := by
  unfold trFunTK_of_cyclic
  rw [show a • y = smulHC a y from rfl,
    pullbackSwitch_smul hcK cyclicToTK_comp_sTK_switch _ _ 6 a y, hsmul]

theorem trFunTK_of_cyclic_omega
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hω : ∀ x, trCyc (applyPullbackC (c := @Field.toCommRing K _)
      (FptCyclicHomotopy.omegaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
        zeta3K zeta3K_sq_add_add_one)
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 x) = trCyc x)
    (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) =
      trFunTK_of_cyclic trCyc y :=
  trFun_pullbackSwitch_invar hcK cyclicToTK_comp_omegaTK.symm cyclicToTK_comp_sTK_switch
    (FptCyclicHomotopy.omegaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
      zeta3K zeta3K_sq_add_add_one)
    omegaTK_comp_sTK
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩ 6
    trCyc hω y

theorem trFunTK_of_cyclic_sigma
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hσ : ∀ x, trCyc (applyPullbackC (c := @Field.toCommRing K _)
      (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
        genericH_sigmaP3)
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 x) = trCyc x)
    (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) =
      trFunTK_of_cyclic trCyc y :=
  trFun_pullbackSwitch_invar hcK cyclicToTK_comp_sigmaTK.symm cyclicToTK_comp_sTK_switch
    (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous genericH_sigmaP3)
    sigmaTK_comp_sTK
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩ 6
    trCyc hσ y

theorem trFunTK_of_cyclic_pi
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (x : H_dR FptNormContactMap.sP3 ⟨FptGysinBindP3.p3StdCover⟩ 6) :
    trFunTK_of_cyclic trCyc
        (H_dR_pullback FptNormContactMap.piTK_comp_sP3 ⟨tkCover4⟩ ⟨FptGysinBindP3.p3StdCover⟩ 6 x) =
      trCyc (applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.piTK_comp_sP3 K FptSymbols.genericH genericH_isHomogeneous)
        ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩
        ⟨FptCyclicHomotopy.p3StdCover K⟩ 6
        (castH_dR hcK (by simpa using sP3_eq_cyclic_sP3) (Subsingleton.elim _ _) 6 x)) :=
  trFun_pullbackSwitch_comp_cov hcK
    (by simpa using sP3_eq_cyclic_sP3)
    (by rw [← tkToCyclic_comp_piTK, ← Category.assoc, cyclicToTK_comp_tkToCyclic, Category.id_comp])
    cyclicToTK_comp_sTK_switch FptNormContactMap.piTK_comp_sP3
    (FptCyclicHomotopy.piTK_comp_sP3 K FptSymbols.genericH genericH_isHomogeneous)
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩
    ⟨FptCyclicHomotopy.p3StdCover K⟩ ⟨FptGysinBindP3.p3StdCover⟩ (Subsingleton.elim _ _) 6 trCyc x

/-- Transport of the nonzero bi-eigenvector `w ∈ H³_{dR}(T_K / K)[ζ₃, -1]` vanishing on `A₀`
to `CyclicThreefold K genericH genericH_isHomogeneous`. -/
theorem exists_nonzero_biEigen_res_A0_cyclic_eq_zero
    (hne : kunnethProj13 FptGysinClass.prodDataCxTK ⟨FptGysinClass.curveCover2⟩ ⟨tkCover4⟩
      hCxTK_cov gammaGlob_biEigen ≠ 0) :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one 3,
      w ≠ 0 ∧
      applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
          genericH_sigmaP3)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        negHC (c := @Field.toCommRing K _) w.1 ∧
      applyPullbackC (c := @Field.toCommRing K _)
        (f := jA0_cyclic_to_openTH ≫ (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι)
        (sX := A0_cyclic.ι ≫ sT_cyc)
        (by rw [Category.assoc]; exact jA0_cyclic_to_openTH_comp_sTH)
        hA0_cyclic_cov
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        zeroHC (c := @Field.toCommRing K _) := by
  obtain ⟨w0, hw0_ne, hw0_ω, hw0_σ, hw0_A0⟩ := exists_nonzero_biEigen_res_A0_eq_zero hne
  have hcomp : (jA0_cyclic_to_openTH ≫ (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι) ≫ cyclicToTK =
      jA0_cyclic_to_A0 ≫ A0_open.ι := by
    rw [jA0_cyclic_to_openTH_comp_ι, jA0_cyclic_to_A0_comp_ι]
  have hsj : jA0_cyclic_to_A0 ≫ (A0_open.ι ≫ sTK) =
      (A0_cyclic.ι ≫ sT_cyc) ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of K c)) hcK) := by
    have h0 : jA0_cyclic_to_A0 ≫ (A0_open.ι ≫ sTK) = A0_cyclic.ι ≫ sT_cyc := by
      rw [← Category.assoc, jA0_cyclic_to_A0_comp_ι, Category.assoc, cyclicToTK_comp_sTK]
    simpa using h0
  exact transport_biEigen_res_zero_field genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one
    (c2 := ⟨inferInstance⟩) hcK
    tkToCyclic_comp_cyclicToTK cyclicToTK_comp_sTK_switch (by simpa using tkToCyclic_comp_sT)
    cyclicToTK_comp_omegaTK omegaTK_comp_sTK
    cyclicToTK_comp_sigmaTK
    (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous genericH_sigmaP3)
    sigmaTK_comp_sTK
    hcomp (by rw [Category.assoc]; exact jA0_cyclic_to_openTH_comp_sTH)
    (rfl : A0_open.ι ≫ sTK = A0_open.ι ≫ sTK) hsj
    ⟨tkCover4⟩ hA0_cyclic_cov hA0_cov 3 w0
    (by rwa [zeroHC_eq])
    ((applyPullbackC_eq omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w0).trans
      (hw0_ω.trans (smulHC_eq zeta3K w0).symm))
    ((applyPullbackC_eq sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w0).trans
      (hw0_σ.trans (negHC_eq w0).symm))
    ((applyPullbackC_eq (f := A0_open.ι) (sY := sTK) rfl hA0_cov ⟨tkCover4⟩ 3 w0).trans
      (hw0_A0.trans zeroHC_eq.symm))

end CohomologyBridge

/-! ## Part 4: Off-Graph Affine Ring Hom `Sec sT A0_cyclic →ₐ[K] CubicExt (ιF genericH)` -/

section OffGraphToCubicFrac

/-- `genericH * F_Z` is nonzero in `MvPolynomial (Fin 4) K`. -/
theorem genericH_mul_F_Z_ne_zero : FptSymbols.genericH * F_Z ≠ 0 := by
  refine mul_ne_zero ?_ F_Z_ne_zero
  intro h0
  obtain ⟨D, hD⟩ := genericH_smoothSextic.jac_irrel
  have hmem := hD 0
  have hp0 : (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH) = {0} := by
    ext q
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; rw [h0, map_zero]
    · rintro rfl; exact ⟨0, by rw [h0, map_zero]⟩
  rw [hp0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
  exact pow_ne_zero D (MvPolynomial.X_ne_zero (R := K) (0 : Fin 4)) hmem

section GenericOffGraph

variable {L : Type} [Field L] [CharZero L]

private abbrev Frac4L (L : Type) [Field L] := FractionRing (MvPolynomial (Fin 4) L)

private abbrev ιFrac4L (L : Type) [Field L] : MvPolynomial (Fin 4) L →ₐ[L] Frac4L L :=
  IsScalarTower.toAlgHom L (MvPolynomial (Fin 4) L) (Frac4L L)

/-- Polymorphic `L`-algebra map from the homogeneous away ring at `H * G` into `CubicExt (ιFrac4L H)`. -/
def valA0ToCubicFracGen (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (hHG_ne : H * G ≠ 0) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    FptCyclicHomotopy.ProjSecAway (FptCyclicHomotopy.tkZeroEquiv L H)
      (FptCyclicHomotopy.ofBaseGraded L H (H * G)) →ₐ[L]
      FptCyclicHomotopy.CubicExt (ιFrac4L L H) := by
  letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  let HG := FptCyclicHomotopy.ofBaseGraded L H (H * G)
  let fBase : FptCyclicHomotopy.CubicExt H →ₐ[L] FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
    FptCyclicHomotopy.CubicExt.map (ιFrac4L L)
  have hne : ιFrac4L L (H * G) ≠ 0 := fun h0 =>
    hHG_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4L L) (h0.trans (map_zero _).symm))
  have hHu : IsUnit (fBase HG) := by
    have h1 : fBase HG =
        FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) := by
      apply FptCyclicHomotopy.CubicExt.ext
      · rfl
      · exact map_zero (ιFrac4L L)
      · exact map_zero (ιFrac4L L)
    rw [h1]
    exact hne.isUnit.map (FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H))
  let liftHG : Localization.Away HG →ₐ[L] FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
    { toRingHom := IsLocalization.Away.lift HG hHu
      commutes' := fun c => by
        change IsLocalization.Away.lift HG hHu
            (algebraMap (FptCyclicHomotopy.CubicExt H) _
              (algebraMap L (FptCyclicHomotopy.CubicExt H) c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact fBase.commutes c }
  exact liftHG.comp
    { toRingHom := FptCyclicHomotopy.ProjSecAway.valHom (FptCyclicHomotopy.tkZeroEquiv L H) HG
      commutes' := fun _ => rfl }

/-- Exact evaluation of `valA0ToCubicFracGen` on homogeneous fractions `x / (H * G)^n`. -/
theorem valA0ToCubicFracGen_mk (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (dG : ℕ) (hG : G.IsHomogeneous dG) (hHG_ne : H * G ≠ 0) (n : ℕ)
    (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) L) H)
    (hx : x ∈ FptCyclicHomotopy.cyclicGrading L H (n • (6 + dG))) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    valA0ToCubicFracGen H G hH hHG_ne
        (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
          ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) n x hx) =
      ⟨(ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L x.p0,
       (ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L x.p1,
       (ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L x.p2⟩ := by
  let _ : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  let HG := FptCyclicHomotopy.ofBaseGraded L H (H * G)
  let fBase : FptCyclicHomotopy.CubicExt H →ₐ[L] FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
    FptCyclicHomotopy.CubicExt.map (ιFrac4L L)
  have hne : ιFrac4L L (H * G) ≠ 0 := fun h0 =>
    hHG_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4L L) (h0.trans (map_zero _).symm))
  have hu : IsUnit (FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G))) :=
    hne.isUnit.map (FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H))
  apply (hu.pow n).mul_right_cancel
  have hHu : IsUnit (fBase.toRingHom HG) := by
    have h1 : fBase HG =
        FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) := by
      apply FptCyclicHomotopy.CubicExt.ext
      · rfl
      · exact map_zero (ιFrac4L L)
      · exact map_zero (ιFrac4L L)
    change IsUnit (fBase HG)
    rw [h1]; exact hu
  have hlift : ∀ y : FptCyclicHomotopy.CubicExt H,
      IsLocalization.Away.lift HG hHu
        (algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) y) = fBase y :=
    fun y => IsLocalization.Away.lift_eq HG hHu y
  have hofHG : fBase (HG ^ n) =
      FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) ^ n := by
    rw [map_pow]; congr 1
    apply FptCyclicHomotopy.CubicExt.ext
    · rfl
    · exact map_zero (ιFrac4L L)
    · exact map_zero (ιFrac4L L)
  change IsLocalization.Away.lift HG hHu
      (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) n x hx).val *
      FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) ^ n = _
  conv_lhs => rw [← hofHG, ← hlift (HG ^ n), ← map_mul, HomogeneousLocalization.Away.val_mk]
  have hcan : (Localization.mk x (⟨HG ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers HG) : Localization.Away HG) *
      algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) (HG ^ n) =
      algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) x := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  change IsLocalization.Away.lift HG hHu
      ((Localization.mk x (⟨HG ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers HG) : Localization.Away HG) *
        algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) (HG ^ n)) = _
  rw [hcan, hlift x]
  have hpow_base : FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H)
      (ιFrac4L L (H * G)) ^ n = ⟨ιFrac4L L (H * G) ^ n, 0, 0⟩ := by
    rw [← map_pow]; rfl
  rw [hpow_base]
  have hcancel : ∀ a : Frac4L L,
      (ιFrac4L L (H * G))⁻¹ ^ n * a * (ιFrac4L L (H * G)) ^ n = a := fun a => by
    calc (ιFrac4L L (H * G))⁻¹ ^ n * a * (ιFrac4L L (H * G)) ^ n
        = a * ((ιFrac4L L (H * G))⁻¹ * ιFrac4L L (H * G)) ^ n := by rw [mul_pow]; ring
      _ = a := by rw [inv_mul_cancel₀ hne, one_pow, mul_one]
  apply FptCyclicHomotopy.CubicExt.ext <;>
    simp only [fBase, FptCyclicHomotopy.CubicExt.map,
      FptCyclicHomotopy.CubicExt.mul_p0, FptCyclicHomotopy.CubicExt.mul_p1,
      FptCyclicHomotopy.CubicExt.mul_p2, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, mul_zero, add_zero, zero_add, sub_zero] <;>
    exact (hcancel _).symm

/-- Polymorphic `L`-algebra map `Sec (sT L H hH) D_+(H * G) →ₐ[L] CubicExt (ιFrac4L L H)`. -/
abbrev secA0ToCubicFracGen (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (dG : ℕ) (hG : G.IsHomogeneous dG) (hHG_ne : H * G ≠ 0) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    Sec (FptCyclicHomotopy.sT L H hH)
      (Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G))) →ₐ[L]
      FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
  letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  (valA0ToCubicFracGen H G hH hHG_ne).comp
    (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
      ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega)).symm.toAlgHom

private lemma secA0ToCubicFracGen_comp_res_openTH_aux (H G : MvPolynomial (Fin 4) L)
    (hH : H.IsHomogeneous 6) (dG : ℕ) (hG : G.IsHomogeneous dG)
    (hle_open :
      letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
        FptCyclicHomotopy.cyclicGradedRing L H hH
      Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) ≤ FptCyclicHomotopy.openTH hH)
    (valF :
      letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
        FptCyclicHomotopy.cyclicGradedRing L H hH
      FptCyclicHomotopy.ProjSecAway (FptCyclicHomotopy.tkZeroEquiv L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) →ₐ[L]
        FptCyclicHomotopy.CubicExt (ιFrac4L L H))
    (n : ℕ) (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) L) H)
    (hx : x ∈ FptCyclicHomotopy.cyclicGrading L H (n • 6)) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    (valF.comp
      (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega)).symm.toAlgHom)
        (secRes (FptCyclicHomotopy.sT L H hH) hle_open
          (FptCyclicHomotopy.secEquivOfEq (FptCyclicHomotopy.sT L H hH)
            (FptCyclicHomotopy.openTH_eq_basicOpen hH).symm
            (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
              ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
              (by omega)
              (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
                ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
                n x hx)))) =
      valF (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) n
        (x * FptCyclicHomotopy.ofBaseGraded L H G ^ n)
        (by
          have h1 := SetLike.mul_mem_graded hx
            (SetLike.pow_mem_graded n ((FptCyclicHomotopy.ofBaseGraded L H).map_mem hG))
          rwa [show n • 6 + n • dG = n • (6 + dG) by simp only [smul_eq_mul]; ring] at h1)) := by
  let _ : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  have hmul : FptCyclicHomotopy.ofBaseGraded L H (H * G) =
      FptCyclicHomotopy.ofBaseGraded L H H * FptCyclicHomotopy.ofBaseGraded L H G :=
    map_mul (FptCyclicHomotopy.ofBaseGraded L H) H G
  have hG_mem : FptCyclicHomotopy.ofBaseGraded L H G ∈ FptCyclicHomotopy.cyclicGrading L H dG :=
    (FptCyclicHomotopy.ofBaseGraded L H).map_mem hG
  have hH_mem : FptCyclicHomotopy.ofBaseGraded L H H ∈ FptCyclicHomotopy.cyclicGrading L H 6 :=
    (FptCyclicHomotopy.ofBaseGraded L H).map_mem hH
  have hle_basic : Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) ≤
      Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H) (FptCyclicHomotopy.ofBaseGraded L H H) := by
    rw [hmul, Proj.basicOpen_mul]; exact inf_le_left
  let z : FptCyclicHomotopy.ProjSecAway (FptCyclicHomotopy.tkZeroEquiv L H)
      (FptCyclicHomotopy.ofBaseGraded L H H) :=
    HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H) hH_mem n x hx
  have hres_comp : secRes (FptCyclicHomotopy.sT L H hH) hle_open
        (FptCyclicHomotopy.secEquivOfEq (FptCyclicHomotopy.sT L H hH)
          (FptCyclicHomotopy.openTH_eq_basicOpen hH).symm
          (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H) hH_mem (by omega) z)) =
      secRes (FptCyclicHomotopy.sProj (FptCyclicHomotopy.tkZeroEquiv L H)) hle_basic
        (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H) hH_mem (by omega) z) := by
    change ((secRes (FptCyclicHomotopy.sT L H hH) hle_open).comp
      (secRes (FptCyclicHomotopy.sT L H hH) (le_of_eq (FptCyclicHomotopy.openTH_eq_basicOpen hH)))) _ = _
    rw [secRes_comp]; rfl
  rw [hres_comp]
  have hproj_res := FptCyclicHomotopy.projBasicOpenSecEquiv_res
    (FptCyclicHomotopy.tkZeroEquiv L H) hH_mem (by omega) hG_mem hmul hle_basic z
  rw [hproj_res]
  change valF
    ((FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega)).symm
      ((FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega))
        (FptCyclicHomotopy.projAwayMapAlg (FptCyclicHomotopy.tkZeroEquiv L H) hG_mem hmul z))) = _
  rw [AlgEquiv.symm_apply_apply]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [FptCyclicHomotopy.val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]

/-- Polymorphic compatibility of `secA0ToCubicFracGen` with restriction from `openTH`. -/
theorem secA0ToCubicFracGen_comp_res_openTH_mk (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (dG : ℕ) (hG : G.IsHomogeneous dG) (hHG_ne : H * G ≠ 0) (hG_ne : G ≠ 0)
    (hle_open :
      letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
        FptCyclicHomotopy.cyclicGradedRing L H hH
      Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) ≤ FptCyclicHomotopy.openTH hH)
    (n : ℕ) (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) L) H)
    (hx : x ∈ FptCyclicHomotopy.cyclicGrading L H (n • 6)) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    secA0ToCubicFracGen H G hH dG hG hHG_ne
        (secRes (FptCyclicHomotopy.sT L H hH) hle_open
          (FptCyclicHomotopy.secEquivOfEq (FptCyclicHomotopy.sT L H hH)
            (FptCyclicHomotopy.openTH_eq_basicOpen hH).symm
            (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
              ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
              (by omega)
              (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
                ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
                n x hx)))) =
      ⟨(ιFrac4L L H)⁻¹ ^ n * ιFrac4L L x.p0,
       (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L x.p1,
       (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L x.p2⟩ := by
  let _ : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  refine (secA0ToCubicFracGen_comp_res_openTH_aux H G hH dG hG hle_open
      (valA0ToCubicFracGen H G hH hHG_ne) n x hx).trans ?_
  rw [valA0ToCubicFracGen_mk H G hH dG hG hHG_ne]
  have hG_ne_F : ιFrac4L L G ≠ 0 := fun h0 =>
    hG_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4L L) (h0.trans (map_zero _).symm))
  have hofG_pow : FptCyclicHomotopy.ofBaseGraded L H G ^ n =
      FptCyclicHomotopy.ofBaseGraded L H (G ^ n) :=
    (map_pow (FptCyclicHomotopy.ofBaseGraded L H) G n).symm
  rw [hofG_pow]
  have hmul_comp : ∀ (a : MvPolynomial (Fin 4) L),
      (ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L (a * G ^ n) = (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L a := fun a => by
    rw [map_mul, mul_inv, mul_pow, map_mul, map_pow]
    calc (ιFrac4L L H)⁻¹ ^ n * (ιFrac4L L G)⁻¹ ^ n * (ιFrac4L L a * ιFrac4L L G ^ n)
        = (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L a * ((ιFrac4L L G)⁻¹ * ιFrac4L L G) ^ n := by
          rw [mul_pow]; ring
      _ = (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L a := by
          rw [inv_mul_cancel₀ hG_ne_F, one_pow, mul_one]
  have hmul_ofBase : ∀ (a : MvPolynomial (Fin 4) L),
      x * FptCyclicHomotopy.ofBaseGraded L H a = ⟨x.p0 * a, x.p1 * a, x.p2 * a⟩ := fun a => by
    apply FptCyclicHomotopy.CubicExt.ext <;>
      simp [FptCyclicHomotopy.CubicExt.mul_p0, FptCyclicHomotopy.CubicExt.mul_p1,
        FptCyclicHomotopy.CubicExt.mul_p2, FptCyclicHomotopy.ofBaseGraded,
        FptCyclicHomotopy.CubicExt.ofBase]
  rw [hmul_ofBase]
  apply FptCyclicHomotopy.CubicExt.ext <;> exact hmul_comp _

end GenericOffGraph

/-- Canonical `K`-algebra homomorphism `Sec sT A0_cyclic →ₐ[K] CubicExt (ιFrac4L K genericH)`. -/
abbrev secA0CyclicToCubicFrac :=
  secA0ToCubicFracGen FptSymbols.genericH F_Z genericH_isHomogeneous F_Z_deg F_Z_isHomogeneous
    genericH_mul_F_Z_ne_zero

/-- Compatibility of `secA0CyclicToCubicFrac` with restriction from `openTH` via
`projBasicOpenSecEquiv`: sending `x / H^n` on `openTH` to `A0_cyclic` and then into
`CubicExt (ιFrac4L K genericH)` yields `(ιFrac4L K H)⁻¹ ^ n * ιFrac4L K x`. -/
theorem secA0CyclicToCubicFrac_comp_res_openTH_mk (n : ℕ)
    (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) K) FptSymbols.genericH)
    (hx : x ∈ cycGrad (n • 6)) :
    secA0CyclicToCubicFrac
        (secRes sT_cyc A0_cyclic_le_openTH
          (FptCyclicHomotopy.secEquivOfEq sT_cyc
            (FptCyclicHomotopy.openTH_eq_basicOpen genericH_isHomogeneous).symm
            (FptCyclicHomotopy.projBasicOpenSecEquiv
              (FptCyclicHomotopy.tkZeroEquiv K FptSymbols.genericH)
              ((FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH).map_mem
                (FptCyclicHomotopy.mem_P3Grad_of_isHomog K genericH_isHomogeneous))
              (by omega)
              (HomogeneousLocalization.Away.mk cycGrad
                ((FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH).map_mem
                  (FptCyclicHomotopy.mem_P3Grad_of_isHomog K genericH_isHomogeneous))
                n x hx)))) =
      ⟨(ιFrac4L K FptSymbols.genericH)⁻¹ ^ n * ιFrac4L K x.p0,
       (ιFrac4L K FptSymbols.genericH)⁻¹ ^ n * ιFrac4L K x.p1,
       (ιFrac4L K FptSymbols.genericH)⁻¹ ^ n * ιFrac4L K x.p2⟩ :=
  secA0ToCubicFracGen_comp_res_openTH_mk FptSymbols.genericH F_Z genericH_isHomogeneous F_Z_deg
    F_Z_isHomogeneous genericH_mul_F_Z_ne_zero F_Z_ne_zero A0_cyclic_le_openTH n x hx

end OffGraphToCubicFrac

end FptDerivedBridge

end
