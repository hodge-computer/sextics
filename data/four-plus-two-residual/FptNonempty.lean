import Proposal.FptJacobianFrame
import Proposal.FptHomotopyProject

/-!
# Nonemptiness of the generic 48-dimensional rational realization kernel

Embeds the 50-parameter rational function field `K₅₀ = Frac(ℚ[Sextic ⊕ Fin 6])`
into `GenericField = Frac(ℂ[Fin 44])` by sending the 44 sextic coordinates to
the shifted universal sextic coordinates and the 6 slice coordinates to six
`ℚ`-algebraically independent complex numbers. Transporting the separated
norm-contact relation `(P₀, w)` along this embedding produces a nonzero
`(12, 1)`-homogeneous polynomial `P₀ ∉ J_{genericH}` whose pole-order-2 symbol
vanishes under `FptSymbols.rationalRealize`, yielding a nonzero vector in
`FptSymbols.genericFrameKernel`.
-/

set_option autoImplicit false

namespace FptNonempty

open MvPolynomial Module
  DoubleOctic.Grading DoubleOctic.Labels DoubleOctic.Rank DoubleOctic.Directions DoubleOctic.Euler
  DoubleOctic.Homotopy DoubleOctic.Separation DoubleOctic.Projection DoubleOctic.Differential
  KoszulTrace.GradedChart
  FptMonomials FptSymbols FptJacobianFrame FptSexticNormal FptNormContactData
  FptNormContactFamily FptHomotopyProject

noncomputable section

section MonomialEquiv

private theorem E44_wt (e : Fin 44) : wt (toExp (E44 e)) = sextic := by
  have hd := E44_deg e
  have hp := E44_even e
  unfold wt sextic totalDeg yParity at *
  ext
  · change (E44 e 0 : ℤ) + E44 e 1 + E44 e 2 + E44 e 3 = 6
    omega
  · change (E44 e 2 : ZMod 2) + E44 e 3 = 0
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hp

/-- Bijection between `Fin 44` (`FptMonomials.E44`) and `Sextic = Label (6, 0)`. -/
def e44Equiv : Fin 44 ≃ Sextic :=
  Equiv.ofBijective (fun e => ⟨toExp (E44 e), E44_wt e⟩) <| by
    have hinj : Function.Injective (fun e : Fin 44 => (⟨toExp (E44 e), E44_wt e⟩ : Sextic)) := by
      intro a b h
      exact E44_injective (toExp_injective (congrArg Subtype.val h))
    have hcard : Fintype.card (Fin 44) = Fintype.card Sextic := by
      rw [Fintype.card_fin, count_sextic]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

@[simp] theorem e44Equiv_val (e : Fin 44) : (e44Equiv e).val = toExp (E44 e) := rfl

end MonomialEquiv

section ComplexTranscendence

private theorem not_countable_real : ¬ Countable ℝ := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat ℝ
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun n p =>
    let m₁ := (2 * p.1 + p.2) / 3
    let m₂ := (p.1 + 2 * p.2) / 3
    if f n < m₂ then (m₂, p.2) else (p.1, m₁)
  let seg : ℕ → ℝ × ℝ := Nat.rec (0, 1) step
  let a : ℕ → ℝ := fun n => (seg n).1
  let b : ℕ → ℝ := fun n => (seg n).2
  have hlt : ∀ n, a n < b n := by
    intro n
    induction n with
    | zero => show (0 : ℝ) < 1; norm_num
    | succ n ih =>
      change (step n (seg n)).1 < (step n (seg n)).2
      dsimp only [step]
      split_ifs <;> linarith
  have ha_step : ∀ n, a n ≤ a (n + 1) := by
    intro n
    have := hlt n
    change a n ≤ (step n (seg n)).1
    dsimp only [step]
    split_ifs <;> linarith
  have hb_step : ∀ n, b (n + 1) ≤ b n := by
    intro n
    have := hlt n
    change (step n (seg n)).2 ≤ b n
    dsimp only [step]
    split_ifs <;> linarith
  have ha_mono : Monotone a := monotone_nat_of_le_succ ha_step
  have hb_anti : Antitone b := antitone_nat_of_succ_le hb_step
  have hab : ∀ m n, a m < b n := by
    intro m n
    rcases le_total m n with hmn | hnm
    · exact lt_of_le_of_lt (ha_mono hmn) (hlt n)
    · exact lt_of_lt_of_le (hlt m) (hb_anti hnm)
  let x : ℝ := sSup (Set.range a)
  have hbdd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨m, rfl⟩; exact le_of_lt (hab m 0)⟩
  have hne : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  have hax : ∀ n, a n ≤ x := fun n => le_csSup hbdd ⟨n, rfl⟩
  have hxb : ∀ n, x ≤ b n := fun n => csSup_le hne (by rintro _ ⟨m, rfl⟩; exact le_of_lt (hab m n))
  obtain ⟨n, hn⟩ := hf x
  have hln := hlt n
  have hax1 := hax (n + 1)
  have hxb1 := hxb (n + 1)
  change (step n (seg n)).1 ≤ x at hax1
  change x ≤ (step n (seg n)).2 at hxb1
  dsimp only [step] at hax1 hxb1
  split_ifs at hax1 hxb1 with hcmp
  · linarith
  · linarith

private theorem not_countable_complex : ¬ Countable ℂ := fun _h =>
  not_countable_real (Function.Injective.countable (f := Complex.ofReal) Complex.ofReal_injective)

/-- Existence of `n` complex numbers algebraically independent over `ℚ`. -/
theorem exists_algIndep_complex (n : ℕ) :
    ∃ α : Fin n → ℂ, AlgebraicIndependent ℚ α := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q h
    have he (r : MvPolynomial (Fin 0) ℚ) :
        aeval (Fin.elim0 : Fin 0 → ℂ) r = algebraMap ℚ ℂ (r.coeff 0) := by
      rw [show r = C (r.coeff 0) from by
        ext a; rw [Subsingleton.elim a 0]; simp]
      simp
    rw [he p, he q] at h
    have hcoeff : p.coeff 0 = q.coeff 0 := (algebraMap ℚ ℂ).injective h
    ext a
    rw [Subsingleton.elim a 0, hcoeff]
  | succ n ih =>
    obtain ⟨α, hα⟩ := ih
    let f : MvPolynomial (Fin n) ℚ →+* ℂ := (MvPolynomial.aeval α).toRingHom
    have hf_inj : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp hα
    let bad : Set ℂ := ⋃ (p : {p : Polynomial (MvPolynomial (Fin n) ℚ) // p ≠ 0}),
      {z : ℂ | Polynomial.eval z (p.val.map f) = 0}
    have : Countable (MvPolynomial (Fin n) ℚ) := by
      classical
      refine Function.Injective.countable
        (f := fun p : MvPolynomial (Fin n) ℚ =>
          p.support.image (fun a => (fun i : Fin n => a i, p.coeff a))) ?_
      intro p q h
      dsimp only at h
      apply MvPolynomial.ext
      intro a
      by_cases hp : p.coeff a = 0
      · by_cases hq : q.coeff a = 0
        · rw [hp, hq]
        · exfalso
          have hmem : (fun i => a i, q.coeff a) ∈
              q.support.image (fun b => (fun i => b i, q.coeff b)) :=
            Finset.mem_image.mpr ⟨a, MvPolynomial.mem_support_iff.mpr hq, rfl⟩
          rw [← h, Finset.mem_image] at hmem
          obtain ⟨b, _, hba⟩ := hmem
          have hab : b = a := Finsupp.ext (congrFun (Prod.mk.inj hba).1)
          subst hab
          exact hq ((Prod.mk.inj hba).2.symm.trans hp)
      · have hmem : (fun i => a i, p.coeff a) ∈
            p.support.image (fun b => (fun i => b i, p.coeff b)) :=
          Finset.mem_image.mpr ⟨a, MvPolynomial.mem_support_iff.mpr hp, rfl⟩
        rw [h, Finset.mem_image] at hmem
        obtain ⟨b, _, hba⟩ := hmem
        have hab : b = a := Finsupp.ext (congrFun (Prod.mk.inj hba).1)
        subst hab
        exact (Prod.mk.inj hba).2.symm
    have : Countable (Polynomial (MvPolynomial (Fin n) ℚ)) := by
      classical
      refine Function.Injective.countable
        (f := fun p : Polynomial (MvPolynomial (Fin n) ℚ) =>
          p.support.image (fun k => (k, p.coeff k))) ?_
      intro p q h
      dsimp only at h
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro k
      by_cases hp : p.coeff k = 0
      · by_cases hq : q.coeff k = 0
        · rw [hp, hq]
        · exfalso
          have hmem : (k, q.coeff k) ∈ q.support.image (fun j => (j, q.coeff j)) :=
            Finset.mem_image.mpr ⟨k, Polynomial.mem_support_iff.mpr hq, rfl⟩
          rw [← h, Finset.mem_image] at hmem
          obtain ⟨j, _, hjk⟩ := hmem
          obtain ⟨rfl, hval⟩ := Prod.mk.inj hjk
          exact hq (hval.symm.trans hp)
      · have hmem : (k, p.coeff k) ∈ p.support.image (fun j => (j, p.coeff j)) :=
          Finset.mem_image.mpr ⟨k, Polynomial.mem_support_iff.mpr hp, rfl⟩
        rw [h, Finset.mem_image] at hmem
        obtain ⟨j, _, hjk⟩ := hmem
        obtain ⟨rfl, hval⟩ := Prod.mk.inj hjk
        exact hval.symm
    have hbad_count : bad.Countable := by
      apply Set.countable_iUnion
      intro p
      have hne : p.val.map f ≠ 0 := by
        intro hz
        apply p.property
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro k
        have := congrArg (fun q : Polynomial ℂ => q.coeff k) hz
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact hf_inj (this.trans (map_zero f).symm)
      have hsub : {z : ℂ | Polynomial.eval z (p.val.map f) = 0} ⊆
          ↑(p.val.map f).roots.toFinset := by
        intro z hz
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot]
        exact hz
      exact (Finset.countable_toSet _).mono hsub
    have hex : ∃ z : ℂ, z ∉ bad := by
      by_contra h
      push Not at h
      have huniv : (Set.univ : Set ℂ) ⊆ bad := fun z _ => h z
      exact not_countable_complex ((Set.countable_univ_iff).mp (hbad_count.mono huniv))
    obtain ⟨z, hz⟩ := hex
    refine ⟨Fin.snoc α z, ?_⟩
    rw [algebraicIndependent_iff]
    intro q hq
    let p : Polynomial (MvPolynomial (Fin n) ℚ) := finSuccEquivLast ℚ n q
    have hev : Polynomial.eval z (p.map f) = aeval (Fin.snoc α z) q := by
      have hcomm : ∀ r : MvPolynomial (Fin (n + 1)) ℚ,
          Polynomial.eval z ((finSuccEquivLast ℚ n r).map f) =
            aeval (Fin.snoc α z) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp [f, finSuccEquivLast_C]
        | add a b ha hb => simp [map_add, Polynomial.eval_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ha]
          suffices hX : Polynomial.eval z ((finSuccEquivLast ℚ n (X i)).map f) =
              aeval (Fin.snoc α z) (X i) by rw [hX]
          cases i using Fin.lastCases with
          | last =>
            rw [finSuccEquivLast_X_last, Polynomial.map_X, Polynomial.eval_X, aeval_X,
              Fin.snoc_last]
          | cast j =>
            rw [finSuccEquivLast_X_castSucc, Polynomial.map_C, Polynomial.eval_C, aeval_X,
              Fin.snoc_castSucc]
            simp [f]
      exact hcomm q
    have hp0 : p = 0 := by
      by_contra hne
      apply hz
      exact Set.mem_iUnion.mpr ⟨⟨p, hne⟩, hev.trans hq⟩
    exact (finSuccEquivLast ℚ n).injective (hp0.trans (map_zero _).symm)

end ComplexTranscendence

section FieldEmbedding

private def fermatShift (e : Fin 44) : ℂ :=
  (((fermat6 ℚ).coeff (e44Equiv e).val : ℚ) : ℂ)

private def embedPts (α : Fin 6 → ℂ) : NCBase → ParamPoly :=
  Sum.elim (fun a => X (e44Equiv.symm a) - C (fermatShift (e44Equiv.symm a))) (fun k => C (α k))

private theorem embedPts_algIndep (α : Fin 6 → ℂ) (hα : AlgebraicIndependent ℚ α) :
    AlgebraicIndependent ℚ (embedPts α) := by
  let τ : ParamPoly →ₐ[ℂ] ParamPoly := aeval (fun e : Fin 44 => X e + C (fermatShift e))
  have hτ_pts (b : NCBase) :
      τ (embedPts α b) = Sum.elim (fun a => X (e44Equiv.symm a)) (fun k => C (α k)) b := by
    cases b with
    | inl a => simp [embedPts, τ]
    | inr k => simp [embedPts, τ]
  rw [algebraicIndependent_iff]
  intro p hp
  have hτ0 : aeval (Sum.elim (fun a : Sextic => (X (e44Equiv.symm a) : ParamPoly))
      (fun k : Fin 6 => (C (α k) : ParamPoly))) p = 0 := by
    have hc : (τ.restrictScalars ℚ).comp (aeval (embedPts α)) =
        aeval (Sum.elim (fun a : Sextic => (X (e44Equiv.symm a) : ParamPoly))
          (fun k : Fin 6 => (C (α k) : ParamPoly))) := by
      apply MvPolynomial.algHom_ext
      intro b
      simp [hτ_pts]
    have := DFunLike.congr_fun hc p
    rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', hp, map_zero] at this
    exact this.symm
  let eqv : MvPolynomial NCBase ℚ →ₐ[ℚ] MvPolynomial Sextic (MvPolynomial (Fin 6) ℚ) :=
    aeval (Sum.elim (fun a : Sextic => (X a : MvPolynomial Sextic (MvPolynomial (Fin 6) ℚ)))
      (fun k : Fin 6 => C (X k)))
  let eqvInv : MvPolynomial Sextic (MvPolynomial (Fin 6) ℚ) →+* MvPolynomial NCBase ℚ :=
    eval₂Hom (aeval (fun k : Fin 6 => (X (.inr k) : MvPolynomial NCBase ℚ))).toRingHom
      (fun a : Sextic => X (.inl a))
  have heqv_left : ∀ r : MvPolynomial NCBase ℚ, eqvInv (eqv r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [eqv, eqvInv]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul_X x b hx =>
      rw [map_mul, map_mul, hx]
      suffices hX : eqvInv (eqv (X b)) = X b by rw [hX]
      cases b with
      | inl a => simp [eqv, eqvInv]
      | inr k => simp [eqv, eqvInv]
  let q : MvPolynomial Sextic (MvPolynomial (Fin 6) ℚ) := eqv p
  have hgen : ∀ r : MvPolynomial NCBase ℚ,
      (aeval (Sum.elim (fun a : Sextic => (X (e44Equiv.symm a) : ParamPoly))
        (fun k : Fin 6 => (C (α k) : ParamPoly))) r) =
      MvPolynomial.rename e44Equiv.symm (MvPolynomial.map (aeval α).toRingHom (eqv r)) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [eqv]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul_X x b hx =>
      rw [map_mul, map_mul, map_mul, map_mul, hx]
      suffices hX : (aeval (Sum.elim (fun a : Sextic => (X (e44Equiv.symm a) : ParamPoly))
          (fun k : Fin 6 => (C (α k) : ParamPoly))) (X b)) =
          MvPolynomial.rename e44Equiv.symm (MvPolynomial.map (aeval α).toRingHom (eqv (X b))) by
        rw [hX]
      cases b with
      | inl a => simp [eqv]
      | inr k => simp [eqv]
  have hq0 : q = 0 := by
    apply MvPolynomial.ext
    intro m
    have hm := congrArg (fun s : ParamPoly => s.coeff (Finsupp.mapDomain e44Equiv.symm m))
      (hgen p)
    rw [hτ0, show (0 : ParamPoly).coeff _ = 0 from rfl,
      MvPolynomial.coeff_rename_mapDomain _ e44Equiv.symm.injective,
      MvPolynomial.coeff_map] at hm
    exact (algebraicIndependent_iff.mp hα _ hm.symm).trans rfl
  have hp0 : eqvInv (eqv p) = 0 := by
    change eqvInv q = 0
    rw [hq0, map_zero]
  exact (heqv_left p).symm.trans hp0

private theorem exists_embedding_into_frac
    (K₅₀ G : Type) [Field K₅₀] [CharZero K₅₀]
    [Algebra (MvPolynomial NCBase ℚ) K₅₀] [IsFractionRing (MvPolynomial NCBase ℚ) K₅₀]
    [Field G] [CharZero G] [Algebra ParamPoly G] [IsFractionRing ParamPoly G] :
    ∃ φ : K₅₀ →+* G,
      MvPolynomial.map φ (univSextic K₅₀) =
        MvPolynomial.map (algebraMap ParamPoly G) (universalH ℂ) := by
  obtain ⟨α, hα⟩ := exists_algIndep_complex 6
  have hind : AlgebraicIndependent ℚ (embedPts α) := embedPts_algIndep α hα
  let toG : ParamPoly →+* G := algebraMap ParamPoly G
  have htoG_inj : Function.Injective toG := IsFractionRing.injective ParamPoly G
  have hqG (c : ℚ) : algebraMap ℚ G c = toG (C (c : ℂ)) := by
    have h1 : (toG.comp (C : ℂ →+* ParamPoly)) (c : ℂ) = (c : G) :=
      map_ratCast (toG.comp (C : ℂ →+* ParamPoly)) c
    exact (eq_ratCast (algebraMap ℚ G) c).trans h1.symm
  have hmap_toG : ∀ r : MvPolynomial NCBase ℚ,
      aeval (toG ∘ embedPts α) r = toG (aeval (embedPts α) r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, aeval_C]
      exact hqG c
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul_X x b hx => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hx]; rfl
  have hindG : AlgebraicIndependent ℚ (toG ∘ embedPts α) := by
    rw [algebraicIndependent_iff]
    intro p hp
    rw [hmap_toG p] at hp
    exact algebraicIndependent_iff.mp hind p (htoG_inj (hp.trans (map_zero toG).symm))
  have hhtG := algebraicIndependent_iff_injective_aeval.mp hindG
  let φAlg : K₅₀ →ₐ[ℚ] G := IsFractionRing.liftAlgHom hhtG
  refine ⟨φAlg.toRingHom, ?_⟩
  have hφ_var (b : NCBase) : φAlg.toRingHom (variableAt K₅₀ b) = toG (embedPts α b) := by
    have h1 := IsFractionRing.lift_algebraMap (K := K₅₀) hhtG (X b)
    exact h1.trans (aeval_X _ b)
  have hcomp : φAlg.toRingHom ∘ variableAt K₅₀ = toG ∘ embedPts α := funext hφ_var
  rw [univSextic, ncFamily_map, hcomp, ncFamily]
  have hferm : fermat6 G =
      assemble sextic (fun a => toG (C (fermatShift (e44Equiv.symm a)))) := by
    have h1 : fermat6 G = MvPolynomial.map (algebraMap ℚ G) (fermat6 ℚ) := (fermat6_map _).symm
    rw [h1, ← assemble_coeff (pure_fermat6 (K := ℚ))]
    simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_monomial]
    apply Finset.sum_congr rfl
    intro a _
    refine congrArg (monomial a.val) ?_
    simp only [fermatShift, e44Equiv.apply_symm_apply]
    exact hqG ((fermat6 ℚ).coeff a.val)
  rw [hferm]
  simp only [Function.comp_apply, embedPts, Sum.elim_inl, assemble, LinearMap.coe_mk, AddHom.coe_mk,
    map_sub, ← Finset.sum_add_distrib]
  trans (∑ a : Sextic, monomial a.val (toG (X (e44Equiv.symm a))))
  · apply Finset.sum_congr rfl
    intro a _
    exact add_sub_cancel _ _
  · rw [← e44Equiv.sum_comp]
    simp only [e44Equiv_val, Equiv.symm_apply_apply, universalH, map_sum, map_monomial]
    rfl

/-- Embed `K₅₀ = Frac(ℚ[NCBase])` into `GenericField = Frac(ℂ[Fin 44])`,
mapping `univSextic K₅₀` identically onto `FptSymbols.genericH`. -/
theorem exists_embedding_into_genericField :
    let K₅₀ := FractionRing (MvPolynomial NCBase ℚ)
    ∃ φ : K₅₀ →+* GenericField,
      MvPolynomial.map φ (univSextic K₅₀) = genericH :=
  exists_embedding_into_frac (FractionRing (MvPolynomial NCBase ℚ)) GenericField

end FieldEmbedding

section KernelWitness

/-- Transport `P ∉ gradient H` across any field homomorphism `φ : K →+* G`. -/
private theorem not_mem_gradient_map {K G : Type*} [Field K] [Field G] (φ : K →+* G)
    (H P : Poly K) (hP : P ∉ gradient H) :
    MvPolynomial.map φ P ∉ gradient (MvPolynomial.map φ H) := by
  let : Algebra K G := φ.toAlgebra
  obtain ⟨r, hr1⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : G) ≠ 0)
  have hproj_map (q : Poly K) : project r (MvPolynomial.map φ q) = q := by
    ext a
    rw [project_coeff, coeff_map]
    change r (algebraMap K G (q.coeff a)) = q.coeff a
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hr1, smul_eq_mul, mul_one]
  intro hmem
  apply hP
  rw [gradient, Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hproj := congrArg (project r) hc
  rw [hproj_map, map_sum] at hproj
  rw [← hproj]
  apply Ideal.sum_mem
  intro i _
  have hp : partialD G i (MvPolynomial.map φ H) = MvPolynomial.map φ (partialD K i H) :=
    pderiv_map
  rw [hp, mul_comm]
  change project r (MvPolynomial.map (algebraMap K G) (partialD K i H) * c i) ∈ gradient H
  rw [project_mul]
  exact Ideal.mul_mem_right _ _ (derivative_mem H i)

/-- Transport a `twistedDiv` identity across any field homomorphism `φ : K →+* G`. -/
private theorem twistedDiv_map {K G : Type*} [Field K] [Field G] [CharZero K] [CharZero G]
    (φ : K →+* G) (H P : Poly K) (w : Fin 4 → FractionRing (Poly K))
    (hw : FptSymbols.twistedDiv H w =
      (10 / 9 : FractionRing (Poly K)) *
        algebraMap (Poly K) (FractionRing (Poly K)) P *
        (algebraMap (Poly K) (FractionRing (Poly K)) H)⁻¹) :
    ∃ W : Fin 4 → FractionRing (Poly G),
      FptSymbols.twistedDiv (MvPolynomial.map φ H) W =
        (10 / 9 : FractionRing (Poly G)) *
          algebraMap (Poly G) (FractionRing (Poly G)) (MvPolynomial.map φ P) *
          (algebraMap (Poly G) (FractionRing (Poly G)) (MvPolynomial.map φ H))⁻¹ := by
  let mapP : Poly K →+* Poly G := MvPolynomial.map φ
  have hmapP_inj : Function.Injective mapP := MvPolynomial.map_injective φ φ.injective
  have hmapP_nzd : ∀ y ∈ nonZeroDivisors (Poly K), mapP y ∈ nonZeroDivisors (Poly G) := fun y hy =>
    mem_nonZeroDivisors_iff_ne_zero.mpr fun hz =>
      mem_nonZeroDivisors_iff_ne_zero.mp hy (hmapP_inj (hz.trans (map_zero mapP).symm))
  let Φ : FractionRing (Poly K) →+* FractionRing (Poly G) :=
    IsLocalization.map (FractionRing (Poly G)) mapP (M := nonZeroDivisors (Poly K))
      (T := nonZeroDivisors (Poly G)) hmapP_nzd
  have hΦ_alg (q : Poly K) :
      Φ (algebraMap (Poly K) (FractionRing (Poly K)) q) =
        algebraMap (Poly G) (FractionRing (Poly G)) (mapP q) :=
    IsLocalization.map_eq _ q
  have hΦ_deriv (i : Fin 4) (x : FractionRing (Poly K)) :
      FptSymbols.spatialPartial G i (Φ x) = Φ (FptSymbols.spatialPartial K i x) := by
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hprod⟩ := IsLocalization.surj (nonZeroDivisors (Poly K)) x
    have hb0 : algebraMap (Poly G) (FractionRing (Poly G)) (mapP b) ≠ 0 := by
      intro hz
      have hmb : mapP b = 0 :=
        IsFractionRing.injective (Poly G) (FractionRing (Poly G)) (hz.trans (map_zero _).symm)
      exact mem_nonZeroDivisors_iff_ne_zero.mp hb (hmapP_inj (hmb.trans (map_zero mapP).symm))
    have hprodG : Φ x * algebraMap (Poly G) (FractionRing (Poly G)) (mapP b) =
        algebraMap (Poly G) (FractionRing (Poly G)) (mapP a) := by
      rw [← hΦ_alg, ← hΦ_alg, ← map_mul, hprod]
    have e1 := congrArg (FptSymbols.spatialPartial G i) hprodG
    have e2 := congrArg (fun y => Φ (FptSymbols.spatialPartial K i y)) hprod
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      FptSymbols.spatialPartial_algebraMap, FptSymbols.spatialPartial_algebraMap] at e1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      FptSymbols.spatialPartial_algebraMap, FptSymbols.spatialPartial_algebraMap,
      hΦ_alg, hΦ_alg, hΦ_alg] at e2
    have hpd (q : Poly K) : pderiv i (mapP q) = mapP (pderiv i q) := pderiv_map
    rw [hpd a, hpd b] at e1
    exact mul_right_cancel₀ hb0 (by linear_combination e1 - e2)
  refine ⟨fun i => Φ (w i), ?_⟩
  unfold FptSymbols.twistedDiv at hw ⊢
  dsimp only
  have he := congrArg Φ hw
  simp only [map_sub, map_mul, map_div₀, map_sum, map_inv₀, map_ofNat] at he
  have hsum1 : ∑ i : Fin 4, FptSymbols.spatialPartial G i (Φ (w i)) =
      ∑ i : Fin 4, Φ (FptSymbols.spatialPartial K i (w i)) :=
    Finset.sum_congr rfl fun i _ => hΦ_deriv i (w i)
  have hsum2 : ∑ i : Fin 4, Φ (w i) * algebraMap (Poly G) (FractionRing (Poly G)) (pderiv i (mapP H)) =
      ∑ i : Fin 4, Φ (w i) * Φ (algebraMap (Poly K) (FractionRing (Poly K)) (pderiv i H)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hΦ_alg, show pderiv i (mapP H) = mapP (pderiv i H) from pderiv_map]
  change (∑ i : Fin 4, FptSymbols.spatialPartial G i (Φ (w i))) -
      5 / (3 * algebraMap (Poly G) (FractionRing (Poly G)) (mapP H)) *
        (∑ i : Fin 4, Φ (w i) * algebraMap (Poly G) (FractionRing (Poly G)) (pderiv i (mapP H))) =
    10 / 9 * algebraMap (Poly G) (FractionRing (Poly G)) (mapP P) *
      (algebraMap (Poly G) (FractionRing (Poly G)) (mapP H))⁻¹
  rw [hsum1, hsum2, ← hΦ_alg H, ← hΦ_alg P]
  exact he

private theorem pure12_to_HG {G : Type*} [Field G] {P : Poly G} (h : Pure (12, 1) P) :
    HG P 12 1 := by
  intro a ha
  have hw := h.of_mem (mem_support_iff.mpr ha)
  rw [weight_exp]
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  change (a 0 : ℤ) + a 1 + a 2 + a 3 = 12 at h1
  change (a 2 : ZMod 2) + a 3 = 1 at h2
  ext
  · change a 0 + a 1 + a 2 + a 3 = 12; omega
  · change ((yParity (fun i => a i) : ℕ) : ZMod 2) = 1
    unfold yParity
    rw [← h2, ← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (Nat.mod_modEq (a 2 + a 3) 2)

/-- Main Pillar 2 theorem: the 48-dimensional generic rational realization kernel
`FptSymbols.genericFrameKernel` is nontrivial. -/
theorem genericFrameKernel_ne_bot : FptSymbols.genericFrameKernel ≠ ⊥ := by
  classical
  let K₅₀ := FractionRing (MvPolynomial NCBase ℚ)
  obtain ⟨sp⟩ := exists_separated_presentation K₅₀
  let P₀ := evalU0 K₅₀ (project sp.m (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det)
  obtain ⟨w, hw⟩ := exists_twistedDiv_relation K₅₀ sp
  obtain ⟨φ, hφH⟩ := exists_embedding_into_genericField
  let Pgen : Poly GenericField := MvPolynomial.map φ P₀
  have hHG : HG Pgen 12 1 := pure12_to_HG (sp.pureP0.map φ)
  have hnotJ : Pgen ∉ gradient genericH := by
    rw [← hφH]
    exact not_mem_gradient_map φ (univSextic K₅₀) P₀ sp.nonIdeal
  obtain ⟨W, hW⟩ := twistedDiv_map φ (univSextic K₅₀) P₀ w hw
  rw [hφH] at hW
  -- Expand Pgen in the degree-12 Jacobian frame columns of FptJacobianFrame!
  let toG : ParamPoly →+* GenericField := algebraMap ParamPoly GenericField
  obtain ⟨c, hc⟩ := exists_column_expansion toG generic_frame_units.2.1 Pgen hHG
  -- Some Standard (B12) coefficient c j₀ must be nonzero, else Pgen ∈ gradient genericH!
  have hex_std : ∃ j₀ : Index 12 1, Standard j₀ ∧ c j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hnotJ
    rw [← hc]
    apply Ideal.sum_mem
    intro j _
    by_cases hstd : Standard j
    · rw [h j hstd, zero_smul]; exact (gradient genericH).zero_mem
    · rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      simp only [column, dite_eq_right hstd, map_mul, ← pderiv_map]
      exact Ideal.mul_mem_left _ _ (derivative_mem genericH (pivot hstd))
  -- Reduce symbol 2 Pgen into vectorRealize genericH v with v (.inr k) = c (lowerIndex k)!
  have hred6 : homogeneousPoles toG 1 6 ≤ boundedPoles toG 1 6 :=
    (lower_pole toG 0 0 generic_frame_units.1).trans
      (sup_le le_rfl (by
        rintro _ ⟨P, hP, rfl⟩
        have hP0 : P = 0 := by
          ext a
          rw [AddMonoidAlgebra.coeff_zero]
          by_contra ha
          have hw0 := hP ha
          rw [weight_exp] at hw0
          have h1 := congrArg Prod.fst hw0
          have h2 := congrArg Prod.snd hw0
          change a 0 + a 1 + a 2 + a 3 = 0 at h1
          have h23 : a 2 + a 3 = 0 := by omega
          simp [yParity, h23] at h2
        simp [hP0, symbol_zero]))
  have hnonstd_in_b6 :
      (∑ j ∈ Finset.univ.filter (fun j : Index 12 1 => ¬ Standard j),
        c j • symbol GenericField genericH 2 (MvPolynomial.map toG (column j))) ∈
        boundedPoles toG 1 6 := by
    apply Submodule.sum_mem
    intro j hj
    have hnot : ¬ Standard j := (Finset.mem_filter.mp hj).2
    apply Submodule.smul_mem
    apply hred6
    let i := pivot hnot
    let a := exp j - Finsupp.single i 5
    let u : GenericField := toG (C (6 : ℂ)⁻¹)
    let G := monomial a u
    have hcol : MvPolynomial.map toG (column j) = G * pderiv i genericH := by
      simp only [column, dite_eq_right hnot, map_mul, map_monomial, ← pderiv_map]
      rfl
    have hG_hg : HG (pderiv i G) 6 1 := by
      have hw : Finsupp.weight bidegreeWeight a + (5, (bidegreeWeight i).2) = (12, (1 : ZMod 2)) := by
        rw [← weight_single_five, ← map_add, tsub_add_cancel_of_le (pivot_le hnot)]
        exact j.property
      intro d hd
      rw [coeff_pderiv] at hd
      have hGne : G.coeff (d + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hd
      have hda : d + Finsupp.single i 1 = a := by
        by_contra hne
        exact hGne (by simp [G, coeff_monomial, Ne.symm hne])
      have hdw : Finsupp.weight bidegreeWeight d + bidegreeWeight i = Finsupp.weight bidegreeWeight a := by
        rw [← hda, map_add, Finsupp.weight_single, one_smul]
      have h1 := congrArg Prod.fst hw; have h2 := congrArg Prod.snd hw
      have h3 := congrArg Prod.fst hdw; have h4 := congrArg Prod.snd hdw
      have hi1 : (bidegreeWeight i).1 = 1 := by generalize i = k; fin_cases k <;> decide
      have hi2 : (bidegreeWeight i).2 + (bidegreeWeight i).2 = 0 := by
        generalize i = k; fin_cases k <;> decide
      ext
      · change (Finsupp.weight bidegreeWeight d).1 = 6
        change (Finsupp.weight bidegreeWeight a).1 + 5 = 12 at h1
        change (Finsupp.weight bidegreeWeight d).1 + (bidegreeWeight i).1 =
          (Finsupp.weight bidegreeWeight a).1 at h3
        omega
      · change (Finsupp.weight bidegreeWeight d).2 = 1
        change (Finsupp.weight bidegreeWeight a).2 + (bidegreeWeight i).2 = 1 at h2
        change (Finsupp.weight bidegreeWeight d).2 + (bidegreeWeight i).2 =
          (Finsupp.weight bidegreeWeight a).2 at h4
        calc (Finsupp.weight bidegreeWeight d).2
            = (Finsupp.weight bidegreeWeight d).2 + ((bidegreeWeight i).2 + (bidegreeWeight i).2) := by
              rw [hi2, add_zero]
          _ = ((Finsupp.weight bidegreeWeight d).2 + (bidegreeWeight i).2) + (bidegreeWeight i).2 := by
              rw [add_assoc]
          _ = 1 := by rw [h4, h2]
    refine ⟨pderiv i G, hG_hg, ?_⟩
    rw [symbolLin_apply, hcol]
    exact (FptSymbols.divergence GenericField genericH 1 i G).symm
  -- Extract upper coordinates u : Fin 32 → GenericField for the boundedPoles 1 6 part
  have hb6_eq : boundedPoles toG 1 6 =
      Submodule.span GenericField (Set.range fun i : Fin 32 => basisSymbol genericH (.inl i)) := by
    unfold boundedPoles
    congr 1; ext x; constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨i, rfl⟩ := upperIndex.surjective e
      refine ⟨i, ?_⟩
      change basisSymbol genericH (.inl i) =
        symbol GenericField genericH 1 (monomial (exp (upperIndex i).val) 1)
      rw [exp_upperIndex]; rfl
    · rintro ⟨i, rfl⟩
      refine ⟨upperIndex i, ?_⟩
      change symbol GenericField genericH 1 (monomial (exp (upperIndex i).val) 1) =
        basisSymbol genericH (.inl i)
      rw [exp_upperIndex]; rfl
  rw [hb6_eq] at hnonstd_in_b6
  have hnonstd_span :
      (∑ j ∈ Finset.univ.filter (fun j : Index 12 1 => ¬ Standard j),
        c j • symbol GenericField genericH 2 (MvPolynomial.map toG (column j))) ∈
        Submodule.span GenericField (Set.range fun i : Fin 32 => basisSymbol genericH (.inl i)) :=
    hnonstd_in_b6
  rw [Submodule.mem_span_range_iff_exists_fun] at hnonstd_span
  obtain ⟨u, hu⟩ := hnonstd_span
  -- Assemble v : FptMonomials.Label → GenericField
  let v : FptMonomials.Label → GenericField := Sum.elim u (fun k => c (lowerIndex k).val)
  have hv_eq : vectorRealize genericH v = symbol GenericField genericH 2 Pgen := by
    rw [← hc]
    change vectorRealize genericH v = symbolLin GenericField genericH 2 _
    rw [map_sum]
    simp_rw [map_smul, symbolLin_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Index 12 1 => Standard j)]
    rw [vectorRealize_apply, Fintype.sum_sum_type, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- Standard part matches Fin 16 sum via lowerIndex
      simp only [v, Sum.elim_inr]
      have hbij : ∑ k : Fin 16, c (lowerIndex k).val • basisSymbol genericH (.inr k) =
          ∑ e : Bounded 12 1, c e.val • symbol GenericField genericH 2 (monomial (exp e.val) 1) := by
        rw [← lowerIndex.sum_comp]
        apply Finset.sum_congr rfl
        intro k _
        simp only [basisSymbol, mon, labelPole, labelTuple, exp_lowerIndex]
      rw [hbij, ← Finset.sum_coe_sort (Finset.univ.filter (fun j : Index 12 1 => Standard j))]
      let eSub : Bounded 12 1 ≃ ↥(Finset.univ.filter (fun j : Index 12 1 => Standard j)) :=
        { toFun := fun e => ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩⟩
          invFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← eSub.sum_comp]
      apply Finset.sum_congr rfl
      intro e _
      simp only [eSub, Equiv.coe_fn_mk]
      have hcol : MvPolynomial.map toG (column e.val) = monomial (exp e.val) 1 := by
        simp [column, e.property]
      rw [hcol]
    · -- Non-standard part matches u sum
      simpa [v] using hu
  -- Show v ≠ 0 and v ∈ genericFrameKernel!
  have hv_ne : v ≠ 0 := by
    obtain ⟨j₀, hstd₀, hc₀⟩ := hex_std
    intro h0
    let k₀ : Fin 16 := lowerIndex.symm ⟨j₀, hstd₀⟩
    have hv0 : v (.inr k₀) = 0 := congrFun h0 (.inr k₀)
    have hlk : (lowerIndex k₀).val = j₀ := congrArg Subtype.val (lowerIndex.apply_symm_apply _)
    simp only [v, Sum.elim_inr, hlk] at hv0
    exact hc₀ hv0
  have hv_mem : v ∈ FptSymbols.genericFrameKernel := by
    change rationalRealize genericH genericH_ne_zero (vectorRealize genericH v) = 0
    rw [hv_eq, rationalRealize_symbol, Submodule.Quotient.mk_eq_zero]
    refine ⟨W, hW.trans ?_⟩
    simp only [pochhammer23_two, show (1 : ℤ) - (2 : ℕ) = -1 by omega, zpow_neg_one,
      Rat.cast_div, Rat.cast_ofNat]
    rfl
  intro hbot
  rw [hbot, Submodule.mem_bot] at hv_mem
  exact hv_ne hv_mem

end KernelWitness

end

end FptNonempty
