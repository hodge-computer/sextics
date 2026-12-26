import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Polynomial curves on simultaneous weighted levels

Krull’s height theorem and the Nullstellensatz give a nonzero solution of
the positive coefficient equations. They all vanish at the origin, so no
homogenization of the coefficient variables is needed.
Prepared with OpenAI Codex assistance for `benediamond`.
-/

noncomputable section
namespace VariableLevels
open MvPolynomial

variable {σ ι K : Type*} [Fintype σ] [Fintype ι] [Field K]

omit [Fintype σ] in
private theorem coordHeight (K : Type*) [Field K] (s : Finset σ) :
    (s.card : ℕ∞) ≤ (Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K))).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let I (s : Finset σ) := Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K))
    have hp (t : Finset σ) : (I t).IsPrime := span_X_image_isPrime ..
    have hlt : I s < I (insert a s) := by
      refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono ?_)) ?_
      · simp
      intro h
      have hm : X a ∈ I s := h (Ideal.subset_span ⟨a, by simp, rfl⟩)
      unfold I at hm
      rw [span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at hm
      simp [ha] at hm
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

/-- A system through zero with fewer equations than variables has a second root. -/
theorem nonzero_common_root [IsAlgClosed K] (f : ι → MvPolynomial σ K)
    (h0 : ∀ i, aeval (0 : σ → K) (f i) = 0) (h : Fintype.card ι < Fintype.card σ) :
    ∃ v : σ → K, v ≠ 0 ∧ ∀ i, aeval v (f i) = 0 := by
  classical
  let I := Ideal.span (Set.range f)
  have hz (v : σ → K) : v ∈ zeroLocus K I ↔ ∀ i, aeval v (f i) = 0 := by
    simp [I, zeroLocus_span]
  have hn : I ≠ ⊤ := by
    have hh := (hz 0).mpr h0
    intro he
    simp [he] at hh
  obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes hn
  by_contra! hc
  have hs : idealOfVars σ K ≤ p := by
    refine le_trans ?_ (hp.1.1.radical_le_iff.mpr hp.1.2)
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩ v hv
    by_cases he : v = 0
    · simp [he]
    exact (hc v he).elim fun j hj => (hj ((hz v).mp hv j)).elim
  have hu := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range f) hp
  have hl : (Fintype.card σ : ℕ∞) ≤ (idealOfVars σ K).height := by
    simpa [idealOfVars] using coordHeight K (Finset.univ : Finset σ)
  have hh : Fintype.card σ ≤ (Set.range f).ncard := by
    exact_mod_cast hl.trans ((Ideal.height_mono hs).trans hu)
  apply h.not_ge
  refine hh.trans ?_
  rw [← Set.image_univ]
  simpa using Set.ncard_image_le (s := Set.univ) (f := f)

end VariableLevels

namespace VariableLevels
open Polynomial

variable {σ ι K : Type*} [Fintype σ] [Fintype ι] [Field K]

abbrev Slots (w : σ → ℕ) := Σ i, Fin (w i)

def curve (w : σ → ℕ) {R : Type*} [CommRing R] (x : σ → R) (b : Slots w → R)
    (i : σ) : Polynomial R :=
  C (x i) + ∑ j : Fin (w i), C (b ⟨i,j⟩) * X^(j.val+1)

omit [Fintype σ] in
lemma curve_coeff (w : σ → ℕ) (x : σ → K) (b : Slots w → K) (i : σ) (j : Fin (w i)) :
    (curve w x b i).coeff (j.val + 1) = b ⟨i,j⟩ := by
  simp [curve,Fin.val_inj]

/-- Keep all levels constant, with the weighted degree bounds expressed on
the universal curve. No smoothness or nonzero initial speed is required. -/
theorem exists_curve [IsAlgClosed K] (w : σ → ℕ) (d : ι → ℕ)
    (x : σ → K) (W : ι → MvPolynomial σ K)
    (hd : ∀ l, (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
      (curve w (MvPolynomial.C ∘ x) MvPolynomial.X) (W l)).natDegree ≤ d l)
    (h : ∑ l, d l < ∑ i, w i) :
    ∃ b : Slots w → K, b ≠ 0 ∧ ∀ l,
      MvPolynomial.eval₂Hom C (curve w x b) (W l) = C (MvPolynomial.aeval x (W l)) := by
  classical
  let P (l : ι) := MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (curve w (MvPolynomial.C ∘ x) MvPolynomial.X) (W l)
  let ev (b : Slots w → K) := (MvPolynomial.aeval (R := K) b).toRingHom
  have hs (b : Slots w → K) (l : ι) :
      (P l).map (ev b) = MvPolynomial.eval₂Hom C (curve w x b) (W l) := by
    have he : (mapRingHom (ev b)).comp
        (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
          (curve w (MvPolynomial.C ∘ x) MvPolynomial.X)) =
        MvPolynomial.eval₂Hom C (curve w x b) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev]
      · intro i; simp [curve,ev,Polynomial.map_sum]
    exact RingHom.congr_fun he (W l)
  have hc (l : ι) : (P l).coeff 0 = MvPolynomial.C (MvPolynomial.aeval x (W l)) := by
    have he : constantCoeff.comp
        (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
          (curve w (MvPolynomial.C ∘ x) MvPolynomial.X)) =
        MvPolynomial.C.comp (MvPolynomial.aeval (R := K) x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [curve]
    exact RingHom.congr_fun he (W l)
  let f (a : Slots d) := (P a.1).coeff (a.2.val+1)
  have h0 (a : Slots d) : MvPolynomial.aeval (0 : Slots w → K) (f a) = 0 := by
    change ev 0 ((P a.1).coeff (a.2.val+1)) = _
    rw [← coeff_map, hs]
    have he : MvPolynomial.eval₂Hom C (curve w x 0) =
        C.comp (MvPolynomial.aeval (R := K) x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [curve]
    rw [he]; simp
  obtain ⟨b,hb,hf⟩ := nonzero_common_root f h0 (by simpa [Slots,Fintype.card_sigma] using h)
  refine ⟨b,hb,fun l => ?_⟩
  rw [← hs]
  ext n
  rw [coeff_map]
  cases n with
  | zero => simp [hc,ev]
  | succ n =>
    rw [coeff_C,ite_eq_right (by omega)]
    by_cases hn : n < d l
    · exact hf ⟨l,⟨n,hn⟩⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd l) (by omega)),map_zero]
omit [Fintype σ] in
lemma curve_degree {R : Type*} [CommRing R] [Nontrivial R] (w : σ → ℕ) (x : σ → R)
    (b : Slots w → R) (i : σ) : (curve w x b i).natDegree ≤ w i := by
  unfold curve
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact ((natDegree_mul_le).trans (by simp))

omit [Fintype σ] in
/-- Substitution by bounded-degree curves converts the weighted degree bound
into an ordinary degree bound in the curve parameter. -/
theorem degree_subst {k R : Type*} [CommRing k] [CommRing R] (φ : k →+* R)
    (w : σ → ℕ) (y : σ → Polynomial R) (hy : ∀ i, (y i).natDegree ≤ w i)
    (p : MvPolynomial σ k) :
    (MvPolynomial.eval₂Hom (C.comp φ) y p).natDegree ≤ p.weightedTotalDegree w := by
  change (MvPolynomial.eval₂ (C.comp φ) y p).natDegree ≤ _
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  refine (natDegree_mul_le.trans ?_).trans (MvPolynomial.le_weightedTotalDegree w hd)
  rw [RingHom.comp_apply, natDegree_C, zero_add, Finsupp.weight_apply, Finsupp.sum]
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [smul_eq_mul]
  exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hy i))

/-- A nonconstant polynomial curve through any geometric point on the
joint level. Only the sum of the weighted degrees matters. -/
theorem exists_level_curve {n : ℕ} {k : Type*} [Field k] [Algebra k K] [IsAlgClosed K]
    (w : Fin n → ℕ) (x : Fin n → K) (W : ι → MvPolynomial (Fin n) k)
    (h : ∑ l, MvPolynomial.weightedTotalDegree w (W l) < ∑ i, w i) :
    ∃ b : Slots w → K, b ≠ 0 ∧ ∀ l, MvPolynomial.aeval (curve w x b) (W l) =
      C (MvPolynomial.aeval x (W l)) := by
  have hd (l : ι) := degree_subst (MvPolynomial.C : K →+* MvPolynomial (Slots w) K) w
    (curve w (MvPolynomial.C ∘ x) MvPolynomial.X) (curve_degree _ _ _)
    (MvPolynomial.map (algebraMap k K) (W l))
  obtain ⟨b,hb,he⟩ := exists_curve w (fun l => (W l).weightedTotalDegree w) x
    (fun l => MvPolynomial.map (algebraMap k K) (W l)) (fun l => (hd l).trans
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) h
  refine ⟨b,hb,fun l => ?_⟩
  rw [← MvPolynomial.aeval_map_algebraMap K, ← MvPolynomial.aeval_map_algebraMap K x]
  exact he l

end VariableLevels
