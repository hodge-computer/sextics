import Proposal.DeckPresent
import Proposal.DeckSample

/-!
# A surviving coordinate in the Jacobian quotient

If a diagonal specialization has nonzero partials, the derivative words give a
basis in every bidegree of the generic polynomial ring. The Cramer coordinate
at the reduced mark annihilates the entire gradient ideal. Its specialization
can be read directly from a coefficient, without specializing any denominator.
-/

namespace Deck.Survival

open Deck.Grading Deck.Shape Deck.Normal Deck.Family DoubleOctic.Specializes
  DoubleOctic.Directions MvPolynomial Matrix Deck.Labels

noncomputable section

variable {L : Type*} [Field L] [CharZero L] {f u : Poly L} {g v : Poly ℚ} {c : Fin 5 → ℚ}

private def scale (c : Fin 5 → ℚ) (a : Exp) : ℚ := ∏ i, c i ^ (a i / cap i)

private theorem scale_ne (hc : ∀ i, c i ≠ 0) (a : Exp) : scale c a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i)

private theorem diagonal_word
    (hg : ∀ i, partialD ℚ i g = C (c i) * X i ^ cap i) (a : Exp) :
    word g a = monomial a (scale c a) := by
  have h (i : Fin 5) (n : ℕ) : factor g i n = C (c i ^ (n / cap i)) * X i ^ n := by
    rw [factor, hg, mul_pow, map_pow, ← pow_mul, mul_left_comm, ← pow_add, Nat.mod_add_div]
  simp only [word, h, Finset.prod_mul_distrib, ← map_prod, monomial_eq,
    Finsupp.prod_pow, scale]

private def frame (f : Poly L) (c : Fin 5 → ℚ) (r : Grade) : Matrix (Label r) (Label r) L :=
  Matrix.of fun i j => algebraMap ℚ L ((scale c j.val)⁻¹) * (word f j.val).coeff i.val

private theorem specialize_frame (t : Test ℚ L) (hf : t.Poly f g) (hc : ∀ i, c i ≠ 0)
    (hg : ∀ i, partialD ℚ i g = C (c i) * X i ^ cap i) (r : Grade) :
    t.Mat (frame f c r) 1 := by
  intro i j
  have e := t.mul (t.scalar (scale c j.val)⁻¹) (Deck.Normal.specialize t hf j.val i.val)
  rw [diagonal_word hg, coeff_monomial] at e
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst i
    simpa only [ite_true, inv_mul_cancel₀ (scale_ne hc j.val), frame, Matrix.of_apply] using e
  · simpa only [h, Ne.symm h, Subtype.val_inj, ite_false, mul_zero, frame,
      Matrix.of_apply] using e

private def project (r : Grade) : Poly L →ₗ[L] (Label r → L) where
  toFun := coefficients r
  map_add' _ _ := rfl
  map_smul' k p := by ext a; exact coeff_smul _ _ _

private def marked : Label (wt mark) := ⟨mark, rfl⟩

private def row (f : Poly L) (c : Fin 5 → ℚ) : Poly L →ₗ[L] L :=
  (LinearMap.proj marked).comp ((frame f c (wt mark)).cramer.comp (project _))

private theorem row_word (hc : ∀ i, c i ≠ 0) (hp : Pure degree f) {a : Exp} (ha : a ≠ mark) :
    row f c (word f a) = 0 := by
  by_cases h : wt a = wt mark
  · let j : Label (wt mark) := ⟨a, h⟩
    let k := algebraMap ℚ L (scale c a)⁻¹
    have hk : k ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr
      (inv_ne_zero (scale_ne hc a))
    apply (mul_eq_zero.mp (show k * row f c (word f a) = 0 from ?_)).resolve_left hk
    rw [← smul_eq_mul, ← map_smul]
    let A := frame f c (wt mark)
    change A.cramer (coefficients (wt mark) (k • word f a)) marked = 0
    have hb (i) : coefficients (wt mark) (k • word f a) i = A i j := coeff_smul _ _ _
    rw [cramer_row_self A _ j hb, Pi.single_apply]
    exact ite_eq_right (show marked ≠ j from fun he => ha (congrArg Subtype.val he.symm))
  · have hzero : coefficients (wt mark) (word f a) = 0 := by
      funext i
      exact word_pure hp a _ (fun e => h (e.symm.trans i.property))
    change (frame f c (wt mark)).cramer (coefficients _ (word f a)) marked = 0
    rw [hzero, map_zero]
    rfl

private theorem spans (c : Fin 5 → ℚ) (hp : Pure degree f) {r : Grade}
    {p : Poly L} (h : Pure r p) :
    ∃ v : Label r → L, (∑ a : Label r, v a • word f a.val) = (frame f c r).det • p := by
  let A := frame f c r
  let b := coefficients r p
  let v := fun j : Label r => A.cramer b j * algebraMap ℚ L (scale c j.val)⁻¹
  refine ⟨v, ?_⟩
  have hu : Pure r (∑ a : Label r, v a • word f a.val) := by
    apply pure_sum
    intro a _
    exact ((word_pure hp a.val).regrade a.property).smul _
  apply coefficients_injective hu (h.smul _)
  funext i
  have he := congrFun (mulVec_cramer A b) i
  change (∑ a : Label r, A i a * A.cramer b a) = A.det * p.coeff i.val at he
  change (∑ a : Label r, v a • word f a.val).coeff i.val = (A.det • p).coeff i.val
  simp only [coeff_sum, coeff_smul, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) he
  change (A.cramer b a * _) * _ = (_ * _) * A.cramer b a
  rw [mul_assoc, mul_comm]

private theorem shifted (a : Exp) (i : Fin 5) :
    a + Finsupp.single i (cap i) ≠ mark := by
  have hm : mark i < cap i := by fin_cases i <;> decide +kernel
  intro he
  have ht := DFunLike.congr_fun he i
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at ht
  omega

private theorem kill (t : Test ℚ L) (hf : t.Poly f g) (hc : ∀ i, c i ≠ 0)
    (hg : ∀ i, partialD ℚ i g = C (c i) * X i ^ cap i)
    (hp : Pure degree f) (p : Poly L) (i : Fin 5) :
    row f c (p * partialD L i f) = 0 := by
  have hw (a : Exp) : row f c (word f a * partialD L i f) = 0 := by
    rw [← word_step]
    exact row_word hc hp (shifted a i)
  induction p using MvPolynomial.induction_on' with
  | add p q h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  | monomial a k =>
    have hd := t.nonzero (t.det (specialize_frame t hf hc hg (wt a)))
      (by rw [det_one]; exact one_ne_zero)
    obtain ⟨v, hv⟩ := spans c hp (pure_monomial a k)
    apply (mul_eq_zero.mp (show (frame f c (wt a)).det *
      row f c (monomial a k * partialD L i f) = 0 from ?_)).resolve_left hd
    rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, ← hv, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_mul_assoc, map_smul, hw, smul_zero]

/-- A reduced coefficient at a diagonal fibre detects a nonzero class in the
generic Jacobian quotient. No bound on the degree of an ideal representation is needed. -/
theorem survives (t : Test ℚ L) (hf : t.Poly f g) (hu : t.Poly u v)
    (hg : ∀ i : Fin 5, ∃ c : ℚ, c ≠ 0 ∧ partialD ℚ i g = C c * X i ^ cap i)
    (hv : v.coeff mark ≠ 0) (hp : Pure degree f) : u ∉ gradient f := by
  choose c hc he using hg
  have ha := specialize_frame t hf hc he (wt mark)
  have hrow : row f c u ≠ 0 := t.nonzero (DoubleOctic.Expansion.cramer_at t ha
    (v := coefficients _ u) (w := coefficients _ v) (fun i => hu i.val) marked) hv
  intro h
  obtain ⟨P, hP⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  apply hrow
  rw [← hP, map_sum]
  exact Finset.sum_eq_zero fun i _ => kill t hf hc he hp (P i) i

end
end Deck.Survival

/-!
# Detection of the generic determinant

The tangent at the diagonal fibre detects a nonzero Jacobian class. The
same specialization also witnesses the two hypotheses needed to pass
from a Koszul current to a rational primitive.
-/

namespace Deck.Detected

open Deck.Grading Deck.Shape Deck.Family DoubleOctic.Specializes
  KoszulTrace.KoszulMatrix MvPolynomial

noncomputable section

variable {L : Type*} [Field L] [CharZero L] (t : Test ℚ L)

private theorem poly_prod {ι : Type*} {f : ι → Poly L} {g : ι → Poly ℚ}
    (s : Finset ι) (h : ∀ i, t.Poly (f i) (g i)) :
    t.Poly (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.poly_fixed (1 : Poly ℚ)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact t.poly_mul (h i) ih

private theorem poly_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (Poly L)} {B : Matrix n n (Poly ℚ)}
    (h : ∀ i j, t.Poly (A i j) (B i j)) : t.Poly A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply t.poly_sum
  intro σ
  apply t.poly_mul
  · simpa only [map_intCast] using t.poly_fixed ((Equiv.Perm.sign σ : ℤ) : Poly ℚ)
  · exact poly_prod t _ fun i => h _ _

theorem survives (V W : Fin 6 → Poly L) (hv : Shaped V)
    (ha : ∀ i, t.Poly (V i) (Deck.Sample.Y i)) (hb : ∀ i, t.Poly (W i) (Deck.Sample.Z i)) :
    V 0 ≠ 0 ∧ IsRelPrime (V 2) (V 0) ∧ (jacobian V W).det ∉ gradient (qform V) := by
  have h0 := t.poly_nonzero (ha 0) Deck.Sample.base_ne
  have hm := t.poly_nonzero (t.poly_partial (t.poly_partial (ha 2) 4) 3) Deck.Sample.mixed_ne
  have hq : t.Poly (qform V) (qform Deck.Sample.Y) :=
    t.poly_add (t.poly_add (t.poly_mul (ha 0) (ha 1)) (t.poly_mul (ha 2) (ha 3)))
      (t.poly_mul (ha 4) (ha 5))
  have hj : t.Poly (jacobian V W).det (jacobian Deck.Sample.Y Deck.Sample.Z).det := by
    apply poly_det
    intro i j
    cases j using Fin.lastCases
    · simp only [jacobian, Matrix.of_apply, Fin.lastCases_last]
      exact hb i
    · simp only [jacobian, Matrix.of_apply, Fin.lastCases_castSucc]
      exact t.poly_partial (ha i) _
  exact ⟨h0, coprime hv h0 hm, Deck.Survival.survives t hq hj Deck.Sample.diagonal
    Deck.Sample.detected hv.qform⟩

end
end Deck.Detected
