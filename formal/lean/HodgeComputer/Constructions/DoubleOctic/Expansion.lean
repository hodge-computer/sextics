import HodgeComputer.Constructions.DoubleOctic.Normal

/-!
# Clearing a reduction denominator at the Fermat point

Cramer's rule expands a polynomial in the normal basis after multiplying
by a determinant with value one at the special point. Thus polynomial
families stay polynomial. No denominator depending on the order of
differentiation is used in the specialized formulas.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Expansion

open MvPolynomial Matrix DoubleOctic.Normal DoubleOctic.Grading DoubleOctic.Specializes DoubleOctic.Labels
  DoubleOctic.Presentation DoubleOctic.Euler DoubleOctic.Rank
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (t : Test K L)

theorem cramer_at {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Matrix ι ι L}
    (h : t.Mat A 1) {v : ι → L} {w : ι → K} (hv : ∀ i, t.rel (v i) (w i)) (i : ι) :
    t.rel (A.cramer v i) (w i) := by
  have he : t.Mat (A.updateCol i v) ((1 : Matrix ι ι K).updateCol i w) := by
    intro j k
    by_cases hk : k = i
    · subst k; rw [updateCol_self, updateCol_self]; exact hv j
    · rw [updateCol_ne hk, updateCol_ne hk]; exact h j k
  have hd := t.det he
  rw [← cramer_apply, ← cramer_apply, cramer_one] at hd
  exact hd

variable [CharZero K] {g : Grade} {f p : Poly L}

theorem expand (h : t.Poly f (fermat K)) (hf : Pure octic f) (hp : Pure g p) :
    ∃ (c : L) (v : Label g → L), t.rel c 1 ∧
      (∑ a : Label g, v a • word f a.val) = c • p ∧
      ∀ q : Poly K, t.Poly p q → ∀ a : Label g, t.rel (v a) (q.coeff a.val) := by
  classical
  let A := Matrix.of fun i j : Label g => (word f j.val).coeff i.val
  have ha : t.Mat A 1 := by
    intro i j
    have e := specialize t h j.val i.val
    rw [word_fermat] at e
    change t.rel ((word f j.val).coeff i.val) ((1 : Matrix (Label g) (Label g) K) i j)
    rw [Matrix.one_apply]
    simpa only [coeff_monomial, Subtype.val_inj, eq_comm (a := j)] using e
  let b := fun i : Label g => p.coeff i.val
  let v := A.cramer b
  refine ⟨A.det, v, (by simpa using t.det ha), ?_, fun q hq =>
    cramer_at t ha (w := fun i => q.coeff i.val) (fun i => hq i.val)⟩
  have hu : Pure g (∑ a : Label g, v a • word f a.val) := by
    apply pure_sum
    intro a _
    have hw := word_pure hf a.val
    rw [a.property] at hw
    exact hw.smul _
  apply coefficients_injective hu (hp.smul _)
  funext i
  have he := congrFun (mulVec_cramer A b) i
  change (∑ a : Label g, (word f a.val).coeff i.val * v a) = A.det * p.coeff i.val at he
  change (∑ a : Label g, v a • word f a.val).coeff i.val = (A.det • p).coeff i.val
  simp only [coeff_sum, coeff_smul, smul_eq_mul]
  simpa only [mul_comm] using he

end
end DoubleOctic.Expansion
