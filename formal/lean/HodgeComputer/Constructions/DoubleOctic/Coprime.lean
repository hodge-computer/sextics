import HodgeComputer.Constructions.DoubleOctic.Generic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Coprimality in the generic family

A common nonunit factor would give a syzygy in which the coefficient
of b has degree less than two. At the sample the supported terms then
have distinct monomials, so the same columns are independent generically.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Coprime

open MvPolynomial DoubleOctic.Labels DoubleOctic.Rank DoubleOctic.Presentation DoubleOctic.Euler DoubleOctic.Grading
  DoubleOctic.Specializes DoubleOctic.Generic DoubleOctic.Sample Matrix
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem homogeneous {p : Poly K} {g : Grade} (h : Pure g p) :
    p.IsHomogeneous g.1.toNat := by
  intro a ha
  have he := congrArg Prod.fst (h.of_mem (mem_support_iff.mpr ha))
  change (a 0 : ℤ) + a 1 + a 2 + a 3 = g.1 at he
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty]
  norm_num
  omega

/-- Independence can be checked by a single diagonal minor at a sample. -/
theorem distinct {ι : Type*} [Fintype ι] (t : Test K L) (a : ι → Exp)
    (h : Function.Injective a) (p : ι → Poly L)
    (hp : ∀ j, t.Poly (p j) (monomial (a j) 1))
    (c : ι → L) (hc : ∑ j, c j • p j = 0) : c = 0 := by
  classical
  let A := Matrix.of fun i j => (p j).coeff (a i)
  have ha : t.Mat A 1 := by
    intro i j
    have e := hp j (a i)
    change t.rel ((p j).coeff (a i)) ((1 : Matrix ι ι K) i j)
    rw [Matrix.one_apply]
    simpa only [coeff_monomial, h.eq_iff, eq_comm (a := j)] using e
  apply Matrix.mulVec_injective_of_isUnit (t.unit ha)
  rw [Matrix.mulVec_zero]
  funext i
  have he := congrArg (fun q : Poly L => q.coeff (a i)) hc
  simp only [coeff_sum, coeff_smul, smul_eq_mul] at he
  change ∑ j, (p j).coeff (a i) * c j = 0
  change (∑ x, c x * (p x).coeff (a i)) = 0 at he
  simpa only [mul_comm] using he

private theorem expand (p b : Poly L) :
    (∑ a : p.support, p.coeff a.val • (monomial a.val 1 * b)) = p * b := by
  rw [Finset.sum_coe_sort p.support (fun a => p.coeff a • (monomial a 1 * b))]
  simp only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one, ← Finset.sum_mul]
  exact congrArg (· * b) p.as_sum.symm

/-- A relation with bounded first coefficient vanishes. -/
theorem no_relation (t : Test K L) {b h : Poly L}
    (hb : t.Poly b (X 2 ^ 4)) (hh : t.Poly h (X 0 ^ 2))
    (p q : Poly L) (hp : p.totalDegree < 2) (he : p * b = q * h) : p = 0 := by
  classical
  let n := (Finsupp.single (2 : Fin 4) 4 : Exp)
  let m := (Finsupp.single (0 : Fin 4) 2 : Exp)
  let a : p.support ⊕ q.support → Exp :=
    Sum.elim (fun u => u.val + n) (fun v => v.val + m)
  let f : p.support ⊕ q.support → Poly L :=
    Sum.elim (fun u => monomial u.val 1 * b) (fun v => monomial v.val 1 * h)
  let c : p.support ⊕ q.support → L :=
    Sum.elim (fun u => p.coeff u.val) (fun v => -q.coeff v.val)
  have hd (u : p.support) (v : q.support) : u.val + n ≠ v.val + m := by
    intro e
    have h₀ := (le_degreeOf_of_mem_support 0 u.property).trans_lt
      ((degreeOf_le_totalDegree p 0).trans_lt hp)
    have h₁ := DFunLike.congr_fun e 0
    simp [n, m] at h₁
    omega
  have ha : Function.Injective a := by
    intro i j he
    cases i <;> cases j
    · exact congrArg Sum.inl (Subtype.ext (add_right_cancel he))
    · exact (hd _ _ he).elim
    · exact (hd _ _ he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (add_right_cancel he))
  have hf (i) : t.Poly (f i) (monomial (a i) 1) := by
    cases i with
    | inl u =>
      change t.Poly (monomial u.val 1 * b) (monomial (u.val + n) 1)
      rw [show n = Finsupp.single (2 : Fin 4) 4 from rfl, monomial_add_single]
      exact t.poly_mul (t.poly_monomial _ t.ones) hb
    | inr v =>
      change t.Poly (monomial v.val 1 * h) (monomial (v.val + m) 1)
      rw [show m = Finsupp.single (0 : Fin 4) 2 from rfl, monomial_add_single]
      exact t.poly_mul (t.poly_monomial _ t.ones) hh
  have hc : ∑ i, c i • f i = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [f, c, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
    rw [expand, expand, he, add_neg_cancel]
  have hz := distinct t a ha f hf c hc
  ext u
  by_cases hu : u ∈ p.support
  · exact congrFun hz (Sum.inl ⟨u, hu⟩)
  · exact not_ne_iff.mp (mt mem_support_iff.mpr hu)

theorem coprime (t : Test K L) {b h : Poly L}
    (hb : t.Poly b (X 2 ^ 4)) (hh : t.Poly h (X 0 ^ 2)) (hd : h.IsHomogeneous 2) :
    h ≠ 0 ∧ IsRelPrime b h := by
  have hn : h ≠ 0 := t.poly_nonzero hh (pow_ne_zero 2 (X_ne_zero _))
  refine ⟨hn, ?_⟩
  rintro g ⟨q, hq⟩ ⟨p, hp⟩
  have hgp : g * p ≠ 0 := hp ▸ hn
  obtain ⟨hg, hp'⟩ := mul_ne_zero_iff.mp hgp
  have he := hd.totalDegree hn
  rw [hp, totalDegree_mul_of_isDomain hg hp'] at he
  by_cases h₀ : g.totalDegree = 0
  · have hg₀ := totalDegree_eq_zero_iff_eq_C.mp h₀
    have hx : g.coeff 0 ≠ 0 := fun hz => hg (hg₀.trans (by rw [hz, map_zero]))
    exact hg₀.symm ▸ (isUnit_iff_ne_zero.mpr hx).map C
  · exact (hp' (no_relation t hb hh p q (by omega) (by rw [hp, hq]; ring))).elim

theorem generic {x : Axis → L} (hx : AlgebraicIndependent K x) :
    forms column x 3 ≠ 0 ∧ IsRelPrime (forms column x 1) (forms column x 3) :=
  let t := Test.atPoint hx (entries column (sample K))
  coprime t (at_forms hx sample_shape 1) (at_forms hx sample_shape 3)
    (homogeneous (forms_shape x 3))

end
end DoubleOctic.Coprime
