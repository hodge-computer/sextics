import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Compositional bounds for weighted total degree

These rules propagate natural-number bounds through a polynomial expression
without expanding its monomials. They also apply when some weights are zero.
Prepared with OpenAI Codex assistance for `benediamond`.
-/

namespace VariableLevels.Degree

open MvPolynomial

variable {σ R : Type*} [CommRing R] {w : σ → ℕ} {p q : MvPolynomial σ R} {d e : ℕ}

theorem add (hp : p.weightedTotalDegree w ≤ d) (hq : q.weightedTotalDegree w ≤ e) :
    (p + q).weightedTotalDegree w ≤ max d e := by
  classical
  refine Finset.sup_le fun i hi => ?_
  rcases Finset.mem_union.mp (support_add hi) with h | h
  · exact le_max_of_le_left ((le_weightedTotalDegree w h).trans hp)
  · exact le_max_of_le_right ((le_weightedTotalDegree w h).trans hq)

theorem neg (hp : p.weightedTotalDegree w ≤ d) : (-p).weightedTotalDegree w ≤ d := by
  simpa only [weightedTotalDegree, support_neg] using hp

theorem sub (hp : p.weightedTotalDegree w ≤ d) (hq : q.weightedTotalDegree w ≤ e) :
    (p - q).weightedTotalDegree w ≤ max d e := by
  rw [sub_eq_add_neg]
  exact add hp (neg hq)

theorem mul (hp : p.weightedTotalDegree w ≤ d) (hq : q.weightedTotalDegree w ≤ e) :
    (p * q).weightedTotalDegree w ≤ d + e := by
  classical
  refine Finset.sup_le fun i hi => ?_
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul p q hi)
  rw [map_add]
  exact Nat.add_le_add ((le_weightedTotalDegree w hj).trans hp)
    ((le_weightedTotalDegree w hk).trans hq)

theorem constant {a : R} : (C a).weightedTotalDegree w ≤ 0 :=
  ((isWeightedHomogeneous_zero_iff_weightedTotalDegree_eq_zero).mp
    (isWeightedHomogeneous_C w a)).le

theorem one : (1 : MvPolynomial σ R).weightedTotalDegree w ≤ 0 := by
  rw [← C_1]
  exact constant

theorem numeral {m : ℕ} [m.AtLeastTwo] :
    (ofNat(m) : MvPolynomial σ R).weightedTotalDegree w ≤ 0 := by
  rw [← map_ofNat (C : R →+* MvPolynomial σ R)]
  exact constant

theorem coord {i : σ} : (X i : MvPolynomial σ R).weightedTotalDegree w ≤ w i := by
  refine Finset.sup_le fun d hd => ?_
  have he : d = Finsupp.single i 1 := Finset.mem_singleton.mp (support_monomial_subset hd)
  rw [he, Finsupp.weight_single, one_smul]

theorem pow {m : ℕ} (hp : p.weightedTotalDegree w ≤ d) :
    (p ^ m).weightedTotalDegree w ≤ m * d := by
  induction m with
  | zero => simpa only [pow_zero, zero_mul] using (one (R := R) (w := w))
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul ih hp

end VariableLevels.Degree
