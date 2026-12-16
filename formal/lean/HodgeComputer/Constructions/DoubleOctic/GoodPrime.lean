import HodgeComputer.Constructions.DoubleOctic.Jets

/-!
# Specialization modulo a sufficiently large prime

A rational number is usable when its denominator stays nonzero.
All coefficients of a fixed polynomial are usable at large primes,
and differentiation preserves this property with the very same bound.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.GoodPrime

open MvPolynomial DoubleOctic.OddFrame DoubleOctic.Grading DoubleOctic.Kernel DoubleOctic.Family DoubleOctic.Slice
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def Good (p : ℕ) (x : ℚ) : Prop := (x.den : ZMod p) ≠ 0

theorem nat_good (n : ℕ) : Good p (n : ℚ) := by simp [Good]

omit [Fact p.Prime] in
theorem large {x : ℚ} (h : x.den < p) : Good p x := by
  rw [Good, Ne, ZMod.natCast_eq_zero_iff]
  exact fun he => h.not_ge (Nat.le_of_dvd x.den_pos he)

variable {x y : ℚ}

theorem Good.dvd (hx : Good p x) (hy : Good p y) {z : ℚ}
    (h : z.den ∣ x.den * y.den) : Good p z := by
  rw [Good, Ne, ZMod.natCast_eq_zero_iff] at *
  intro hz
  exact ((Fact.out : Nat.Prime p).dvd_mul.mp (hz.trans h)).elim hx hy

theorem Good.mul (hx : Good p x) (hy : Good p y) : Good p (x * y) :=
  hx.dvd hy (Rat.mul_den_dvd x y)

theorem Good.sub (hx : Good p x) (hy : Good p y) : Good p (x - y) :=
  hx.dvd hy (Rat.sub_den_dvd x y)

theorem sum_good {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i, Good p (f i)) :
    Good p (∑ i ∈ s, f i) ∧ ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Good]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨(h i).dvd ih.1 (Rat.add_den_dvd _ _), ?_⟩
    rw [Rat.cast_add_of_ne_zero (h i) ih.1, ih.2]

theorem hit_good (a : Exp) (b : Frame) : Good p (hit a b) := by
  rw [hit]
  split
  · exact nat_good _
  · simp [Good]

def Allowed (p : ℕ) (f : Params) : Prop := ∀ a, Good p (f.coeff a)

def height (f : Params) := f.support.sup (fun a => (f.coeff a).den)

theorem allowed {f : Params} (h : height f < p) : Allowed p f := by
  intro a
  by_cases ha : a ∈ f.support
  · exact large (lt_of_le_of_lt (Finset.le_sup (f := fun b => (f.coeff b).den) ha) h)
  · rw [not_ne_iff.mp (mt mem_support_iff.mpr ha)]
    simp [Good]

theorem Allowed.partial {f : Params} (h : Allowed p f) (i : Base) :
    Allowed p (pderiv i f) := by
  intro a
  rw [coeff_pderiv, ← Nat.cast_add_one]
  exact (h _).mul (nat_good _)

omit [Fact p.Prime] in
theorem Allowed.value {f : Params} (h : Allowed p f) : Good p (atF f) := by
  rw [atF, aeval_zero']
  exact h 0

theorem high {f : Params} {a : Base →₀ ℕ} (i : Base) (n : ℕ)
    (h : degreeOf i f < a i + n) :
    (((pderiv i)^[n] f : Params).coeff a) = 0 := by
  induction n generalizing a with
  | zero =>
    by_contra hn
    have := monomial_le_degreeOf i (mem_support_iff.mpr hn) (f := f) (m := a)
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih, zero_mul]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega

theorem exhausted {f : Params} (i : Base) (n : ℕ) (h : f.totalDegree < n) :
    (pderiv i)^[n] f = 0 := by
  ext a
  exact high i n (by have := degreeOf_le_totalDegree f i; omega)

end
end DoubleOctic.GoodPrime
