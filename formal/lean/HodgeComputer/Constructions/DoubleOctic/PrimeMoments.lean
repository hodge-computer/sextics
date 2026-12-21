import HodgeComputer.Constructions.DoubleOctic.GoodPrime

/-!
# Modular reduction of repeated derivatives in one parameter

Take an arbitrary polynomial parameter ring and a finite frame. In one
direction the specialized derivative is the difference between a
coefficient derivative and a translation on exponents. On functions of
these two inputs the pullbacks commute. Their p-th powers therefore
separate in characteristic p, and the coefficient derivative vanishes
once p exceeds the degree. No bound on the length of a mixed jet, or
common denominator for an entire relation space, is required.

This is the one-direction calculation of fqlx and kejace, abstracted
from the grading, the deformation space and the number of pole layers.
Consolidated with OpenAI Codex.
-/

namespace DoubleOctic.PrimeMoments

open MvPolynomial
open DoubleOctic.GoodPrime (Good large nat_good sum_good)
noncomputable section

variable {σ E ι : Type}

/-- Specialization at the origin of the parameter space. -/
def atF : MvPolynomial σ ℚ →ₐ[ℚ] ℚ := aeval (fun _ => 0)

section Denominators
variable {p : ℕ} [Fact p.Prime]

def Allowed (p : ℕ) (f : MvPolynomial σ ℚ) : Prop := ∀ a, Good p (f.coeff a)

def height (f : MvPolynomial σ ℚ) := f.support.sup (fun a => (f.coeff a).den)

theorem allowed {f : MvPolynomial σ ℚ} (h : height f < p) : Allowed p f := by
  intro a
  by_cases ha : a ∈ f.support
  · exact large (lt_of_le_of_lt (Finset.le_sup (f := fun b => (f.coeff b).den) ha) h)
  · rw [not_ne_iff.mp (mt mem_support_iff.mpr ha)]
    simp [DoubleOctic.GoodPrime.Good]

theorem Allowed.partial {f : MvPolynomial σ ℚ} (h : Allowed p f) (i : σ) :
    Allowed p (pderiv i f) := by
  intro a
  rw [coeff_pderiv, ← Nat.cast_add_one]
  exact (h _).mul (nat_good _)

omit [Fact p.Prime] in
theorem Allowed.value {f : MvPolynomial σ ℚ} (h : Allowed p f) : Good p (atF f) := by
  rw [atF, aeval_zero']
  exact h 0

theorem high {f : MvPolynomial σ ℚ} {a : σ →₀ ℕ} (i : σ) (n : ℕ)
    (h : degreeOf i f < a i + n) :
    (((pderiv i)^[n] f : MvPolynomial σ ℚ).coeff a) = 0 := by
  induction n generalizing a with
  | zero =>
    by_contra hn
    have := monomial_le_degreeOf i (mem_support_iff.mpr hn) (f := f) (m := a)
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih, zero_mul]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega

theorem exhausted {f : MvPolynomial σ ℚ} (i : σ) (n : ℕ) (h : f.totalDegree < n) :
    (pderiv i)^[n] f = 0 := by
  ext a
  exact high i n (by have := degreeOf_le_totalDegree f i; omega)

end Denominators

abbrev Functions (σ E : Type) (p : ℕ) := MvPolynomial σ ℚ → E → ZMod p

section Operators
variable (p : ℕ) [Fact p.Prime]

def diff (E : Type) (e : σ) : Module.End (ZMod p) (Functions σ E p) where
  toFun g f a := g (pderiv e f) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diff_pow (e : σ) (g : Functions σ E p) (n : ℕ) (f : MvPolynomial σ ℚ) (a : E) :
    (diff p E e ^ n) g f a = g ((pderiv e)^[n] f) a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih (pderiv e f)

def entry (σ : Type) (hit : E → ι → ℚ) (b : ι) : Functions σ E p :=
  fun f a => (atF f : ZMod p) * (hit a b : ZMod p)

variable [AddCommMonoid E]

def shift (σ : Type) (d : E) : Module.End (ZMod p) (Functions σ E p) where
  toFun g f a := g f (a + d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pow (d : E) (g : Functions σ E p) (n : ℕ) (f : MvPolynomial σ ℚ) (a : E) :
    (shift p σ d ^ n) g f a = g f (a + n • d) := by
  induction n generalizing a with
  | zero => rw [zero_smul, add_zero]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, succ_nsmul', ← add_assoc]
    exact ih _

theorem commute (e : σ) (d : E) :
    (diff p E e - shift p σ d) ^ p = diff p E e ^ p - shift p σ d ^ p := by
  let R := Module.End (ZMod p) (Functions σ E p)
  have : CharP R p := charP_of_injective_ringHom (algebraMap (ZMod p) R).injective p
  exact sub_pow_char_of_commute p (show Commute (diff p E e) (shift p σ d) from rfl)

end Operators

section Moments
variable [AddCommMonoid E] (e : σ) (d : E) (hit : E → ι → ℚ)
  (mom : ℕ → E → MvPolynomial σ ℚ → ι → ℚ)
  (hzero : ∀ a f b, mom 0 a f b = atF f * hit a b)
  (hstep : ∀ n a f b, mom (n+1) a f b = mom n a (pderiv e f) b - mom n (a+d) f b)
  {p : ℕ} [Fact p.Prime] (hg : ∀ a b, Good p (hit a b))

include hzero hstep hg

/-- Reduction of the recurrence modulo p keeps every denominator invertible. -/
theorem compute (n : ℕ) {f : MvPolynomial σ ℚ} (hf : Allowed p f) (a : E) (b : ι) :
    Good p (mom n a f b) ∧
      (mom n a f b : ZMod p) = ((diff p E e - shift p σ d) ^ n) (entry p σ hit b) f a := by
  induction n generalizing f a with
  | zero =>
    rw [hzero]
    exact ⟨hf.value.mul (hg a b), Rat.cast_mul_of_ne_zero hf.value (hg a b)⟩
  | succ n ih =>
    obtain ⟨hd, hd'⟩ := ih (hf.partial e) a
    obtain ⟨ht, ht'⟩ := ih hf (a + d)
    rw [hstep]
    refine ⟨hd.sub ht, ?_⟩
    rw [Rat.cast_sub_of_ne_zero hd ht, hd', ht', pow_succ', mul_apply_eq_comp]
    rfl

/-- The p-th moment reduces to a single negative shift by p copies of d. -/
theorem iterate {f : MvPolynomial σ ℚ} (hf : Allowed p f)
    (hd : f.totalDegree < p) (a : E) (b : ι) :
    Good p (mom p a f b) ∧
      (mom p a f b : ZMod p) = -((atF f : ZMod p) * (hit (a + p • d) b : ZMod p)) := by
  obtain ⟨hh, he⟩ := compute e d hit mom hzero hstep hg p hf a b
  refine ⟨hh, ?_⟩
  rw [he, commute, LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, diff_pow,
    shift_pow, exhausted e _ hd, entry, map_zero, Rat.cast_zero, zero_mul, zero_sub]
  rfl

end Moments

variable [Fintype ι]

/-- A bound depending only on a polynomial lift and a rational annihilator. -/
def threshold (v : ι → MvPolynomial σ ℚ) (l : ι → ℚ) : ℕ :=
  Finset.univ.sup fun a : ι => max (height (v a)) (max (v a).totalDegree (l a).den)

/-- A rational annihilator of the p-th moment kills the shifted pairing modulo p. -/
theorem paired [AddCommMonoid E] (e : σ) (d : E) (hit : E → ι → ℚ) (x : ι → E)
    (mom : ℕ → E → MvPolynomial σ ℚ → ι → ℚ)
    (hzero : ∀ a f b, mom 0 a f b = atF f * hit a b)
    (hstep : ∀ n a f b, mom (n+1) a f b = mom n a (pderiv e f) b - mom n (a+d) f b)
    (v : ι → MvPolynomial σ ℚ) (l : ι → ℚ) (p : ℕ) [Fact p.Prime]
    (hg : ∀ a b, Good p (hit a b)) (hp : threshold v l < p)
    (hz : ∑ j, (∑ i : ι, mom p (x i) (v i)) j * l j = 0) :
    (∑ i, (atF (v i) : ZMod p) * ∑ j, (hit (x i + p • d) j : ZMod p) * (l j : ZMod p)) = 0 := by
  have hb (i : ι) : height (v i) < p ∧ (v i).totalDegree < p ∧ (l i).den < p := by
    have h := (Finset.le_sup (s := Finset.univ) (f := fun a : ι =>
      max (height (v a)) (max (v a).totalDegree (l a).den)) (Finset.mem_univ i)).trans_lt hp
    simpa only [max_lt_iff] using h
  let m := fun (i : ι) => mom p (x i) (v i)
  let w := fun (j : ι) => ∑ i, m i j
  have ht (i j : ι) : Good p (m i j) ∧
      (m i j : ZMod p) = -((atF (v i) : ZMod p) * (hit (x i + p • d) j : ZMod p)) :=
    iterate e d hit mom hzero hstep hg (allowed (hb i).1) (hb i).2.1 _ _
  have hw (j : ι) : Good p (w j) ∧ (w j : ZMod p) = ∑ i, (m i j : ZMod p) :=
    sum_good _ _ (fun i => (ht i j).1)
  have hl (j : ι) := large (hb j).2.2
  have hcast := (sum_good Finset.univ (fun j => w j * l j)
    (fun j => (hw j).1.mul (hl j))).2
  simp only [Finset.sum_apply] at hz
  have hz' : ∑ j, w j * l j = 0 := hz
  rw [hz', Rat.cast_zero] at hcast
  have he (j : ι) :
      ((w j * l j : ℚ) : ZMod p) =
        -∑ i, (atF (v i) : ZMod p) * ((hit (x i + p • d) j : ZMod p) * (l j : ZMod p)) := by
    rw [Rat.cast_mul_of_ne_zero (hw j).1 (hl j), (hw j).2, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(ht i j).2, neg_mul, mul_assoc]
  simp_rw [he] at hcast
  rw [Finset.sum_neg_distrib, Finset.sum_comm, eq_neg_iff_add_eq_zero, zero_add] at hcast
  simpa only [Finset.mul_sum] using hcast

end
end DoubleOctic.PrimeMoments
