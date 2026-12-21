import Proposal.DeckGraph
import Proposal.DeckRelations
import Proposal.DeckShifts
import HodgeComputer.Constructions.DoubleOctic.Propagation
import HodgeComputer.Constructions.DoubleOctic.GoodPrime

/-!
# Arithmetic propagation in the two weighted layers

We adapt the DoubleOctic pivot method, using its shared results on pivots,
annihilators, rational denominators and prime-field arithmetic. The grade,
connection matrices, graph and prime shifts here are those of the weighted
threefold.
-/

namespace Deck.GoodPrime

open Deck.Labels MvPolynomial Deck.OddFrame Deck.Grading Deck.Kernel Deck.Family
noncomputable section

variable {p : ℕ} [Fact p.Prime]

open DoubleOctic.GoodPrime (Good large nat_good)

theorem hit_good (a : Exp) (b : Frame) : Good p (hit a b) := by
  rw [hit]
  split
  · exact nat_good _
  · simp [DoubleOctic.GoodPrime.Good]

def Allowed (p : ℕ) (f : Params) : Prop := ∀ a, Good p (f.coeff a)

def height (f : Params) := f.support.sup (fun a => (f.coeff a).den)

theorem allowed {f : Params} (h : height f < p) : Allowed p f := by
  intro a
  by_cases ha : a ∈ f.support
  · exact large (lt_of_le_of_lt (Finset.le_sup (f := fun b => (f.coeff b).den) ha) h)
  · rw [not_ne_iff.mp (mt mem_support_iff.mpr ha)]
    simp [DoubleOctic.GoodPrime.Good]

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
end Deck.GoodPrime

namespace Deck.Iterate

open MvPolynomial Deck.OddFrame Deck.Grading Deck.Kernel Deck.Jets Deck.GoodPrime
  Deck.Labels

open DoubleOctic.GoodPrime (Good large nat_good)
noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev Functions := Params → Exp → ZMod p

def diff (e : Label (12, 0)) : Module.End (ZMod p) (Functions p) where
  toFun g f a := g (pderiv (Sum.inl e : Base) f) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shift (e : Label (12, 0)) : Module.End (ZMod p) (Functions p) where
  toFun g f a := g f (a + e.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entry (b : Frame) : Functions p :=
  fun f a => (atF f : ZMod p) * (hit a b : ZMod p)

theorem commute (e : Label (12, 0)) :
    (diff p e - shift p e) ^ p = diff p e ^ p - shift p e ^ p := by
  let R := Module.End (ZMod p) (Functions p)
  have : CharP R p := charP_of_injective_ringHom (algebraMap (ZMod p) R).injective p
  exact sub_pow_char_of_commute p (show Commute (diff p e) (shift p e) from rfl)

theorem diff_pow (e : Label (12, 0)) (g : Functions p) (n : ℕ) (f : Params) (a : Exp) :
    (diff p e ^ n) g f a = g ((pderiv (Sum.inl e : Base))^[n] f) a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih (pderiv (Sum.inl e : Base) f)

theorem shift_pow (e : Label (12, 0)) (g : Functions p) (n : ℕ) (f : Params) (a : Exp) :
    (shift p e ^ n) g f a = g f (a + n • e.val) := by
  induction n generalizing a with
  | zero => rw [zero_smul, add_zero]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, succ_nsmul', ← add_assoc]
    exact ih _

variable {p}

/-- This calculation never casts a sum with an uncontrolled denominator. -/
theorem compute (e : Label (12, 0)) (n : ℕ) {f : Params} (hf : Allowed p f)
    (a : Exp) (b : Frame) :
    let c := moment (List.replicate n (Sum.inl e)) a f b
    Good p c ∧ (c : ZMod p) = ((diff p e - shift p e) ^ n) (entry p b) f a := by
  induction n generalizing f a with
  | zero =>
    have hg := hit_good (p := p) a b
    exact ⟨hf.value.mul hg, Rat.cast_mul_of_ne_zero hf.value hg⟩
  | succ n ih =>
    obtain ⟨hd, hd'⟩ := ih (hf.partial (Sum.inl e)) a
    obtain ⟨ht, ht'⟩ := ih hf (a + e.val)
    dsimp only [List.replicate_succ, moment, Pi.sub_apply]
    refine ⟨hd.sub ht, ?_⟩
    rw [Rat.cast_sub_of_ne_zero hd ht, hd', ht', pow_succ', mul_apply_eq_comp]
    rfl

theorem iterate (e : Label (12, 0)) {f : Params} (hf : Allowed p f)
    (hd : f.totalDegree < p) (a : Exp) (b : Frame) :
    let c := moment (List.replicate p (Sum.inl e)) a f b
    Good p c ∧ (c : ZMod p) = -((atF f : ZMod p) * (hit (a + p • e.val) b : ZMod p)) := by
  obtain ⟨hh, he⟩ := compute e p hf a b
  refine ⟨hh, ?_⟩
  rw [he, commute, LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, diff_pow,
    shift_pow, exhausted (Sum.inl e : Base) _ hd, entry, map_zero, Rat.cast_zero, zero_mul, zero_sub]
  rfl

end
end Deck.Iterate

namespace Deck.Propagation

open DoubleOctic.Pivots Deck.Graph Deck.OddFrame Deck.Labels Deck.Grading
noncomputable section

open DoubleOctic.Propagation (survives)

def number (a : Frame) : ℕ := code a.val

theorem vertex (a : Frame) : Vertex a.val :=
  a.property.2.imp (fun h => ⟨h, a.property.1⟩) (fun h => ⟨h, a.property.1⟩)

theorem injective : Function.Injective number :=
  fun a b he => Subtype.ext (code_inj (vertex a) (vertex b) he)

def pairing (p : ℕ) [Fact p.Prime] (e : Exp) (v l : Vec ℚ) : ZMod p :=
  ∑ i, (v i : ZMod p) * ∑ j, (hit (i.val + p • e) j : ZMod p) * (l j : ZMod p)

/-- The input needed from the connection. It suffices to have the
specialized pairing for each fixed triple outside a finite set of
primes, which can depend on the triple. -/
def Orthogonal (W : Submodule ℚ (Vec ℚ)) : Prop :=
  ∀ v ∈ W, ∀ l, Kills W l → ∀ e : Label (12,0), ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
    N < p → pairing p e.val v l = 0

variable {W : Submodule ℚ (Vec ℚ)} {a b : Frame} {p : ℕ} [Fact p.Prime]

theorem support (i j : Frame) (e : Exp) :
    (hit (i.val + p • e) j : ZMod p) ≠ 0 ↔ Deck.Shifts.Live p e i j := by
  by_cases h : Hits (i.val + p • e) j
  · rw [hit, ite_eq_left h, Rat.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact ⟨fun hn => ⟨h, hn⟩, fun hh => hh.2⟩
  · rw [hit, ite_eq_right h, Rat.cast_zero]
    exact ⟨fun hn => (hn rfl).elim, fun hh => (h hh.1).elim⟩

theorem isolate {v l : Vec ℚ} (hv : First number v a) (hl : ∀ j, number b < number j → l j = 0)
    (M : Frame → Frame → ZMod p)
    (hm : ∀ i j, M i j ≠ 0 → number i + number b = number a + number j) :
    (∑ i, (v i : ZMod p) * ∑ j, M i j * (l j : ZMod p)) =
      (v a : ZMod p) * (M a b * (l b : ZMod p)) := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    intro j _ hj
    by_cases h : M a j = 0
    · rw [h, zero_mul]
    · exact (hj (injective (add_left_cancel (hm a j h)).symm)).elim
  · intro i _ hi
    by_cases h : number i < number a
    · rw [hv.2 _ h, Rat.cast_zero, zero_mul]
    · have ht : number a < number i := lt_of_le_of_ne (le_of_not_gt h)
        (fun he => hi (injective he.symm))
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro j _
      by_cases he : M i j = 0
      · rw [he, zero_mul]
      · have := hm i j he
        rw [hl j (by omega), Rat.cast_zero, mul_zero]

/-- A nonzero entry of a translation matrix moves the pivot. -/
theorem move (h : Orthogonal W) (ha : Pivot number W a) (e : Label (12,0))
    (shifts : ∀ N : ℕ, ∃ p : ℕ, ∃ _ : Fact p.Prime, N < p ∧
      (hit (a.val + p • e.val) b : ZMod p) ≠ 0 ∧
      ∀ i j : Frame, (hit (i.val + p • e.val) j : ZMod p) ≠ 0 →
        number i + number b = number a + number j) :
    Pivot number W b := by
  by_contra hb
  obtain ⟨v, hv, hv'⟩ := ha
  obtain ⟨l, hl, he, hl'⟩ := dual_of_missing hb
  obtain ⟨N, hN⟩ := h v hv l hl e
  obtain ⟨q, hq, hlt, hne, ht⟩ := shifts (max N (DoubleOctic.Propagation.bound (v a)))
  have hx := hN q ((le_max_left _ _).trans_lt hlt)
  have hy := survives (p := q) hv'.1 ((le_max_right _ _).trans_lt hlt)
  unfold pairing at hx
  rw [isolate hv' hl' _ ht, he, Rat.cast_one, mul_one] at hx
  exact mul_ne_zero hy hne hx

theorem across (h : Orthogonal W) (e : Label (12,0)) (he : a.val + e.val = b.val) :
    Pivot number W a ↔ Pivot number W b := by
  have hn : number a + code e.val = number b := (code_add _ _).symm.trans (congrArg Deck.Graph.code he)
  constructor
  · intro ha
    apply move h ha e
    intro N
    obtain ⟨q, hq, ht, hr⟩ := Deck.Primes.one (max N 12)
    have : Fact q.Prime := ⟨hq⟩
    have hu : 12 < q := (le_max_right _ _).trans_lt ht
    refine ⟨q, this, (le_max_left _ _).trans_lt ht,
      ((support a b _).trans (Deck.Shifts.up hq hu hr _ _ _)).mpr he, ?_⟩
    intro i j hij
    have hs := ((support i j _).trans (Deck.Shifts.up hq hu hr _ _ _)).mp hij
    have : number i + code e.val = number j := (code_add _ _).symm.trans (congrArg Deck.Graph.code hs)
    omega
  · intro hb
    apply move h hb e
    intro N
    obtain ⟨q, hq, ht, hr⟩ := Deck.Primes.eleven (max N 12)
    have : Fact q.Prime := ⟨hq⟩
    have hu : 12 < q := (le_max_right _ _).trans_lt ht
    refine ⟨q, this, (le_max_left _ _).trans_lt ht,
      ((support b a _).trans (Deck.Shifts.down hq hu hr _ _ _)).mpr he, ?_⟩
    intro i j hij
    have hs := ((support i j _).trans (Deck.Shifts.down hq hu hr _ _ _)).mp hij
    have : number j + code e.val = number i := (code_add _ _).symm.trans (congrArg Deck.Graph.code hs)
    omega

theorem propagate (h : Orthogonal W) (hne : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨a, ha⟩ := pivot_exists number hne
  apply full injective
  intro b
  let P (x : Exp) := ∃ i : Frame, i.val = x ∧ Pivot number W i
  have hp (i : Frame) : P i.val ↔ Pivot number W i := by
    constructor
    · rintro ⟨j, he, hj⟩
      obtain rfl : j = i := Subtype.ext he
      exact hj
    · exact fun hi => ⟨i, rfl, hi⟩
  apply (hp b).mp
  refine (connected P ?_ (vertex a) (vertex b)).mp ((hp a).mpr ha)
  intro x y hx hy hxy
  obtain ⟨e, he⟩ := direction hx hy hxy
  let i : Frame := ⟨x, hx.2, Or.inl hx.1⟩
  let j : Frame := ⟨y, hy.2, Or.inr hy.1⟩
  exact (hp i).trans ((across (a := i) (b := j) h e he).trans (hp j).symm)

end
end Deck.Propagation

namespace Deck.Universal

open MvPolynomial Deck.Grading Deck.OddFrame Deck.Kernel Deck.Jets Deck.Labels
  Deck.GoodPrime DoubleOctic.Pivots Deck.Propagation Deck.Twist
open DoubleOctic.GoodPrime (Good large sum_good)
noncomputable section

/-- One bound on the data, independent of the iteration count. -/
def threshold (v : Vec Params) (l : Vec ℚ) : ℕ :=
  Finset.univ.sup fun a : Frame => max (height (v a)) (max (v a).totalDegree (l a).den)

theorem paired (e : Label (12,0)) (v : Vec Params) (l : Vec ℚ) (p : ℕ) [Fact p.Prime]
    (hp : threshold v l < p)
    (hz : ∑ j, (∑ i : Frame, moment (List.replicate p (Sum.inl e)) i.val (v i)) j * l j = 0) :
    pairing p e.val (atF ∘ v) l = 0 := by
  have hb (i : Frame) : height (v i) < p ∧ (v i).totalDegree < p ∧ (l i).den < p := by
    have h := (Finset.le_sup (s := Finset.univ) (f := fun a : Frame =>
      max (height (v a)) (max (v a).totalDegree (l a).den)) (Finset.mem_univ i)).trans_lt hp
    simpa only [max_lt_iff] using h
  let m := fun (i : Frame) => moment (List.replicate p (Sum.inl e)) i.val (v i)
  let w := fun (j : Frame) => ∑ i, m i j
  have ht (i j : Frame) : Good p (m i j) ∧
      (m i j : ZMod p) = -((atF (v i) : ZMod p) * (hit (i.val + p • e.val) j : ZMod p)) :=
    Deck.Iterate.iterate e (allowed (hb i).1) (hb i).2.1 _ _
  have hw (j : Frame) : Good p (w j) ∧ (w j : ZMod p) = ∑ i, (m i j : ZMod p) :=
    sum_good _ _ (fun i => (ht i j).1)
  have hl (j : Frame) := large (hb j).2.2
  have hcast := (sum_good Finset.univ (fun j => w j * l j)
    (fun j => (hw j).1.mul (hl j))).2
  simp only [Finset.sum_apply] at hz
  have hz' : ∑ j, w j * l j = 0 := hz
  rw [hz', Rat.cast_zero] at hcast
  have he (j : Frame) :
      ((w j * l j : ℚ) : ZMod p) =
        -∑ i, (atF (v i) : ZMod p) * ((hit (i.val + p • e.val) j : ZMod p) * (l j : ZMod p)) := by
    rw [Rat.cast_mul_of_ne_zero (hw j).1 (hl j), (hw j).2, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(ht i j).2, neg_mul, mul_assoc]
  simp_rw [he] at hcast
  rw [Finset.sum_neg_distrib, Finset.sum_comm, eq_neg_iff_add_eq_zero, zero_add] at hcast
  simpa only [pairing, Function.comp_apply, Finset.mul_sum] using hcast

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]
  (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

theorem orthogonal : Orthogonal (space K F) := by
  intro y hy l hl e
  obtain ⟨v, hv, he⟩ := polynomial_witness K F hy
  have hv' : atF ∘ v = y := funext hv
  refine ⟨threshold v l, fun p _ hp => ?_⟩
  rw [← hv']
  exact paired e v l p hp (hl _ (moments_mem K F v he _))

/-- All coordinates lift to rational relations over the function field. -/
theorem full (seed : Seed K F) : space K F = ⊤ :=
  propagate (orthogonal K F) (Deck.Value.ne_bot K F seed)

end
end Deck.Universal
