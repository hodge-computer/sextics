import HodgeComputer.Constructions.DoubleOctic.Graph
import HodgeComputer.Constructions.DoubleOctic.Primes
import HodgeComputer.Constructions.DoubleOctic.Pivots
import HodgeComputer.Constructions.DoubleOctic.Shifts

/-!
# From modular pairings to all 144 coordinates

Fix the ordering once, in characteristic zero. If one endpoint of an
edge is a pivot and the other is missing, take a vector starting at
the pivot and a dual vector ending at the missing position. Exactly
one summand survives the prime shift. This contradicts orthogonality.
The reverse implication uses a different prime but the same ordering.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Propagation

open DoubleOctic.Pivots DoubleOctic.Graph DoubleOctic.OddFrame DoubleOctic.Labels DoubleOctic.Grading
noncomputable section

def bound (x : ℚ) := max x.num.natAbs x.den

theorem survives {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) (hp : bound x < p) :
    (x : ZMod p) ≠ 0 := by
  rw [Rat.cast_def]
  apply div_ne_zero
  · rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact fun h => (lt_of_le_of_lt (le_max_left _ _) hp).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)) h)
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (lt_of_le_of_lt (le_max_right _ _) hp).not_ge (Nat.le_of_dvd x.den_pos h)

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
  ∀ v ∈ W, ∀ l, Kills W l → ∀ e : Label (8,0), ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
    N < p → pairing p e.val v l = 0

variable {W : Submodule ℚ (Vec ℚ)} {a b : Frame} {p : ℕ} [Fact p.Prime]

theorem support (i j : Frame) (e : Exp) :
    (hit (i.val + p • e) j : ZMod p) ≠ 0 ↔ DoubleOctic.Shifts.Live p e i j := by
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
theorem move (h : Orthogonal W) (ha : Pivot number W a) (e : Label (8,0))
    (shifts : ∀ N : ℕ, ∃ p : ℕ, ∃ _ : Fact p.Prime, N < p ∧
      (hit (a.val + p • e.val) b : ZMod p) ≠ 0 ∧
      ∀ i j : Frame, (hit (i.val + p • e.val) j : ZMod p) ≠ 0 →
        number i + number b = number a + number j) :
    Pivot number W b := by
  by_contra hb
  obtain ⟨v, hv, hv'⟩ := ha
  obtain ⟨l, hl, he, hl'⟩ := dual_of_missing hb
  obtain ⟨N, hN⟩ := h v hv l hl e
  obtain ⟨q, hq, hlt, hne, ht⟩ := shifts (max N (bound (v a)))
  have hx := hN q ((le_max_left _ _).trans_lt hlt)
  have hy := survives (p := q) hv'.1 ((le_max_right _ _).trans_lt hlt)
  unfold pairing at hx
  rw [isolate hv' hl' _ ht, he, Rat.cast_one, mul_one] at hx
  exact mul_ne_zero hy hne hx

theorem across (h : Orthogonal W) (e : Label (8,0)) (he : a.val + e.val = b.val) :
    Pivot number W a ↔ Pivot number W b := by
  have hn : number a + code e.val = number b := (code_add _ _).symm.trans (congrArg DoubleOctic.Graph.code he)
  constructor
  · intro ha
    apply move h ha e
    intro N
    obtain ⟨q, hq, ht, hr⟩ := DoubleOctic.Primes.one (max N 8)
    have : Fact q.Prime := ⟨hq⟩
    have hu : 8 < q := (le_max_right _ _).trans_lt ht
    refine ⟨q, this, (le_max_left _ _).trans_lt ht,
      ((support a b _).trans (DoubleOctic.Shifts.up hq hu hr _ _ _)).mpr he, ?_⟩
    intro i j hij
    have hs := ((support i j _).trans (DoubleOctic.Shifts.up hq hu hr _ _ _)).mp hij
    have : number i + code e.val = number j := (code_add _ _).symm.trans (congrArg DoubleOctic.Graph.code hs)
    omega
  · intro hb
    apply move h hb e
    intro N
    obtain ⟨q, hq, ht, hr⟩ := DoubleOctic.Primes.seven (max N 8)
    have : Fact q.Prime := ⟨hq⟩
    have hu : 8 < q := (le_max_right _ _).trans_lt ht
    refine ⟨q, this, (le_max_left _ _).trans_lt ht,
      ((support b a _).trans (DoubleOctic.Shifts.down hq hu hr _ _ _)).mpr he, ?_⟩
    intro i j hij
    have hs := ((support i j _).trans (DoubleOctic.Shifts.down hq hu hr _ _ _)).mp hij
    have : number j + code e.val = number i := (code_add _ _).symm.trans (congrArg DoubleOctic.Graph.code hs)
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
end DoubleOctic.Propagation
