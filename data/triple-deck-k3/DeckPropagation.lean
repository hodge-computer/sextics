import Proposal.DeckGraph
import Proposal.DeckRelations
import Proposal.DeckShifts
import HodgeComputer.Constructions.DoubleOctic.PivotTranslation
import HodgeComputer.Constructions.DoubleOctic.PrimeMoments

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

open DoubleOctic.GoodPrime (Good nat_good)

theorem hit_good (a : Exp) (b : Frame) : Good p (hit a b) := by
  rw [hit]
  split
  · exact nat_good _
  · simp [DoubleOctic.GoodPrime.Good]

end
end Deck.GoodPrime

namespace Deck.Propagation

open DoubleOctic.Pivots Deck.Graph Deck.OddFrame Deck.Labels Deck.Grading
noncomputable section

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

theorem across (h : Orthogonal W) (e : Label (12,0)) (he : a.val + e.val = b.val) :
    Pivot number W a ↔ Pivot number W b := by
  apply DoubleOctic.PivotTranslation.across (a := a) (b := b) (W := W)
    (fun i : Frame => i.val) code code_add injective e.val he
    (fun p i j => hit (i.val + p • e.val) j) (fun v hv l hl => h v hv l hl e)
  · intro N
    obtain ⟨q, hq, ht, hr⟩ := DoubleOctic.FermatShifts.one (max N 12)
    have : Fact q.Prime := ⟨hq⟩
    have hu : 12 < q := (le_max_right _ _).trans_lt ht
    exact ⟨q, this, (le_max_left _ _).trans_lt ht, fun i j =>
      (support (p := q) i j e.val).trans (Deck.Shifts.up hq hu hr _ _ _)⟩
  · intro N
    obtain ⟨q, hq, ht, hr⟩ := DoubleOctic.FermatShifts.eleven (max N 12)
    have : Fact q.Prime := ⟨hq⟩
    have hu : 12 < q := (le_max_right _ _).trans_lt ht
    exact ⟨q, this, (le_max_left _ _).trans_lt ht, fun i j =>
      (support (p := q) i j e.val).trans (Deck.Shifts.down hq hu hr _ _ _)⟩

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
open DoubleOctic.PrimeMoments (threshold paired)
noncomputable section

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]
  (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

theorem orthogonal : Orthogonal (space K F) := by
  intro y hy l hl e
  obtain ⟨v, hv, he⟩ := polynomial_witness K F hy
  have hv' : atF ∘ v = y := funext hv
  refine ⟨threshold v l, fun p _ hp => ?_⟩
  rw [← hv']
  exact paired (Sum.inl e : Base) e.val hit (fun i : Frame => i.val)
    (fun n => moment (List.replicate n (Sum.inl e : Base))) (fun _ _ _ => rfl)
    (fun n a f b => by simp only [List.replicate_succ, moment, Pi.sub_apply])
    v l p hit_good hp (hl _ (moments_mem K F v he _))

/-- All coordinates lift to rational relations over the function field. -/
theorem full (seed : Seed K F) : space K F = ⊤ :=
  propagate (orthogonal K F) (Deck.Value.ne_bot K F seed)

end
end Deck.Universal
