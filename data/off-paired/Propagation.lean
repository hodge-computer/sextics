import Proposal.Elimination
import Proposal.Lattice

/-!
# Propagation on the diagonal cone

The five Euler equations encode the toric boundary orders. A single
vanishing symbol propagates to its positive translates, then down to
every interior exponent in its coset. The descent uses strict positivity
only in the coordinate being decreased.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open Moments

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- One logarithmic Euler equation. -/
def Eqn (t : Col → K) (m : Lat → V) (w : Lat → ℤ) : Prop :=
  ∀ e, valid e →
    (∑ j, ((w (col j) : K) * t j) • m (e + col j)) = -(w e : K) • m e

def Balanced (t : Col → K) (m : Lat → V) : Prop :=
  ∀ i : Fin 5, Eqn t m (fun e => facet e i)

variable {t : Col → K} {m : Lat → V} {u v : Lat → ℤ}

theorem Eqn.add (hu : Eqn t m u) (hv : Eqn t m v) : Eqn t m (fun e => u e + v e) := by
  intro e he
  simp only [Int.cast_add, add_mul, add_smul, Finset.sum_add_distrib, hu e he,
    hv e he, neg_add]

theorem Eqn.sub (hu : Eqn t m u) (hv : Eqn t m v) : Eqn t m (fun e => u e - v e) := by
  intro e he
  simp only [Int.cast_sub, sub_mul, sub_smul, Finset.sum_sub_distrib, hu e he, hv e he]
  rw [← sub_smul,neg_sub_neg,neg_sub]

theorem Eqn.scale (hu : Eqn t m u) (c : ℤ) : Eqn t m (fun e => c * u e) := by
  intro e he
  simp only [Int.cast_mul, mul_assoc, mul_smul (c : K), ← Finset.smul_sum]
  rw [hu e he, ← mul_smul, mul_neg]

theorem four_eqns (h : ∀ i, Eqn t m (fun e => e i)) : Balanced t m := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact ((h 0).add (h 1)).sub (h 2)

theorem Balanced.euler {T : Parameters Col K} (h : Balanced T.t m) :
    Euler columns T m := by
  have h' (i : Fin 4) : Eqn T.t m (fun e => e i) := by
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
  intro e he i
  change valid e at he
  fin_cases i
  · exact ((((h' 0).scale 2).sub ((h' 1).scale 10)).sub
      ((h' 2).scale 12) |>.sub ((h' 3).scale 16)) _ he
  · exact (((h' 1).sub (h' 2)).scale 12) _ he
  · exact ((h' 2).scale 24) _ he
  · exact ((h' 3).scale 24) _ he

section Propagation
variable {T : Parameters Col K} (M : System columns T V)

theorem advance {b : Lat} (hb : valid b) (hz : M.m b = 0) (j : Col) :
    M.m (b + col j) = 0 := by
  have h := M.step j b hb
  rw [hz,map_zero] at h
  exact h.symm

/-- Ascend from a zero to every exponent above it. -/
theorem upward {b : Lat} (hb : valid b) (hz : M.m b = 0)
    (a : Lat) (ha : valid a) (h : closed (a-b)) : M.m a = 0 := by
  suffices ∀ n : ℕ, (wt (a - b)).toNat ≤ n → M.m a = 0 from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro hn
    have h0 : 0 ≤ (a-b) 0 := h 0
    have h1 : 0 ≤ (a-b) 1 := h 1
    have h2 : 0 ≤ (a-b) 2 := h 2
    have h3 : 0 ≤ (a-b) 3 := h 3
    have h4 : 0 ≤ (a-b) 0 + (a-b) 1 - (a-b) 2 := h 4
    by_cases hd : 0 < wt (a-b)
    · have hdeg : wt (a-b) % 12 = 0 := by
        rw [wt_sub]; unfold valid at ha hb; omega
      have hpar : ((a-b) 1 + (a-b) 2) % 2 = 0 := by
        simp only [Pi.sub_apply]; unfold valid at ha hb; omega
      obtain ⟨j,hj⟩ := peel h hdeg hd hpar
      have ht : (wt (a-col j-b)).toNat < n := by
        rw [show a-col j-b = a-b-col j by abel, wt_sub, (col_props j).1]
        omega
      have h' : closed (a-col j-b) := (show a-col j-b = a-b-col j by abel).symm ▸ hj
      have hl := ih _ ht _ (valid_sub ha j) h' le_rfl
      simpa using advance M (valid_sub ha j) hl j
    · have heq : a-b = 0 := by
        unfold wt at hd
        ext i
        fin_cases i
        · change (a-b) 0 = 0; omega
        · change (a-b) 1 = 0; omega
        · change (a-b) 2 = 0; omega
        · change (a-b) 3 = 0; omega
      rwa [sub_eq_zero.mp heq]

def gap (b a : Lat) : ℕ := ∑ i, (facet b i - facet a i).toNat

theorem less_gap {b a : Lat} {j : Col} {i : Fin 5} (h : facet a i < facet b i)
    (hp : 0 < facet (col j) i) : gap b (a + col j) < gap b a := by
  apply Finset.sum_lt_sum
  · intro k _
    rw [facet_add]
    have := closed_col j k
    omega
  · refine ⟨i,Finset.mem_univ i,?_⟩
    rw [facet_add]
    omega

theorem propagate [CharZero K] (hE : Balanced T.t M.m)
    {b : Lat} (hb : valid b) (hz : M.m b = 0)
    (a : Lat) (ha : valid a) (hp : interior a) : M.m a = 0 := by
  suffices ∀ n : ℕ, gap b a ≤ n → M.m a = 0 from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro hn
    by_cases h : closed (a-b)
    · exact upward M hb hz a ha h
    unfold closed at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [facet_sub, sub_neg] at hi
    have e := hE i a ha
    have z : ∑ j, ((facet (col j) i : K) * T.t j) • M.m (a + col j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases (closed_col j i).eq_or_lt with he | ht
      · rw [← he,Int.cast_zero,zero_mul,zero_smul]
      · have hw : interior (a+col j) := by
          intro k
          rw [facet_add]
          exact add_pos_of_pos_of_nonneg (hp k) (closed_col j k)
        rw [ih _ ((less_gap hi ht).trans_le hn) _ (valid_add ha j) hw le_rfl, smul_zero]
    exact (smul_eq_zero.mp (e.symm.trans z)).resolve_left
      (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (hp i).ne'))

end Propagation
end OffPaired
