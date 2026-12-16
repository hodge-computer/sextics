import HodgeComputer.Constructions.DoubleOctic.Labels

/-!
# Connectivity of the two octic frames

Each degree-eight vertex is below a degree-sixteen vertex with all
entries at least three. Complementation gives the reverse assertion.
We will propagate a common set of pivot positions, so connectivity
alone suffices in place of the strict matching inequality.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Graph

open DoubleOctic.Grading

/-- The odd reduced indices, before and after an octic shift. -/
def Level (d : ℤ) (a : Exp) : Prop := wt a = (d, 1) ∧ ∀ i, a i < 7

def Vertex (a : Exp) : Prop := Level 8 a ∨ Level 16 a

noncomputable def tuple (x y u v : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![x, y, u, v]

theorem level_iff (a : Exp) (d : ℤ) :
    Level d a ↔ (a 0 : ℤ) + a 1 + a 2 + a 3 = d ∧
      (a 2 + a 3) % 2 = 1 ∧ ∀ i, a i < 7 := by
  have h : (↑(a 2) + ↑(a 3) : ZMod 2) = 1 ↔ (a 2 + a 3) % 2 = 1 := by
    rw [← Nat.cast_add, ← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff']
  simp only [Level, wt, Prod.mk.injEq, h, and_assoc]

theorem tuple_level (x y u v : ℕ) (d : ℤ) :
    Level d (tuple x y u v) ↔ (x : ℤ) + y + u + v = d ∧
      (u + v) % 2 = 1 ∧ x < 7 ∧ y < 7 ∧ u < 7 ∧ v < 7 := by
  rw [level_iff]
  simp only [Fin.forall_fin_succ]
  simp [tuple]

noncomputable def other (a : Exp) : Exp := tuple (6-a 0) (6-a 1) (6-a 2) (6-a 3)

theorem other_apply (a : Exp) (i : Fin 4) : other a i = 6 - a i := by
  fin_cases i <;> rfl

theorem reflect {a : Exp} {d : ℤ} (ha : Level d a) : Level (24 - d) (other a) := by
  obtain ⟨hs, ho, hb⟩ := (level_iff a d).mp ha
  unfold other
  rw [tuple_level]
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  omega

/-- Fill one pair of the small neighbor. The pair with smaller sum
leaves space for five, and the other leaves space for three. -/
theorem room (x y n : ℕ) (hx : x < 7) (hy : y < 7)
    (h : (x+y ≤ 3 ∧ n = 5) ∨ (x+y ≤ 7 ∧ n = 3)) :
    ∃ u v : ℕ, u + v = n ∧ u ≤ 3 ∧ v ≤ 3 ∧ x + u ≤ 6 ∧ y + v ≤ 6 := by
  refine ⟨min 3 (6-x), n - min 3 (6-x), ?_⟩
  omega

theorem small_neighbor {a : Exp} (ha : Level 8 a) :
    ∃ b, Level 8 b ∧ (∀ i, b i ≤ 3) ∧ ∀ i, a i + b i ≤ 6 := by
  obtain ⟨hs, ho, hb⟩ := (level_iff a 8).mp ha
  obtain ⟨m, n, h, hm, hn⟩ : ∃ m n : ℕ, (m+n = 8 ∧ n % 2 = 1) ∧
      ((a 0 + a 1 ≤ 3 ∧ m = 5) ∨ (a 0 + a 1 ≤ 7 ∧ m = 3)) ∧
      ((a 2 + a 3 ≤ 3 ∧ n = 5) ∨ (a 2 + a 3 ≤ 7 ∧ n = 3)) := by
    by_cases he : a 0 + a 1 ≤ 3
    · exact ⟨5, 3, by omega⟩
    · exact ⟨3, 5, by omega⟩
  obtain ⟨x, y, he, hx, hy, hax, hay⟩ := room _ _ m (hb 0) (hb 1) hm
  obtain ⟨u, v, hf, hu, hv, hau, hav⟩ := room _ _ n (hb 2) (hb 3) hn
  refine ⟨tuple x y u v, (tuple_level _ _ _ _ _).mpr (by omega), ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption

theorem above {a : Exp} (ha : Level 8 a) :
    ∃ b, Level 16 b ∧ a ≤ b ∧ ∀ i, 3 ≤ b i := by
  obtain ⟨c, hc, ht, hs⟩ := small_neighbor ha
  refine ⟨other c, reflect hc, fun i => ?_, fun i => ?_⟩
  · rw [other_apply]
    have := hs i
    omega
  · rw [other_apply]
    have := ht i
    omega

theorem below {b : Exp} (hb : Level 16 b) : ∃ a, Level 8 a ∧ a ≤ b := by
  obtain ⟨a, ha, _, hs⟩ := small_neighbor (a := other b) (reflect hb)
  refine ⟨a, ha, fun i => ?_⟩
  have hi := hs i
  rw [other_apply] at hi
  omega

/-- The difference of incident vertices is an allowed parameter. -/
theorem direction {a b : Exp} (ha : Level 8 a) (hb : Level 16 b) (hab : a ≤ b) :
    ∃ e : DoubleOctic.Labels.Label (8, 0), a + e.val = b := by
  have he := add_tsub_cancel_of_le hab
  have hw := congrArg wt he
  rw [wt_add, ha.1, hb.1] at hw
  have ht : (8, (1 : ZMod 2)) + ((8, 0) : Grade) = (16, 1) := by decide
  exact ⟨⟨b-a, add_left_cancel (hw.trans ht.symm)⟩, he⟩

/-- All vertices agree on any predicate constant across an edge. -/
theorem connected (P : Exp → Prop)
    (h : ∀ a b, Level 8 a → Level 16 b → a ≤ b → (P a ↔ P b))
    {x y : Exp} (hx : Vertex x) (hy : Vertex y) : P x ↔ P y := by
  let c := tuple 1 2 2 3
  have hc : Level 8 c := (tuple_level _ _ _ _ _).mpr (by decide)
  have ht (i : Fin 4) : c i ≤ 3 := by fin_cases i <;> decide
  have low (a : Exp) (ha : Level 8 a) : P a ↔ P c := by
    obtain ⟨b, hb, hab, hu⟩ := above ha
    exact (h _ _ ha hb hab).trans (h _ _ hc hb (fun i => (ht i).trans (hu i))).symm
  have all (a : Exp) (ha : Vertex a) : P a ↔ P c := by
    rcases ha with ha | ha
    · exact low a ha
    obtain ⟨z, hz, hza⟩ := below ha
    exact (h _ _ hz ha hza).symm.trans (low _ hz)
  exact (all _ hx).trans (all _ hy).symm

/-- Base-seven numbering keeps all translations order-preserving. -/
def code (a : Exp) : ℕ := a 0 + 7 * a 1 + 49 * a 2 + 343 * a 3

theorem code_add (a e : Exp) : code (a + e) = code a + code e := by
  simp only [code, Finsupp.add_apply]
  omega

theorem bounded {a : Exp} (ha : Vertex a) (i : Fin 4) : a i < 7 :=
  ha.elim (fun h => h.2 i) (fun h => h.2 i)

theorem code_inj {a b : Exp} (ha : Vertex a) (hb : Vertex b) (he : code a = code b) : a = b := by
  have ht (i : Fin 4) := And.intro (bounded ha i) (bounded hb i)
  have := ht 0
  have := ht 1
  have := ht 2
  have := ht 3
  unfold code at he
  ext i
  fin_cases i <;> dsimp <;> omega

end DoubleOctic.Graph
