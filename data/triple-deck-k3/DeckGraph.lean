import Proposal.DeckFrame

/-!
# Connectivity of the weighted frame

Every lower vertex and (1,1,1,1,1) have a common upper neighbor. Three
explicit lower vertices suffice to reach every upper vertex. These two
facts let the pivot argument use one ordering in both prime classes.
-/

namespace Deck.Graph

open Deck.Grading Deck.Normal

/-- Reduced indices in character two, before and after a degree shift. -/
def Level (d : ℤ) (a : Exp) : Prop := wt a = (d, 2) ∧ ∀ i, a i < cap i

def Vertex (a : Exp) : Prop := Level 12 a ∨ Level 24 a

noncomputable def tuple (x y a u v : ℕ) : Exp :=
  Finsupp.equivFunOnFinite.symm ![x,y,a,u,v]

theorem tuple_level (x y a u v : ℕ) (d : ℤ) :
    Level d (tuple x y a u v) ↔
    2 * ((x : ℤ) + y + a) + 3 * ((u : ℤ) + v) = d ∧
      2 * (a : ZMod 4) + u - v = 2 ∧ x < 5 ∧ y < 5 ∧ a < 5 ∧ u < 3 ∧ v < 3 := by
  simp [Level, wt, tuple, cap, Fin.forall_fin_succ, and_assoc]

theorem cover_up : ∀ x y a : Fin 5, ∀ u v : Fin 3,
    2 * ((x.val : ℤ) + y.val + a.val) + 3 * ((u.val : ℤ) + v.val) = 12 →
      2 * (a.val : ZMod 4) + u.val - v.val = 2 →
      (x.val ≤ 1 ∧ y.val ≤ 2 ∧ a.val ≤ 3) ∨
      (x.val ≤ 1 ∧ a.val ≤ 1) ∨
      (x.val ≤ 3 ∧ y.val ≤ 3 ∧ a.val ≤ 3 ∧ u.val ≤ 1 ∧ v.val ≤ 1) ∨
      (y.val ≤ 1 ∧ a.val ≤ 1) := by decide +kernel

theorem cover_down : ∀ x y a : Fin 5, ∀ u v : Fin 3,
    2 * ((x.val : ℤ) + y.val + a.val) + 3 * ((u.val : ℤ) + v.val) = 24 →
      2 * (a.val : ZMod 4) + u.val - v.val = 2 →
      (1 ≤ y.val ∧ 2 ≤ a.val ∧ 2 ≤ v.val) ∨
      (1 ≤ x.val ∧ 2 ≤ a.val ∧ 2 ≤ u.val) ∨
      (1 ≤ x.val ∧ 1 ≤ y.val ∧ 1 ≤ a.val ∧ 1 ≤ u.val ∧ 1 ≤ v.val) := by decide +kernel

theorem above {a : Exp} (ha : Level 12 a) :
    ∃ b, Level 24 b ∧ a ≤ b ∧ ∀ i, 1 ≤ b i := by
  have hh := cover_up ⟨a 0, ha.2 0⟩ ⟨a 1, ha.2 1⟩ ⟨a 2, ha.2 2⟩
    ⟨a 3, ha.2 3⟩ ⟨a 4, ha.2 4⟩ (congrArg Prod.fst ha.1) (congrArg Prod.snd ha.1)
  have h0 := ha.2 0
  have h1 := ha.2 1
  have h2 := ha.2 2
  have h3 := ha.2 3
  have h4 := ha.2 4
  simp [cap] at h0 h1 h2 h3 h4
  dsimp only at hh
  rcases hh with h | h | h | h
  · refine ⟨tuple 1 2 3 2 2, (tuple_level _ _ _ _ _ _).mpr (by decide), ?_, by intro i; fin_cases i <;> decide⟩
    intro i
    fin_cases i <;> simp [tuple] <;> omega
  · refine ⟨tuple 1 4 1 2 2, (tuple_level _ _ _ _ _ _).mpr (by decide), ?_, by intro i; fin_cases i <;> decide⟩
    intro i
    fin_cases i <;> simp [tuple] <;> omega
  · refine ⟨tuple 3 3 3 1 1, (tuple_level _ _ _ _ _ _).mpr (by decide), ?_, by intro i; fin_cases i <;> decide⟩
    intro i
    fin_cases i <;> simp [tuple] <;> omega
  · refine ⟨tuple 4 1 1 2 2, (tuple_level _ _ _ _ _ _).mpr (by decide), ?_, by intro i; fin_cases i <;> decide⟩
    intro i
    fin_cases i <;> simp [tuple] <;> omega

theorem below {a : Exp} (ha : Level 24 a) :
    ∃ b, Level 12 b ∧ b ≤ a := by
  have hh := cover_down ⟨a 0, ha.2 0⟩ ⟨a 1, ha.2 1⟩ ⟨a 2, ha.2 2⟩
    ⟨a 3, ha.2 3⟩ ⟨a 4, ha.2 4⟩ (congrArg Prod.fst ha.1) (congrArg Prod.snd ha.1)
  have h0 := ha.2 0
  have h1 := ha.2 1
  have h2 := ha.2 2
  have h3 := ha.2 3
  have h4 := ha.2 4
  simp [cap] at h0 h1 h2 h3 h4
  dsimp only at hh
  rcases hh with h | h | h
  · refine ⟨tuple 0 1 2 0 2, (tuple_level _ _ _ _ _ _).mpr (by decide), ?_⟩
    intro i
    fin_cases i <;> simp [tuple] <;> omega
  · refine ⟨tuple 1 0 2 2 0, (tuple_level _ _ _ _ _ _).mpr (by decide), ?_⟩
    intro i
    fin_cases i <;> simp [tuple] <;> omega
  · refine ⟨tuple 1 1 1 1 1, (tuple_level _ _ _ _ _ _).mpr (by decide), ?_⟩
    intro i
    fin_cases i <;> simp [tuple] <;> omega

/-- The difference of incident vertices is an allowed parameter. -/
theorem direction {a b : Exp} (ha : Level 12 a) (hb : Level 24 b) (hab : a ≤ b) :
    ∃ e : Deck.Labels.Label (12, 0), a + e.val = b := by
  have he := add_tsub_cancel_of_le hab
  have hw := congrArg wt he
  rw [wt_add, ha.1, hb.1] at hw
  have ht : (12, (2 : ZMod 4)) + ((12, 0) : Grade) = (24, 2) := by decide
  exact ⟨⟨b-a, add_left_cancel (hw.trans ht.symm)⟩, he⟩

/-- All vertices agree on any predicate constant across an edge. -/
theorem connected (P : Exp → Prop)
    (h : ∀ a b, Level 12 a → Level 24 b → a ≤ b → (P a ↔ P b))
    {x y : Exp} (hx : Vertex x) (hy : Vertex y) : P x ↔ P y := by
  let c := tuple 1 1 1 1 1
  have hc : Level 12 c := (tuple_level _ _ _ _ _ _).mpr (by decide)
  have ht (i : Fin 5) : c i ≤ 1 := by fin_cases i <;> decide
  have low (a : Exp) (ha : Level 12 a) : P a ↔ P c := by
    obtain ⟨b, hb, hab, hu⟩ := above ha
    exact (h _ _ ha hb hab).trans (h _ _ hc hb (fun i => (ht i).trans (hu i))).symm
  have all (a : Exp) (ha : Vertex a) : P a ↔ P c := by
    rcases ha with ha | ha
    · exact low a ha
    obtain ⟨z, hz, hza⟩ := below ha
    exact (h _ _ hz ha hza).symm.trans (low _ hz)
  exact (all _ hx).trans (all _ hy).symm

/-- Base-five numbering keeps all translations order-preserving. -/
def code (a : Exp) : ℕ := a 0 + 5 * a 1 + 25 * a 2 + 125 * a 3 + 625 * a 4

theorem code_add (a e : Exp) : code (a + e) = code a + code e := by
  simp only [code, Finsupp.add_apply]
  omega

theorem bounded {a : Exp} (ha : Vertex a) (i : Fin 5) : a i < cap i :=
  ha.elim (fun h => h.2 i) (fun h => h.2 i)

theorem code_inj {a b : Exp} (ha : Vertex a) (hb : Vertex b) (he : code a = code b) : a = b := by
  have ht (i : Fin 5) := And.intro (bounded ha i) (bounded hb i)
  have := ht 0
  have := ht 1
  have := ht 2
  have := ht 3
  have := ht 4
  simp [cap] at *
  unfold code at he
  ext i
  fin_cases i <;> dsimp <;> omega

end Deck.Graph
