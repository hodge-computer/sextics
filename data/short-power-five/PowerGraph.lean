import Proposal.PowerFrame

/-!
# Connectivity for the sparse family

Fix the last three exponents and write r for the least possible sum
of the first three. It is 1, 3 or 5. Two triples of sum r have a
common upper triple of sum r+6, since their coordinatewise maximum
has sum at most 2r. Every upper triple contains some lower triple.

Thus we can always take z-exponent zero to make a move in a,b,z,
and x-exponent zero to make the move x⁴p².
-/

namespace Power.Graph

open Power.Grading Power.Normal Power.OddFrame Power.Labels
noncomputable section

def Vertex (a : Exp) : Prop := Small a ∧ ∃ j, wt a = pole j

def tuple (x y z a b p : ℕ) : Exp :=
  Finsupp.equivFunOnFinite.symm ![x,y,z,a,b,p]

theorem tuple_eq (a : Exp) : tuple (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = a := by
  ext i
  fin_cases i <;> simp [tuple]

def Tail (a b p : ℕ) : Prop :=
  a ≤ 4 ∧ b ≤ 4 ∧ p ≤ 4 ∧ (a+b)%2 = 1 ∧ p%2 = 0

theorem tuple_vertex (x y z a b p : ℕ) :
    Vertex (tuple x y z a b p) ↔
      x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4 ∧ Tail a b p ∧ (x+y+z+a+b+p)%6 = 0 := by
  simp [Vertex, OddFrame.Small, cap, wt, tuple, pole, Fin.forall_fin_succ,
    Tail]
  rw [← Nat.cast_add (R := ZMod 2), ← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast,
    ZMod.val_one, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨_, ⟨j, hj⟩, _⟩
    omega
  · intro h
    refine ⟨by omega, ⟨(x+y+z+a+b+p) / 6, ?_⟩, by omega⟩
    omega

def Along (P : Exp → Prop) : Prop :=
  ∀ x y, Vertex x → Vertex y → ∀ e : Base, x + direction e = y → (P x ↔ P y)

def residue (a b p : ℕ) : ℕ := (18 - (a+b+p)) % 6

def Fit (r x y z : ℕ) : Prop := x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4 ∧ x+y+z = r

theorem residue_lt (a b p : ℕ) : residue a b p ≤ 5 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem layers {x y z a b p : ℕ} :
    Vertex (tuple x y z a b p) ↔ Tail a b p ∧
      (Fit (residue a b p) x y z ∨ Fit (residue a b p + 6) x y z) := by
  rw [tuple_vertex]
  unfold Fit residue Tail
  omega

theorem fill {x y z n : ℕ} (hx : x ≤ 4) (hy : y ≤ 4) (hz : z ≤ 4)
    (lo : x+y+z ≤ n) (hi : n ≤ 12) :
    ∃ X Y Z, Fit n X Y Z ∧ x ≤ X ∧ y ≤ Y ∧ z ≤ Z := by
  let X := min 4 (n-y-z)
  let Y := min 4 (n-X-z)
  let Z := n-X-Y
  refine ⟨X, Y, Z, ?_⟩
  dsimp [Fit, Z, Y, X]
  omega

theorem take {x y z n : ℕ} (hx : x ≤ 4) (hy : y ≤ 4) (hz : z ≤ 4) (hn : n ≤ x+y+z) :
    ∃ X Y Z, Fit n X Y Z ∧ X ≤ x ∧ Y ≤ y ∧ Z ≤ z := by
  let X := min x n
  let Y := min y (n-X)
  let Z := n-X-Y
  refine ⟨X, Y, Z, ?_⟩
  dsimp [Fit, Z, Y, X]
  omega

variable {P : Exp → Prop} {a b p x y z X Y Z : ℕ}

theorem above (h : Along P) (ht : Tail a b p) (hl : Fit (residue a b p) x y z)
    (hu : Fit (residue a b p + 6) X Y Z) (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) :
    P (tuple x y z a b p) ↔ P (tuple X Y Z a b p) := by
  let δ := Finsupp.equivFunOnFinite.symm ![X-x, Y-y, Z-z]
  have hd : δ 0 + δ 1 + δ 2 = 6 := by
    simp [δ]
    unfold Fit at hl hu
    omega
  apply h _ _ (layers.mpr ⟨ht, Or.inl hl⟩) (layers.mpr ⟨ht, Or.inr hu⟩) (.inl ⟨δ, hd⟩)
  ext i
  fin_cases i <;> simp [tuple, direction, δ] <;> omega

theorem lower (h : Along P) (ht : Tail a b p) (hl : Fit (residue a b p) x y z)
    (hl' : Fit (residue a b p) X Y Z) :
    P (tuple x y z a b p) ↔ P (tuple X Y Z a b p) := by
  have hr := residue_lt a b p
  have hf : ∃ A B C, Fit (residue a b p + 6) A B C ∧
      max x X ≤ A ∧ max y Y ≤ B ∧ max z Z ≤ C := by
    unfold Fit at hl hl'
    apply fill <;> omega
  obtain ⟨A, B, C, hu, hx, hy, hz⟩ := hf
  exact (above h ht hl hu (le_max_left _ _ |>.trans hx)
      (le_max_left _ _ |>.trans hy) (le_max_left _ _ |>.trans hz)).trans
    (above h ht hl' hu (le_max_right _ _ |>.trans hx)
      (le_max_right _ _ |>.trans hy) (le_max_right _ _ |>.trans hz)).symm

def core (P : Exp → Prop) (a b p : ℕ) : Prop :=
  P (tuple (min 4 (residue a b p)) (residue a b p - 4) 0 a b p)

theorem canonical (a b p : ℕ) :
    Fit (residue a b p) (min 4 (residue a b p)) (residue a b p - 4) 0 := by
  have := residue_lt a b p
  unfold Fit
  omega

theorem fibre (h : Along P) (hv : Vertex (tuple x y z a b p)) :
    P (tuple x y z a b p) ↔ core P a b p := by
  obtain ⟨ht, hl | hu⟩ := layers.mp hv
  · exact lower h ht hl (canonical a b p)
  have hc : ∃ X Y Z, Fit (residue a b p) X Y Z ∧ X ≤ x ∧ Y ≤ y ∧ Z ≤ z := by
    unfold Fit at hu
    apply take <;> omega
  obtain ⟨X, Y, Z, hl, hx, hy, hz⟩ := hc
  exact (above h ht hl hu hx hy hz).symm.trans (lower h ht hl (canonical a b p))

variable {c d q : ℕ}

/-- A direction between two admissible triples connects their entire fibres. -/
theorem link (h : Along P) (hv : Vertex (tuple x y z a b p))
    (hu : OddFrame.Small (tuple X Y Z c d q)) (e : Base)
    (he : tuple x y z a b p + direction e = tuple X Y Z c d q) :
    core P a b p ↔ core P c d q := by
  obtain ⟨j, hj⟩ := hv.2
  have hw : Vertex (tuple X Y Z c d q) := by
    refine ⟨hu, j+1, ?_⟩
    rw [← he, wt_add, direction_degree, hj, pole_step]
  exact (fibre h hv).symm.trans ((h _ _ hv hw e he).trans (fibre h hw))

theorem second (h : Along P) (ht : Tail a b p) (ht' : Tail c d p)
    (ha : a ≤ c) (hb : b ≤ d) : core P a b p ↔ core P c d p := by
  by_cases he : a+b = c+d
  · obtain rfl : a = c := by omega
    obtain rfl : b = d := by omega
    rfl
  let u := 6 - ((c+d) - (a+b))
  let δ := Finsupp.equivFunOnFinite.symm ![c-a, d-b, u]
  have hd : δ 0 + δ 1 + δ 2 = 6 ∧ δ 2 % 2 = 0 := by
    simp [δ, u]
    unfold Tail at ht ht'
    omega
  have hv := layers.mpr ⟨ht, Or.inl (canonical a b p)⟩
  refine link h hv (X := min 4 (residue a b p)) (Y := residue a b p - 4)
    (Z := u) ?_ (.inr (.inl ⟨δ, hd⟩)) ?_
  · have hr := residue_lt a b p
    unfold Tail at ht ht'
    intro i
    fin_cases i <;> simp [tuple, cap, u] <;> omega
  ext i
  fin_cases i <;> simp [tuple, direction, δ] <;> omega

theorem last (h : Along P) (ht : Tail a b p) (hp : p+2 ≤ 4) :
    core P a b p ↔ core P a b (p+2) := by
  have hr := residue_lt a b p
  let y := min 4 (residue a b p)
  let z := residue a b p - 4
  have hf : Fit (residue a b p) 0 y z := by dsimp [Fit, y, z]; omega
  have hv := layers.mpr ⟨ht, Or.inl hf⟩
  refine link h hv (X := 4) (Y := y) (Z := z) ?_ (.inr (.inr ())) ?_
  · unfold Tail at ht
    unfold Fit at hf
    intro i
    fin_cases i <;> simp [tuple, cap] <;> omega
  ext i
  fin_cases i <;> simp [tuple, direction]

theorem reach (h : Along P) (ht : Tail a b p) : core P a b p ↔ core P 1 0 0 := by
  have h₁ : Tail 1 0 p := by unfold Tail at *; omega
  have h₂ : Tail 0 1 p := by unfold Tail at *; omega
  have h₃ : Tail 1 2 p := by unfold Tail at *; omega
  apply Iff.trans (b := core P 1 0 p)
  · by_cases ha : 1 ≤ a
    · exact (second h h₁ ht ha (Nat.zero_le _)).symm
    have hb : 1 ≤ b := by unfold Tail at *; omega
    exact (second h h₂ ht (Nat.zero_le _) hb).symm.trans
      ((second h h₂ h₃ (by decide) (by decide)).trans
        (second h h₁ h₃ (by decide) (by decide)).symm)
  have h₀ : Tail 1 0 0 := by unfold Tail; decide
  have h4 : Tail 1 0 2 := by unfold Tail; decide
  have hp : p = 0 ∨ p = 2 ∨ p = 4 := by unfold Tail at ht; omega
  rcases hp with rfl | rfl | rfl
  · rfl
  · exact (last h h₀ (by decide)).symm
  · exact ((last h h₀ (by decide)).trans (last h h4 (by decide))).symm

theorem connected (P : Exp → Prop) (h : Along P) {u v : Exp} (hu : Vertex u) (hv : Vertex v) :
    P u ↔ P v := by
  have all (t : Exp) (ht : Vertex t) : P t ↔ core P 1 0 0 := by
    rw [← tuple_eq t] at ht ⊢
    exact (fibre h ht).trans (reach h (layers.mp ht).1)
  exact (all _ hu).trans (all _ hv).symm

/-- Base-five numbering keeps all translations order-preserving. -/
def code (a : Exp) : ℕ := a 0 + 5 * a 1 + 25 * a 2 + 125 * a 3 + 625 * a 4 + 3125 * a 5

theorem code_add (a e : Exp) : code (a + e) = code a + code e := by
  simp only [code, Finsupp.add_apply]
  omega

theorem bounded {a : Exp} (ha : Vertex a) (i : Fin 6) : a i < cap i :=
  ha.1 i

theorem code_inj {a b : Exp} (ha : Vertex a) (hb : Vertex b) (he : code a = code b) : a = b := by
  have ht (i : Fin 6) := And.intro (bounded ha i) (bounded hb i)
  have := ht 0
  have := ht 1
  have := ht 2
  have := ht 3
  have := ht 4
  have := ht 5
  simp [cap] at *
  unfold code at he
  ext i
  fin_cases i <;> dsimp <;> omega

end
end Power.Graph
