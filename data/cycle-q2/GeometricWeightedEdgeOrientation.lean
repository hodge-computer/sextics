import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Compatible orientations of the three normal-pair residues -/

namespace CycleQ2WeightedEdgeOrientation

abbrev I := Fin 5

def signed {M : Type*} [Neg M] (odd : Bool) (x : M) : M :=
  if odd then -x else x

private theorem signed_xor {M : Type*} [AddCommGroup M] (a b : Bool) (x : M) :
    signed (a ^^ b) x = signed a (signed b x) := by
  cases a <;> cases b <;> simp [signed]

private theorem neg_signed_not {M : Type*} [AddCommGroup M] (a : Bool) (x : M) :
    - signed (!a) x = signed a x := by
  cases a <;> simp [signed]

/-- Sort three labels while retaining the parity of the reordering. -/
private def sortTriple (a b c : I) : Bool × (Fin 3 → I) :=
  if a < b then
    if b < c then (false, ![a,b,c])
    else if a < c then (true, ![a,c,b]) else (false, ![c,a,b])
  else
    if a < c then (true, ![b,a,c])
    else if b < c then (false, ![b,c,a]) else (true, ![c,b,a])

private def applyTriple {M : Type*} (H : I → I → I → M) (v : Fin 3 → I) : M :=
  H (v 0) (v 1) (v 2)

private theorem sortTriple_spec {M : Type*} [AddCommGroup M] (H : I → I → I → M)
    (s₁ : ∀ a b c, H a b c = -H b a c) (s₂ : ∀ a b c, H a b c = -H a c b) (a b c : I) :
    H a b c = signed (sortTriple a b c).1 (applyTriple H (sortTriple a b c).2) := by
  unfold sortTriple
  split
  · split
    · rfl
    · split
      · exact s₂ _ _ _
      · change H a b c = H c a b
        rw [s₂ a b c, s₁ a c b, neg_neg]
  · split
    · exact s₁ _ _ _
    · split
      · change H a b c = H b c a
        rw [s₁ a b c, s₂ b a c, neg_neg]
      · change H a b c = -H c b a
        rw [s₁ a b c, s₂ b a c, s₁ b c a, neg_neg]

/-- The complement of the two normals, in ascending order. -/
def complement (a b : I) : Fin 3 → I :=
  fun i => (((List.finRange 5).erase a).erase b).getD i.val 0

/-- Parity of the two oriented deletions from the five-coordinate volume. -/
def edgeOdd (a b : I) : Bool :=
  (a.val + b.val + (if a < b then 1 else 0)) % 2 == 1

def edge {M : Type*} [AddCommGroup M] (H : I → I → I → M) (a b : I) : M :=
  if a = b then 0 else signed (edgeOdd a b) (applyTriple H (complement a b))

@[simp] theorem edge_self {M : Type*} [AddCommGroup M] (H : I → I → I → M) (i : I) :
    edge H i i = 0 := by simp [edge]

@[simp] theorem map_edge {M N : Type*} [AddCommGroup M] [AddCommGroup N] (g : M →+ N)
    (H : I → I → I → M) (i j : I) :
    g (edge H i j) = edge (fun a b c => g (H a b c)) i j := by
  by_cases h : i = j
  · subst j; simp
  · cases hs : edgeOdd i j <;> simp [edge, h, hs, signed, applyTriple]

private theorem reverse_table : ∀ i j : I, i ≠ j →
    edgeOdd j i = !(edgeOdd i j) ∧ complement j i = complement i j := by decide

theorem edge_swap {M : Type*} [AddCommGroup M] (H : I → I → I → M) (i j : I) :
    edge H i j = -edge H j i := by
  by_cases h : i = j
  · subst j; simp
  obtain ⟨hs,hc⟩ := reverse_table i j h
  simp only [edge, ite_eq_right h, ite_eq_right (Ne.symm h), hs, hc, neg_signed_not]

private def order (i j k : I) : Fin 5 → I :=
  let rest := (((List.finRange 5).erase i).erase j).erase k
  ![i,j,k,rest.getD 0 0,rest.getD 1 0]

private def triangleOdd (i j k : I) :=
  edgeOdd j k ^^ (sortTriple i (order i j k 3) (order i j k 4)).1

private def edgeData (i j : I) : Bool × (Fin 3 → I) := (edgeOdd i j, complement i j)

private theorem table : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    let e := order i j k
    let a := triangleOdd i j k
    let x := sortTriple i (e 3) (e 4)
    let y := sortTriple j (e 3) (e 4)
    let z := sortTriple k (e 3) (e 4)
    Function.Bijective e ∧
    edgeData j k = (a ^^ x.1, x.2) ∧
    edgeData i k = (!(a ^^ y.1), y.2) ∧
    edgeData i j = (a ^^ z.1, z.2) := by decide

/-- The three displayed gradient indices followed by their increasing complement. -/
def tripleOrder (i j k : I) : Fin 5 → I := order i j k

/-- The common parity of the three oriented edges in the ordered gradient coordinates. -/
def tripleOdd (i j k : I) : Bool :=
  let inversions := (if j < i then 1 else 0) + (if k < i then 1 else 0) + (if k < j then 1 else 0)
  (i.val + j.val + k.val + inversions) % 2 == 0

private theorem tripleOdd_spec : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    tripleOdd i j k = triangleOdd i j k := by decide

/-- In the same order and parity used by the coordinate triple one-form, the
three oriented edges are Euler contractions with their respective remaining normals. -/
theorem triangle_on_order {M : Type*} [AddCommGroup M] (H : I → I → I → M)
    (s₁ : ∀ a b c, H a b c = -H b a c) (s₂ : ∀ a b c, H a b c = -H a c b)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let e := tripleOrder i j k
    let a := tripleOdd i j k
    Function.Bijective e ∧
    edge H j k = signed a (H i (e 3) (e 4)) ∧
    -edge H i k = signed a (H j (e 3) (e 4)) ∧
    edge H i j = signed a (H k (e 3) (e 4)) := by
  dsimp only [tripleOrder]
  rw [tripleOdd_spec i j k hij hik hjk]
  obtain ⟨he,h₀,h₁,h₂⟩ := table i j k hij hik hjk
  refine ⟨he, ?_, ?_, ?_⟩
  all_goals unfold edge
  · simp only [ite_eq_right hjk]
    simp only [edgeData, Prod.mk.injEq] at h₀
    rw [h₀.1, h₀.2, signed_xor]
    exact congrArg (signed _) (sortTriple_spec H s₁ s₂ i _ _).symm
  · simp only [ite_eq_right hik]
    simp only [edgeData, Prod.mk.injEq] at h₁
    rw [h₁.1, h₁.2, neg_signed_not, signed_xor]
    exact congrArg (signed _) (sortTriple_spec H s₁ s₂ j _ _).symm
  · simp only [ite_eq_right hij]
    simp only [edgeData, Prod.mk.injEq] at h₂
    rw [h₂.1, h₂.2, signed_xor]
    exact congrArg (signed _) (sortTriple_spec H s₁ s₂ k _ _).symm

/-- All three oriented edges of a triangle use the same overall sign after ordering
the five coordinates as the three given normals followed by their complement. -/
theorem triangle {M : Type*} [AddCommGroup M] (H : I → I → I → M)
    (s₁ : ∀ a b c, H a b c = -H b a c) (s₂ : ∀ a b c, H a b c = -H a c b)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ (e : Fin 5 ≃ I) (a : Bool), e 0 = i ∧ e 1 = j ∧ e 2 = k ∧
      edge H j k = signed a (H i (e 3) (e 4)) ∧
      -edge H i k = signed a (H j (e 3) (e 4)) ∧
      edge H i j = signed a (H k (e 3) (e 4)) := by
  obtain ⟨he,h₀,h₁,h₂⟩ := triangle_on_order H s₁ s₂ i j k hij hik hjk
  exact ⟨Equiv.ofBijective _ he, tripleOdd i j k, rfl, rfl, rfl, h₀, h₁, h₂⟩

end CycleQ2WeightedEdgeOrientation

#print axioms CycleQ2WeightedEdgeOrientation.triangle

#print axioms CycleQ2WeightedEdgeOrientation.triangle_on_order
