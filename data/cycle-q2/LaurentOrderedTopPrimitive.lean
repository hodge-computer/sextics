import Proposal.GeometricHodgeTwistCech
import Proposal.OrderedFourCocycleDetermination

/-!
# Actual ordered Laurent top cocycles and their four-face coefficient

CHECKED: Lean 4.36.0 elaboration and independent leanchecker replay passed.
This is a development check, separate from protected proposal acceptance.

The degree-three primitive removes every monomial with a nonnegative
coordinate by the original prepend-a-vertex contraction. The remainder
has all four exponents negative, so its support condition forces repeated
vertex tuples to vanish. The genuine five-term cocycle relation determines
this remainder by its value on (0,1,2,3). Thus a zero native top coefficient
has an actual finite Laurent primitive on all ordered triples.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2LaurentOrderedTopPrimitive

open CycleQ2HodgeTwistCech

variable {A : Type*} [AddCommGroup A] {t : ℤ}

attribute [local instance] Classical.propDecidable

/-- The original five-term Čech cocycle identity, after retaining every
Laurent coefficient in the common normal-form module. -/
def ClosedThree (c : C3 A t) : Prop := ∀ a b d e f : Vertex,
  (c b d e f).val - (c a d e f).val + (c a b e f).val -
    (c a b d f).val + (c a b d e).val = 0

def topValue (c : C3 A t) : Top A t :=
  restrict (Finset.subset_univ _) (c 0 1 2 3)

private def nonnegativeVertex (e : Exp) : Vertex :=
  if h : ∃ i, 0 ≤ e i then Classical.choose h else 0

private theorem nonnegativeVertex_nonneg (e : Exp) (h : ¬AllNegative e) :
    0 ≤ e (nonnegativeVertex e) := by
  have he : ∃ i, 0 ≤ e i := by
    simpa only [AllNegative, not_forall, not_lt] using h
  simpa only [nonnegativeVertex, dite_eq_left he] using Classical.choose_spec he

private def splitNonnegative (v : Vertex → NormalForm A) : NormalForm A := fun j =>
  ∑ a : Vertex, (v a j).filter (fun e => ¬AllNegative e ∧ nonnegativeVertex e = a)

private theorem splitNonnegative_coeff (v : Vertex → NormalForm A) (j : Fin 3) (e : Exp) :
    splitNonnegative v j e = if AllNegative e then 0 else v (nonnegativeVertex e) j e := by
  classical
  by_cases he : AllNegative e
  · simp [splitNonnegative, Finsupp.finsetSum_apply, he]
  · simp [splitNonnegative, Finsupp.finsetSum_apply, Finsupp.filter_apply, he, eq_comm]

/-- A concrete finite Laurent two-cochain on the original ordered triples. -/
def contractThree (c : C3 A t) : C2 A t := fun a b d => by
  refine ⟨splitNonnegative (fun v => (c v a b d).val), ?_⟩
  intro j e hn
  rw [splitNonnegative_coeff]
  split_ifs with he
  · rfl
  · apply (c (nonnegativeVertex e) a b d).property j e
    intro hp
    apply hn
    refine ⟨hp.1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp (hp.2 i hi) with hvi | hm
    · have hv := nonnegativeVertex_nonneg e he
      rw [← hvi] at hv
      exact False.elim ((not_lt_of_ge hv) hi)
    · exact hm

/-- The contraction removes precisely the part with at least one
nonnegative exponent. The sign is the original ordered d² sign. -/
theorem d2_contractThree_coeff (c : C3 A t) (hc : ClosedThree c)
    (a b d f : Vertex) (j : Fin 3) (e : Exp) :
    (d2 (contractThree c) a b d f).val j e =
      if AllNegative e then 0 else (c a b d f).val j e := by
  change splitNonnegative (fun v => (c v b d f).val) j e -
    splitNonnegative (fun v => (c v a d f).val) j e +
    splitNonnegative (fun v => (c v a b f).val) j e -
    splitNonnegative (fun v => (c v a b d).val) j e = _
  rw [splitNonnegative_coeff, splitNonnegative_coeff,
    splitNonnegative_coeff, splitNonnegative_coeff]
  by_cases he : AllNegative e
  · simp only [ite_eq_left he, sub_self, add_zero]
  · simp only [ite_eq_right he]
    have h := congrArg (fun v : NormalForm A => v j e)
      (hc (nonnegativeVertex e) a b d f)
    change (c a b d f).val j e - (c (nonnegativeVertex e) b d f).val j e +
      (c (nonnegativeVertex e) a d f).val j e -
      (c (nonnegativeVertex e) a b f).val j e +
      (c (nonnegativeVertex e) a b d).val j e = 0 at h
    abel_nf at h ⊢
    grind

private theorem tuple_injective_of_allowed (a b c d : Vertex) (e : Exp)
    (he : AllNegative e) (hp : ∀ i, e i < 0 → i ∈ ({a,b,c,d} : Finset Vertex)) :
    Function.Injective ![a,b,c,d] := by
  have hs : Function.Surjective ![a,b,c,d] := by
    intro i
    have h := hp i (he i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  exact ((Fintype.bijective_iff_surjective_and_card ![a,b,c,d]).mpr ⟨hs,rfl⟩).1

private theorem negative_coefficient_degenerate (c : C3 A t)
    (a b d f : Vertex) (h : ¬Function.Injective ![a,b,d,f])
    (j : Fin 3) (e : Exp) (he : AllNegative e) : (c a b d f).val j e = 0 :=
  (c a b d f).property j e (fun hp => h (tuple_injective_of_allowed a b d f e he hp.2))

/-- Vanishing of the increasing top coefficient forces every
all-negative coefficient of a closed ordered three-cochain to vanish. -/
theorem negative_coefficients_zero (c : C3 A t) (hc : ClosedThree c)
    (hz : negativePart (topValue c) = 0) (j : Fin 3) (e : Exp) (he : AllNegative e) :
    ∀ a b d f : Vertex, (c a b d f).val j e = 0 := by
  let v : Vertex → Vertex → Vertex → Vertex → A := fun a b d f => (c a b d f).val j e
  have hv : ∀ a b d f g, v b d f g - v a d f g + v a b f g - v a b d g + v a b d f = 0 := by
    intro a b d f g
    exact congrArg (fun p : NormalForm A => p j e) (hc a b d f g)
  have hd : ∀ a b d f, ¬Function.Injective ![a,b,d,f] → v a b d f = 0 := by
    intro a b d f h
    exact negative_coefficient_degenerate c a b d f h j e he
  have hb : v 0 1 2 3 = 0 := by
    have h := congrArg (fun p : Top A t => p.val j e) hz
    simpa [negativePart, Finsupp.filter_apply, he, topValue, restrict, v] using h
  exact CycleQ2OrderedFourCocycleDetermination.zero_of_closed_degenerate v hv hd hb

/-- This is an actual primitive in the full ordered complex, including
all repeated indices; it is not an assumed comparison with derived H³. -/
theorem three_primitive_of_negative_top_zero (c : C3 A t) (hc : ClosedThree c)
    (hz : negativePart (topValue c) = 0) : d2 (contractThree c) = c := by
  funext a b d f
  apply Subtype.ext
  funext j
  apply Finsupp.ext
  intro e
  rw [d2_contractThree_coeff c hc]
  by_cases he : AllNegative e
  · rw [ite_eq_left he]
    exact (negative_coefficients_zero c hc hz j e he a b d f).symm
  · rw [ite_eq_right he]

private theorem triple_negative_coefficient (a b c : Vertex)
    (p : sections A t {a,b,c}) (j : Fin 3) (e : Exp) (he : AllNegative e) : p.val j e = 0 := by
  apply p.property j e
  intro hp
  have hsub : Finset.univ ⊆ ({a,b,c} : Finset Vertex) := fun i _ => hp.2 i (he i)
  have hc := Finset.card_le_card hsub
  have h1 := Finset.card_insert_le a ({b,c} : Finset Vertex)
  have h2 := Finset.card_insert_le b ({c} : Finset Vertex)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc h1 h2
  omega

/-- Evaluation of an actual ordered boundary has zero all-negative top
part. This is the exact well-definedness needed for the native quotient. -/
theorem negative_top_d2 (b : C2 A t) : negativePart (topValue (d2 b)) = 0 := by
  classical
  apply Subtype.ext
  funext j
  apply Finsupp.ext
  intro e
  by_cases he : AllNegative e
  · change (if AllNegative e then (topValue (d2 b)).val j e else 0) = 0
    rw [ite_eq_left he]
    change (b 1 2 3).val j e - (b 0 2 3).val j e +
      (b 0 1 3).val j e - (b 0 1 2).val j e = 0
    rw [triple_negative_coefficient 1 2 3 (b 1 2 3) j e he,
      triple_negative_coefficient 0 2 3 (b 0 2 3) j e he,
      triple_negative_coefficient 0 1 3 (b 0 1 3) j e he,
      triple_negative_coefficient 0 1 2 (b 0 1 2) j e he]
    abel
  · change (if AllNegative e then (topValue (d2 b)).val j e else 0) = 0
    rw [ite_eq_right he]

end CycleQ2LaurentOrderedTopPrimitive

#print axioms CycleQ2LaurentOrderedTopPrimitive.three_primitive_of_negative_top_zero
#print axioms CycleQ2LaurentOrderedTopPrimitive.negative_top_d2
