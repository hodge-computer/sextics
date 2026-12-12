import Mathlib.Tactic
import Proposal.GeometricHodgeTwistCech
import Proposal.NativeModuleCech
import Proposal.NativeTwistCoordinatesLinear
import Proposal.NativeStructureTraceLinear

/-!
# Detection of top Čech cohomology by ordered Laurent coefficients

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## A normalized ordered four-vertex top cocycle is determined by one value

This finite calculation retains all ordered tuples. The five-term cocycle
identity and vanishing on tuples with repeated vertices imply that the
value on (0,1,2,3) determines the entire cocycle. It will be applied only
after the actual Laurent support condition proves degeneracy vanishing.
-/

noncomputable section

namespace CycleQ2OrderedFourCocycleDetermination

variable {A : Type*} [AddCommGroup A]

/-- The genuine ordered cocycle relation, with signs +,-,+,-,+, controls
all 24 nondegenerate orderings. -/
theorem zero_of_closed_degenerate
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → A)
    (hc : ∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0)
    (hd : ∀ a b c d, ¬Function.Injective ![a,b,c,d] → f a b c d = 0)
    (hbase : f 0 1 2 3 = 0) : ∀ a b c d, f a b c d = 0 := by
  have h01 (a b c : Fin 4) : f a a b c = 0 := by
    apply hd
    intro hinj
    have he : (0 : Fin 4) = 1 := hinj (show ![a,a,b,c] 0 = ![a,a,b,c] 1 from rfl)
    exact (by decide : (0 : Fin 4) ≠ 1) he
  have h02 (a b c : Fin 4) : f a b a c = 0 := by
    apply hd
    intro hinj
    have he : (0 : Fin 4) = 2 := hinj (show ![a,b,a,c] 0 = ![a,b,a,c] 2 from rfl)
    exact (by decide : (0 : Fin 4) ≠ 2) he
  have h03 (a b c : Fin 4) : f a b c a = 0 := by
    apply hd
    intro hinj
    have he : (0 : Fin 4) = 3 := hinj (show ![a,b,c,a] 0 = ![a,b,c,a] 3 from rfl)
    exact (by decide : (0 : Fin 4) ≠ 3) he
  have h12 (a b c : Fin 4) : f a b b c = 0 := by
    apply hd
    intro hinj
    have he : (1 : Fin 4) = 2 := hinj (show ![a,b,b,c] 1 = ![a,b,b,c] 2 from rfl)
    exact (by decide : (1 : Fin 4) ≠ 2) he
  have h13 (a b c : Fin 4) : f a b c b = 0 := by
    apply hd
    intro hinj
    have he : (1 : Fin 4) = 3 := hinj (show ![a,b,c,b] 1 = ![a,b,c,b] 3 from rfl)
    exact (by decide : (1 : Fin 4) ≠ 3) he
  have h23 (a b c : Fin 4) : f a b c c = 0 := by
    apply hd
    intro hinj
    have he : (2 : Fin 4) = 3 := hinj (show ![a,b,c,c] 2 = ![a,b,c,c] 3 from rfl)
    exact (by decide : (2 : Fin 4) ≠ 3) he
  have swapFirst (a b c d : Fin 4) : f b a c d = -f a b c d := by
    have he := hc a b a c d
    rw [h01, h02, h02] at he
    simp only [sub_zero, add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  have swapMiddle (a b c d : Fin 4) : f a c b d = -f a b c d := by
    have he := hc a b c b d
    rw [h02, h12, h13] at he
    apply eq_neg_of_add_eq_zero_left
    apply neg_eq_zero.mp
    simpa only [zero_sub, add_zero, zero_add, sub_eq_add_neg, neg_add] using he
  have swapLast (a b c d : Fin 4) : f a b d c = -f a b c d := by
    have he := hc a b c d c
    rw [h13, h13, h23] at he
    simp only [sub_zero, zero_add] at he
    exact eq_neg_of_add_eq_zero_left he
  have z0123 : f 0 1 2 3 = 0 := hbase
  have z1023 : f 1 0 2 3 = 0 := by
    rw [swapFirst 0 1 2 3, z0123, neg_zero]
  have z0213 : f 0 2 1 3 = 0 := by
    rw [swapMiddle 0 1 2 3, z0123, neg_zero]
  have z0132 : f 0 1 3 2 = 0 := by
    rw [swapLast 0 1 2 3, z0123, neg_zero]
  have z1203 : f 1 2 0 3 = 0 := by
    rw [swapMiddle 1 0 2 3, z1023, neg_zero]
  have z1032 : f 1 0 3 2 = 0 := by
    rw [swapLast 1 0 2 3, z1023, neg_zero]
  have z2013 : f 2 0 1 3 = 0 := by
    rw [swapFirst 0 2 1 3, z0213, neg_zero]
  have z0231 : f 0 2 3 1 = 0 := by
    rw [swapLast 0 2 1 3, z0213, neg_zero]
  have z0312 : f 0 3 1 2 = 0 := by
    rw [swapMiddle 0 1 3 2, z0132, neg_zero]
  have z2103 : f 2 1 0 3 = 0 := by
    rw [swapFirst 1 2 0 3, z1203, neg_zero]
  have z1230 : f 1 2 3 0 = 0 := by
    rw [swapLast 1 2 0 3, z1203, neg_zero]
  have z1302 : f 1 3 0 2 = 0 := by
    rw [swapMiddle 1 0 3 2, z1032, neg_zero]
  have z2031 : f 2 0 3 1 = 0 := by
    rw [swapLast 2 0 1 3, z2013, neg_zero]
  have z0321 : f 0 3 2 1 = 0 := by
    rw [swapMiddle 0 2 3 1, z0231, neg_zero]
  have z3012 : f 3 0 1 2 = 0 := by
    rw [swapFirst 0 3 1 2, z0312, neg_zero]
  have z2130 : f 2 1 3 0 = 0 := by
    rw [swapLast 2 1 0 3, z2103, neg_zero]
  have z1320 : f 1 3 2 0 = 0 := by
    rw [swapMiddle 1 2 3 0, z1230, neg_zero]
  have z3102 : f 3 1 0 2 = 0 := by
    rw [swapFirst 1 3 0 2, z1302, neg_zero]
  have z2301 : f 2 3 0 1 = 0 := by
    rw [swapMiddle 2 0 3 1, z2031, neg_zero]
  have z3021 : f 3 0 2 1 = 0 := by
    rw [swapFirst 0 3 2 1, z0321, neg_zero]
  have z2310 : f 2 3 1 0 = 0 := by
    rw [swapMiddle 2 1 3 0, z2130, neg_zero]
  have z3120 : f 3 1 2 0 = 0 := by
    rw [swapFirst 1 3 2 0, z1320, neg_zero]
  have z3201 : f 3 2 0 1 = 0 := by
    rw [swapFirst 2 3 0 1, z2301, neg_zero]
  have z3210 : f 3 2 1 0 = 0 := by
    rw [swapFirst 2 3 1 0, z2310, neg_zero]
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact h01 _ _ _
    | exact h02 _ _ _
    | exact h03 _ _ _
    | exact h12 _ _ _
    | exact h13 _ _ _
    | exact h23 _ _ _
    | exact z0123
    | exact z1023
    | exact z0213
    | exact z0132
    | exact z1203
    | exact z1032
    | exact z2013
    | exact z0231
    | exact z0312
    | exact z2103
    | exact z1230
    | exact z1302
    | exact z2031
    | exact z0321
    | exact z3012
    | exact z2130
    | exact z1320
    | exact z3102
    | exact z2301
    | exact z3021
    | exact z2310
    | exact z3120
    | exact z3201
    | exact z3210

end CycleQ2OrderedFourCocycleDetermination

end

/-!
## Actual ordered Laurent top cocycles and their four-face coefficient

The degree-three primitive removes every monomial with a nonnegative
coordinate by the original prepend-a-vertex contraction. The remainder
has all four exponents negative, so its support condition forces repeated
vertex tuples to vanish. The genuine five-term cocycle relation determines
this remainder by its value on (0,1,2,3). Thus a zero native top coefficient
has an actual finite Laurent primitive on all ordered triples.
-/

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

end

/-!
## The actual full ordered top twist row maps injectively to the native quotient

The common Laurent chart reads every original ordered tuple section.
The explicit Laurent degree-three primitive is lifted through the original
face-coordinate equivalences. All repeated tuple indices are retained.
The evaluation on (0,1,2,3) then descends to an injective K-linear map from
actual ordered H³ to the original four-face top quotient. This is a direct
cochain comparison; no additive Ext identification is an assumption.
-/

noncomputable section

namespace CycleQ2NativeOrderedTopComparison

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient)
open CycleQ2HodgeTwistTorusChart (chart nativeLaurentSections)
open CycleQ2HodgeTwistCoordinates (read read_res faceCoordinates faceCoordinates_val)
open CycleQ2HodgeTwistCech (Vertex NormalForm sections C2 C3 Top negativePart d2)
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_comp moduleRes_refl)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (k : ℤ)

private theorem tupleOpen_eq_face {q : ℕ} (α : Fin (q + 1) → Vertex) :
    opensInter (coordinateOpen φ) α = (Finset.univ.image α).inf (coordinateOpen φ) := by
  classical
  apply le_antisymm
  · apply Finset.le_inf
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact opensInter_le (coordinateOpen φ) α j
  · apply le_iInf
    intro j
    exact Finset.inf_le (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

private theorem torus_le_tuple {q : ℕ} (α : Fin (q + 1) → Vertex) :
    torus φ ≤ opensInter (coordinateOpen φ) α := le_iInf fun j => torus_le φ (α j)

private def sectionCongr {V W : (threefold φ).Opens} (e : V = W) :
    Γ(twist φ k,V) ≃+ Γ(twist φ k,W) := by
  subst W
  exact AddEquiv.refl _

private theorem sectionCongr_restrict {V W : (threefold φ).Opens} (e : V = W)
    (s : Γ(twist φ k,V)) : sectionCongr φ k e s = moduleRes (twist φ k) e.ge s := by
  subst W
  rw [moduleRes_refl]
  rfl

/-- The original native Laurent-coordinate equivalence on an actual ordered overlap. -/
def tupleCoordinates {q : ℕ} (α : Fin (q + 1) → Vertex) :
    Γ(twist φ k,opensInter (coordinateOpen φ) α) ≃+
      sections K k (Finset.univ.image α) :=
  (sectionCongr φ k (tupleOpen_eq_face φ α)).trans
    (faceCoordinates (nativeLaurentSections φ h k) (Finset.univ.image α)
      ⟨α 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0,rfl⟩⟩)

def tupleRead {q : ℕ} (α : Fin (q + 1) → Vertex) :
    Γ(twist φ k,opensInter (coordinateOpen φ) α) →+ NormalForm K :=
  read (chart φ h k) (torus_le_tuple φ α)

theorem tupleCoordinates_val {q : ℕ} (α : Fin (q + 1) → Vertex)
    (s : Γ(twist φ k,opensInter (coordinateOpen φ) α)) :
    (tupleCoordinates φ h k α s).val = tupleRead φ h k α s := by
  change read (chart φ h k) _ (sectionCongr φ k (tupleOpen_eq_face φ α) s) = _
  rw [sectionCongr_restrict]
  exact read_res (chart φ h k) _ _ s

theorem tupleRead_restrict {q r : ℕ} (α : Fin (q + 1) → Vertex) (β : Fin (r + 1) → Vertex)
    (e : opensInter (coordinateOpen φ) β ≤ opensInter (coordinateOpen φ) α)
    (s : Γ(twist φ k,opensInter (coordinateOpen φ) α)) :
    tupleRead φ h k β (moduleRes (twist φ k) e s) = tupleRead φ h k α s :=
  read_res (chart φ h k) _ e s

private theorem read_cochain_congr {q : ℕ} (c : moduleCochains φ (twist φ k) q)
    {α β : Fin (q + 1) → Vertex} (e : α = β) :
    tupleRead φ h k α (c α) = tupleRead φ h k β (c β) := by
  subst β
  rfl

/-- The published ordered Čech differential reads as its exact alternating
sum of unchanged Laurent normal forms. -/
theorem tupleRead_differential (q : ℕ) (c : moduleCochains φ (twist φ k) q)
    (α : Fin (q + 2) → Vertex) :
    tupleRead φ h k α (moduleDiff φ (twist φ k) q c α) =
      ∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        tupleRead φ h k (α ∘ j.succAbove) (c (α ∘ j.succAbove)) := by
  change (α : Fin (q + 1) → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  change tupleRead φ h k α
      (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        moduleRes (twist φ k) (opensInter_le_face (coordinateOpen φ) α j)
          (c (α ∘ j.succAbove))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, tupleRead_restrict]

/-- The original degree-zero ordered cochain in the individual chart
Laurent coordinates, for an arbitrary integral twist. -/
def coordinates0 (c : moduleCochains φ (twist φ k) 0) :
    CycleQ2HodgeTwistCech.C0 K k := fun i =>
  ⟨tupleRead φ h k (fun _ : Fin 1 => i) (c (fun _ => i)), by
    change (α : Fin 1 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
    have hp := (tupleCoordinates φ h k (fun _ : Fin 1 => i) (c (fun _ => i))).property
    rw [tupleCoordinates_val] at hp
    simpa using hp⟩

theorem coordinates0_equal (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) (i j : Vertex) :
    (coordinates0 φ h k c i).val = (coordinates0 φ h k c j).val := by
  change (α : Fin 1 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  let α : Fin 2 → Vertex := ![i,j]
  have hz := congrArg (fun v : moduleCochains φ (twist φ k) 1 =>
    tupleRead φ h k α (v α)) hc
  change tupleRead φ h k α (moduleDiff φ (twist φ k) 0 c α) = tupleRead φ h k α 0 at hz
  have hz := (tupleRead_differential φ h k 0 c α).symm.trans
    (hz.trans (tupleRead φ h k α).map_zero)
  rw [Fin.sum_univ_two] at hz
  have face (a : Fin 2) (b : Vertex) (he : α ∘ a.succAbove = fun _ : Fin 1 => b) :
      tupleRead φ h k (α ∘ a.succAbove) (c (α ∘ a.succAbove)) =
        tupleRead φ h k (fun _ : Fin 1 => b) (c (fun _ => b)) :=
    read_cochain_congr φ h k c he
  rw [face 0 j (by funext a; fin_cases a; rfl),
    face 1 i (by funext a; fin_cases a; rfl)] at hz
  change (1 : ℤ) • (coordinates0 φ h k c j).val +
    (-1 : ℤ) • (coordinates0 φ h k c i).val = 0 at hz
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at hz
  exact (sub_eq_zero.mp hz).symm

/-- A closed actual zero-cochain has one common normal form with no poles. -/
def zeroCocycleCoordinates (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) : sections K k ∅ :=
  ⟨(coordinates0 φ h k c 0).val, by
    apply (CycleQ2HodgeTwistGlobal.mem_all_singletons _).mp
    intro i
    rw [coordinates0_equal φ h k c hc 0 i]
    exact (coordinates0 φ h k c i).property⟩

/-- The existing global-section equivalence supplies a section of the
original twist, without changing the ordered zero-cochain. -/
def zeroCocycleGlobal (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) : Γ(twist φ k,⊤) :=
  (CycleQ2HodgeTwistTorusChart.globalSections φ h k).symm
    (zeroCocycleCoordinates φ h k c hc)

theorem zeroCocycleGlobal_restrict (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) (α : Fin 1 → Vertex) :
    moduleRes (twist φ k) (show opensInter (coordinateOpen φ) α ≤ ⊤ from le_top)
      (zeroCocycleGlobal φ h k c hc) = c α := by
  change (α : Fin 1 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  apply (tupleCoordinates φ h k α).injective
  apply Subtype.ext
  rw [tupleCoordinates_val, tupleCoordinates_val]
  change read (chart φ h k) (torus_le_tuple φ α)
    (moduleRes (twist φ k) le_top (zeroCocycleGlobal φ h k c hc)) = _
  refine (read_res (chart φ h k) (torus_le_tuple φ α) le_top
    (zeroCocycleGlobal φ h k c hc)).trans ?_
  have he := congrArg Subtype.val
    ((CycleQ2HodgeTwistTorusChart.globalSections φ h k).apply_symm_apply
      (zeroCocycleCoordinates φ h k c hc))
  change read (chart φ h k) le_top (zeroCocycleGlobal φ h k c hc) =
    (zeroCocycleCoordinates φ h k c hc).val at he
  rw [he]
  have hα : (fun _ : Fin 1 => α 0) = α := by funext a; fin_cases a; rfl
  have hj := coordinates0_equal φ h k c hc 0 (α 0)
  change (zeroCocycleCoordinates φ h k c hc).val =
    tupleRead φ h k (fun _ : Fin 1 => α 0) (c (fun _ => α 0)) at hj
  rwa [hα] at hj

private theorem image_three (α : Fin 3 → Vertex) :
    Finset.univ.image α = {α 0,α 1,α 2} := by
  ext i
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

private theorem image_four (α : Fin 4 → Vertex) :
    Finset.univ.image α = {α 0,α 1,α 2,α 3} := by
  ext i
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

def coordinates2 (c : moduleCochains φ (twist φ k) 2) : C2 K k := fun a b d =>
  ⟨tupleRead φ h k ![a,b,d] (c ![a,b,d]), by
    change (α : Fin 3 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
    have hp := (tupleCoordinates φ h k ![a,b,d] (c ![a,b,d])).property
    rw [tupleCoordinates_val] at hp
    have hs : Finset.univ.image (![a,b,d] : Fin 3 → Vertex) = {a,b,d} :=
      image_three ![a,b,d]
    exact hs ▸ hp⟩

def coordinates3 (c : moduleCochains φ (twist φ k) 3) : C3 K k := fun a b d f =>
  ⟨tupleRead φ h k ![a,b,d,f] (c ![a,b,d,f]), by
    change (α : Fin 4 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
    have hp := (tupleCoordinates φ h k ![a,b,d,f] (c ![a,b,d,f])).property
    rw [tupleCoordinates_val] at hp
    have hs : Finset.univ.image (![a,b,d,f] : Fin 4 → Vertex) = {a,b,d,f} :=
      image_four ![a,b,d,f]
    exact hs ▸ hp⟩

theorem coordinates3_closed (c : moduleCochains φ (twist φ k) 3)
    (hc : moduleDiff φ (twist φ k) 3 c = 0) :
    CycleQ2LaurentOrderedTopPrimitive.ClosedThree (coordinates3 φ h k c) := by
  change (α : Fin 4 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  intro a b d f g
  let α : Fin 5 → Vertex := ![a,b,d,f,g]
  have hz := congrArg (fun v : moduleCochains φ (twist φ k) 4 =>
    tupleRead φ h k α (v α)) hc
  change tupleRead φ h k α (moduleDiff φ (twist φ k) 3 c α) = tupleRead φ h k α 0 at hz
  have hz := (tupleRead_differential φ h k 3 c α).symm.trans
    (hz.trans (tupleRead φ h k α).map_zero)
  rw [Fin.sum_univ_succ, Fin.sum_univ_four] at hz
  simp only [Fin.reduceSucc] at hz
  have reduce (j : Fin 5) (r s t u : Vertex) (e : α ∘ j.succAbove = ![r,s,t,u]) :
      tupleRead φ h k (α ∘ j.succAbove) (c (α ∘ j.succAbove)) =
        tupleRead φ h k ![r,s,t,u] (c ![r,s,t,u]) :=
    read_cochain_congr φ h k c e
  rw [reduce 0 b d f g (by funext x; fin_cases x <;> rfl),
    reduce 1 a d f g (by funext x; fin_cases x <;> rfl),
    reduce 2 a b f g (by funext x; fin_cases x <;> rfl),
    reduce 3 a b d g (by funext x; fin_cases x <;> rfl),
    reduce 4 a b d f (by funext x; fin_cases x <;> rfl)] at hz
  change (1 : ℤ) • _ + ((-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _) = 0 at hz
  simpa only [coordinates3, one_zsmul, neg_one_zsmul, sub_eq_add_neg, add_assoc] using hz

theorem coordinates3_differential (c : moduleCochains φ (twist φ k) 2) :
    coordinates3 φ h k (moduleDiff φ (twist φ k) 2 c) = d2 (coordinates2 φ h k c) := by
  change (α : Fin 3 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  funext a b d f
  apply Subtype.ext
  change tupleRead φ h k ![a,b,d,f] (moduleDiff φ (twist φ k) 2 c ![a,b,d,f]) =
    tupleRead φ h k ![b,d,f] (c ![b,d,f]) - tupleRead φ h k ![a,d,f] (c ![a,d,f]) +
      tupleRead φ h k ![a,b,f] (c ![a,b,f]) - tupleRead φ h k ![a,b,d] (c ![a,b,d])
  let α : Fin 4 → Vertex := ![a,b,d,f]
  have hz := tupleRead_differential φ h k 2 c α
  rw [Fin.sum_univ_four] at hz
  have reduce (j : Fin 4) (r s t : Vertex) (e : α ∘ j.succAbove = ![r,s,t]) :
      tupleRead φ h k (α ∘ j.succAbove) (c (α ∘ j.succAbove)) =
        tupleRead φ h k ![r,s,t] (c ![r,s,t]) :=
    read_cochain_congr φ h k c e
  rw [reduce 0 b d f (by funext x; fin_cases x <;> rfl),
    reduce 1 a d f (by funext x; fin_cases x <;> rfl),
    reduce 2 a b f (by funext x; fin_cases x <;> rfl),
    reduce 3 a b d (by funext x; fin_cases x <;> rfl)] at hz
  change _ = (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ at hz
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz

theorem coordinates3_injective : Function.Injective (coordinates3 φ h k) := by
  intro c d he
  change (α : Fin 4 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c d
  funext α
  apply (tupleCoordinates φ h k α).injective
  apply Subtype.ext
  rw [tupleCoordinates_val, tupleCoordinates_val]
  have hα : ![α 0,α 1,α 2,α 3] = α := by funext j; fin_cases j <;> rfl
  have hz := congrArg (fun v : C3 K k => (v (α 0) (α 1) (α 2) (α 3)).val) he
  change tupleRead φ h k ![α 0,α 1,α 2,α 3] (c ![α 0,α 1,α 2,α 3]) =
    tupleRead φ h k ![α 0,α 1,α 2,α 3] (d ![α 0,α 1,α 2,α 3]) at hz
  rwa [hα] at hz

/-- Lift the actual finite Laurent primitive to the original triple sections. -/
def liftTwo (b : C2 K k) : moduleCochains φ (twist φ k) 2 := fun α =>
  (tupleCoordinates φ h k α).symm ⟨(b (α 0) (α 1) (α 2)).val, by
    rw [image_three]
    exact (b (α 0) (α 1) (α 2)).property⟩

theorem coordinates2_liftTwo (b : C2 K k) : coordinates2 φ h k (liftTwo φ h k b) = b := by
  funext a d f
  apply Subtype.ext
  change tupleRead φ h k ![a,d,f] ((tupleCoordinates φ h k ![a,d,f]).symm _) = _
  rw [← tupleCoordinates_val, AddEquiv.apply_symm_apply]
  rfl

def topEvaluation (c : moduleCochains φ (twist φ k) 3) : Γ(twist φ k,torus φ) :=
  moduleRes (twist φ k) (torus_le_tuple φ ![0,1,2,3]) (c ![0,1,2,3])

/-- Evaluation on the original full overlap commutes with every actual
morphism of twists, including each component of the gradient map. -/
theorem topEvaluation_moduleHom {l : ℤ} (f : twist φ k ⟶ twist φ l)
    (c : moduleCochains φ (twist φ k) 3) :
    topEvaluation φ l (moduleHomCochain φ f 3 c) =
      f.app (torus φ) (topEvaluation φ k c) :=
  CycleQ2SeedSectionSheafLocal.moduleRes_app f
    (torus_le_tuple φ ![0,1,2,3]) (c ![0,1,2,3])

/-- The exact top native coefficient used by the existing four-face quotient. -/
theorem topValue_coordinates3 (c : moduleCochains φ (twist φ k) 3) :
    CycleQ2LaurentOrderedTopPrimitive.topValue (coordinates3 φ h k c) =
      nativeTopCoordinatesLinearEquiv φ h k (topEvaluation φ k c) := by
  apply Subtype.ext
  change _ = (CycleQ2HodgeTwistCoordinates.nativeTopCoordinates
    (nativeLaurentSections φ h k) (topEvaluation φ k c)).val
  rw [← torusCoordinates_eq_nativeTopCoordinates]
  rfl

/-- A vanishing native quotient coefficient has a primitive on all actual
ordered triples, even before any comparison with sheaf cohomology. -/
theorem three_primitive (c : moduleCochains φ (twist φ k) 3)
    (hc : moduleDiff φ (twist φ k) 3 c = 0)
    (hz : nativeNegativeMap φ h k (topEvaluation φ k c) = 0) :
    ∃ b : moduleCochains φ (twist φ k) 2, moduleDiff φ (twist φ k) 2 b = c := by
  have hz' : negativePart
      (CycleQ2LaurentOrderedTopPrimitive.topValue (coordinates3 φ h k c)) = 0 := by
    rw [topValue_coordinates3]
    exact hz
  have he := CycleQ2LaurentOrderedTopPrimitive.three_primitive_of_negative_top_zero
    (coordinates3 φ h k c) (coordinates3_closed φ h k c hc) hz'
  refine ⟨liftTwo φ h k (CycleQ2LaurentOrderedTopPrimitive.contractThree (coordinates3 φ h k c)),
    coordinates3_injective φ h k ?_⟩
  rw [coordinates3_differential, coordinates2_liftTwo]
  exact he

theorem topEvaluation_boundary (b : moduleCochains φ (twist φ k) 2) :
    nativeNegativeMap φ h k (topEvaluation φ k (moduleDiff φ (twist φ k) 2 b)) = 0 := by
  have he := CycleQ2LaurentOrderedTopPrimitive.negative_top_d2 (coordinates2 φ h k b)
  rw [← coordinates3_differential, topValue_coordinates3] at he
  exact he

theorem topEvaluation_add (c d : moduleCochains φ (twist φ k) 3) :
    topEvaluation φ k (c + d) = topEvaluation φ k c + topEvaluation φ k d :=
  (moduleRes (twist φ k) (torus_le_tuple φ ![0,1,2,3])).map_add _ _

theorem topEvaluation_smul (a : K) (c : moduleCochains φ (twist φ k) 3) :
    topEvaluation φ k (a • c) = commonCoefficient φ a • topEvaluation φ k c := by
  let : Module K Γ(twist φ k,torus φ) :=
    CycleQ2SharedNativeConormalFaces.structuralModule φ (twist φ k) (torus φ)
  have hc : commonCoefficient φ a =
      CycleQ2SmoothRelativeFrames.sectionCoefficients (toBase φ) (torus φ) a := by
    exact congrArg (fun f : K →+* Γ(threefold φ,torus φ) => f a)
      (CycleQ2NativeStructureTraceLinear.commonCoefficient_eq_structural φ)
  have hs := (moduleRestriction φ (twist φ k) (torus_le_tuple φ ![0,1,2,3])).map_smul
    a (c ![0,1,2,3])
  change topEvaluation φ k (a • c) =
    CycleQ2SmoothRelativeFrames.sectionCoefficients (toBase φ) (torus φ) a • topEvaluation φ k c at hs
  rw [hc]
  exact hs

/-- Evaluation into the original native quotient, with the actual
structural K-action preserved rather than transported arbitrarily. -/
def cocyclesToNative :
    (moduleComplex φ (twist φ k)).cycles 3 →ₗ[K] NativeTopLinearQuotient φ h k where
  toFun c := (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c.val)
  map_add' c d := by
    exact (congrArg (nativeBoundarySubmodule φ h k).mkQ
      (topEvaluation_add φ k c.val d.val)).trans ((nativeBoundarySubmodule φ h k).mkQ.map_add _ _)
  map_smul' a c := by
    exact (congrArg (nativeBoundarySubmodule φ h k).mkQ
      (topEvaluation_smul φ k a c.val)).trans ((nativeBoundarySubmodule φ h k).mkQ.map_smul a _)

theorem cocyclesToNative_boundary
    (c : (moduleComplex φ (twist φ k)).cycles 3)
    (hc : c ∈ (moduleComplex φ (twist φ k)).boundariesInCycles 3) :
    cocyclesToNative φ h k c = 0 := by
  have hcb : c.val ∈ (moduleComplex φ (twist φ k)).boundaries 3 := hc
  obtain ⟨b,hb⟩ := ((moduleComplex φ (twist φ k)).mem_boundaries_succ_iff 2 c.val).mp hcb
  change (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c.val) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change nativeNegativeMap φ h k (topEvaluation φ k c.val) = 0
  rw [← hb]
  exact topEvaluation_boundary φ h k b

/-- The actual full ordered H³ maps to the original native four-face
quotient by the value of an original cocycle on (0,1,2,3). -/
def topCohomology :
    (moduleComplex φ (twist φ k)).H 3 →ₗ[K] NativeTopLinearQuotient φ h k :=
  ((moduleComplex φ (twist φ k)).boundariesInCycles 3).liftQ
    (cocyclesToNative φ h k) (fun c hc => cocyclesToNative_boundary φ h k c hc)

@[simp] theorem topCohomology_mkH (c : moduleCochains φ (twist φ k) 3)
    (hc : moduleDiff φ (twist φ k) 3 c = 0) :
    topCohomology φ h k ((moduleComplex φ (twist φ k)).mkH 3 c hc) =
      (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c) := rfl

theorem topCohomology_eq_zero (x : (moduleComplex φ (twist φ k)).H 3)
    (hx : topCohomology φ h k x = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : moduleDiff φ (twist φ k) 3 c.val = 0 := c.property
    change (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c.val) = 0 at hx
    have hn : nativeNegativeMap φ h k (topEvaluation φ k c.val) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨b,hb⟩ := three_primitive φ h k c.val hc hn
    change (moduleComplex φ (twist φ k)).mkH 3 c.val hc = 0
    exact ((moduleComplex φ (twist φ k)).mkH_eq_zero_iff 3 c.val hc).mpr
      (((moduleComplex φ (twist φ k)).mem_boundaries_succ_iff 2 c.val).mpr ⟨b,hb⟩)

/-- Injectivity is proved by the actual finite Laurent primitive on all
ordered triples, including repeated indices. -/
theorem topCohomology_injective : Function.Injective (topCohomology φ h k) := by
  intro x y he
  apply sub_eq_zero.mp
  apply topCohomology_eq_zero φ h k (x - y)
  rw [map_sub, he, sub_self]

include h in
/-- A finite all-negative coordinate space now bounds the actual ordered
negative-twist H³. This is not yet the character-one Jacobian bound. -/
theorem negative_hThree_finite (n : ℕ) :
    Module.Finite K ((moduleComplex φ (twist φ (-(n : ℤ)))).H 3) := by
  let _ := nativeTopLinearQuotient_finite φ h n
  exact Module.Finite.of_injective (topCohomology φ h (-(n : ℤ)))
    (topCohomology_injective φ h (-(n : ℤ)))

end CycleQ2NativeOrderedTopComparison

end
