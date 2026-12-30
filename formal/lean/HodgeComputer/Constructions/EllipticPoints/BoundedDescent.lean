import HodgeComputer.Constructions.EllipticPoints.Allowed
import HodgeComputer.Constructions.EllipticPoints.Skew
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The point and field bounds over the marking field

The marked polynomial and the denominator descend to the field L generated
by the marking. The point data need only be available initially in an
algebraic closure. After grouping terms with the same parameter, the
closed vector fields descend with the retained points.
-/

noncomputable section
namespace EllipticPoints
open IntermediateField Polynomial Module MarkingTrace FieldBounds

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [CharZero K]
  [Fintype I]

/-- The moving identity (2) over L with the bounds of Theorems B and C.
Degrees of the individual point fields are measured inside the ambient
algebraic closure, using the inclusion of the common field M. -/
def BoundedOver (d : I → Derivation ℚ k k) (L : IntermediateField k K)
    (f : K) (n : ℕ) (p : Cubic k) (S : L[X]) : Prop :=
  let q₀ := (nonzeroRoots S K).card
  let i := algebraMap k L
  let q₁ := (parameters S (pencil (i p.a) (i p.b) (i p.c) (i p.d)) K).card
  let extra := delta S n
  ∃ (c : L) (δ : I → Derivation ℚ L L),
    L.val c = f ∧ (∀ i x, δ i (algebraMap k L x) = algebraMap k L (d i x)) ∧
    ∃ (M : IntermediateField L K) (_ : FiniteDimensional L M) (e : I → Derivation ℚ M M)
      (U : Type) (_ : Fintype U) (a y : U → M),
      (∀ i x, e i (algebraMap L M x) = algebraMap L M (δ i x)) ∧
      MovingAt e (algebraMap L M c) a y ∧
      Fintype.card U ≤ q₁ + extra ∧ q₁ + extra ≤ q₀ + extra ∧ q₀ + extra ≤ n ∧
      finrank L M ≤ 6 ^ (q₁ + extra) * q₁.factorial ∧
      6 ^ (q₁ + extra) * q₁.factorial ≤ 6 ^ (q₀ + extra) * q₀.factorial ∧
      6 ^ (q₀ + extra) * q₀.factorial ≤ 6 ^ n * n.factorial ∧
      ∀ u, finrank L L⟮(a u : K), (y u : K)⟯ ≤ 6 * n

/-- Forgetting the bounds recovers the criterion of Theorem A. -/
theorem BoundedOver.overMarking {d : I → Derivation ℚ k k} {L : IntermediateField k K}
    {f : K} {n : ℕ} {p : Cubic k} {S : L[X]} (h : BoundedOver d L f n p S) : OverMarking d L f := by
  obtain ⟨c, δ, hc, hδ, M, hM, e, U, hU, a, y, he, hid, _⟩ := h
  exact ⟨c, δ, hc, hδ, M, hM, e, he, hid.moving⟩

omit [CharZero k] [CharZero K] in
/-- The slope is a rational expression in the coordinates of the marking.
Thus only r, α and s need to belong to the chosen field. -/
private theorem marking_over (L : IntermediateField k K) (p : Cubic k)
    {r α s g : K}
    (mark : Marking (algebraMap k K p.a) (algebraMap k K p.b)
      (algebraMap k K p.c) (algebraMap k K p.d) r α s g)
    (hr : r ∈ L) (hα : α ∈ L) (hs : s ∈ L) :
    ∃ g' : L, Marking (algebraMap k L p.a) (algebraMap k L p.b)
      (algebraMap k L p.c) (algebraMap k L p.d) ⟨r,hr⟩ ⟨α,hα⟩ ⟨s,hs⟩ g' := by
  let m := algebraMap k L
  let i := algebraMap L K
  have comp (a : k) : i (m a) = algebraMap k K a := (IsScalarTower.algebraMap_apply k L K a).symm
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, rfl⟩⟩
  · exact (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mp mark.top)
  · apply i.injective
    simp only [Q, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
      show ∀ a, i (algebraMap k L a) = algebraMap k K a from comp]
    exact mark.root
  · apply i.injective
    rw [map_pow, comp]
    exact mark.cube
  · apply i.injective
    simp only [P, map_pow, map_add, map_mul,
      show ∀ a, i (algebraMap k L a) = algebraMap k K a from comp]
    exact mark.sq
  · exact (_root_.map_ne_zero i).mp mark.unit

omit [CharZero k] [CharZero K] in
private theorem sixth_splits [Algebra ℂ k] (L : IntermediateField k K) :
    (X ^ 6 - 1 : L[X]).Splits := by
  let i := (algebraMap k L).comp (algebraMap ℂ k)
  have h := (IsAlgClosed.splits (X ^ 6 - 1 : ℂ[X])).map i
  change ((Polynomial.mapRingHom i) (X ^ 6 - 1)).Splits at h
  rw [map_sub, map_pow, map_one] at h
  rw [show (Polynomial.mapRingHom i) X = X from map_X i] at h
  exact h

/-- Start with any number of allowed moving points over the closure.
Group them by fibre parameter, adjoin the required radicals once, and
average the forms down to that field without changing their number. -/
theorem bounded_descent [IsAlgClosure k K] [Algebra ℂ k]
    (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (hd : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (L : IntermediateField k K) [FiniteDimensional k L]
    (p : Cubic k) (hp : p.d ≠ 0) {r α s g : K}
    (mark : Marking (algebraMap k K p.a) (algebraMap k K p.b)
      (algebraMap k K p.c) (algebraMap k K p.d) r α s g)
    (hr : r ∈ L) (hα : α ∈ L) (hs : s ∈ L)
    (S : L[X]) (hS : S ≠ 0) {n : ℕ} (hn : 0 < n) (hm : S.natDegree ≤ n)
    (f : K) (hf : f ∈ L) {J : Type} [Fintype J] (a y : J → K)
    (hid : MovingAt D f a y)
    (ha : ∀ j, Allowed (algebraMap k K p.a) (algebraMap k K p.b)
      (algebraMap k K p.c) (algebraMap k K p.d) r (S.map (algebraMap L K)) n (a j)) :
    BoundedOver d L f n p S := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : IsAlgClosure L K := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) L⟩
  obtain ⟨g', m⟩ := marking_over L p mark hr hα hs
  have hsup := supported_of_allowed m hS (n := n) a y hid.1
    (by simpa only [← IsScalarTower.algebraMap_apply] using! ha)
  choose δ hδ using fun i => finite_derivation (d i) L
  have hD (i : I) := finite_compatible (d i) (D i) (hd i) L (δ i) (hδ i)
  obtain ⟨M, hM, e, U, hU, a', y', he, hid', h₁, h₂, h₃, h₄, h₅, h₆, hpt⟩ :=
    Orbits.bounded_identity (sixth_splits L) m ((_root_.map_ne_zero _).mpr hp)
      S hn hm δ D hD ⟨f,hf⟩ a y hid hsup
  exact ⟨⟨f,hf⟩, δ, rfl, hδ, M, hM, e, U, hU, a', y', he, hid',
    h₁, h₂, h₃, h₄, h₅, h₆, hpt⟩

end EllipticPoints
