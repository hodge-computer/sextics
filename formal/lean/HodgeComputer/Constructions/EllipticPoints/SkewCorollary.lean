import HodgeComputer.Constructions.EllipticPoints.Skew
import HodgeComputer.Constructions.EllipticPoints.Average
import HodgeComputer.Constructions.EllipticPoints.Twist

/-!
# Two forms of the skew criterion

In §10 the elliptic variable is eliminated and each closed form is defined
over its own point field. In §12 the elliptic variable is retained and the
two radicals are removed from the coefficient field.
-/

noncomputable section
namespace EllipticPoints.Skew
open Polynomial IntermediateField CyclicCover.Skew Change.Skew Ambient

section
variable {Param K : Type} [Field Param] [CharZero Param] [Field K] [CharZero K]
  [Algebra Param K] [IsAlgClosed K] [Algebra.IsAlgebraic Param K]

/-- Equation (24) over the marking field. -/
def TraceForm (d : Fin 3 → Derivation ℚ Param Param) (R : Param[X]) (r s α : K) : Prop :=
    let L := adjoin Param ({r,s,α} : Set K)
    let f : L := ⟨aeval r R / (α*s), coefficient_mem _ _ _ _⟩
      ∃ (δ : Fin 3 → Derivation ℚ L L),
        (∀ i x, δ i (algebraMap Param L x) = algebraMap Param L (d i x)) ∧
        ∃ (J : Type) (_ : Fintype J) (S : J → IntermediateField L K)
          (_ : ∀ j, FiniteDimensional L (S j)) (e : ∀ j, Fin 3 → Derivation ℚ (S j) (S j))
          (a y : ∀ j, S j),
          (∀ j, S j = adjoin L {(a j : K), (y j : K)}) ∧
          (∀ j i x, e j i (algebraMap L (S j) x) = algebraMap L (S j) (δ i x)) ∧
          TracedAt δ f S e a y

private theorem trace_form_iff (d : Fin 3 → Derivation ℚ Param Param) (R : Param[X])
    (r s α : K) : OverMarking d (adjoin Param {r,s,α}) (aeval r R / (α*s)) ↔
      TraceForm d R r s α := by
  unfold TraceForm
  dsimp only
  let L := adjoin Param ({r,s,α} : Set K)
  let f : L := ⟨aeval r R / (α*s), coefficient_mem _ _ _ _⟩
  have : FiniteDimensional Param L := finiteDimensional_adjoin fun a _ =>
    (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := Param) L
  choose E hE using fun i => extend_derivation (K := K) (d i)
  rw [overMarking_iff d E hE L _ (coefficient_mem _ _ _ _)]
  constructor
  · intro hm
    choose δ hδ using fun i => finite_derivation (d i) L
    exact ⟨δ, hδ, (moving_iff_traces δ E
      (fun i => finite_compatible (d i) (E i) (hE i) L (δ i) (hδ i)) f).mp hm⟩
  · rintro ⟨δ, hδ, ht⟩
    exact (moving_iff_traces δ E
      (fun i => finite_compatible (d i) (E i) (hE i) L (δ i) (hδ i)) f).mpr ht

/-- Equation (27), with the total derivative of P(r). -/
def QuarticForm (d : Fin 3 → Derivation ℚ Param Param) (P : Cubic Param)
    (R : Param[X]) (r : K) : Prop :=
    let k₁ := adjoin Param ({r} : Set K)
    let r₁ := AdjoinSimple.gen Param r
    let A := algebraMap Param k₁ P.a
    let p := aeval r₁ P.toPoly
      ∃ δ : Fin 3 → Derivation ℚ k₁ k₁,
        (∀ i x, δ i (algebraMap Param k₁ x) = algebraMap Param k₁ (d i x)) ∧
        TwistedExact δ (fun i => δ i A / (3*A) + δ i p / (2*p))
          (aeval r₁ R)

private theorem quartic_form_iff (d : Fin 3 → Derivation ℚ Param Param) (P : Cubic Param)
    (R : Param[X]) (r s α : K) (hs : s^2 = aeval r P.toPoly)
    (hα : α^3 = algebraMap Param K P.a) (hα₀ : α ≠ 0) (hs₀ : s ≠ 0) :
    OverMarking d (adjoin Param {r,s,α}) (aeval r R / (α*s)) ↔ QuarticForm d P R r := by
  let k₁ := adjoin Param ({r} : Set K)
  let r₁ := AdjoinSimple.gen Param r
  let A := algebraMap Param k₁ P.a
  let p := aeval r₁ P.toPoly
  let L := adjoin Param ({r,s,α} : Set K)
  have : FiniteDimensional Param L := finiteDimensional_adjoin fun a _ =>
    (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have : FiniteDimensional Param k₁ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic r).isIntegral
  have : Algebra.IsAlgebraic k₁ K := Algebra.IsAlgebraic.tower_top (K := Param) k₁
  choose E hE using fun i => extend_derivation (K := K) (d i)
  have ea : α^3 = algebraMap k₁ K A :=
    hα.trans (IsScalarTower.algebraMap_apply Param k₁ K P.a)
  have ep : s^2 = algebraMap k₁ K p := hs.trans (k₁.aeval_coe r₁ P.toPoly)
  have er : aeval r R = algebraMap k₁ K (aeval r₁ R) :=
    k₁.aeval_coe r₁ R
  rw [overMarking_iff d E hE L _ (coefficient_mem _ _ _ _), er]
  have equiv (δ : Fin 3 → Derivation ℚ k₁ k₁)
      (hδ : ∀ i x, δ i (algebraMap Param k₁ x) = algebraMap Param k₁ (d i x)) :=
    quartic_twist_iff δ E (fun i => finite_compatible (d i) (E i) (hE i) k₁ (δ i) (hδ i))
      A p (aeval r₁ R) α s ea ep hα₀ hs₀
  have test (f : K) : Moving E f ↔ Exact E f := by
    rw [Exact, ellipticExact_iff]
    exact ⟨(canonical E).sufficient, (canonical E).necessary⟩
  rw [test]
  constructor
  · intro he
    choose δ hδ using fun i => finite_derivation (d i) k₁
    exact ⟨δ, hδ, (equiv δ hδ).mp he⟩
  · rintro ⟨δ, hδ, he⟩
    exact (equiv δ hδ).mpr he

end

/-- Theorem A stated with ordinary traces from the individual point fields,
as in equation (24). The number of conjugate terms is unrestricted here. -/
theorem point_traces (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r s α : K) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap Param K P.a) :
    (∃ u v : Base, 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
      TraceForm d (Pencil.R h q) r s α := by
  exact (theoremA h q red r s α hr hs hα).trans (trace_form_iff _ _ _ _ _)

/-- Corollary 6 for the original pair equation, with all unknown functions
in k(r)(E). Neither radical is required in this statement. -/
theorem corollary6 (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r : K) (hr : aeval r (Pencil.Q P) = 0) :
    (∃ u v : Base, 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
      QuarticForm d P (Pencil.R h q) r := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (aeval r P.toPoly) (by decide : 0 < 2)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Param K P.a) (by decide : 0 < 3)
  have m := marking_map r s α hr hs hα
  exact (theoremA h q red r s α hr hs hα).trans
    (quartic_form_iff _ P _ r s α hs hα m.nonzero m.unit)

end EllipticPoints.Skew
