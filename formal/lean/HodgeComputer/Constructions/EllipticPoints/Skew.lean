import HodgeComputer.Constructions.EllipticPoints.Reverse
import HodgeComputer.Constructions.EllipticPoints.Ambient
import HodgeComputer.Constructions.EllipticPoints.MarkingDegree

/-!
# The moving-point criterion for the skew sextic

Theorem A of Ben Diamond and Alexander “Ben” Burns. The statement concerns
solvability of (1). The input polynomials, marking, and differential fields
below refer to the actual skew pencil.
-/

noncomputable section
namespace EllipticPoints
open Polynomial IntermediateField

section
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  {I : Type} [Fintype I]

/-- Equation (2) over some finite extension of L inside the chosen closure.
The derivative restrictions are included in the statement. -/
def OverMarking (d : I → Derivation ℚ k k) (L : IntermediateField k K) (f : K) : Prop :=
  ∃ (a : L) (δ : I → Derivation ℚ L L),
    L.val a = f ∧ (∀ i x, δ i (algebraMap k L x) = algebraMap k L (d i x)) ∧
    ∃ (M : IntermediateField L K) (_ : FiniteDimensional L M) (D : I → Derivation ℚ M M),
      (∀ i x, D i (algebraMap L M x) = algebraMap L M (δ i x)) ∧
      Moving D (algebraMap L M a)

theorem overMarking_iff [Algebra.IsAlgebraic k K]
    (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (hd : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (L : IntermediateField k K) [FiniteDimensional k L] (f : K) (hf : f ∈ L) :
    OverMarking d L f ↔ Moving D f := by
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := k) L
  constructor
  · rintro ⟨a, δ, rfl, hδ, hM⟩
    exact (moving_iff_finite δ D
      (fun i => finite_compatible (d i) (D i) (hd i) L (δ i) (hδ i)) a).mpr hM
  · intro h
    choose δ hδ using fun i => finite_derivation (d i) L
    refine ⟨⟨f, hf⟩, δ, rfl, hδ, ?_⟩
    exact (moving_iff_finite δ D
      (fun i => finite_compatible (d i) (D i) (hd i) L (δ i) (hδ i)) ⟨f,hf⟩).mp h

omit [CharZero k] [CharZero K] in
theorem coefficient_mem (p : k[X]) (r s α : K) :
    aeval r p / (α*s) ∈ adjoin k ({r,s,α} : Set K) := by
  let L := adjoin k ({r,s,α} : Set K)
  have hr : r ∈ L := subset_adjoin _ _ (by simp)
  have ha : α ∈ L := subset_adjoin _ _ (by simp)
  have hs : s ∈ L := subset_adjoin _ _ (by simp)
  apply div_mem _ (mul_mem ha hs)
  have h := L.aeval_coe (⟨r,hr⟩ : L) p
  exact h.symm ▸ (aeval (⟨r,hr⟩ : L) p).property

theorem finite_criterion {Ω : Type} [Field Ω] [CharZero Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [IsAlgClosure k K] [IsAlgClosed K]
    (d : I → Derivation ℚ k k) (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω)
    (dt₀ : ∀ a, dt (algebraMap k Ω a) = 0)
    (ext : ∀ i a, B i (algebraMap k Ω a) = algebraMap k Ω (d i a))
    (comm : ∀ i, Function.Commute (B i) dt)
    (p : Cubic k) (hi : Irreducible (Pencil.Q p)) (hp : p.a ≠ 0)
    {r α s g : K} (hr : aeval r (Pencil.Q p) = 0)
    (m : MarkingTrace.Marking (algebraMap k K p.a) (algebraMap k K p.b)
      (algebraMap k K p.c) (algebraMap k K p.d) r α s g)
    (t z : Ω) (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) Ω)
    (ht : dt t = 1) (hz : z ≠ 0) (he : z^6 = aeval t p.toPoly)
    (R : k[X]) (hd : R.natDegree ≤ 1) :
    DivExact dt B (aeval t R / z^5) ↔
      OverMarking d (adjoin k {r,s,α}) (aeval r R / (α*s)) := by
  let i : K →ₐ[k] Ω := IsAlgClosed.lift
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  choose dK hdK using fun n => extend_derivation (K := K) (d n)
  have : FiniteDimensional k (adjoin k {r,s,α}) :=
    IntermediateField.finiteDimensional_adjoin fun a _ =>
      (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  rw [overMarking_iff d dK hdK _ _ (coefficient_mem _ _ _ _)]
  obtain ⟨v, u, huv⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  rw [huv]
  simp only [map_add, map_mul, aeval_C, aeval_X]
  rw [add_comm (_ * _), add_comm (_ * _)]
  exact four_markings d dK hdK dt B dt₀ ext comm p hi hp hr m t z alg ht hz he u v

end

namespace Skew
open CyclicCover.Skew Change.Skew Ambient

abbrev K := AlgebraicClosure Param
def P := Pencil.pencil b c lam

theorem curve_law : Z^6 = aeval t P.toPoly := by
  change (w/x 2)^6 = aeval (1/x 2^2) _
  rw [div_pow, Change.Skew.cover, Pencil.regroup _ _ _ _ (x_ne 2),
    mul_div_cancel_left₀ _ (pow_ne_zero 6 (x_ne 2))]
  simp only [P, Pencil.pencil, Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X,
    eval_pow, eval_one, map_add, map_mul, map_pow, map_div₀, map_one, map_sub, map_ofNat,
    aeval_C, aeval_X]
  rfl

theorem lift_eval (p : Param[X]) :
    algebraMap Cover Ω (aeval t p) = aeval (algebraMap Cover Ω t) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, aeval_C, aeval_X, map_pow,
      IsScalarTower.algebraMap_apply Param Cover Ω]

/-- Theorem A for every marking and every solution of the input reduction.
Equation (1) is written out in the original rational function field.
`OverMarking` states (2), including every zero-divergence condition. -/
theorem theoremA (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r s α : K) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap Param K P.a) :
    (∃ u v : Base, 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
    OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s)) := by
  have hc : (algebraMap Cover Ω Z)^6 = aeval (algebraMap Cover Ω t) P.toPoly := by
    rw [← map_pow, curve_law, lift_eval]
  have hz : algebraMap Cover Ω Z ≠ 0 :=
    (_root_.map_ne_zero _).mpr (div_ne_zero w_ne (x_ne 2))
  change CyclicCover.PairEquation D T G (z 2) ↔ _
  rw [reduction_iff h q red, map_div₀, lift_eval, map_pow]
  exact finite_criterion d dt B dt_param B_param comm P quartic_irreducible
    pencil_data.1 hr (marking_map r s α hr hs hα) _ _ algebraic dt_t hz hc _
    (Pencil.affine (Cubic.natDegree_of_a_ne_zero pencil_data.1) red)

/-- Closed form of Theorem A, including existence of all inputs, the
degree of the marking field and nonvanishing of the specified coefficient. -/
theorem skew_criterion :
    ∃ (h q : Param[X]) (r s α : K),
      Pencil.Reduces P.toPoly h q ∧
      aeval r (Pencil.Q P) = 0 ∧ s^2 = aeval r P.toPoly ∧
      α^3 = algebraMap Param K P.a ∧
      MarkingDegree.adjoinDegree Param {r,s,α} = 24 ∧
      aeval r (Pencil.R h q) / (α*s) ≠ 0 ∧
      ((∃ u v : Base, 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
        OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s))) := by
  obtain ⟨⟨h,q⟩, ⟨red, _⟩, _⟩ := exists_reduction
  obtain ⟨r,s,α,hr,hs,hα,hdeg⟩ := exists_marking K
  exact ⟨h,q,r,s,α,red,hr,hs,hα,hdeg,marking_f r s α hr hs hα red,
    theoremA h q red r s α hr hs hα⟩

end Skew
end EllipticPoints
