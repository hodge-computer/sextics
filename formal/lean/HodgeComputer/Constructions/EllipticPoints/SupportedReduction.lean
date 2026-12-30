import HodgeComputer.Constructions.EllipticPoints.Kernels
import HodgeComputer.Constructions.EllipticPoints.Reduction
import HodgeComputer.Constructions.EllipticPoints.Independence
import HodgeComputer.Constructions.EllipticPoints.Average

/-!
# Moving points supported on the poles of a given primitive

The necessity direction of Theorem 5 of Diamond and Burns, with explicit
control of where the moving terms originate. The abscissa set is a subset
of the poles of the even base components. This is the step in §7 tracking
support from the elliptic primitive to the moving identity.
-/

noncomputable section
namespace EllipticPoints
open RatFunc (X C)
variable {K : Type} [Field K] [CharZero K] {I : Type} [Fintype I]
  {d : I → Derivation ℚ K K} {dx : Derivation ℚ (RatFunc K) (RatFunc K)}
  {B : I → Derivation ℚ (RatFunc K) (RatFunc K)}

section Closed
variable [IsAlgClosed K] (F : Frame d dx B)
include F

/-- Choose one sign for each ordinate, and put all components over the
same finite set of abscissas before differentiating. -/
private theorem common_poles (g : I → RatFunc K) :
    ∃ (s : Finset K) (y : K → K) (h : I → RatFunc K) (v u : I → K) (w : K → I → K),
      (∀ a, y a ^ 2 = a ^ 3 + 1) ∧ (∀ a ∈ s, y a ≠ 0) ∧
      (∀ a ∈ s, ∃ i, (g i).denom.eval a = 0) ∧
      ∀ i, g i = op dx (h i) + C (v i) + C (u i) * X +
        ∑ a ∈ s, C (y a * w a i) / (X - C a) := by
  classical
  choose h v u t c ht he using fun i => reduce_supported dx F.x F.c (g i)
  choose y hy using fun a : K => IsAlgClosed.exists_pow_nat_eq (a ^ 3 + 1) (by decide : 0 < 2)
  let s := Finset.univ.biUnion t
  have nz (a : K) (ha : a ∈ s) : y a ≠ 0 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    intro hz
    exact (ht i a hi).1 (by rw [← hy, hz]; norm_num)
  refine ⟨s, y, h, v, u, fun a i => if a ∈ t i then c i a / y a else 0, hy, nz, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact ⟨i, (ht i a hi).2⟩
  intro i
  have sub : t i ⊆ s := Finset.subset_biUnion_of_mem t (Finset.mem_univ i)
  rw [he i]
  congr 1
  symm
  rw [← Finset.sum_subset sub (by intro a _ ha; simp [ha])]
  exact Finset.sum_congr rfl fun a ha => by simp only [ite_eq_left ha, mul_div_cancel₀ _ (nz a (sub ha))]

omit [IsAlgClosed K] in
/-- Equation (18) summed first over the base, then over the poles. -/
private theorem collect (s : Finset K) (y : K → K) (w : K → I → K)
    (hy : ∀ a, y a ^ 2 = a ^ 3 + 1) (nz : ∀ a ∈ s, y a ≠ 0) :
    (∑ i, B i (∑ a ∈ s, C (y a * w a i) / (X - C a))) =
      op dx (∑ a ∈ s, -C (pairing d a (y a) (w a)) / (X - C a)) +
      (C (∑ a ∈ s, -(a * pairing d a (y a) (w a))) +
        C (∑ a ∈ s, pairing d a (y a) (w a)) * X) +
      ∑ a ∈ s, C (y a * ∑ i, d i (w a i)) / (X - C a) := by
  simp only [map_sum, op_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [F.kernel_sum a (y a) (w a) (hy a) (nz a ha)]
  simp only [map_neg, map_mul]
  ring

/-- The constant and residue equations of §6, retaining the poles of the input
as in §7. Each abscissa occurs at most once, even when several components share
the same pole. The vertical part of the primitive is unrestricted. -/
theorem Frame.necessary_at {f : K} (H : RatFunc K) (g : I → RatFunc K)
    (eq : C f = op dx H + ∑ i, B i (g i)) :
    ∃ (s : Finset K) (y : K → K), MovingAt d f (fun a : s => a.val) (fun a : s => y a) ∧
      ∀ a ∈ s, ∃ i, (g i).denom.eval a = 0 := by
  classical
  obtain ⟨s, y, h, v, u, w, hy, nz, support, hg⟩ := common_poles F g
  let p (a : K) := pairing d a (y a) (w a)
  let z := H + (∑ i, B i (h i)) + ∑ a ∈ s, -C (p a) / (X - C a)
  let A := (∑ i, d i (v i)) + (∑ a ∈ s, -(a * p a)) - f
  let L := (∑ i, d i (u i)) + (∑ a ∈ s, p a)
  let c (a : K) := y a * ∑ i, d i (w a i)
  have main : op dx (-z) = C A + C L * X + ∑ a ∈ s, C (c a) / (X - C a) := by
    have lin (i : I) : B i (C (u i) * X) = C (d i (u i)) * X := by
      rw [Derivation.leibniz, F.bx, F.bc, smul_eq_mul, smul_eq_mul]
      ring
    simp only [hg, map_add, F.base_op, F.bc, lin, Finset.sum_add_distrib] at eq
    rw [collect F s y w hy nz, ← op_sum, ← map_sum, ← Finset.sum_mul, ← map_sum] at eq
    have neg : op dx (-z) = -op dx z := by simp [op]; ring
    rw [neg]
    simp only [z, A, L, c, p, map_sub, map_add, op_add]
    linear_combination eq
  have hs (a : K) (ha : a ∈ s) : a ^ 3 + 1 ≠ 0 := by
    rw [← hy a]
    exact pow_ne_zero _ (nz a ha)
  obtain ⟨hA, _, hc⟩ := independent dx F.x F.c (-z) A L s c hs main
  refine ⟨s, y, ⟨fun a => hy a, fun a => nz a a.property, v, fun a i => -(w a i),
    ?_, ?_⟩, support⟩
  · intro a
    have hw := (mul_eq_zero.mp (hc a a.property)).resolve_left (nz a a.property)
    simp only [map_neg, Finset.sum_neg_distrib, hw, neg_zero]
  · apply (sub_eq_zero.mp hA).symm.trans
    congr 1
    rw [← Finset.sum_attach s]
    apply Finset.sum_congr rfl
    intro a _
    simp only [pointTerm, p, pairing, neg_mul, Finset.sum_neg_distrib]
    ring

/-- If the base components of the primitive are regular away from a specified
locus and the branch points, all moving terms can be chosen on that locus. -/
theorem Frame.necessary_supported {f : K} (H : RatFunc K) (g : I → RatFunc K)
    (eq : C f = op dx H + ∑ i, B i (g i)) (S : K → Prop)
    (reg : ∀ a : K, a^3 + 1 ≠ 0 → ¬ S a → ∀ i, (g i).denom.eval a ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (a y : J → K), MovingAt d f a y ∧ ∀ j, S (a j) := by
  obtain ⟨s, y, hm, hs⟩ := F.necessary_at H g eq
  refine ⟨↥s, inferInstance, Subtype.val, fun a => y a, hm, ?_⟩
  intro a
  obtain ⟨i, hi⟩ := hs a a.property
  have hn : a.val ^ 3 + 1 ≠ 0 := (hm.1 a) ▸ pow_ne_zero _ (hm.2.1 a)
  by_contra h
  exact reg a hn h i hi

end Closed

end EllipticPoints
