import HodgeComputer.Constructions.DoubleOctic.Iterate
import HodgeComputer.Constructions.DoubleOctic.Propagation
import HodgeComputer.Constructions.DoubleOctic.Value

/-!
# Exactness for every odd numerator of the universal even octic

We start with a polynomial relation, iterate in a single parameter
direction, then specialize once. Pair against any rational annihilator
and reduce the resulting scalar equality modulo a large prime. The
propagation theorem then gives every required direction.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Universal

open MvPolynomial DoubleOctic.Grading DoubleOctic.Euler DoubleOctic.OddFrame DoubleOctic.Kernel DoubleOctic.Jets DoubleOctic.Labels
  DoubleOctic.GoodPrime DoubleOctic.Pivots DoubleOctic.Propagation DoubleOctic.Slice DoubleOctic.Twist
noncomputable section

/-- One bound on the data, independent of the iteration count. -/
def threshold (v : Vec Params) (l : Vec ℚ) : ℕ :=
  Finset.univ.sup fun a : Frame => max (height (v a)) (max (v a).totalDegree (l a).den)

theorem paired (e : Label (8,0)) (v : Vec Params) (l : Vec ℚ) (p : ℕ) [Fact p.Prime]
    (hp : threshold v l < p)
    (hz : ∑ j, (∑ i : Frame, moment (List.replicate p (Sum.inl e)) i.val (v i)) j * l j = 0) :
    pairing p e.val (atF ∘ v) l = 0 := by
  have hb (i : Frame) : height (v i) < p ∧ (v i).totalDegree < p ∧ (l i).den < p := by
    have h := (Finset.le_sup (s := Finset.univ) (f := fun a : Frame =>
      max (height (v a)) (max (v a).totalDegree (l a).den)) (Finset.mem_univ i)).trans_lt hp
    simpa only [max_lt_iff] using h
  let m := fun (i : Frame) => moment (List.replicate p (Sum.inl e)) i.val (v i)
  let w := fun (j : Frame) => ∑ i, m i j
  have ht (i j : Frame) : Good p (m i j) ∧
      (m i j : ZMod p) = -((atF (v i) : ZMod p) * (hit (i.val + p • e.val) j : ZMod p)) :=
    DoubleOctic.Iterate.iterate e (allowed (hb i).1) (hb i).2.1 _ _
  have hw (j : Frame) : Good p (w j) ∧ (w j : ZMod p) = ∑ i, (m i j : ZMod p) :=
    sum_good _ _ (fun i => (ht i j).1)
  have hl (j : Frame) := large (hb j).2.2
  have hcast := (sum_good Finset.univ (fun j => w j * l j)
    (fun j => (hw j).1.mul (hl j))).2
  simp only [Finset.sum_apply] at hz
  have hz' : ∑ j, w j * l j = 0 := hz
  rw [hz', Rat.cast_zero] at hcast
  have he (j : Frame) :
      ((w j * l j : ℚ) : ZMod p) =
        -∑ i, (atF (v i) : ZMod p) * ((hit (i.val + p • e.val) j : ZMod p) * (l j : ZMod p)) := by
    rw [Rat.cast_mul_of_ne_zero (hw j).1 (hl j), (hw j).2, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(ht i j).2, neg_mul, mul_assoc]
  simp_rw [he] at hcast
  rw [Finset.sum_neg_distrib, Finset.sum_comm, eq_neg_iff_add_eq_zero, zero_add] at hcast
  simpa only [pairing, Function.comp_apply, Finset.mul_sum] using hcast

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]
  (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

theorem orthogonal : Orthogonal (space K F) := by
  intro y hy l hl e
  obtain ⟨v, hv, he⟩ := polynomial_witness K F hy
  have hv' : atF ∘ v = y := funext hv
  refine ⟨threshold v l, fun p _ hp => ?_⟩
  rw [← hv']
  exact paired e v l p hp (hl _ (moments_mem K F v he _))

/-- All coordinates lift to rational relations over the function field. -/
theorem full : space K F = ⊤ :=
  propagate (orthogonal K F) (DoubleOctic.Value.ne_bot K F)

/-- The twisted divergence equation for an arbitrary odd numerator
of degree 8j, with no assumptions on ranks, connections or cycles. -/
theorem divergence (j : ℕ) (P : Poly K) (hP : Pure (pole j) P) :
    let H := generic K F
    ∃ w : Fin 4 → F,
      (∑ i, DoubleOctic.SeedRelation.dx K F i (w i)) -
        (∑ i, DoubleOctic.SeedRelation.dx K F i H * w i) / (2 * H) =
          -(algebraMap (Poly K) F P / H ^ j) := by
  exact exact_iff.mp (numerator K F (full K F) j P hP)

end
end DoubleOctic.Universal
