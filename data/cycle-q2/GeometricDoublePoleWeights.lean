import Proposal.GeometricWeightedHorizontal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Ring

/-! # Weighted changes of the vertex and edge residue coefficients -/

noncomputable section
namespace CycleQ2DoublePoleWeights

open MvPolynomial
variable {σ k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The weighted coordinate change from the second frame to the first. -/
def scale (w : σ → ℕ) (u : R) (x : σ → R) (j : σ) := u ^ w j * x j

theorem eval_scale {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ k}
    (hp : p.IsWeightedHomogeneous w d) (u : R) (x : σ → R) :
    aeval (scale w u x) p = u^d * aeval x p := by
  classical
  simp only [aeval_def, eval₂_eq, scale, Finset.mul_sum, mul_pow, ← pow_mul,
    Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hwt := hp (mem_support_iff.mp hm)
  change ∑ i ∈ m.support, m i • w i = d at hwt
  have hwt' : ∑ i ∈ m.support, w i * m i = d := by
    simpa [nsmul_eq_mul, mul_comm] using hwt
  rw [Finset.prod_pow_eq_pow_sum, hwt']
  ring

variable (w : σ → ℕ) (u : Rˣ) (x : σ → R)

/-- If a is the inverse of the gradient in x, this is the inverse
in the scaled coordinates. -/
def scaleInverse (m : ℕ) (a : R) := (↑u⁻¹ : R)^m * a

theorem scaleInverse_spec {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsWeightedHomogeneous w d)
    (i : σ) (hi : w i ≤ d) (a : R) (ha : a * aeval x (pderiv i f) = 1) :
    scaleInverse u (d-w i) a * aeval (scale w (u : R) x) (pderiv i f) = 1 := by
  rw [eval_scale (hf.pderiv (Nat.sub_add_cancel hi)), scaleInverse]
  calc
    _ = ((↑u⁻¹ : R) * ↑u) ^ (d-w i) * (a * aeval x (pderiv i f)) := by rw [mul_pow]; ring
    _ = _ := by simp [ha]

/-- Homogeneous normal-chart density multiplying the Euler three-form
with its i-th contraction. -/
def vertex (x : σ → R) (f p : MvPolynomial σ k) (i : σ) (a : R) : R :=
  a^2 * aeval x (pderiv i p) - aeval x p * a^3 * aeval x (pderiv i (pderiv i f))

theorem vertex_weight {d : ℕ} (f p : MvPolynomial σ k)
    (hf : f.IsWeightedHomogeneous w d) (hp : p.IsWeightedHomogeneous w d)
    (i : σ) (hi : 2 * w i ≤ d) (a : R) :
    (u : R)^(d - w i) * vertex (scale w (u : R) x) f p i (scaleInverse u (d-w i) a) =
      vertex x f p i a := by
  let m := d - w i
  let n := d - 2 * w i
  have hm : m + w i = d := by dsimp [m]; omega
  have hn : n + w i = m := by dsimp [m,n]; omega
  have hdegs : m + d + n = m * 3 := by omega
  have cancel : (u : R)^m * (↑u⁻¹ : R)^m = 1 := by rw [← mul_pow]; simp
  change (u : R)^m * vertex (scale w (u : R) x) f p i (scaleInverse u m a) = _
  rw [vertex, eval_scale (hp.pderiv hm), eval_scale hp, eval_scale ((hf.pderiv hm).pderiv hn)]
  unfold vertex scaleInverse
  have c₂ : (u : R)^(m+d+n) * ((↑u⁻¹ : R)^m)^3 = 1 := by
    rw [hdegs, pow_mul, ← mul_pow, cancel, one_pow]
  rw [pow_add, pow_add] at c₂
  calc
    _ = ((u : R)^m * (↑u⁻¹ : R)^m)^2 * (a^2 * aeval x (pderiv i p)) -
        (((u : R)^m * (u : R)^d * (u : R)^n) * ((↑u⁻¹ : R)^m)^3) *
        (aeval x p * a^3 * aeval x (pderiv i (pderiv i f))) := by ring
    _ = _ := by rw [cancel, c₂]; ring

/-- The Euler two-form on the ij-edge has weight d-w i-w j.
Its multiplier is the normalized numerator divided by both gradients. -/
theorem edge_weight {d : ℕ} (p : MvPolynomial σ k) (hp : p.IsWeightedHomogeneous w d)
    (i j : σ) (hij : w i + w j ≤ d) (a b : R) :
    (u : R)^(d-w i-w j) *
      (aeval (scale w (u : R) x) p * scaleInverse u (d-w i) a * scaleInverse u (d-w j) b) =
      aeval x p * a * b := by
  have hw : d-w i-w j + d = (d-w i) + (d-w j) := by omega
  have cancel : (u : R)^(d-w i-w j+d) *
      ((↑u⁻¹ : R)^(d-w i) * (↑u⁻¹ : R)^(d-w j)) = 1 := by
    rw [← pow_add, hw, ← mul_pow]; simp
  rw [pow_add] at cancel
  rw [eval_scale hp]
  unfold scaleInverse
  calc
    _ = ((u : R)^(d-w i-w j) * (u : R)^d *
      ((↑u⁻¹ : R)^(d-w i) * (↑u⁻¹ : R)^(d-w j))) * (aeval x p * a * b) := by ring
    _ = _ := by rw [cancel, one_mul]

open CycleQ2WeightedHorizontal (chartForm chartForm_rescale)

variable {w u x}

/-- The relative three-form vertex is unchanged when homogeneous chart
coordinates are rescaled by a varying unit. -/
theorem vertex_invariant {d : ℕ} (f p : MvPolynomial σ k)
    (hf : f.IsWeightedHomogeneous w d) (hp : p.IsWeightedHomogeneous w d)
    (i : σ) (hi : 2 * w i ≤ d) (a : R) (j : σ) (l : List σ)
    (hl : ((j :: l).map w).sum = d-w i) :
    vertex (scale w (u : R) x) f p i (scaleInverse u (d-w i) a) •
      chartForm k w (scale w (u : R) x) j l =
      vertex x f p i a • chartForm k w x j l := by
  unfold scale
  rw [chartForm_rescale, hl, smul_smul, mul_comm]
  exact congrArg (· • _) (vertex_weight w u x f p hf hp i hi a)

/-- The relative two-form edge is unchanged under the varying change
of frame on a projective chart overlap. -/
theorem edge_invariant {d : ℕ} (p : MvPolynomial σ k) (hp : p.IsWeightedHomogeneous w d)
    (i j : σ) (hij : w i + w j ≤ d) (a b : R) (o : σ) (l : List σ)
    (hl : ((o :: l).map w).sum = d-w i-w j) :
    (aeval (scale w (u : R) x) p * scaleInverse u (d-w i) a * scaleInverse u (d-w j) b) •
      chartForm k w (scale w (u : R) x) o l =
      (aeval x p * a * b) • chartForm k w x o l := by
  unfold scale
  rw [chartForm_rescale, hl, smul_smul, mul_comm]
  exact congrArg (· • _) (edge_weight w u x p hp i j hij a b)

section WeightedThreefold

/-- Weights of the order-three sextic in the repository's homogeneous coordinates. -/
abbrev sexticWeight : Fin 5 → ℕ := ![1,1,1,1,2]

def vertexIndices (i : Fin 5) : List (Fin 5) := (List.finRange 5).erase i

def edgeIndices (i j : Fin 5) : List (Fin 5) := (vertexIndices i).erase j

theorem vertex_indices_weight : ∀ i, ((vertexIndices i).map sexticWeight).sum = 6 - sexticWeight i := by decide
theorem edge_indices_weight : ∀ i j, i ≠ j →
    ((edgeIndices i j).map sexticWeight).sum = 6 - sexticWeight i - sexticWeight j := by decide

end WeightedThreefold

end CycleQ2DoublePoleWeights

#print axioms CycleQ2DoublePoleWeights.vertex_weight
#print axioms CycleQ2DoublePoleWeights.edge_weight

#print axioms CycleQ2DoublePoleWeights.vertex_invariant
#print axioms CycleQ2DoublePoleWeights.edge_invariant
