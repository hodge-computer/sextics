import HodgeComputer.Constructions.EllipticPoints.Orbits

/-!
# Exact correction at infinity

The coordinate version of (23) in Diamond and Burns. The residual
coefficient H of dc ∧ dλ is independent of b and c. In contraction
coordinates the potential cH dλ changes the divergence term by a vector
with components −cH θ_c and cH θ_b, where θ = X dX / (2Y).
-/

noncomputable section
namespace EllipticPoints.Infinity

open Orbits

variable {K E I J : Type} [Field K] [Field E] [CharZero E]

/-- A scalar of the form u∞ z∞⁻⁵ is constant for any derivative which
annihilates u∞ and λ. -/
theorem branch_constant (D : Derivation ℚ E E) {u z l : E}
    (hu : D u = 0) (hz : z ^ 6 = 1 + l ^ 6) (hl : D l = 0) :
    D (u / z ^ 5) = 0 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have he := congrArg D hz
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    hl, mul_zero, add_zero, nsmul_eq_mul, smul_eq_mul] at he
  have hd : D z = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_left
      (pow_ne_zero _ hz0)
  simp [Derivation.leibniz_div, Derivation.leibniz_pow, hd, hu]

theorem weighted_constant [Fintype J] (D : Derivation ℚ E E)
    (a u z : J → E) (l : E) (ha : ∀ j, D (a j) = 0) (hu : ∀ j, D (u j) = 0)
    (hz : ∀ j, z j ^ 6 = 1 + l ^ 6) (hl : D l = 0) :
    D (∑ j, a j * (u j / z j ^ 5)) = 0 := by
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Derivation.leibniz, branch_constant D (hu j) (hz j) hl, ha, smul_zero, smul_zero, add_zero]

/-- The components of the pullback of Xω. -/
def theta (D : Derivation ℚ E E) (x y : E) := x / (2 * y) * D x

private theorem dy (D : Derivation ℚ E E) {x y : E} (he : y ^ 2 = x ^ 3 + 1) (hy : y ≠ 0) :
    D y = 3 * x ^ 2 * D x / (2 * y) := by
  have rel := congrArg D he
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add,
    Derivation.map_one_eq_zero, add_zero] at rel
  apply (eq_div_iff (mul_ne_zero (by norm_num) hy)).mpr
  norm_num at rel
  linear_combination rel

theorem theta_closed (B C : Derivation ℚ E E) (comm : Function.Commute B C)
    {x y : E} (he : y ^ 2 = x ^ 3 + 1) (hy : y ≠ 0) :
    B (theta C x y) = C (theta B x y) := by
  have two (D : Derivation ℚ E E) : D 2 = 0 := by
    rw [show (2 : E) = 1 + 1 by norm_num, map_add]
    simp
  simp only [theta, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul, two,
    dy _ he hy, comm x]
  ring

variable [Fintype I]

/-- The vector field corresponding to H dc ∧ dλ in the ordered coordinates
b, c, λ. Expressed in any finite index notation with a distinguished b. -/
def axis (b : I) (H : E) (i : I) : E := by
  classical
  exact if i = b then H else 0

theorem axis_div (d : I → Derivation ℚ E E) (b : I) (H : E) :
    (∑ i, d i (axis b H i)) = d b H := by
  classical
  simp [axis, apply_ite (d _)]

theorem axis_term (d : I → Derivation ℚ E E) (b : I) (x y H : E) :
    pointTerm d x y (axis b H) = H * theta (d b) x y := by
  classical
  simp only [pointTerm, axis, ite_mul, zero_mul, Fintype.sum_ite_eq', theta]
  ring

/-- The correction to β, with u denoting the coordinate c itself. -/
def correction (d : I → Derivation ℚ E E) (b c : I) (u H x y : E) (i : I) : E :=
  axis c (u * H * theta (d b) x y) i - axis b (u * H * theta (d c) x y) i

/-- Equation (23) paired with θ. This is the divergence of −θ ∧ (cH dλ). -/
theorem correction_div (d : I → Derivation ℚ E E) (b c : I)
    (comm : Function.Commute (d b) (d c)) {u H x y : E}
    (hub : d b u = 0) (huc : d c u = 1) (hb : d b H = 0) (hc : d c H = 0)
    (he : y ^ 2 = x ^ 3 + 1) :
    (∑ i, d i (correction d b c u H x y i)) = pointTerm d x y (axis b H) := by
  by_cases hy : y = 0
  · simp [hy, correction, theta, axis, pointTerm]
  simp only [correction, map_sub, Finset.sum_sub_distrib, axis_div, axis_term,
    Derivation.leibniz, smul_eq_mul, hub, huc, hb, hc, theta_closed _ _ comm he hy]
  ring

theorem subtract_closed (d : I → Derivation ℚ E E) (b : I)
    {H : E} (hb : d b H = 0) {w : I → E} (hw : ∑ i, d i (w i) = 0) :
    (∑ i, d i (w i - axis b H i)) = 0 := by
  simp only [map_sub, Finset.sum_sub_distrib, hw, axis_div, hb, sub_zero]

theorem subtract_term (d : I → Derivation ℚ E E) (x y : E) (w h : I → E) :
    pointTerm d x y (fun i => w i - h i) = pointTerm d x y w - pointTerm d x y h := by
  simp only [pointTerm, sub_mul, Finset.sum_sub_distrib, mul_sub]

variable [Fintype J]

/-- Subtract the exact infinity contribution even at points reached by
other branches. The subtracted coefficient may be zero. -/
theorem corrected_identity (d : I → Derivation ℚ E E) (b c : I)
    (comm : Function.Commute (d b) (d c)) {u : E}
    (hub : d b u = 0) (huc : d c u = 1) (H a y : J → E)
    (hb : ∀ j, d b (H j) = 0) (hc : ∀ j, d c (H j) = 0)
    (he : ∀ j, y j ^ 2 = a j ^ 3 + 1)
    (v : I → E) (w : J → I → E) (f : E)
    (hf : f = (∑ i, d i (v i)) + ∑ j, pointTerm d (a j) (y j) (w j)) :
    f = (∑ i, d i (v i + ∑ j, correction d b c u (H j) (a j) (y j) i)) +
      ∑ j, pointTerm d (a j) (y j) (fun i => w j i - axis b (H j) i) := by
  have hsum :
      (∑ i, d i (∑ j, correction d b c u (H j) (a j) (y j) i)) =
        ∑ j, pointTerm d (a j) (y j) (axis b (H j)) := by
    simp only [map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => correction_div d b c comm hub huc (hb j) (hc j) (he j)
  simp only [hf, map_add, Finset.sum_add_distrib, hsum, subtract_term, Finset.sum_sub_distrib]
  ring

variable [Algebra K E]

/-- Extract the supported identity needed in `Orbits.bounded_identity`. The
support requirement applies only to terms still contributing after (23).
It ignores all terms with Y = 0 and all constant points. -/
theorem corrected_supported (d : I → Derivation ℚ E E) (b c : I)
    (comm : Function.Commute (d b) (d c)) {u : E}
    (hub : d b u = 0) (huc : d c u = 1) (H a y : J → E)
    (hb : ∀ j, d b (H j) = 0) (hc : ∀ j, d c (H j) = 0)
    (he : ∀ j, y j ^ 2 = a j ^ 3 + 1)
    (v : I → E) (w : J → I → E) (hw : ∀ j, ∑ i, d i (w j i) = 0) (f : E)
    (hf : f = (∑ i, d i (v i)) + ∑ j, pointTerm d (a j) (y j) (w j))
    (S P : Polynomial K) (n : ℕ) (r α s g : K)
    (hs : ∀ j, pointTerm d (a j) (y j) (fun i => w j i - axis b (H j) i) ≠ 0 →
      ∃ t ∈ FieldBounds.slots S P n E, ∃ z : E, z ^ 6 = Polynomial.aeval t P ∧
        (a j, y j) = FieldBounds.point r α s g t z) :
    ∃ (U : Type) (_ : Fintype U) (a' y' : U → E),
      MovingAt d f a' y' ∧ Supported S P n r α s g a' y' := by
  classical
  let W (j : J) (i : I) := w j i - axis b (H j) i
  let term (j : J) := pointTerm d (a j) (y j) (W j)
  let keep := Finset.univ.filter (fun j => term j ≠ 0)
  have hk (j : keep) : term j ≠ 0 := (Finset.mem_filter.mp j.2).2
  have hsum : (∑ j : keep, term j) = ∑ j, term j := by
    refine (Finset.sum_attach keep term).trans ?_
    apply Finset.sum_subset (Finset.subset_univ keep)
    intro j _ hn
    by_contra hj
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  let V (i : I) := v i + ∑ j, correction d b c u (H j) (a j) (y j) i
  refine ⟨keep, inferInstance, fun j => a j, fun j => y j, ?_, fun j => hs j (hk j)⟩
  refine ⟨fun j => he j, ?_, V, fun j => W j, fun j => subtract_closed d b (hb j) (hw j), ?_⟩
  · intro j h
    exact hk j (by simp [term, pointTerm, h])
  · change f = (∑ i, d i (V i)) + ∑ j : keep, term j
    rw [hsum]
    exact corrected_identity d b c comm hub huc H a y hb hc he v w f hf

end EllipticPoints.Infinity
