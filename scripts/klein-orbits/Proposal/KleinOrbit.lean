import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Frobenius periods, full tangent rank and the projected lifting obstruction

The three linear algebra inputs are supplied by the separate coefficient calculations.
No smoothness assertion or protected certificate is assumed as an axiom.
-/
namespace KleinOrbit

section Periods

variable {G : Type*} [Group G]

theorem period_one (x : G) : x^5 = x ↔ x^4 = 1 := by
  rw [pow_succ]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul x).symm)
  · intro h
    rw [h,one_mul]

theorem period_two (x : G) : (x^5)^5 = x ↔ x^24 = 1 := by
  rw [← pow_mul]
  change x^(24+1) = x ↔ _
  rw [pow_succ]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul x).symm)
  · intro h
    rw [h,one_mul]

theorem period_three (x : G) : ((x^5)^5)^5 = x ↔ x^124 = 1 := by
  rw [← pow_mul, ← pow_mul]
  change x^(124+1) = x ↔ _
  rw [pow_succ]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul x).symm)
  · intro h
    rw [h,one_mul]

end Periods

open Module LinearMap

section Rigidity

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- The symmetry directions exhaust every coefficient motion. -/
theorem full_kernel (g : U →ₗ[K] V) (D : V →ₗ[K] W)
    (hV : finrank K V = 462) (hg : finrank K (range g) = 51)
    (hD : finrank K (range D) = 411) (h : ∀ u, D (g u) = 0) :
    range g = ker D := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u,rfl⟩
    exact h u
  · have H := D.finrank_range_add_finrank_ker
    omega

theorem motion_is_symmetry (g : U →ₗ[K] V) (D : V →ₗ[K] W)
    (hV : finrank K V = 462) (hg : finrank K (range g) = 51)
    (hD : finrank K (range D) = 411) (h : ∀ u, D (g u) = 0)
    {v : V} (hv : D v = 0) : ∃ u, g u = v := by
  change v ∈ range g
  rw [full_kernel g D hV hg hD h]
  exact hv

omit [FiniteDimensional K V] in
/-- Independent projected discrepancies in the directions of five and t
cannot be absorbed by an arbitrary matrix or correction variation. -/
theorem projected_obstruction (D : V →ₗ[K] W) (a b : W →ₗ[K] K)
    (ha : ∀ v, a (D v) = 0) (hb : ∀ v, b (D v) = 0)
    {X Y : W} (hd : a X*b Y - a Y*b X ≠ 0)
    {r s : K} {v : V} (h : D v + r • (X - Y) + s • Y = 0) :
    r = 0 ∧ s = 0 := by
  have x := congrArg a h
  have y := congrArg b h
  simp only [map_add, map_sub, map_smul, smul_eq_mul, ha, hb, map_zero, zero_add] at x y
  have hr : r = 0 := by
    apply (mul_eq_zero.mp (show (a X*b Y - a Y*b X)*r = 0 from ?_)).resolve_left hd
    linear_combination b Y * x - a Y * y
  refine ⟨hr, ?_⟩
  apply (mul_eq_zero.mp (show (a X*b Y - a Y*b X)*s = 0 from ?_)).resolve_left hd
  linear_combination (a X - a Y)*y - (b X - b Y)*x

/-- Rank-nullity for the five-dimensional auxiliary fiber of a smooth
curve, expressed in the 520 coordinates of the generator images. -/
theorem curve_kernel_dim (D : V →ₗ[K] W)
    (hV : finrank K V = 520) (hD : finrank K (range D) = 515) :
    finrank K (ker D) = 5 := by
  have h := D.finrank_range_add_finrank_ker
  omega

/-- If the ambient generator variations give 195 independent compatible
motions, every infinitesimal embedded motion comes from them. -/
theorem ambient_motion (g : U →ₗ[K] V) (D : V →ₗ[K] W)
    (hV : finrank K V = 520) (hg : finrank K (range g) = 195)
    (hD : finrank K (range D) = 325) (h : ∀ u, D (g u) = 0)
    {v : V} (hv : D v = 0) : ∃ u, g u = v := by
  have e : range g = ker D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨u,rfl⟩
      exact h u
    · have H := D.finrank_range_add_finrank_ker
      omega
  change v ∈ range g
  rw [e]
  exact hv

end Rigidity
section Join
variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

/-- Joining restrictions of a character vector is lossless if the
stacked exponent map is carried to identity plus zero rows. -/
theorem join_exact (f : V →+ W) (decode : W →+ V) (test : W →+ U)
    (left : ∀ v, decode (f v) = v)
    (zero : ∀ v, test (f v) = 0)
    (joint : ∀ x y, decode x = decode y → test x = test y → x = y)
    (w : W) : test w = 0 ↔ ∃! v, f v = w := by
  constructor
  · intro hw
    refine ⟨decode w, joint _ _ (left _) ((zero _).trans hw.symm), ?_⟩
    intro v hv
    exact (left v).symm.trans (congrArg decode hv)
  · rintro ⟨v,rfl,_⟩
    exact zero v

end Join
end KleinOrbit
