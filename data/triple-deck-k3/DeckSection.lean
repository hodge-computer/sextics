import Proposal.DeckDirections
import Proposal.DeckPresent
import HodgeComputer.Constructions.DoubleOctic.Expansion

/-!
# A transverse slice through the split presentation
-/

namespace Deck.Section
open MvPolynomial Deck.Shape Deck.Grading Deck.Labels Deck.Sample Deck.Directions
  KoszulTrace.KoszulMatrix DoubleOctic.Specializes DoubleOctic.Directions
noncomputable section

def filtered (v : Fin 6 → Poly ℚ) (i : Fin 6) : Poly ℚ :=
  cut (column i) (v i)

theorem polar_cut (hY : Shaped Y) (v : Fin 6 → Poly ℚ) :
    cut degree (polar Y v) = polar Y (filtered v) := by
  simp only [polar, filtered, map_add, (hY _).cut_mul]
  rw [show degree - column 0 = column 1 by decide,
      show degree - column 1 = column 0 by decide,
      show degree - column 2 = column 3 by decide,
      show degree - column 3 = column 2 by decide,
      show degree - column 4 = column 5 by decide,
      show degree - column 5 = column 4 by decide]

variable {K : Type} [Field K]

theorem polar_scale (Y v : Fin 6 → Poly K) (c : K) :
    polar Y (fun j => c • v j) = c • polar Y v := by
  simp only [polar, smul_add, mul_smul_comm]

theorem polar_sum {ι : Type} [Fintype ι] (Y : Fin 6 → Poly K)
    (v : ι → Fin 6 → Poly K) :
    polar Y (fun j => ∑ i, v i j) = ∑ i, polar Y (v i) := by
  simp only [polar, Finset.mul_sum, Finset.sum_add_distrib]

theorem lifts (hY : Shaped Y) (a : Label degree) :
    ∃ v : Fin 6 → Poly ℚ, Shaped v ∧ polar Y v = monomial a.val 1 := by
  obtain ⟨v, hv⟩ := preimages _ (row_mem a)
  refine ⟨fun i => (24 : ℚ)⁻¹ • filtered v i, fun i => (pure_cut _ _).smul _, ?_⟩
  rw [polar_scale, ← polar_cut hY, hv, mono_row, show (24 : Poly ℚ) = C (24 : ℚ) by rw [map_ofNat],
      ← smul_eq_C_mul, map_smul, inv_smul_smul₀ (by norm_num : (24 : ℚ) ≠ 0)]
  exact ((pure_monomial a.val 1).regrade a.property).cut_eq

abbrev Param := Label degree
abbrev Axis := Option Param

def basis (h : Shaped Y) (i : Param) : Fin 6 → Poly ℚ := Classical.choose (lifts h i)

theorem basis_shape (h : Shaped Y) (i : Param) : Shaped (basis h i) :=
  (Classical.choose_spec (lifts h i)).1

theorem basis_polar (h : Shaped Y) (i : Param) : polar Y (basis h i) = monomial i.val 1 :=
  (Classical.choose_spec (lifts h i)).2

variable {L : Type} [Field L] [CharZero L] (h : Shaped Y)

def liftTo (L : Type) [Field L] [CharZero L] (v : Fin 6 → Poly ℚ) (j : Fin 6) : Poly L :=
  MvPolynomial.map (algebraMap ℚ L) (v j)

theorem lift_shape {v : Fin 6 → Poly ℚ} (hv : Shaped v) : Shaped (liftTo L v) :=
  fun i => (hv i).map _

def motion (x : Axis → L) (j : Fin 6) : Poly L :=
  x none • liftTo L Z j + ∑ i : Param, x (some i) • liftTo L (basis h i) j

def model (x : Axis → L) (j : Fin 6) : Poly L :=
  liftTo L Y j + motion h x j

theorem motion_shape (hZ : Shaped Z) (x : Axis → L) : Shaped (motion h x) :=
  fun i => ((lift_shape hZ i).smul _).add
    (pure_sum _ _ (fun j _ => (lift_shape (basis_shape h j) i).smul _))

theorem model_shape (hZ : Shaped Z) (x : Axis → L) : Shaped (model h x) :=
  fun i => (lift_shape h i).add (motion_shape h hZ x i)

theorem model_deriv (d : Derivation ℤ L L) (x : Axis → L) (j : Fin 6) :
    vertical d (model h x j) = motion h (d ∘ x) j := by
  simp only [model, motion, liftTo, map_sum, map_add, smul_eq_C_mul,
    vertical_map_zero d (DoubleOctic.Differential.rat_zero d), Derivation.leibniz,
    vertical_C, smul_eq_mul, zero_mul, zero_add, Function.comp_apply, mul_comm]

theorem polar_mapped (t : Test ℚ L) (V : Fin 6 → Poly L) (W : Fin 6 → Poly ℚ)
    (hv : ∀ i, t.Poly (V i) (Y i)) :
    t.Poly (polar V (liftTo L W)) (polar Y W) :=
  t.poly_add (t.poly_add (t.poly_add (t.poly_add (t.poly_add
    (t.poly_mul (hv 0) (t.poly_fixed (W 1))) (t.poly_mul (hv 1) (t.poly_fixed (W 0))))
      (t.poly_mul (hv 2) (t.poly_fixed (W 3)))) (t.poly_mul (hv 3) (t.poly_fixed (W 2))))
      (t.poly_mul (hv 4) (t.poly_fixed (W 5)))) (t.poly_mul (hv 5) (t.poly_fixed (W 4)))

theorem scalar_at (t : Test ℚ L) {a : L} {b : ℚ} (ha : t.rel a b) (p : Poly ℚ) :
    t.Poly (a • MvPolynomial.map (algebraMap ℚ L) p) (b • p) := by
  intro i
  rw [coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, coeff_map]
  exact t.mul ha (t.scalar _)

theorem motion_at (t : Test ℚ L) {x : Axis → L} {y : Axis → ℚ}
    (hx : ∀ i, t.rel (x i) (y i)) (j : Fin 6) :
    t.Poly (motion h x j) (y none • Z j + ∑ i, y (some i) • basis h i j) :=
  t.poly_add (scalar_at t (hx none) (Z j)) (t.poly_sum _ fun i =>
    scalar_at t (hx (some i)) (basis h i j))

theorem model_at {x : Axis → L} (hx : AlgebraicIndependent ℚ x) (j : Fin 6) :
    (Test.atPoint hx 0).Poly (model h x j) (Y j) := by
  let t := Test.atPoint hx 0
  simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using!
    t.poly_add (t.poly_fixed (Y j)) (motion_at h t (Test.variable_at hx 0) j)

def tangent (V : Fin 6 → Poly L) : Matrix Param Param L :=
  Matrix.of fun i j => (polar V (liftTo L (basis h j))).coeff i.val

def rhs (V : Fin 6 → Poly L) (i : Param) : L :=
  (polar V (liftTo L Z)).coeff i.val

def velocity (V : Fin 6 → Poly L) : Axis → L :=
  fun k => k.elim (tangent h V).det (fun i => -(tangent h V).cramer (rhs V) i)

theorem tangent_at {x : Axis → L} (hx : AlgebraicIndependent ℚ x) :
    (Test.atPoint hx 0).Mat (tangent h (model h x)) 1 := by
  intro i j
  simpa only [basis_polar, coeff_monomial, Matrix.one_apply, Subtype.val_inj, eq_comm] using!
    polar_mapped (Test.atPoint hx 0) (model h x) (basis h j) (model_at h hx) i.val

theorem rhs_at {x : Axis → L} (hx : AlgebraicIndependent ℚ x) (i : Param) :
    (Test.atPoint hx 0).rel (rhs (model h x) i) 0 := by
  simpa only [stationary] using!
    polar_mapped (Test.atPoint hx 0) (model h x) Z (model_at h hx) i.val

theorem velocity_at {x : Axis → L} (hx : AlgebraicIndependent ℚ x) (i : Axis) :
    (Test.atPoint hx 0).rel (velocity h (model h x) i) ((Pi.single none 1 : Axis → ℚ) i) := by
  cases i
  · simpa only [Pi.single_eq_same, Matrix.det_one] using!
      (Test.atPoint hx 0).det (tangent_at h hx)
  · rename_i i
    simpa only [Pi.single_apply, reduceCtorEq, ite_false, Pi.zero_apply, neg_zero] using!
      (Test.atPoint hx 0).neg
        (DoubleOctic.Expansion.cramer_at _ (tangent_at h hx) (w := 0) (rhs_at h hx) i)

theorem vertical_at {x : Axis → L} (hx : AlgebraicIndependent ℚ x) (j : Fin 6) :
    (Test.atPoint hx 0).Poly (motion h (velocity h (model h x)) j) (Z j) := by
  simpa [Pi.single_apply] using motion_at h _ (velocity_at h hx) j

theorem polar_add (V W U : Fin 6 → Poly K) :
    polar V (fun i => W i + U i) = polar V W + polar V U := by
  simp only [polar, mul_add]
  abel

theorem polar_motion (V : Fin 6 → Poly L) (x : Axis → L) :
    polar V (motion h x) = x none • polar V (liftTo L Z) +
      ∑ i : Param, x (some i) • polar V (liftTo L (basis h i)) := by
  unfold motion
  rw [polar_add, polar_scale, polar_sum]
  simp only [polar_scale]

theorem coefficients_motion (V : Fin 6 → Poly L) (x : Axis → L) :
    coefficients degree (polar V (motion h x)) =
      x none • rhs V + (tangent h V).mulVec (fun i => x (some i)) := by
  funext i
  have add (p q : Poly L) : (p + q).coeff i.val = p.coeff i.val + q.coeff i.val := rfl
  simp only [polar_motion, coefficients, add, coeff_sum, coeff_smul, smul_eq_mul,
    Pi.add_apply, Pi.smul_apply, tangent, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]

theorem vertical_zero (V : Fin 6 → Poly L) :
    coefficients degree (polar V (motion h (velocity h V))) = 0 := by
  rw [coefficients_motion]
  change (tangent h V).det • rhs V + (tangent h V).mulVec (-((tangent h V).cramer (rhs V))) = 0
  rw [Matrix.mulVec_neg, Matrix.mulVec_cramer, add_neg_cancel]

theorem transverse {x : Axis → L} (hx : AlgebraicIndependent ℚ x) (w : Param → L) :
    ∃ z : Axis → L, coefficients degree (polar (model h x) (motion h z)) = w := by
  obtain ⟨b, hb⟩ :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Test.atPoint hx 0).unit (tangent_at h hx)) w
  refine ⟨fun i => i.elim 0 b, ?_⟩
  simpa only [coefficients_motion, Option.elim_none, Option.elim_some, zero_smul,
    zero_add] using hb

end
end Deck.Section
