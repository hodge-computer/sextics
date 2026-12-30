import HodgeComputer.Constructions.EllipticPoints.FrameSections
import Mathlib.RingTheory.Smooth.Basic

/-!
# Infinitesimal lifting on the projective charts

An explicit first order Taylor formula produces a lift across any
square-zero ideal. The gradient generates the unit ideal in every
normalized chart by the Jacobian calculation on the cone.
-/

noncomputable section
namespace EllipticPoints.Projective
open MvPolynomial

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem gradient_one (x : Index → B) {i : Index} (hi : x i = 1) :
    ∃ v : Index → B, ∑ j, v j * grad x F j = 1 := by
  obtain ⟨n,hn⟩ := variable_in_radical i
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
  refine ⟨aeval x ∘ v,?_⟩
  have h := congrArg (aeval x) hv
  simpa only [map_sum, map_mul, map_pow, aeval_X, hi, one_pow, grad, Function.comp_apply] using h

theorem taylor_linear (x v : Index → B) {t : B} (ht : t^2 = 0) (p : P) :
    aeval (x + t • v) p = aeval x p + t * ∑ j, v j * grad x p j := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [grad]
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add]
    simp only [grad, map_add, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hd : ∑ j, v j * grad x (p * MvPolynomial.X i) j =
        x i * ∑ j, v j * grad x p j + aeval x p * v i := by
      simp only [grad, pderiv_mul, map_add, map_mul, aeval_X, mul_add,
        Finset.sum_add_distrib, mul_left_comm (v _) (aeval x p), ← Finset.mul_sum]
      have h₁ : ∑ j, v j * (aeval x (pderiv j p) * x i) =
          x i * ∑ j, v j * aeval x (pderiv j p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h₁]
      simp [pderiv_X, Pi.single_apply, apply_ite (aeval x)]
    rw [hd, map_mul, hp, aeval_X, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (v i * ∑ j, v j * grad x p j) * ht

variable (L : Ideal B) (hL : L ^ 2 = ⊥)

include hL in
theorem sqzero_product {a b : B} (ha : Ideal.Quotient.mkₐ ℂ L a = 0)
    (hb : Ideal.Quotient.mkₐ ℂ L b = 0) : a*b = 0 := by
  have h : a*b ∈ L*L :=
    Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha) (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  rwa [← pow_two,hL,Ideal.mem_bot] at h

include hL in
theorem unit_over_one {a : B} (ha : Ideal.Quotient.mkₐ ℂ L a = 1) : IsUnit a := by
  have h : Ideal.Quotient.mkₐ ℂ L (a-1) = 0 := by rw [map_sub, ha, map_one, sub_self]
  have hn : IsNilpotent (a-1) := ⟨2, (pow_two _).trans (sqzero_product L hL h h)⟩
  simpa only [sub_add_cancel] using hn.isUnit_add_one

include hL in
theorem lift_equation {i : Index} (z : Index → B ⧸ L) (hi : z i = 1) (hz : equation z = 0) :
    ∃ y : Index → B, equation y = 0 ∧ IsUnit (y i) ∧ (Ideal.Quotient.mkₐ ℂ L) ∘ y = z := by
  let π := Ideal.Quotient.mkₐ ℂ L
  choose x hx using fun j => Ideal.Quotient.mkₐ_surjective ℂ L (z j)
  have hπ : π ∘ x = z := funext hx
  have h₀ : π (aeval x F) = 0 := by rw [eval_map, hπ, eval_F, hz]
  obtain ⟨v,hv⟩ := gradient_one z hi
  choose w hw using fun j => Ideal.Quotient.mkₐ_surjective ℂ L (-v j)
  have h₁ : π (1 + ∑ j, w j * grad x F j) = 0 := by
    simp only [map_add, map_one, map_sum, map_mul, grad_map, hπ, show ∀ j, π (w j) = -v j from hw,
      neg_mul, Finset.sum_neg_distrib, hv, add_neg_cancel]
  let y := x + (aeval x F) • w
  have hy : π ∘ y = z := by
    funext j
    simp only [y, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      h₀, zero_mul, add_zero]
    exact hx j
  refine ⟨y,?_,unit_over_one L hL ((congrFun hy i).trans hi),hy⟩
  have ht := (pow_two _).trans (sqzero_product L hL h₀ h₀)
  rw [← eval_F, show y = _ from rfl, taylor_linear x w ht]
  simpa only [mul_add, mul_one] using sqzero_product L hL h₀ h₁

end EllipticPoints.Projective
