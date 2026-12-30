import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Regularity at a finite point

Rational functions with no pole at a form a subring. We use the reduced
denominator to test membership, so cancellations are allowed.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
open scoped Polynomial

variable {K : Type} [Field K]

private theorem eval_ne_of_dvd {a : K} {p q : K[X]} (h : p ∣ q) (hq : q.eval a ≠ 0) :
    p.eval a ≠ 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [Polynomial.eval_mul] at hq
  exact left_ne_zero_of_mul hq

/-- The local ring of the affine line at a finite point. -/
def regularAt (a : K) : Subring (RatFunc K) where
  carrier := {f | f.denom.eval a ≠ 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {f g} hf hg := eval_ne_of_dvd (denom_add_dvd f g)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hf hg)
  mul_mem' {f g} hf hg := eval_ne_of_dvd (denom_mul_dvd f g)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hf hg)
  neg_mem' {f} hf := by
    have h : (-f).denom ∣ f.denom := (denom_dvd f.denom_ne_zero).mpr
      ⟨-f.num, by rw [map_neg, neg_div, f.num_div_denom]⟩
    exact eval_ne_of_dvd h hf

theorem mem_regularAt (a : K) (f : RatFunc K) :
    f ∈ regularAt a ↔ f.denom.eval a ≠ 0 := Iff.rfl

theorem regular_C (a b : K) : C b ∈ regularAt a := by
  simp [mem_regularAt]

theorem regular_X (a : K) : X ∈ regularAt a := by
  simp [mem_regularAt]

theorem regular_poly (a : K) (p : K[X]) :
    algebraMap K[X] (RatFunc K) p ∈ regularAt a := by
  simp [mem_regularAt]

theorem regular_inv (a : K) (p : K[X]) (hp : p.eval a ≠ 0) :
    (algebraMap K[X] (RatFunc K) p)⁻¹ ∈ regularAt a := by
  rw [mem_regularAt]
  apply eval_ne_of_dvd (denom_inv_dvd _)
  simpa using hp

end EllipticPoints
