import Proposal.Splitting

/-!
# Simple roots of the original quartic

Use the coordinate a to differentiate in the constant term of the
normalized equation. Its derivative is nonzero, so every root is
simple. We write the polynomial derivative on each root in a form
that no longer contains the constant term.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Sheets

open Plane

variable {K : Type} [Field K]

def Root (a q Q p R : K) : Prop :=
  R^4 + Q/2*R^3 + base a q Q p*R^2 + p^6 = 0

def gradient (a q Q p R : K) := 4*R^3 + 3*(Q/2)*R^2 + 2*base a q Q p*R

def slope (Q p R : K) := 2*R^3 + Q/2*R^2 - 2*p^6/R

def rate (Q p R : K) := 6*R^2 + Q*R + 2*p^6/R^2

def density (Q p R : K) := R^2*rate Q p R / (slope Q p R)^3

variable [CharZero K] {y a q Q p R : K}

omit [CharZero K] in
theorem Root.ne (hr : Root a q Q p R) (hp : p ≠ 0) : R ≠ 0 := by
  intro h; simp [Root,h,hp] at hr

theorem Root.gradient_eq (hr : Root a q Q p R) (hR : R ≠ 0) :
    gradient a q Q p R = slope Q p R := by
  unfold gradient slope
  unfold Root at hr
  field_simp
  linear_combination 4*hr

section Variation

variable (c : Chart K ![y,a,q,Q,p]) (hr : Root a q Q p R)
include c hr

theorem gradient_derivative :
    gradient a q Q p R*c.D 1 R + base₁ a Q p*R^2 = 0 := by
  have hd := congrArg (c.D 1) hr
  simp [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_div,
    dnum _ 2,c.d₃,c.d₄,dbase c] at hd
  unfold gradient
  linear_combination hd

theorem gradient_ne : gradient a q Q p R ≠ 0 := by
  have hn := mul_ne_zero (dbase_ne c) (pow_ne_zero 2 (hr.ne (c.ne 4)))
  intro h
  apply hn
  simpa only [h,zero_mul,zero_add] using gradient_derivative c hr

theorem slope_ne : slope Q p R ≠ 0 := by
  rw [← hr.gradient_eq (hr.ne (c.ne 4))]
  exact gradient_ne c hr

theorem dR : c.D 1 R = -base₁ a Q p*R^2 / slope Q p R := by
  apply (eq_div_iff (slope_ne c hr)).mpr
  rw [← hr.gradient_eq (hr.ne (c.ne 4))]
  linear_combination gradient_derivative c hr

theorem reciprocal : c.D 1 (1/R) = base₁ a Q p * (1/slope Q p R) := by
  have hR := hr.ne (c.ne 4)
  have hn := slope_ne c hr
  rw [Derivation.leibniz_div,dR c hr,Derivation.map_one_eq_zero]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem inverse_slope :
    c.D 1 (1/slope Q p R) = base₁ a Q p * density Q p R := by
  have hR := hr.ne (c.ne 4)
  have hn := slope_ne c hr
  have he : c.D 1 (slope Q p R) = rate Q p R * c.D 1 R := by
    simp [slope,rate,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_div,
      dnum _ 2,c.d₃,c.d₄]
    field_simp
    ring
  rw [Derivation.leibniz_div,Derivation.map_one_eq_zero,he,dR c hr,density]
  simp only [smul_eq_mul]
  field_simp
  ring

end Variation
end OffPaired.Sheets

