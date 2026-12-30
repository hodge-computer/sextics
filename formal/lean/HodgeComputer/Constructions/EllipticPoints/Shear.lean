import HodgeComputer.Constructions.EllipticPoints.Interior

/-!
# Horizontality of projective volume forms

Replacing a list of one-forms D by D + xθ leaves all contractions
beginning with x unchanged. This accounts for the differential of
a nonconstant transition function between projective charts.
-/

noncomputable section
namespace EllipticPoints.Interior

variable {I A E : Type} [CommRing A] [Ring E] [Algebra A E]

def shear (D : I → E) (x : I → A) (θ : E) : I → E := fun i => D i + x i • θ

structure Transverse (D : I → E) (θ : E) : Prop where
  sq : θ * θ = 0
  swap : ∀ i, D i * θ = -(θ * D i)

namespace Transverse
variable {D : I → E} {θ : E} (h : Transverse D θ)
include h

theorem square (y : E) : θ * (θ * y) = 0 := by rw [← mul_assoc, h.sq, zero_mul]

theorem switch (i : I) (y : E) : D i * (θ * y) = -(θ * (D i * y)) := by
  rw [← mul_assoc, h.swap, neg_mul, mul_assoc]

variable (x a b : I → A)

theorem shear₀ (l : List I) :
    w₀ (shear D x θ) l = w₀ D l + θ * w₁ D x l := by
  induction l with
  | nil => simp [w₀,w₁]
  | cons i l ih =>
    rw [w₀, ih, w₀, w₁]
    simp only [shear, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, h.square, h.switch]
    module

theorem shear₁ (l : List I) :
    w₁ (shear D x θ) a l = w₁ D a l - θ * w₂ D x a l := by
  induction l with
  | nil => simp [w₁,w₂]
  | cons i l ih =>
    rw [w₁, ih, h.shear₀, w₁, w₂]
    simp only [shear, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, h.square, h.switch]
    module

theorem shear₂ (l : List I) :
    w₂ (shear D x θ) a b l = w₂ D a b l + θ * w₃ D x a b l := by
  induction l with
  | nil => simp [w₂,w₃]
  | cons i l ih =>
    rw [w₂, ih, h.shear₁, h.shear₁, w₂, w₃]
    simp only [shear, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, h.square, h.switch]
    module

theorem horizontal₁ (l : List I) : w₁ (shear D x θ) x l = w₁ D x l := by
  rw [h.shear₁, diag₂, mul_zero, sub_zero]

theorem horizontal₂ (l : List I) : w₂ (shear D x θ) x a l = w₂ D x a l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [w₂, ih, h.horizontal₁, h.shear₁, w₂]
    simp only [shear, add_mul, smul_mul_assoc]
    module

theorem horizontal₃ (l : List I) : w₃ (shear D x θ) x a b l = w₃ D x a b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [w₃, ih, h.horizontal₂, h.horizontal₂, h.shear₂, w₃]
    simp only [shear, add_mul, smul_mul_assoc]
    module

end Transverse
end EllipticPoints.Interior
