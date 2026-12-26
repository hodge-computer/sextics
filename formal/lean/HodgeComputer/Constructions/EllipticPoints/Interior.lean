import Mathlib.Tactic.Module
import Mathlib.Algebra.Algebra.Basic

/-!
# Interior products of an ordered exterior monomial

The entries D i are one-forms in an algebra E. The functions w₁,…,w₄
are the successive contractions of their ordered product against columns
of scalars. Contraction of a prepended one-form gives a uniform proof
of all the signs, including repeated indices.
-/

noncomputable section
namespace EllipticPoints.Interior

variable {I A E : Type} [CommRing A] [Ring E] [Algebra A E]

def w₀ (D : I → E) : List I → E
  | [] => 1
  | i :: l => D i * w₀ D l

def w₁ (D : I → E) (a : I → A) : List I → E
  | [] => 0
  | i :: l => a i • w₀ D l - D i * w₁ D a l

def w₂ (D : I → E) (a b : I → A) : List I → E
  | [] => 0
  | i :: l => a i • w₁ D b l - b i • w₁ D a l + D i * w₂ D a b l

def w₃ (D : I → E) (a b c : I → A) : List I → E
  | [] => 0
  | i :: l => a i • w₂ D b c l - b i • w₂ D a c l + c i • w₂ D a b l - D i * w₃ D a b c l

def w₄ (D : I → E) (a b c d : I → A) : List I → E
  | [] => 0
  | i :: l => a i • w₃ D b c d l - b i • w₃ D a c d l + c i • w₃ D a b d l -
      d i • w₃ D a b c l + D i * w₄ D a b c d l

variable (D : I → E) (a b c d : I → A)

theorem diag₂ (l : List I) : w₂ D a a l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [w₂, sub_self, ih, mul_zero, zero_add]

theorem diag₃ (l : List I) : w₃ D a b b l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [w₃, diag₂, smul_zero, sub_add_cancel, ih, mul_zero, sub_zero]

structure Exterior (D : I → E) : Prop where
  sq : ∀ i, D i * D i = 0
  swap : ∀ i j, D i * D j = -(D j * D i)

namespace Exterior
variable {D} (h : Exterior D)
include h

theorem vanish (i : I) (x : E) : D i * (D i * x) = 0 := by
  rw [← mul_assoc, h.sq, zero_mul]

theorem cross (i j : I) (x : E) : D i * (D j * x) = -(D j * (D i * x)) := by
  rw [← mul_assoc, h.swap i j, neg_mul, mul_assoc]

theorem wedge₀ {p : I} {l : List I} (hp : p ∈ l) : D p * w₀ D l = 0 := by
  induction l with
  | nil => cases hp
  | cons i l ih =>
    rw [w₀]
    rcases List.mem_cons.mp hp with rfl | ht
    · exact h.vanish _ _
    · rw [h.cross, ih ht, mul_zero, neg_zero]

theorem wedge₁ {p : I} {l : List I} (hp : p ∈ l) : D p * w₁ D a l = a p • w₀ D l := by
  induction l with
  | nil => cases hp
  | cons i l ih =>
    rw [w₁, w₀, mul_sub, mul_smul_comm]
    rcases List.mem_cons.mp hp with rfl | ht
    · rw [h.vanish, sub_zero]
    · rw [h.wedge₀ ht, smul_zero, h.cross, ih ht, mul_smul_comm, sub_neg_eq_add, zero_add]

theorem wedge₂ {p : I} {l : List I} (hp : p ∈ l) :
    D p * w₂ D a b l = b p • w₁ D a l - a p • w₁ D b l := by
  induction l with
  | nil => cases hp
  | cons i l ih =>
    simp only [w₂, w₁, mul_add, mul_sub, mul_smul_comm]
    rcases List.mem_cons.mp hp with rfl | ht
    · rw [h.vanish]
      module
    · rw [h.wedge₁ b ht, h.wedge₁ a ht, h.cross, ih ht, mul_sub, mul_smul_comm, mul_smul_comm]
      module

theorem wedge₃ {p : I} {l : List I} (hp : p ∈ l) :
    D p * w₃ D a b c l = a p • w₂ D b c l - b p • w₂ D a c l + c p • w₂ D a b l := by
  induction l with
  | nil => cases hp
  | cons i l ih =>
    simp only [w₃, w₂, mul_sub, mul_add, mul_smul_comm]
    rcases List.mem_cons.mp hp with rfl | ht
    · rw [h.vanish]
      module
    · rw [h.wedge₂ b c ht, h.wedge₂ a c ht, h.wedge₂ a b ht, h.cross, ih ht]
      simp only [mul_sub, mul_add, mul_smul_comm]
      module

theorem wedge₄ {p : I} {l : List I} (hp : p ∈ l) :
    D p * w₄ D a b c d l = -a p • w₃ D b c d l + b p • w₃ D a c d l -
      c p • w₃ D a b d l + d p • w₃ D a b c l := by
  induction l with
  | nil => cases hp
  | cons i l ih =>
    simp only [w₄, w₃, mul_sub, mul_add, mul_smul_comm]
    rcases List.mem_cons.mp hp with rfl | ht
    · rw [h.vanish]
      module
    · rw [h.wedge₃ b c d ht, h.wedge₃ a c d ht, h.wedge₃ a b d ht, h.wedge₃ a b c ht,
        h.cross, ih ht]
      simp only [mul_sub, mul_add, mul_smul_comm, neg_smul, mul_neg]
      module

end Exterior
end EllipticPoints.Interior
