import HodgeComputer.Constructions.EllipticPoints.Shear
import HodgeComputer.Constructions.EllipticPoints.ExteriorForms

/-!
# Transformation laws on overlaps

The unit changing the frame may vary with the point. Its differential
contributes a shear, which disappears in horizontal forms.
-/

noncomputable section
namespace EllipticPoints.Interior

variable {I A B : Type} [CommRing A] [Ring B] [Algebra A B]

section
variable (t : A) (D : I → B) (a b c : I → A)

theorem scale₀ (l : List I) : w₀ (t • D) l = (t^l.length) • w₀ D l := by
  induction l with
  | nil => simp [w₀]
  | cons i l ih =>
    rw [w₀, ih, w₀, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul,
      List.length_cons, pow_succ']

theorem scale₁ (l : List I) : t • w₁ (t • D) a l = t^l.length • w₁ D a l := by
  induction l with
  | nil => simp [w₁]
  | cons i l ih =>
    rw [w₁, scale₀, w₁, Pi.smul_apply, smul_mul_assoc, ← mul_smul_comm, ih, mul_smul_comm,
      List.length_cons, pow_succ]
    module

theorem scale₂ (l : List I) : t^2 • w₂ (t • D) a b l = t^l.length • w₂ D a b l := by
  induction l with
  | nil => simp [w₂]
  | cons i l ih =>
    rw [w₂, w₂, Pi.smul_apply, smul_add, smul_sub, smul_comm (t^2) (a i),
      smul_comm (t^2) (b i), ← mul_smul_comm, ih, pow_two, mul_smul, mul_smul, scale₁, scale₁,
      smul_mul_assoc, mul_smul_comm, List.length_cons, pow_succ]
    module

theorem scale₃ (l : List I) : t^3 • w₃ (t • D) a b c l = t^l.length • w₃ D a b c l := by
  induction l with
  | nil => simp [w₃]
  | cons i l ih =>
    rw [w₃, w₃, Pi.smul_apply, smul_sub, smul_add, smul_sub,
      smul_comm (t^3) (a i), smul_comm (t^3) (b i), smul_comm (t^3) (c i),
      ← mul_smul_comm, ih, pow_succ' t 2, mul_smul, mul_smul, mul_smul,
      scale₂, scale₂, scale₂, smul_mul_assoc, mul_smul_comm, List.length_cons, pow_succ]
    module

theorem left₁ (l : List I) : w₁ D (t • a) l = t • w₁ D a l := by
  induction l with
  | nil => simp [w₁]
  | cons i l ih =>
    rw [w₁, ih, w₁, Pi.smul_apply, smul_eq_mul, mul_smul, mul_smul_comm, smul_sub]

theorem left₂ (l : List I) : w₂ D (t • a) b l = t • w₂ D a b l := by
  induction l with
  | nil => simp [w₂]
  | cons i l ih =>
    rw [w₂, ih, left₁, w₂, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
    module

theorem left₃ (l : List I) : w₃ D (t • a) b c l = t • w₃ D a b c l := by
  induction l with
  | nil => simp [w₃]
  | cons i l ih =>
    rw [w₃, ih, left₂, left₂, w₃, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
    module

end

variable [Algebra ℂ A] (t : A) (x a b : I → A)

theorem dx_scale : dx ∘ (t • x) = shear (t • (dx ∘ x)) x (dx t) := by
  funext i
  simp only [shear, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]

theorem cross_scale : Transverse (t • (dx ∘ x)) (dx t) := by
  refine ⟨dx_sq _, fun i => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, smul_mul_assoc, dx_anticomm, smul_neg, mul_smul_comm]

theorem frame₂ (ht : IsUnit t) (l : List I) (hl : l.length = 6) :
    w₂ (dx ∘ (t • x)) (t • x) a l = t^5 • w₂ (dx ∘ x) x a l := by
  rw [dx_scale, left₂, (cross_scale t x).horizontal₂]
  apply ht.smul_left_cancel.mp
  rw [smul_smul, ← pow_two, scale₂, hl, smul_smul, ← pow_succ']

theorem frame₃ (ht : IsUnit t) (l : List I) (hl : l.length = 6) :
    w₃ (dx ∘ (t • x)) (t • x) a b l = t^4 • w₃ (dx ∘ x) x a b l := by
  rw [dx_scale, left₃, (cross_scale t x).horizontal₃]
  apply (ht.pow 2).smul_left_cancel.mp
  rw [smul_smul, ← pow_succ, scale₃, hl, smul_smul, ← pow_add]

end EllipticPoints.Interior
