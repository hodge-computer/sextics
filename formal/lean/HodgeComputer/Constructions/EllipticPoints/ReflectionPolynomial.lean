import HodgeComputer.Constructions.EllipticPoints.FrameChange

/-!
# The involution on the cone

Negating d,e,v preserves F and negates the numerator P. Differentiating
a polynomial after this substitution introduces one sign per derivative.
-/

noncomputable section
namespace EllipticPoints.Projective.Reflection
open MvPolynomial Interior

variable {A : Type} [CommRing A]

def ε (i : Index) : A := if i.val < 3 then 1 else -1

def changeSign (x : Index → A) (i : Index) : A := ε i * x i

theorem ε_sq (i : Index) : (ε i : A) * ε i = 1 := by
  unfold ε
  split <;> simp

theorem ε_unit (i : Index) : IsUnit (ε i : A) :=
  isUnit_of_mul_isUnit_left ((ε_sq (A := A) i).symm ▸ isUnit_one)

theorem twice (x : Index → A) : changeSign (changeSign x) = x := by
  funext i
  rw [changeSign,changeSign,← mul_assoc,ε_sq,one_mul]

variable [Algebra ℂ A]

theorem fixed_F (x : Index → A) : equation (changeSign x) = equation x := by
  simp [equation,changeSign,ε]
  ring

theorem neg_P (x : Index → A) :
    aeval (changeSign x) numerator = -aeval x numerator := by
  simp [numerator,changeSign,ε]
  ring

def reflect : P →ₐ[ℂ] P := aeval (changeSign (MvPolynomial.X (R := ℂ) (σ := Index)))

theorem map_ε {B : Type} [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (i : Index) :
    φ (ε i) = ε i := by
  unfold ε
  split <;> simp

theorem eval_reflect (x : Index → A) (p : P) :
    aeval x (reflect p) = aeval (changeSign x) p := by
  have he : aeval x ∘ changeSign (MvPolynomial.X (R := ℂ) (σ := Index)) = changeSign x := by
    funext j
    rw [Function.comp_apply,changeSign,map_mul,map_ε,changeSign]
    exact congrArg _ (aeval_X _ j)
  rw [reflect,eval_map,he]

theorem reflect_F : reflect F = F := by
  rw [reflect,eval_F,fixed_F,← eval_F,aeval_X_left_apply]

theorem reflect_P : reflect numerator = -numerator := by
  rw [reflect,neg_P,aeval_X_left_apply]

theorem ε_const (i j : Index) : pderiv i (ε j : P) = 0 := by
  unfold ε
  split <;> simp

theorem derivative (p : P) (i : Index) :
    pderiv i (reflect p) = ε i * reflect (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [reflect]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    have he : reflect (MvPolynomial.X j) = ε j * MvPolynomial.X j := aeval_X _ _
    have hd : pderiv i (reflect (MvPolynomial.X j)) =
        ε i * reflect (pderiv i (MvPolynomial.X j)) := by
      rw [he,pderiv_mul,ε_const,zero_mul,zero_add]
      by_cases h : j = i
      · subst j
        simp
      · simp [pderiv_X,h]
    rw [map_mul,pderiv_mul,hp,hd,pderiv_mul,map_add,map_mul,map_mul]
    ring

theorem reflect_derivative (p : P) (i : Index) :
    reflect (pderiv i p) = ε i * pderiv i (reflect p) := by
  rw [derivative,← mul_assoc,ε_sq,one_mul]

theorem partial_sign (x : Index → A) (p : P) (i : Index) :
    grad (changeSign x) p i = ε i * grad x (reflect p) i := by
  rw [grad,← eval_reflect,reflect_derivative,map_mul,map_ε,grad]

theorem grad_F (x : Index → A) (i : Index) :
    grad (changeSign x) F i = ε i * grad x F i := by rw [partial_sign,reflect_F]

theorem grad_P (x : Index → A) (i : Index) :
    grad (changeSign x) numerator i = -(ε i * grad x numerator i) := by
  rw [partial_sign,reflect_P,grad,map_neg,map_neg,mul_neg,grad]

theorem diagonal_F (x : Index → A) (i : Index) :
    grad (changeSign x) (pderiv i F) i = grad x (pderiv i F) i := by
  rw [partial_sign,reflect_derivative,reflect_F,grad,pderiv_mul,ε_const,zero_mul,zero_add,
    map_mul,map_ε,← mul_assoc,ε_sq,one_mul,grad]

end EllipticPoints.Projective.Reflection
