import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! Interpolation on the three singular conics. We use a commutative
ring so the identity also applies to the first variation of the roots. -/

noncomputable section
namespace SymmetricSexticResidual.ThreeConics

section
variable {R : Type*} [CommRing R]

/-- Conic in a diagonal frame and the shifts in its two discriminants. -/
structure Data (R : Type*) where
  S : R
  T : R
  x : R
  y : R
  R₀ : R
  N : R
  k : R

namespace Data

variable (p : Data R)

def map {K : Type*} [CommRing K] (φ : R →+* K) : Data K :=
  ⟨φ p.S, φ p.T, φ p.x, φ p.y, φ p.R₀, φ p.N, φ p.k⟩

def α := p.x - p.R₀
def β := p.y - p.N
def d := p.k*p.x*p.β - p.y*p.α
def P := p.S*p.x^2 + p.T*p.y^2
def γ := p.S*p.x*p.α + p.k*p.T*p.y*p.β
def V (t : R) := 1+p.k*t
def l (t : R) := p.x+t*p.α
def n (t : R) := p.y+p.k*t*p.β
def h (t : R) := p.V t*p.S*p.l t^2+(1+t)*p.T*p.n t^2
def j (t : R) := p.V t*p.S*p.x*p.l t+(1+t)*p.T*p.y*p.n t
def m (X Y t : R) := ((1+t)*X-t*p.R₀)*(p.V t*Y-p.k*t*p.N)
def h₁ := p.k*p.S*p.x^2+p.T*p.y^2+2*p.γ
def h₂ := p.S*(p.α^2+2*p.k*p.x*p.α)+p.T*(p.k^2*p.β^2+2*p.k*p.y*p.β)
def h₃ := p.k*p.S*p.α^2+p.k^2*p.T*p.β^2
def g' (t : R) := -(p.h₁+2*p.h₂*t+3*p.h₃*t^2)
def g'' (t : R) := -(2*p.h₂+6*p.h₃*t)
def m' (X Y t : R) :=
  (X-p.R₀)*(p.V t*Y-p.k*t*p.N) + ((1+t)*X-t*p.R₀)*p.k*(Y-p.N)

theorem expand (t : R) : p.h t = p.P+p.h₁*t+p.h₂*t^2+p.h₃*t^3 := by
  unfold h V l n P h₁ h₂ h₃ γ
  ring

/-- Lagrange interpolation evaluated with the derivative of -h. -/
theorem interpolate (r w : Fin 3 → R)
    (hr : ∀ i, p.h (r i) = 0) (hw : ∀ i, w i * p.g' (r i) = 1)
    (hd : ∀ i j, i ≠ j → IsUnit (r i - r j)) (a b c : R) :
    ∑ i, w i * (a+b*r i-p.h₃*c*r i^2) = c := by
  let Q := fun z : R => a + b*z - p.h₃*c*z^2
  let D := fun u z : R => -(p.h₁+p.h₂*(u+z)+p.h₃*(u^2+u*z+z^2))
  have eval (i j : Fin 3) :
      w i * Q (r i) * D (r i) (r j) = if i = j then Q (r j) else 0 := by
    split
    · next he =>
      subst j
      have hh : D (r i) (r i) = p.g' (r i) := by unfold D g'; ring
      rw [hh,mul_right_comm,hw,one_mul]
    · next he =>
      have hz : D (r i) (r j) = 0 := by
        apply (hd i j he).mul_right_inj.mp
        rw [mul_zero]
        dsimp only [D]
        have h₀ := hr i
        have h₁' := hr j
        rw [expand] at h₀ h₁'
        linear_combination h₁' - h₀
      rw [hz,mul_zero]
  have van (j : Fin 3) : ∑ i, w i * Q (r i) * D (r i) (r j) = Q (r j) := by
    simp only [eval, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let C := ∑ i, w i * Q (r i)
  have quadratic (i j : Fin 3) (hij : i ≠ j) :
      (∑ n, w n * Q (r n) * (p.h₂+p.h₃*(r n+r i+r j))) =
        -b + p.h₃*c*(r i+r j) := by
    apply (hd i j hij).mul_right_inj.mp
    have h₀ := van i
    have h₁' := van j
    simp only [Fin.sum_univ_three, D] at h₀ h₁' ⊢
    generalize hw0 : w 0 * Q (r 0) = z0 at *
    generalize hw1 : w 1 * Q (r 1) = z1 at *
    generalize hw2 : w 2 * Q (r 2) = z2 at *
    dsimp only [Q] at h₀ h₁'
    linear_combination h₁' - h₀
  have hc : p.h₃ * C = p.h₃*c := by
    apply (hd 1 2 (by decide)).mul_right_inj.mp
    have e := quadratic 0 1 (by decide)
    have f := quadratic 0 2 (by decide)
    simp only [C, Fin.sum_univ_three] at e f ⊢
    linear_combination e - f
  have le : p.h₃*(r 2-r 0)*(r 2-r 1) = -p.g' (r 2) := by
    have h₀ : p.h₁+p.h₂*(r 2+r 0)+p.h₃*((r 2)^2+r 2*r 0+(r 0)^2) = 0 := by
      apply (hd 2 0 (by decide)).mul_right_inj.mp
      have e := hr 2
      have f := hr 0
      rw [expand] at e f
      linear_combination e - f
    have h₁' : p.h₁+p.h₂*(r 2+r 1)+p.h₃*((r 2)^2+r 2*r 1+(r 1)^2) = 0 := by
      apply (hd 2 1 (by decide)).mul_right_inj.mp
      have e := hr 2
      have f := hr 1
      rw [expand] at e f
      linear_combination e - f
    have s : p.h₂ + p.h₃ * (r 2 + r 0 + r 1) = 0 := by
      apply (hd 0 1 (by decide)).mul_right_inj.mp
      linear_combination h₀ - h₁'
    unfold g'
    linear_combination -h₀ + (r 0-r 2)*s
  change C = c
  linear_combination -w 2*(r 2-r 0)*(r 2-r 1)*hc +
    w 2*(C-c)*le - (C-c)*hw 2

def target (X Y e c : R) :=
  p.α*(Y-p.y)+p.k*p.β*X - c*X*Y + p.d*e

/-- On a singular member, both shifted factors of m can be
removed without introducing denominators at U=0 and V=0. -/
private lemma replace (X Y t e : R) (he : (p.k-1)*e = 1) (hh : p.h t = 0) :
    p.j t * p.m X Y t = (1+t)*p.V t *
      (p.j t*(X-p.x)*(Y-p.y)+t*p.d*(p.S*p.l t*(X-p.x)-p.T*p.n t*(Y-p.y)+
      e*(p.k*p.S*p.l t^2+p.T*p.n t^2))) := by
  have hc : p.x*p.n t-p.y*p.l t = t*p.d := by unfold n l d; ring
  have hx : p.j t*p.l t = -(1+t)*p.T*p.n t*t*p.d := by
    unfold h at hh
    unfold j
    linear_combination p.x*hh - (1+t)*p.T*p.n t*hc
  have hy : p.j t*p.n t = p.V t*p.S*p.l t*t*p.d := by
    unfold h at hh
    unfold j
    linear_combination p.y*hh + p.V t*p.S*p.l t*hc
  have hb : p.j t*p.l t*p.n t = (1+t)*p.V t*t*p.d*e*
      (p.k*p.S*p.l t^2+p.T*p.n t^2) := by
    have hv : p.k*(1+t)-p.V t = p.k-1 := by unfold V; ring
    linear_combination e*(p.k*(1+t)*p.l t*hy - p.V t*p.n t*hx) -
      p.j t*p.l t*p.n t*he - e*p.j t*p.l t*p.n t*hv
  rw [show p.m X Y t = (p.l t+(1+t)*(X-p.x))*(p.n t+p.V t*(Y-p.y)) by
    unfold m l n V α β; ring]
  linear_combination hb + (1+t)*(X-p.x)*hy + p.V t*(Y-p.y)*hx

private def q₀ (X Y e : R) :=
  p.k*(p.S*p.x*p.α+p.T*p.y*p.β)*(X-p.x)*(Y-p.y) +
    p.d*(p.S*p.α*(X-p.x)-p.k*p.T*p.β*(Y-p.y)+
      2*e*p.k*(p.S*p.x*p.α+p.T*p.y*p.β))

private def q₁ (e : R) := p.d*e*p.h₃

private lemma reduce (X Y t e c : R) (he : (p.k-1)*e = 1)
    (hc : p.P*c = p.γ) (hh : p.h t = 0) :
    p.j t * p.m X Y t = t^2*(1+t)*p.V t *
      ((p.q₀ X Y e - p.h₂*(X-p.x)*(Y-p.y) - p.h₁*p.target X Y e c) +
        (p.q₁ e - p.h₃*(X-p.x)*(Y-p.y) - p.h₂*p.target X Y e c)*t -
        p.h₃*p.target X Y e c*t^2) := by
  rw [p.replace X Y t e he hh]
  rw [p.expand] at hh
  have h₁' : (p.k*p.S*p.x^2+p.T*p.y^2+p.γ)*(X-p.x)*(Y-p.y) +
      p.d*(p.S*p.x*(X-p.x)-p.T*p.y*(Y-p.y)+e*(p.k*p.S*p.x^2+p.T*p.y^2)) =
        p.P*p.target X Y e c+p.h₁*(X-p.x)*(Y-p.y) := by
    unfold target h₁ P d γ
    unfold P γ at hc
    linear_combination X*Y*hc + p.S*p.x^2*(p.k*p.x*p.β-p.y*p.α)*he
  have hs : p.j t*(X-p.x)*(Y-p.y)+t*p.d*(p.S*p.l t*(X-p.x)-p.T*p.n t*(Y-p.y)+
      e*(p.k*p.S*p.l t^2+p.T*p.n t^2)) =
      p.P*(X-p.x)*(Y-p.y) + t*(p.P*p.target X Y e c+p.h₁*(X-p.x)*(Y-p.y)) +
      t^2*p.q₀ X Y e + t^3*p.q₁ e := by
    rw [← h₁']
    unfold q₀ q₁ j h₃ V l n P γ
    ring
  rw [hs]
  linear_combination (1+t)*p.V t*((X-p.x)*(Y-p.y)+t*p.target X Y e c)*hh

theorem residues (X Y e c : R) (he : (p.k-1)*e = 1) (hc : p.P*c = p.γ)
    (r b : Fin 3 → R) (hr : ∀ i, p.h (r i) = 0) (hd : ∀ i j, i ≠ j → IsUnit (r i-r j))
    (hder : ∀ i, IsUnit (p.g' (r i))) (ht : ∀ i, IsUnit ((r i)^2*(1+r i)*p.V (r i)))
    (hb : ∀ i, p.j (r i)*p.m X Y (r i) =
      (r i)^2*(1+r i)*p.V (r i)*p.g' (r i)*b i) :
    ∑ i, b i = p.target X Y e c := by
  choose w hw using fun i => (hder i).exists_left_inv
  have hz := p.interpolate r w hr hw hd
    (p.q₀ X Y e-p.h₂*(X-p.x)*(Y-p.y)-p.h₁*p.target X Y e c)
    (p.q₁ e-p.h₃*(X-p.x)*(Y-p.y)-p.h₂*p.target X Y e c) (p.target X Y e c)
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  have h := hb i
  rw [p.reduce X Y (r i) e c he hc (hr i), mul_assoc _ (p.g' _) (b i)] at h
  have hi := (ht i).mul_right_inj.mp h
  rw [hi,← mul_assoc,hw,one_mul]

end Data
end
end SymmetricSexticResidual.ThreeConics
