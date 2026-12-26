import Proposal.Pencil
import Proposal.Weierstrass
import HodgeComputer.Constructions.PolynomialCurves.AmbientPullback

/-! The normalized equation of the lifted family is the one obtained
from the sparse cubic. The coordinate change transfers ambient primitives
with no loss in the numerator. -/
noncomputable section
namespace CycleJet
open ResidueCalculus AmbientCurve
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem peel {n : ℕ} (J : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ j, J 0 j = if j = 0 then 1 else 0) :
    J.det = (J.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) ?_]
  · simp [h]
  · intro j _ hj
    rw [h, ite_eq_right hj, mul_zero, zero_mul]

omit [CharZero K] in
theorem vertical_det (J : Matrix (Fin 5) (Fin 5) K)
    (h0 : ∀ j, J 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j, J 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j, J 2 j = if j = 2 then 1 else 0) :
    J.det = J 3 3 * J 4 4 - J 3 4 * J 4 3 := by
  rw [peel J h0, peel _ ?_, peel _ ?_, Matrix.det_fin_two]
  · rfl
  · intro j
    fin_cases j <;> simp only [Matrix.submatrix_apply] <;>
      change J 2 _ = _ <;> rw [h2] <;> rfl
  · intro j
    fin_cases j <;> simp only [Matrix.submatrix_apply] <;>
      change J 1 _ = _ <;> rw [h1] <;> rfl

namespace Pencil
variable {k : Type} [Field k] [CharZero k] (w : Pencil K)

structure Data (p q z v h : K) : Prop where
  a : w.a = p^6+(z^3)^2
  b : w.b = q^6+(z^3)^2
  c : w.c = 1+v^6
  d : w.d = z*(z^3*p*q/2)
  e : w.e = z*(q^3*v/2)
  f : w.f = z*(p*v/2)
  t : w.h = h

omit [CharZero k] in
theorem compare_model (p q z : K) (v h : k) (φ : k →+* K)
    (g : w.Data p q z (φ v) (φ h)) :
    MvPolynomial.eval₂Hom φ ![p,q,z^3,w.X,w.Y] (Weierstrass.equation v h) = w.W := by
  unfold W
  rw [g.a,g.b,g.c,g.d,g.e,g.f,g.t, descend_four, descend_six]
  simp only [Weierstrass.equation, map_pow, map_mul, map_neg, map_add, map_sub, map_one,
    map_ofNat, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, map_inv₀, P, Q, S, M,
    div_eq_mul_inv]
  rfl

def source (k : Type) [Field k] : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2

theorem simple_pole (p q z : K) (v h : k) (φ : k →+* K)
    (g : w.Data p q z (φ v) (φ h))
    (D : Fin 5 → Derivation ℤ K K) (hD : ∀ i j, Function.Commute (D i) (D j))
    (hc : ∀ i c, D i (φ c) = 0)
    (h0 : ∀ i, D i p = if i = 0 then 1 else 0)
    (h1 : ∀ i, D i q = if i = 1 then 1 else 0)
    (h2 : ∀ i, D i (z^3) = if i = 2 then 1 else 0)
    (h3 : w.Vertical (D 3)) (h4 : w.Vertical (D 4))
    (hj : jac (D 3) (D 4) w.x w.y = 1)
    (ha : w.A ≠ 0) (hb : w.beta ≠ 0) (he : w.E ≠ 0) :
    ∃ V : Fin 5 → K, fieldDivergence D V = p^2*q^2*z^3 / w.U := by
  let f : Fin 5 → K := ![p,q,z^3,w.X,w.Y]
  let J : Matrix (Fin 5) (Fin 5) K := Matrix.of fun i j => D j (f i)
  have hdet : J.det = jac (D 3) (D 4) w.X w.Y :=
    vertical_det J h0 h1 h2
  have hne : J.det ≠ 0 := by
    have h1' : jac (D 3) (D 4) w.j w.t ≠ 0 := by
      intro e
      rw [w.jac1 h3 h4, e, mul_zero] at hj
      exact zero_ne_one hj
    have h2' : jac (D 3) (D 4) w.Z w.t ≠ 0 := by
      intro e
      have e' := w.jac2 h3 h4
      rw [e, mul_zero] at e'
      exact mul_ne_zero (mul_ne_zero two_ne_zero ha) h1' e'
    rw [hdet, w.jac3 h3 h4]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero (mul_ne_zero (by norm_num) hb) (by norm_num))
      (div_ne_zero (mul_ne_zero (by norm_num) hb) (by norm_num))) (mul_ne_zero two_ne_zero he)) h2'
  have hW := w.density h3 h4
  rw [hj, mul_one, ← hdet] at hW
  have hnum : MvPolynomial.eval₂Hom φ f (source k) = p^2*q^2*z^3 := by
    simp only [source, map_mul, map_pow, MvPolynomial.eval₂Hom_X']
    rfl
  have hden : MvPolynomial.eval₂Hom φ f (Weierstrass.equation v h) = w.W :=
    w.compare_model p q z v h φ g
  have heq : p^2*q^2*z^3 / w.U = J.det * (MvPolynomial.eval₂Hom φ f (source k) /
      MvPolynomial.eval₂Hom φ f (Weierstrass.equation v h) ^ 1) := by
    rw [hnum, hden, pow_one, hW, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    field_simp
  rw [heq]
  apply reframe D f hD J (fun _ _ => rfl) hne
  intro E _ hE hC
  exact substitute φ f E (fun i c => hC i _ (fun j => hc j c)) hE
    (source k) _ 1 (Weierstrass.integrate v h (source k) 1)

end Pencil
end CycleJet
