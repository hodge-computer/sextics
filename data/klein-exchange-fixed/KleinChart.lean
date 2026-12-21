import HodgeComputer.Constructions.DoubleOctic.Lift
import Mathlib.Tactic.FinCases
import Proposal.KleinRadial
import HodgeComputer.Constructions.DoubleOctic.Tower

/-!
# Passing from the first five quadratic coordinates to the pencil

Write f = (F, a, b, U, V, 14Q), where all five quadratic entries have
been scaled by 14. The sole relation needed is c² = ab. Differentiating
it expresses the row for c, and the determinant of the remaining
change of variables cancels the factor c.
The change of variables adapts the Jacobian argument of fqlx.
Prepared with OpenAI Codex.
-/

namespace KleinPencilJac

open Matrix
noncomputable section

variable {K : Type*} [Field K]

def change (a b y ℓ k : K) : Matrix (Fin 6) (Fin 6) K :=
  !![1, 0, 0, 0, 0, 0;
     0, 2*y*ℓ^2, 2*y*ℓ^2, ℓ, ℓ, 0;
     0, -1, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0;
     0, 4*b*k, 4*a*k, 0, 0, 0;
     0, -(b*k), -(a*k), 0, 0, 1]

theorem det_change (a b y ℓ k : K) :
    (change a b y ℓ k).det = -8 * (a+b) * ℓ * k := by
  simp [change, det_succ_row_zero, submatrix_apply, Fin.sum_univ_succ, Fin.succAbove]
  ring

def pencil (f : Fin 6 → K) (c : K) : Fin 6 → K :=
  ![f 0, (f 3 + f 4) / (-(2 * (f 1 + f 2))), f 2 - f 1,
    f 3 - f 4, 4 * c, f 5 - c]

def matrix (f : Fin 6 → K) (c : K) :=
  change (f 1) (f 2) (f 3 + f 4) (-(2 * (f 1 + f 2)))⁻¹ (2*c)⁻¹

variable [CharZero K] {f : Fin 6 → K} {c : K}

theorem cross (d : Derivation ℤ K K) (hr : f 1 * f 2 = c^2) (hc : c ≠ 0) :
    d c = (2*c)⁻¹ * (f 1 * d (f 2) + f 2 * d (f 1)) := by
  have h := congrArg d hr
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  rw [h, ← mul_assoc 2 c, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hc)]

theorem column (d : Derivation ℤ K K) (hr : f 1 * f 2 = c^2)
    (hc : c ≠ 0) (hl : -(2 * (f 1 + f 2)) ≠ 0) (i : Fin 6) :
    d (pencil f c i) = ∑ k, matrix f c i k * d (f k) := by
  have h₂ : d 2 = 0 := by simpa using d.map_natCast 2
  have h₄ : d 4 = 0 := by simpa using d.map_natCast 4
  have ha : f 1 + f 2 ≠ 0 := by simpa using hl
  fin_cases i <;>
    simp [pencil, matrix, change, Fin.sum_univ_succ, Derivation.leibniz_div,
      Derivation.leibniz, cross d hr hc, h₂, h₄] <;>
    field_simp <;> ring

theorem transform (d : Fin 6 → Derivation ℤ K K) (hr : f 1 * f 2 = c^2)
    (hc : c ≠ 0) (hl : -(2 * (f 1 + f 2)) ≠ 0) :
    (of fun i j => d j (pencil f c i)).det =
      2 / c * (of fun i j => d j (f i)).det := by
  have h : (of fun i j => d j (pencil f c i)) =
      matrix f c * of fun i j => d j (f i) := by
    ext i j
    exact column (d j) hr hc hl i
  rw [h, det_mul, matrix, det_change]
  congr 1
  have ha : f 1 + f 2 ≠ 0 := by simpa using hl
  field_simp
  ring

end
end KleinPencilJac

/-!
## The squared Jacobian in the protected sextic coordinates

Input p consists of h, the final coordinate z₅, and then z₀ through z₄.
The four last pencil coordinates are exactly L, W, u and v.
-/

namespace KleinDiscriminant

open KleinRadix KleinAngular KleinMinor KleinEnergy KleinRadial KleinPencilJac
open PolynomialEncoding.SignedExpressions

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def chart (p : ℕ → K) := pencil (first p) (ringEval p c)

theorem factors (s P B D m w : K) (hd : D = 14 * m ^ 2)
    (he : 7 * ((256 * 14 ^ 3 * s - P)^2 + B) = 1024 * 14 ^ 6 * w ^ 2) :
    (-8 * 14^3 * m * w)^2 = D / 32 * ((256*14^3*s - P)^2 + B) := by
  rw [hd]
  linear_combination -(m^2 / 16) * he

variable (p : ℕ → K) (d : Fin 6 → Derivation ℤ K K)
  (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0)
  (hd : ∀ j i, ringEval p (inc j i) = d j (p i))
  (hc : ringEval p c ≠ 0) (hl : ringEval p x ≠ 0)

include hh hu hd hc hl

theorem angular_det : (jac d (chart p)).det =
    -8 * 14^3 * ringEval p m * ringEval p omegaF := by
  have hr : first p 1 * first p 2 = ringEval p c ^ 2 := rank p hh hu
  have hL : -(2 * (first p 1 + first p 2)) ≠ 0 := by
    change -(2 * (ringEval p a + ringEval p b)) ≠ 0
    simpa only [x, eval_neg, eval_mul, eval_add, ringEval, Nat.cast_ofNat] using hl
  change (Matrix.of fun i j => d j (pencil (first p) (ringEval p c) i)).det = _
  rw [transform d hr hc hL]
  change 2 / ringEval p c * (jac d (first p)).det = _
  rw [determinant p hh hu d hd]
  field_simp
  ring

/-- The unreduced formulas on the original six variables. The two
rational denominators required by the calculation are c and x. -/
theorem square : (jac d (chart p)).det ^ 2 =
    ringEval p D / 32 *
      ((256 * 14^3 * ringEval p F - ringEval p polyP)^2 + ringEval p polyE) := by
  rw [angular_det p d hh hu hd hc hl]
  exact factors _ _ _ _ _ _ (cross_square p hh hu) (KleinRadial.energy p hh hu)

end
end KleinDiscriminant

/-!
## The normal derivative on the new chart

The angular derivation Ω kills the five tangential coordinates.
Inverting the Jacobian therefore gives Ω = Ω(F) ∂ₛ. This identity
also applies to the quartic difference, which varies with s.
-/

namespace KleinNormal

open KleinRadix KleinAngular KleinTangent KleinMinor KleinEnergy KleinRadial KleinDiscriminant
  PolynomialEncoding.SignedExpressions Matrix DoubleOctic.Legal

noncomputable section

variable {K : Type*} [Field K] (p : ℕ → K)
  (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0)
  (d : Fin 6 → Derivation ℤ K K) (hd : ∀ j i, ringEval p (inc j i) = d j (p i))

include hh hu hd

theorem fixed (e : E) (hg : grade (diff velocity e) = some 2)
    (ht : test 2 (2^48) (reduce (diff velocity e)) = true) :
    angular p d (ringEval p e) = 0 := by
  rw [← diff_eval _ _ _ (acts p d hd)]
  exact KleinTangent.zero _ hh hu _ _ (by decide) hg ht

theorem straight (i : Fin 6) :
    angular p d (chart p i) = if i = 0 then ringEval p omegaF else 0 := by
  have h (e : E) := fixed p hh hu d hd e
  fin_cases i
  · change angular p d (ringEval p F) = ringEval p omegaF
    exact (diff_eval _ _ _ (acts p d hd) _).symm
  · have hx := h x (by decide +kernel) (by decide +kernel)
    have hy := h y (by decide +kernel) (by decide +kernel)
    have eq : chart p 1 = ringEval p y / ringEval p x := by
      change (ringEval p U + ringEval p V) / (-(2 * (ringEval p a + ringEval p b))) = _
      simp only [x, y, eval_add, eval_neg, ringEval, Nat.cast_ofNat]
    change angular p d (chart p 1) = 0
    rw [eq, Derivation.leibniz_div, hx, hy]
    simp
  · exact h L (by decide +kernel) (by decide +kernel)
  · exact h W (by decide +kernel) (by decide +kernel)
  · change angular p d (4 * ringEval p c) = 0
    simpa only [u, eval_mul, ringEval, Nat.cast_ofNat] using
      h u (by decide +kernel) (by decide +kernel)
  · exact h v (by decide +kernel) (by decide +kernel)

theorem normal (hj : (jac d (chart p)).det ≠ 0) (z : K) :
    angular p d z =
      ringEval p omegaF * DoubleOctic.Pullback.coords d (jac d (chart p))⁻¹ 0 z := by
  let M := jac d (chart p)
  let w := fun j => ringEval p (direction j)
  have hw (i : Fin 6) : (M *ᵥ w) i = if i = 0 then ringEval p omegaF else 0 := by
    rw [← straight p hh hu d hd, angular_apply]
    exact dotProduct_comm _ _
  have hi : M⁻¹ *ᵥ (M *ᵥ w) = w := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj), one_mulVec]
  have hv (j : Fin 6) : ringEval p (direction j) = M⁻¹ j 0 * ringEval p omegaF := by
    change w j = _
    rw [← hi, mulVec, dotProduct]
    simp only [hw, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [angular_apply, DoubleOctic.Pullback.chain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv]
  change M⁻¹ i 0 * ringEval p omegaF * d i z = ringEval p omegaF * (M⁻¹ i 0 * d i z)
  ring

end
end KleinNormal
