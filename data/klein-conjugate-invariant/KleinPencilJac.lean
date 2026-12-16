import HodgeComputer.Constructions.DoubleOctic.Lift
import Mathlib.Tactic.FinCases

/-!
# Passing from the first five quadratic coordinates to the pencil

Write f = (F, a, b, U, V, 14Q), where all five quadratic entries have
been scaled by 14. The sole relation needed is c² = ab. Differentiating
it expresses the row for c, and the determinant of the remaining
change of variables cancels the factor c.
Prepared with OpenAI Codex.
-/

namespace KleinPencilJac

open Matrix
noncomputable section

variable {K : Type*} [Field K]

def change (a b w ℓ k t : K) : Matrix (Fin 6) (Fin 6) K :=
  !![1, 0, 0, 0, 0, 0;
     0, w*ℓ^2, -(w*ℓ^2), ℓ, -ℓ, 0;
     0, -2*t, -2*t, 0, 0, 0;
     0, 0, 0, t, t, 0;
     0, 4*b*k*t, 4*a*k*t, 0, 0, 0;
     0, -(b*k*t), -(a*k*t), 0, 0, t]

theorem det_change (a b w ℓ k t : K) :
    (change a b w ℓ k t).det = -16 * (b-a) * ℓ * k * t^4 := by
  simp [change, det_succ_row_zero, submatrix_apply, Fin.sum_univ_succ, Fin.succAbove]
  ring

def pencil (f : Fin 6 → K) (c : K) : Fin 6 → K :=
  ![f 0, (f 3 - f 4) / (f 2 - f 1), -(2 * (f 1 + f 2)) / 14,
    (f 3 + f 4) / 14, 4 * c / 14, (f 5 - c) / 14]

def matrix (f : Fin 6 → K) (c : K) :=
  change (f 1) (f 2) (f 3 - f 4) (f 2 - f 1)⁻¹ (2*c)⁻¹ 14⁻¹

variable [CharZero K] {f : Fin 6 → K} {c : K}

theorem cross (d : Derivation ℤ K K) (hr : f 1 * f 2 = c^2) (hc : c ≠ 0) :
    d c = (2*c)⁻¹ * (f 1 * d (f 2) + f 2 * d (f 1)) := by
  have h := congrArg d hr
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  rw [h, ← mul_assoc 2 c, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hc)]

theorem column (d : Derivation ℤ K K) (hr : f 1 * f 2 = c^2)
    (hc : c ≠ 0) (hl : f 2 - f 1 ≠ 0) (i : Fin 6) :
    d (pencil f c i) = ∑ k, matrix f c i k * d (f k) := by
  have h₂ : d 2 = 0 := by simpa using d.map_natCast 2
  have h₄ : d 4 = 0 := by simpa using d.map_natCast 4
  have h₁₄ : d 14 = 0 := by simpa using d.map_natCast 14
  fin_cases i <;>
    simp [pencil, matrix, change, Fin.sum_univ_succ, Derivation.leibniz_div,
      Derivation.leibniz, cross d hr hc, h₂, h₄, h₁₄] <;>
    field_simp <;> ring

theorem transform (d : Fin 6 → Derivation ℤ K K) (hr : f 1 * f 2 = c^2)
    (hc : c ≠ 0) (hl : f 2 - f 1 ≠ 0) :
    (of fun i j => d j (pencil f c i)).det =
      -8 / (14^4 * c) * (of fun i j => d j (f i)).det := by
  have h : (of fun i j => d j (pencil f c i)) =
      matrix f c * of fun i j => d j (f i) := by
    ext i j
    exact column (d j) hr hc hl i
  rw [h, det_mul, matrix, det_change]
  congr 1
  field_simp
  ring

end
end KleinPencilJac
