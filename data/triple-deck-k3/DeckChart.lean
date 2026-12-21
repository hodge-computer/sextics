import HodgeComputer.Constructions.DoubleOctic.Pullback
import Mathlib.Tactic.FinCases

/-!
# A rational chart for the triple deck

The six variables in order are x, y, p, a, q, r. Over h = qr/p²
we use the variables qx, qy, qa, q³, p³. We exhibit the five dual
derivations explicitly and check that multiplying them by q⁶ makes
each one divergence free.
Prepared with OpenAI Codex.
-/

namespace DeckChart

open ResidueCalculus DoubleOctic.Pullback
noncomputable section
variable {K : Type*} [Field K] (z : I → K) (D : I → Derivation ℤ K K)

def parameter := z 4 * z 5 / z 2^2

def point : Fin 5 → K := ![z 4 * z 0, z 4 * z 1, z 4 * z 3, z 4^3, z 2^3]

def density := z 4^6

def fields : Fin 5 → I → K :=
  let c := z 4^3 / 3
  let d := z 4^6 / (3*z 2^3)
  ![![z 4^5, 0, 0, 0, 0, 0],
    ![0, z 4^5, 0, 0, 0, 0],
    ![0, 0, 0, z 4^5, 0, 0],
    ![-c*z 0, -c*z 1, 0, -c*z 3, c*z 4, -c*z 5],
    ![0, 0, d*z 2, 0, 0, 2*d*z 5]]

def horizontal (i : Fin 5) : Derivation ℤ K K :=
  (density z)⁻¹ • coords D (Matrix.of fun j _ => fields z i j) 0

theorem apply_horizontal (i : Fin 5) (x : K) :
    horizontal z D i x = (density z)⁻¹ * act D (fields z i) x := by
  rw [horizontal, _root_.smul_apply, smul_eq_mul, chain]
  rfl

theorem coordinate (i : Fin 5) (j : I) (hz : ∀ j l, D j (z l) = if l = j then 1 else 0) :
    horizontal z D i (z j) = (density z)⁻¹ * fields z i j := by
  rw [apply_horizontal, act]
  simp [hz]

variable [CharZero K] (hz : ∀ j l, D j (z l) = if l = j then 1 else 0)
  (hp : z 2 ≠ 0) (hq : z 4 ≠ 0)

include hz hp hq

theorem base (i : Fin 5) : horizontal z D i (parameter z) = 0 := by
  have he := fun j => coordinate z D i j hz
  rw [parameter, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, he]
  fin_cases i <;> simp [fields, density, hp] <;> field_simp <;> ring

theorem unit (i j : Fin 5) :
    horizontal z D i (point z j) = if j = i then 1 else 0 := by
  have he := fun j => coordinate z D i j hz
  fin_cases j <;> simp [point, Derivation.leibniz, Derivation.leibniz_pow, he] <;>
    fin_cases i <;> simp [fields, density] <;> field_simp <;> ring

omit hq in
theorem divergence (i : Fin 5) : fieldDivergence D (fields z i) = 0 := by
  have h₂ (j : I) : D j 2 = 0 := by simpa using (D j).map_natCast 2
  have h₃ (j : I) : D j 3 = 0 := by simpa using (D j).map_natCast 3
  fin_cases i <;>
    simp [fieldDivergence, fields, Fin.sum_univ_succ, Derivation.leibniz_div,
      Derivation.leibniz, Derivation.leibniz_pow, hz, h₂, h₃] <;> field_simp <;> ring

/-- Pull back the divergence by multiplying each lifted field by the
common density. This avoids a determinant expansion. -/
theorem transport (w : Fin 5 → K) :
    fieldDivergence D (fun j => ∑ i, fields z i j * w i) =
      density z * ∑ i, horizontal z D i (w i) := by
  have hd : density z ≠ 0 := pow_ne_zero _ hq
  rw [fieldDivergence]
  simp only [map_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_horizontal, mul_inv_cancel_left₀ hd]
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, act]
  change _ + w i * fieldDivergence D (fields z i) = _
  rw [divergence z D hz hp i, mul_zero, add_zero]

end
end DeckChart
