import Proposal.PfCart
import Proposal.PfChartBlock

/-!
# Four polynomial pairs from a skew matrix of order six

Use the pivot b=M₀₂. The complementary block indexed by (1,3,4,5)
is multiplied by b before taking the three complementary products.
When b·t=−a this clears the entries with a seventh power of a, so
its derivative vanishes over the residue field.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot
open MvPolynomial Power.Eight Power.Extract
open PfaffianCurrent.Separation.Presentation
noncomputable section

variable {R : Type*} [CommRing R]

def minor (M : Matrix (Fin 6) (Fin 6) R) (i j : Fin 6) :=
  M 0 2 * M i j - M 0 i * M 2 j + M 0 j * M 2 i

def schur (M : Matrix (Fin 6) (Fin 6) R) (a t q r : R) : Fin 8 → R :=
  ![minor M 1 3, t*a^6*minor M 4 5, minor M 1 4, -(t*a^6*minor M 3 5),
    minor M 1 5, t*a^6*minor M 3 4, q, a^7*r]

theorem schur_odd (M : Matrix (Fin 6) (Fin 6) R) (a t q r : R)
    (i : Fin 4) : a^6 ∣ schur M a t q r (Power.Pairs.odd i) := by
  fin_cases i <;> simp [schur, Power.Pairs.odd]
  all_goals first
    | exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    | exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _

theorem schur_pf (M : Matrix (Fin 6) (Fin 6) R) (h : M 2 1 = - M 1 2) :
    minor M 1 3 * minor M 4 5 - minor M 1 4 * minor M 3 5 +
    minor M 1 5 * minor M 3 4 = - M 0 2 * pf M := by
  simp [minor, pf, Fin.sum_univ_five, cof, pf4, h]
  ring

theorem schur_form (M : Matrix (Fin 6) (Fin 6) R) (a t q r : R)
    (h : M 2 1 = - M 1 2) (ht : M 0 2 * t = -a) :
    qform (schur M a t q r) = a^7 * (pf M + q*r) := by
  trans t*a^6*(minor M 1 3 * minor M 4 5 - minor M 1 4 * minor M 3 5 +
    minor M 1 5 * minor M 3 4) + a^7*(q*r)
  · simp [qform, schur]
    ring
  rw [schur_pf M h]
  trans -(M 0 2 * t)*a^6*pf M + a^7*(q*r)
  · ring
  rw [ht]
  ring

def entries (w : Input R) (t : R) : Fin 8 → Poly R :=
  schur (Y w t) (pivot R) (C t) (q w) (Q w)

theorem entries_odd (w : Input R) (t : R) (i : Fin 4) :
    pivot R ^ 6 ∣ entries w t (Power.Pairs.odd i) := schur_odd _ _ _ _ _ _

theorem entries_form (w : Input R) (t : R) (ht : w 0 * t = 1) :
    qform (entries w t) = pivot R ^ 7 * family (output w) := by
  rw [entries, ← family_eq w t ht]
  refine schur_form _ _ _ _ _ ?_ ?_
  · simp [Y, skewBlock, skew]
  · have hc : C (σ := Fin 6) (w 0) * C t = 1 := by rw [← map_mul, ht, map_one]
    change -(C (w 0) * pivot R) * C t = -pivot R
    rw [neg_mul, mul_right_comm, hc, one_mul]

end
end PfaffianCurrent.Pivot
