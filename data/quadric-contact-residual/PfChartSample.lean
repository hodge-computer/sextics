import Proposal.PfChartTransfer
import Proposal.PfCartSample

/-!
# The finite Schur determinant is the residue of the Jacobian

Each column is one square-zero evaluation. The two coefficient columns
use the last two entries of the inverse frame. The inverse scalar has
the opposite infinitesimal part because its value is one.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open Power.Place MvPolynomial DoubleOctic.Homotopy
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {R S : Type} [CommRing R] [CommRing S]

set_option maxHeartbeats 1500000 in
theorem map_value (φ : R →+* S) (x : Fin 6 → R) (w : Input R) (t : R) (i : Fin 8) :
    φ (Pivot.Sample.value x w t i) =
      Pivot.Sample.value (φ ∘ x) (φ ∘ w) (φ t) i := by
  fin_cases i <;>
    simp [Pivot.Sample.value, Pivot.schur, Pivot.minor, skewBlock, last, skew, atN,
      atForm, n, r]

theorem entries_value (w : Input R) (t : R) :
    Pivot.entries w t = Pivot.Sample.value X (C ∘ w) (C t) := by
  rfl

def differential (φ : R →+* S) (d : Derivation ℤ R R) : R →+* Pivot.Sample.JetAt S where
  toFun x := (φ x, φ (d x))
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add φ x y
    · change φ (d (x + y)) = φ (d x) + φ (d y)
      rw [map_add, map_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ x y
    · change φ (d (x * y)) = φ x * φ (d y) + φ (d x) * φ y
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      rw [mul_comm (φ y)]

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

abbrev Reduced := Poly (ZMod 7)

def column (j : Fin 8) : Poly (localAt Parameters L) →+* Pivot.Sample.JetAt Reduced :=
  differential (MvPolynomial.map (π Parameters L)) (Power.Eight.eight (vertical L 0) (vertical L 1) j)

theorem column_fst (j : Fin 8) (p : Poly (localAt Parameters L)) :
    (column L j p).fst = MvPolynomial.map (π Parameters L) p := rfl

theorem column_snd (j : Fin 8) (p : Poly (localAt Parameters L)) :
    (column L j p).snd = MvPolynomial.map (π Parameters L)
      (Power.Eight.eight (vertical L 0) (vertical L 1) j p) := rfl

theorem column_X (j : Fin 8) :
    column L j ∘ X = Pivot.Sample.gx X j := by
  funext k
  apply TrivSqZeroExt.ext
  · rw [Function.comp_apply, column_fst, map_X]
    rfl
  · rw [Function.comp_apply, column_snd]
    change _ = if j = k.castSucc.castSucc then 1 else 0
    cases j using Fin.lastCases with
    | last =>
      rw [Power.Eight.eight_second, DoubleOctic.Directions.vertical_X, map_zero,
        ite_eq_right (show Fin.last 7 ≠ k.castSucc.castSucc by revert k; decide)]
    | cast j =>
      cases j using Fin.lastCases with
      | last =>
        rw [Power.Eight.eight_first, DoubleOctic.Directions.vertical_X, map_zero,
          ite_eq_right (show (Fin.last 6).castSucc ≠ k.castSucc.castSucc by revert k; decide)]
      | cast j => simp [apply_ite (MvPolynomial.map (π Parameters L)), eq_comm]

theorem column_entry (j : Fin 8) :
    column L j ∘ (C ∘ entry L) = Pivot.Sample.raw Reduced j := by
  funext i
  apply TrivSqZeroExt.ext
  · rw [Function.comp_apply, Function.comp_apply, column_fst, map_C, at_zero, map_intCast]
    rfl
  · rw [Function.comp_apply, Function.comp_apply, column_snd]
    change _ = (Pivot.Sample.direction j i : Reduced)
    cases j using Fin.lastCases with
    | last =>
      rw [Power.Eight.eight_second, DoubleOctic.Directions.vertical_C, map_C,
        vertical_specialization, map_intCast, show (1 : Fin 2).natAdd 40 = 41 by decide]
      simp [Pivot.Sample.direction]
    | cast j =>
      cases j using Fin.lastCases with
      | last =>
        rw [Power.Eight.eight_first, DoubleOctic.Directions.vertical_C, map_C,
          vertical_specialization, map_intCast, show (0 : Fin 2).natAdd 40 = 40 by decide]
        simp [Pivot.Sample.direction]
      | cast j =>
        rw [Power.Eight.eight_spatial, DoubleOctic.Directions.partialD_C, map_zero]
        have h6 : j.castSucc.castSucc ≠ 6 := by revert j; decide
        have h7 : j.castSucc.castSucc ≠ 7 := by revert j; decide
        simp [Pivot.Sample.direction, h6, h7]

private theorem right_inverse (j : Fin 8) :
    Pivot.Sample.raw Reduced j 0 * Pivot.Sample.inverse Reduced j = 1 := by
  have hc : (Pivot.Sample.raw Reduced j 0).fst = 1 := by
    change (center 0 : Reduced) = 1
    rw [show center 0 = 1 by decide, Int.cast_one]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, hc, one_mul]
    rfl
  · rw [TrivSqZeroExt.snd_mul, hc, one_smul]
    change -(Pivot.Sample.raw Reduced j 0).snd + (Pivot.Sample.raw Reduced j 0).snd * 1 = 0
    rw [mul_one, neg_add_cancel]

theorem column_inverse (j : Fin 8) :
    column L j (C (invC L)) = Pivot.Sample.inverse Reduced j := by
  have h : column L j (C (invC L)) * Pivot.Sample.raw Reduced j 0 = 1 := by
    have he : column L j (C (entry L 0)) = Pivot.Sample.raw Reduced j 0 :=
      congrFun (column_entry L j) 0
    rw [← he, mul_comm, ← map_mul, ← map_mul, invC_eq, map_one, map_one]
  calc
    _ = column L j (C (invC L)) *
        (Pivot.Sample.raw Reduced j 0 * Pivot.Sample.inverse Reduced j) := by
      rw [right_inverse, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

theorem column_value (j i : Fin 8) :
    column L j (Pivot.entries (entry L) (invC L) i) =
      Pivot.Sample.value (Pivot.Sample.gx X j) (Pivot.Sample.raw Reduced j)
        (Pivot.Sample.inverse Reduced j) i := by
  rw [entries_value, map_value, column_X, column_entry, column_inverse]

theorem localJac_sample :
    MvPolynomial.map (π Parameters L) (localJac L) =
      (Pivot.Sample.sample (fun i => (X i : Poly (ZMod 7)))).det := by
  rw [localJac, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact congrArg TrivSqZeroExt.snd (column_value L j i)

theorem sample_nonzero
    (h : ((Pivot.Sample.sample (fun i => (X i : Poly (ZMod 7)))).det).coeff Pivot.target ≠ 0) :
    π Parameters L ((localJac L).coeff Pivot.target) ≠ 0 := by
  rw [← coeff_map, localJac_sample]
  exact h

end
end PfaffianCurrent.Separation.Presentation
