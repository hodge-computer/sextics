import Proposal.DeckNormal
import HodgeComputer.Constructions.KoszulTrace.GradedNonexact

/-!
# Six-factor presentations of the weighted equation
-/

namespace Deck.Grading
open MvPolynomial

theorem Pure.regrade {K : Type*} [Field K] {g j : Grade} {p : Poly K}
    (h : Pure g p) (he : g = j) : Pure j p := he ▸ h

theorem pure_C {K : Type*} [Field K] (c : K) : Pure 0 (C c : Poly K) :=
  (pure_monomial 0 c).regrade wt_zero

end Deck.Grading

namespace Deck.Shape
open MvPolynomial Deck.Grading DoubleOctic.Directions
noncomputable section

def column : Fin 6 → Grade := ![(4,0), (8,0), (6,0), (6,0), (6,2), (6,2)]

def Shaped {K : Type*} [Field K] (Y : Fin 6 → Poly K) : Prop :=
  ∀ i, Pure (column i) (Y i)

def jacobian {K : Type*} [Field K] (Y Z : Fin 6 → Poly K) :
    Matrix (Fin 6) (Fin 6) (Poly K) :=
  Matrix.of fun r j => Fin.lastCases (Z r) (fun i => partialD K i (Y r)) j

def mark : Exp := Finsupp.equivFunOnFinite.symm ![3,0,3,2,2]

end
end Deck.Shape

/-!
# Jacobians of moving presentations

The three complementary pairs have total weight 36. Taking five spatial
derivatives and one parameter derivative leaves weighted degree 24 and
character two.
-/

namespace Deck.Shape
open MvPolynomial Deck.Grading DoubleOctic.Directions DoubleOctic.Homotopy
  KoszulTrace.KoszulMatrix KoszulTrace.GradedChart
noncomputable section

def row : Fin 6 → Grade := Fin.lastCases 0 varWt

theorem determinant_weight : (∑ i, column i) - (∑ i, row i) = ((24, 2) : Grade) := by
  have hr : row = ![(2,0), (2,0), (2,2), (3,1), (3,-1), (0,0)] := by
    funext i
    cases i using Fin.lastCases
    · rw [row, Fin.lastCases_last]; rfl
    · rename_i i
      rw [row, Fin.lastCases_castSucc]
      fin_cases i <;> simp [varWt, wt]
  rw [hr]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty]
  decide

variable {K L : Type*} [Field K] [Field L]

theorem pure_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (Poly K))
    (v w : n → Grade) (h : ∀ i j, Pure (v i - w j) (A i j)) :
    Pure ((∑ i, v i) - ∑ i, w i) A.det := by
  rw [Matrix.det_apply]
  apply pure_sum
  intro σ _
  have hp := pure_prod Finset.univ (fun i => A (σ i) i) (fun i => v (σ i) - w i)
    (fun i => h (σ i) i)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ v] at hp
  exact hp.smul _

theorem Shaped.determinant {Y : Fin 6 → Poly K} (h : Shaped Y)
    (d : Derivation ℤ K K) : Pure (24, 2) (jac (six d) Y).det := by
  rw [← determinant_weight]
  apply pure_det
  intro i j
  change Pure (column i - row j) (six d j (Y i))
  cases j using Fin.lastCases
  · rw [six_last, row, Fin.lastCases_last, sub_zero]
    exact (h i).vertical d
  · rw [six_spatial, row, Fin.lastCases_castSucc]
    exact (h i).partialD _

theorem Shaped.qform {Y : Fin 6 → Poly K} (h : Shaped Y) : Pure degree (qform Y) :=
  ((((h 0).mul (h 1)).regrade (by decide)).add
    (((h 2).mul (h 3)).regrade (by decide))).add
    (((h 4).mul (h 5)).regrade (by decide))

theorem Shaped.polar {Y V : Fin 6 → Poly K} (h : Shaped Y) (g : Shaped V) :
    Pure degree (polar Y V) :=
  (((((((h 0).mul (g 1)).regrade (by decide)).add
    (((h 1).mul (g 0)).regrade (by decide))).add
    (((h 2).mul (g 3)).regrade (by decide))).add
    (((h 3).mul (g 2)).regrade (by decide))).add
    (((h 4).mul (g 5)).regrade (by decide))).add
    (((h 5).mul (g 4)).regrade (by decide))

theorem jacobian_eq (Y : Fin 6 → Poly K) (d : Derivation ℤ K K) :
    jac (six d) Y = jacobian Y (fun i => vertical d (Y i)) := by
  ext i j : 1
  cases j using Fin.lastCases <;> simp only [jacobian, jac, Matrix.of_apply, six_last, six_spatial,
    Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl

theorem pure_constant {p : Poly K} (h : Pure 0 p) : p = C (p.coeff 0) := by
  ext a
  by_cases he : a = 0
  · simp [he]
  have hne : wt a ≠ 0 := fun hw => he (Finsupp.ext fun i =>
    let h' : 2 * ((a 0 : ℤ) + a 1 + a 2) + 3 * ((a 3 : ℤ) + a 4) = 0 := congrArg Prod.fst hw
    by fin_cases i <;> simp <;> omega)
  rw [h a hne, coeff_C, ite_eq_right (Ne.symm he)]

theorem absent {p : Poly K} (h : Pure (column 0) p)
    {i : Fin 5} (hi : i = 3 ∨ i = 4) : degreeOf i p ≤ 0 :=
  degreeOf_le_iff.mpr fun b hb =>
    let t : 2 * ((b 0 : ℤ) + b 1 + b 2) + 3 * ((b 3 : ℤ) + b 4) = 4 :=
      congrArg Prod.fst (h.of_mem hb)
    by rcases hi with rfl | rfl <;> omega

theorem absent_factor {p z : Poly K} (h : Pure (column 0) p) (hp : p ≠ 0)
    (hz : z ∣ p) {i : Fin 5} (hi : i = 3 ∨ i = 4) : partialD K i z = 0 := by
  obtain ⟨r, rfl⟩ := hz
  have hh := absent h hi
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)] at hh
  exact pderiv_eq_zero_of_notMem_vars fun hv =>
    mem_vars_iff_degreeOf_ne_zero.mp hv (by omega)

theorem divides_derivative {p z : Poly K} {i : Fin 5} (hz : partialD K i z = 0)
    (h : z ∣ p) : z ∣ partialD K i p := by
  obtain ⟨r, rfl⟩ := h
  rw [Derivation.leibniz, hz, smul_zero, add_zero, smul_eq_mul]
  exact dvd_mul_right _ _

theorem coprime {Y : Fin 6 → Poly K} (h : Shaped Y) (h0 : Y 0 ≠ 0)
    (hm : partialD K 3 (partialD K 4 (Y 2)) ≠ 0) : IsRelPrime (Y 2) (Y 0) := by
  intro z hz h0z
  have hd := divides_derivative (absent_factor (h 0) h0 h0z (Or.inl rfl))
    (divides_derivative (absent_factor (h 0) h0 h0z (Or.inr rfl)) hz)
  have hc : Pure 0 (partialD K 3 (partialD K 4 (Y 2))) :=
    (((h 2).partialD 4).partialD 3).regrade (by simp [varWt, wt]; decide)
  rw [pure_constant hc] at hd hm
  exact isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr (mt C_eq_zero.mpr hm)).map C)

end
end Deck.Shape
