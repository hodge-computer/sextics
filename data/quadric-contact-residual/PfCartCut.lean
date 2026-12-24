import Proposal.PfCartPairs
import Proposal.PfCartExtract

/-!
# Vanishing orders after clearing the Schur complement

Every odd numbered row has an entry divisible by the sixth power of the
spatial pivot. Thus its differential is divisible by the fifth power.
The four odd rows together give the twentieth power in all even cofactors.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot
noncomputable section
open Power.Rows Power.Pairs DoubleOctic.Homotopy

variable {R : Type*} [CommRing R] (a : R)

theorem derivative_factor (D : Derivation ℤ R R) (x : R) (h : a^6 ∣ x) :
    a^5 ∣ D x := by
  obtain ⟨z, rfl⟩ := h
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
    nsmul_eq_mul, smul_eq_mul]
  refine dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)

theorem matrix_factor (M : Matrix (Fin 8) (Fin 8) R)
    (h : ∀ i j, a^5 ∣ M (odd i) j) : a^20 ∣ M.det := by
  let v : Fin 8 → R := fun i => if i.val % 2 = 1 then a^5 else 1
  have hd (i j : Fin 8) : v i ∣ M i j := by
    fin_cases i
    · exact one_dvd _
    · exact h 0 j
    · exact one_dvd _
    · exact h 1 j
    · exact one_dvd _
    · exact h 2 j
    · exact one_dvd _
    · exact h 3 j
  choose N hN using hd
  have he : M = Matrix.of (fun i j => v i * Matrix.of N i j) := Matrix.ext hN
  rw [he, Matrix.det_mul_column]
  have hv : (∏ i, v i) = a^20 := by
    simp only [Fin.prod_univ_succ]
    change 1 * (a^5 * (1 * (a^5 * (1 * (a^5 * (1 * (a^5 * 1))))))) = a^20
    ring
  rw [hv]
  exact dvd_mul_right _ _

theorem cofactor_factor (D : Fin 8 → Derivation ℤ R R) (Y : Fin 8 → R)
    (h : ∀ i, a^6 ∣ Y (odd i)) (k : Fin 4) (p : R) :
    a^20 ∣ cofactor D Y (even k) p := by
  rw [cofactor_apply]
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  rw [Matrix.cramer_apply]
  apply matrix_factor
  intro i l
  have ho : odd i ≠ even k := by
    intro h'
    have h'' : 2 * i.val + 1 = 2 * k.val := congrArg Fin.val h'
    omega
  rw [Matrix.updateCol_apply, Pi.single_apply, ite_eq_right ho]
  split
  · exact dvd_zero _
  · exact derivative_factor a (D l) _ (h i)

end
end PfaffianCurrent.Pivot

/-!
## Truncation at the two low exponents

Clear all four pairs by the seventh power of X₁Y₁. This scales the
Jacobian by (X₁Y₁)²⁸. At the two shifted coordinates 7·29 + 6 = 209.
For diagonal terms of weight 24 the Jacobian gives ≥24 powers and
the terms themselves give 168. This leaves 17, short of three sextic
factors. For the correction from a differentiated gap the bound is
17·6 + 20 + 49 + 41 = 212, again out of range.
-/

namespace PfaffianCurrent.Pivot
noncomputable section
open MvPolynomial DoubleOctic.Homotopy Power.Eight Power.Carry Power.Extract
open Power.Rows Power.Pairs

def mark : Exp := Finsupp.equivFunOnFinite.symm ![4,1,4,4,1,4]
def target : Exp := Finsupp.equivFunOnFinite.symm ![4,29,4,4,29,4]
def extra : Exp := Finsupp.equivFunOnFinite.symm ![0,1,0,0,1,0]
def diagonal (K : Type*) [CommRing K] : Fin 6 → K := ![1,2,2,1,2,2]

def pivot (K : Type*) [CommRing K] : Poly K := X 1 * X 4
def term (K : Type*) [CommRing K] (i : Fin 6) : Poly K := C (diagonal K i) * X i ^ 6
def scaled (K : Type*) [CommRing K] (i : Fin 6) : Poly K := pivot K ^ 7 * term K i

variable {K : Type*} [CommRing K]

theorem pivot_dvd (i : Fin 6) : (X i : Poly K) ^ extra i ∣ pivot K := by
  by_cases hi : i = 1
  · subst i
    rw [show extra 1 = 1 by decide +kernel, pow_one]
    exact dvd_mul_right _ _
  by_cases hj : i = 4
  · subst i
    rw [show extra 4 = 1 by decide +kernel, pow_one]
    exact dvd_mul_left _ _
  have he : extra i = 0 := by
    fin_cases i <;> first | decide +kernel | contradiction
  rw [he, pow_zero]
  exact one_dvd _

theorem cut_coeff (i : Fin 6) (r s : ℕ) (a : Exp) (p : Poly K)
    (h : a i < extra i * r + s) (hp : pivot K ^ r * X i ^ s ∣ p) : p.coeff a = 0 := by
  have hd : (X i : Poly K) ^ (extra i * r + s) ∣ p := by
    rw [pow_add, pow_mul]
    exact (mul_dvd_mul (pow_dvd_pow_of_dvd (pivot_dvd i) r) (dvd_refl _)).trans hp
  obtain ⟨z,rfl⟩ := hd
  exact small_coeff _ _ _ h

theorem prod_scaled (b : Exp) (ht : ∑ i, b i = 24) :
    (∏ i, scaled K i ^ b i) = pivot K ^ 168 * ∏ i, term K i ^ b i := by
  simp only [scaled, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ht]
  rw [← pow_mul]

variable [CharP K 7] (d e : Derivation ℤ K K)
variable (Y : Fin 8 → Poly K)

theorem diagonal_cut (hJ : pivot K ^ 24 ∣ (jac (eight d e) Y).det)
    (b : Exp) (ht : ∑ i, b i = 24) (hb : b ≠ shape) :
    Power.Extract.integral d e target ((jac (eight d e) Y).det * ∏ i, scaled K i ^ b i) = 0 := by
  obtain ⟨i, hi⟩ := exists_greater shape b (by rw [shape_sum, ht]) (Ne.symm hb)
  have hd : X i ^ (6 * (shape i + 1)) ∣ ∏ j, term K j ^ b j := by
    rw [pow_mul]
    exact ((pow_dvd_pow_of_dvd (dvd_mul_left (X i ^ 6) (C (diagonal K i))) _).trans
      (pow_dvd_pow (term K i) hi)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h : shifted target (List.finRange 6) i < extra i * 192 + 6 * (shape i + 1) := by
    fin_cases i <;> decide +kernel
  have hh : pivot K ^ 192 ∣ (jac (eight d e) Y).det * pivot K ^ 168 := by
    rw [show 192 = 24 + 168 by decide, pow_add]
    exact mul_dvd_mul hJ (dvd_refl _)
  rw [integral_apply, prod_scaled _ ht, ← mul_assoc,
    cut_coeff _ _ _ _ _ h (mul_dvd_mul hh hd),
    ← Power.Closed.iter_apply e, map_zero, ← Power.Closed.iter_apply d, map_zero]

omit [CharP K 7] in
theorem term_diff (D : Fin 8 → Derivation ℤ (Poly K) (Poly K))
    (hodd : ∀ i, pivot K ^ 6 ∣ Y (odd i)) (j : Fin 4) (i : Fin 6) :
    pivot K ^ 20 * X i ^ 5 ∣ cofactor D Y (even j) (term K i) := by
  obtain ⟨u, hu⟩ := cofactor_factor _ D Y hodd j (X i)
  obtain ⟨v, hv⟩ := cofactor_factor _ D Y hodd j (C (diagonal K i))
  refine ⟨C (diagonal K i) * 6 * u + X i * v, ?_⟩
  rw [term, Derivation.leibniz, Derivation.leibniz_pow, hu, hv]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.reduceSub]
  ring

theorem high_cut (hodd : ∀ i, pivot K ^ 6 ∣ Y (odd i))
    (i : Fin 6) (j : Fin 4) (x : Poly K) (hx : (pivot K ^ 6) ^ 17 ∣ x) :
    Power.Extract.integral d e target
      (x * (scaled K i ^ 6 * cofactor (eight d e) Y (even j) (scaled K i))) = 0 := by
  have h : shifted target (List.finRange 6) i < extra i * 171 + 41 := by
    fin_cases i <;> decide +kernel
  have hd : pivot K ^ 171 * X i ^ 41 ∣
      x * (scaled K i ^ 6 * cofactor (eight d e) Y (even j) (scaled K i)) := by
    obtain ⟨u, hu⟩ := term_diff Y (eight d e) hodd j i
    obtain ⟨v, hv⟩ := hx
    rw [scaled, Derivation.leibniz, Power.Closed.seventh, smul_zero, add_zero, hu,
      smul_eq_mul, hv, term]
    refine ⟨v * C (diagonal K i)^6 * u, ?_⟩
    ring
  rw [integral_apply, cut_coeff _ _ _ _ _ h hd,
    ← Power.Closed.iter_apply e, map_zero, ← Power.Closed.iter_apply d, map_zero]

end
end PfaffianCurrent.Pivot
