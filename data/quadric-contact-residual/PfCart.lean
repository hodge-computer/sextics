import Proposal.PfCartCut

/-!
# Cartier recurrence through a Schur pivot

This adapts the determinant calculation of short-power-five to four
polynomial pairs obtained from a Laurent presentation. The fourth pair
can be arbitrary with second entry divisible by (X₁Y₁)⁶.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot
noncomputable section
open MvPolynomial DoubleOctic.Homotopy Power.Eight Power.Carry Power.Extract
open Power.Rows Power.Pairs

variable {K : Type*} [CommRing K]

theorem pivot_power (n : ℕ) : pivot K ^ n = monomial (n • extra) (1 : K) := by
  have h : extra = Finsupp.single 1 1 + Finsupp.single 4 1 := by
    ext i
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    fin_cases i <;> decide +kernel
  have hp : pivot K = monomial extra (1 : K) := by
    rw [h, monomial_add_single, pow_one, ← X_pow_eq_monomial, pow_one]
    rfl
  rw [hp, monomial_pow, one_pow]

variable [CharP K 7]

theorem constant : (∏ i, diagonal K i ^ shape i) = 4 := by
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  change (1:K)^5 * (2^2 * (2^5 * (1^5 * (2^2 * 2^5)))) = 4
  grind only

theorem product :
    (∏ i, scaled K i ^ shape i) =
      monomial ((168 : ℕ) • extra + (6 : ℕ) • shape) (4 : K) := by
  have h : (∏ i, term K i ^ shape i) = monomial ((6 : ℕ) • shape) (4 : K) := by
    simp only [term, mul_pow, ← pow_mul, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      constant, monomial_eq]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [prod_scaled _ shape_sum, h, pivot_power, monomial_mul_monomial, one_mul]

variable (d e : Derivation ℤ K K)

theorem at_target (p : Poly K) :
    Power.Extract.integral d e target (p * ∏ i, scaled K i ^ shape i) =
      4 * (d^[6]) ((e^[6]) (p.coeff target)) := by
  have h : shifted target (List.finRange 6) =
      (168 : ℕ) • extra + (6 : ℕ) • shape + target := by
    ext i
    fin_cases i <;> decide +kernel
  rw [integral_apply, product, mul_comm, h, coeff_monomial_mul]
  let g := (Power.Closed.iter d 6).comp (Power.Closed.iter e 6)
  have hg (x : K) : g x = (d^[6]) ((e^[6]) x) := by
    rw [AddMonoidHom.comp_apply, Power.Closed.iter_apply, Power.Closed.iter_apply]
  have hs : ∀ x : K, g (4 * x) = 4 * g x := by
    intro x
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul g 4 x
  rw [← hg, hs, hg]

theorem signs {x y : K} (h : 5 * (4 * x) = 6 * y) : x = y := by grind only

attribute [local irreducible] Power.CartierDet.sweep Power.Extract.integral

theorem cartier
    (hc : Function.Commute d e)
    (hd : ∀ x : K, (d^[7]) x = 0) (he : ∀ x : K, (e^[7]) x = 0)
    (Y : Fin 8 → Poly K)
    (hf : qform Y = pivot K ^ 7 * ∑ i, C (diagonal K i) * X i ^ 6)
    (hodd : ∀ i, pivot K ^ 6 ∣ Y (odd i))
    (hJ : pivot K ^ 24 ∣ (jac (eight d e) Y).det) :
    (d^[6]) ((e^[6]) ((jac (eight d e) Y).det.coeff target)) =
      ((jac (eight d e) Y).det.coeff target)^7 := by
  have hF : qform Y = ∑ i, scaled K i := by rw [hf, Finset.mul_sum]; rfl
  have hp (i : Fin 4) : pivot K ^ 6 ∣ pairs Y i := dvd_mul_of_dvd_right (hodd i) _
  have hg (i : Fin 6) : pivot K ^ 6 ∣ scaled K i :=
    dvd_mul_of_dvd_left (pow_dvd_pow (pivot K) (by decide : 6 ≤ 7)) _
  have h := Power.Pairs.compare (eight d e) Y (Power.Extract.integral d e target)
    (scaled K) hF (pivot K ^ 6) (high_cut d e Y hodd) hp hg
    (diagonal_cut d e Y hJ) (exactness d e hd he hc target) (eight_commute hc)
  have hx := at_target d e (jac (eight d e) Y).det
  have hy := Power.Extract.extract d e hd he hc target Y
  exact signs ((congrArg ((5:K) * ·) hx.symm).trans
    (h.trans (congrArg ((6:K) * ·) hy)))

end
end PfaffianCurrent.Pivot
