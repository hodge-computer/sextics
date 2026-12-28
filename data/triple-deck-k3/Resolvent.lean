import Proposal.WeightedSheet
import Mathlib.Tactic.LinearCombination

/-!
# The three conic charts

The cubic of slopes has constant term q³ and leading coefficient −r³.
On each sheet, keeping the slope and qr/p² fixed leaves a sextic in
weights 1, 1, 2, 3. The logarithmic Jacobians sum to six.
Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace TripleDeckDP
open ResidueCalculus AmbientCurve

abbrev I := Fin 6

variable {K : Type} [Field K]

def sextic (x : I → K) :=
  x 0^6 + x 1^6 + x 3^6 + 5/7 * (x 0*x 1^3*x 3^2 + x 0*x 1*x 3^4 +
    x 0*x 3^2*x 2^3) + x 2^6 + x 4^6 + x 5^6 +
    5/7*x 3*(x 1^2*x 4^3 + x 0^2*x 5^3)

def slope (x : I → K) (d : K) :=
  (1-d^2)*(x 4^3 + d*x 5^3) + d*(5/7*x 3*x 0^2 - d*(5/7*x 3*x 1^2))

def chart (x : I → K) (d : K) : I → K :=
  ![x 0, x 1, x 3^2, x 2^3, x 4*x 5/x 2^2, d]

private theorem product_rule (x y a u v d k : K) (hd : d ≠ 0) (hs : 1-d^2 ≠ 0) :
    u^2 + v^2 + k*a*(y^2*u + x^2*v) + (d+d⁻¹)*u*v -
      (k^2*d^2/(1-d^2)^2*x^4 + -(k^2*d*(1+d^2)/(1-d^2)^2)*x^2*y^2 +
        k^2*d^2/(1-d^2)^2*y^4)*a^2 =
    ((1-d^2)*(u + d*v) + d*(k*a*x^2 - d*(k*a*y^2))) *
      (u + d⁻¹*v + k*a*(y^2-d*x^2)/(1-d^2))/(1-d^2) := by
  field_simp
  ring

theorem restriction (x : I → K) (d : K) (hp : x 2 ≠ 0) (hd : d ≠ 0)
    (hs : 1-d^2 ≠ 0) (he : slope x d = 0) :
    level (chart x d 4) (chart x d 5) (chart x d 0) (chart x d 1)
      (chart x d 2) (chart x d 3) = sextic x := by
  have h := product_rule (x 0) (x 1) (x 3) (x 4^3) (x 5^3) d (5/7) hd hs
  unfold slope at he
  rw [he, zero_mul, zero_div] at h
  have ht : (1-(d+d⁻¹)*(x 4*x 5/x 2^2)^3)*(x 2^3)^2 =
      x 2^6 - (d+d⁻¹)*x 4^3*x 5^3 := by field_simp
  simp [level, chart, sextic, ht]
  linear_combination -h

variable [CharZero K] (D : I → Derivation ℤ K K) (x : I → K)
  (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
  (hp : x 2 ≠ 0) (ha : x 3 ≠ 0) (hq : x 4 ≠ 0)

private def angular : Derivation ℤ K K := x 4 • D 4 - x 5 • D 5

omit [CharZero K] in
private theorem minor {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ j, M 0 j = if j = 0 then 1 else 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  simp [h]

omit [CharZero K] in
include hx hp in
private theorem jacobian (d : K) :
    (Matrix.of fun i j => D j (chart x d i)).det = 6*x 3*angular D x d := by
  rw [minor _ (by intro j; simp [chart, hx, eq_comm])]
  rw [minor _ (by intro j; fin_cases j <;> simp [chart, hx])]
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (1 : Fin 4)]
  · norm_num [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, chart,
      angular, _root_.smul_apply, _root_.sub_apply, Derivation.leibniz_pow,
      Derivation.leibniz_div, Derivation.leibniz, hx]
    field_simp
    ring
  · intro j _ hj
    fin_cases j <;> simp_all [chart, Derivation.leibniz_pow]
  · simp

include hx hp ha in
/-- The factors of six come from the chart determinant and the logarithmic sum. -/
private theorem sheet (hc : ∀ i j, Function.Commute (D i) (D j))
    (d : K) (hd : d ≠ 0) (he : slope x d = 0) :
    ∃ v : I → K, fieldDivergence D v =
      angular D x d / d * (x 0^3*x 3^3 / sextic x^2 / 6) := by
  by_cases hz : angular D x d = 0
  · exact ⟨fun _ => 0, by simp [fieldDivergence, hz]⟩
  have hs : 1-d^2 ≠ 0 := by
    intro h
    have e := congrArg (angular D x) (sub_eq_zero.mp h).symm
    simp [Derivation.leibniz_pow, hd, hz] at e
  have eq := restriction x d hp hd hs he
  let J := Matrix.of fun i j => D j (chart x d i)
  have hj : J.det = 6*x 3*angular D x d := jacobian D x hx hp d
  have hn : J.det ≠ 0 := by
    rw [hj]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hz
  have factor : angular D x d / d * (x 0^3*x 3^3 / sextic x^2 / 6) =
      J.det * (x 0^3*x 3^2 / (36*d) / sextic x^2) := by
    rw [hj]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [factor]
  apply reframe D (chart x d) hc J (fun _ _ => rfl) hn
  intro E _ hE _
  obtain ⟨w, hw⟩ := integrate_sheet E (chart x d) hE
  rw [eq] at hw
  refine ⟨![w 0, w 1, w 2, w 3, 0, 0], ?_⟩
  simpa [fieldDivergence, Fin.sum_univ_succ, chart] using hw

omit [CharZero K] in
private theorem logarithms (Z : Derivation ℤ K K) (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : Z (a*b*c) = 6*(a*b*c)) : Z a/a + (Z b/b + Z c/c) = 6 := by
  simp only [Derivation.leibniz, smul_eq_mul] at he
  field_simp
  linear_combination he

include hx hp ha hq in
theorem three_sheets (hr : x 5 ≠ 0) (hc : ∀ i j, Function.Commute (D i) (D j))
    (d : Fin 3 → K) (he : ∀ i, slope x (d i) = 0)
    (hv : d 0*d 1*d 2 = x 4^3/x 5^3) :
    ∃ v : I → K, fieldDivergence D v = x 0^3*x 3^3 / sextic x^2 := by
  have hn : d 0*d 1*d 2 ≠ 0 := by
    rw [hv]
    exact div_ne_zero (pow_ne_zero 3 hq) (pow_ne_zero 3 hr)
  have hd (i : Fin 3) : d i ≠ 0 := by
    fin_cases i
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul hn)
    · exact right_ne_zero_of_mul hn
  have hl : ∑ i, angular D x (d i) / d i = 6 := by
    simp [Fin.sum_univ_succ]
    apply logarithms _ _ _ _ (hd 0) (hd 1) (hd 2)
    rw [hv]
    simp [angular, _root_.smul_apply, _root_.sub_apply, Derivation.leibniz_div,
      Derivation.leibniz_pow, hx]
    field_simp
    ring
  choose w hw using fun i => sheet D x hx hp ha hc (d i) (hd i) (he i)
  refine ⟨fun j => ∑ i, w i j, ?_⟩
  rw [fieldDivergence_sum D w]
  simp only [hw, ← Finset.sum_mul, hl]
  ring

end TripleDeckDP
