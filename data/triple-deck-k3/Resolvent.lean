import Proposal.LogFrame
import Proposal.JetDescent

/-!
# The three conic charts

The cubic of slopes has constant term q³ and leading coefficient −r³.
On each sheet, keeping the slope and qr/p² fixed leaves a sextic in
weights 1, 1, 2, 3. The logarithmic Jacobians sum to six.
Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace TripleDeckDP
open ResidueCalculus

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
    form (Jets.coefficients (chart x d 4) (chart x d 5)) (chart x d 1) (chart x d 0)
      (chart x d 2) (chart x d 3) 0 = sextic x := by
  have h := product_rule (x 0) (x 1) (x 3) (x 4^3) (x 5^3) d (5/7) hd hs
  unfold slope at he
  rw [he, zero_mul, zero_div] at h
  have ht : (1-(d+d⁻¹)*(x 4*x 5/x 2^2)^3)*(x 2^3)^2 =
      x 2^6 - (d+d⁻¹)*x 4^3*x 5^3 := by field_simp; ring
  simp [form, chart, Jets.coefficients, sextic, ht]
  linear_combination -h

variable [CharZero K] (D : I → Derivation ℤ K K) (x : I → K)
  (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
  (hp : x 2 ≠ 0) (ha : x 3 ≠ 0) (hq : x 4 ≠ 0)

include hx hp ha hq in
private theorem dual (d : K) (hz : B D x 5 d ≠ 0) (i j : I) :
    liftedFrame D x d i (chart x d j) = if j = i then 1 else 0 := by
  by_cases hj : j = 5
  · subst j
    by_cases hi : i = 5
    · subst i
      simp [liftedFrame, chart, _root_.smul_apply, hz]
    · simp [liftedFrame, chart, _root_.smul_apply, _root_.sub_apply, hi, Ne.symm hi, hz]
  have h (l : I) : B D x l (chart x d j) = if j = l then 1 else 0 := by
    fin_cases j <;> first | exact (hj rfl).elim | skip
    all_goals
      fin_cases l <;> simp [B, chart, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
        Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, hx] <;>
        field_simp <;> ring
  by_cases hi : i = 5
  · subst i
    simp [liftedFrame, _root_.smul_apply, h, hj]
  · simp [liftedFrame, hi, _root_.smul_apply, _root_.sub_apply, h, hj]

include hx hp ha hq in
private theorem sheet (hc : ∀ i j, Function.Commute (D i) (D j))
    (hf : sextic x ≠ 0) (d : K) (hd : d ≠ 0) (he : slope x d = 0) :
    ∃ v : I → K, fieldDivergence D v =
      B D x 5 d / d * (x 0^3*x 3^3 / sextic x^2) := by
  by_cases hz : B D x 5 d = 0
  · exact ⟨fun _ => 0, by simp [fieldDivergence, hz]⟩
  have hs : 1-d^2 ≠ 0 := by
    intro h
    have e := congrArg (B D x 5) (sub_eq_zero.mp h).symm
    simp [Derivation.leibniz_pow, hd, hz] at e
  have hd' : Jets.den (chart x d 5) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num : (7 : K) ≠ 0) hd) hs
  have eq := restriction x d hp hd hs he
  obtain ⟨w, hw⟩ := solveDP (liftedFrame D x d) (chart x d) hd' (dual D x hx hp ha hq d hz)
    (by rw [eq]; exact hf)
  obtain ⟨v, hv⟩ := transport D x hx hc hp ha d hd hz w
  refine ⟨v, ?_⟩
  rw [hv, hw, eq]
  change x 3 * _ * (x 0 ^ 3 * x 3 ^ 2 / _) = _
  ring

omit [CharZero K] in
private theorem logarithms (Z : Derivation ℤ K K) (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : Z (a*b*c) = 6*(a*b*c)) : Z a/a + (Z b/b + Z c/c) = 6 := by
  simp only [Derivation.leibniz, smul_eq_mul] at he
  field_simp
  linear_combination he

include hx hp ha hq in
theorem three_sheets (hr : x 5 ≠ 0) (hc : ∀ i j, Function.Commute (D i) (D j))
    (hf : sextic x ≠ 0) (d : Fin 3 → K) (he : ∀ i, slope x (d i) = 0)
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
  have hl : ∑ i, B D x 5 (d i) / d i = 6 := by
    simp [Fin.sum_univ_succ]
    apply logarithms _ _ _ _ (hd 0) (hd 1) (hd 2)
    rw [hv]
    simp [B, _root_.smul_apply, _root_.sub_apply, Derivation.leibniz_div,
      Derivation.leibniz_pow, hx]
    field_simp
    ring
  choose w hw using fun i => sheet D x hx hp ha hq hc hf (d i) (hd i) (he i)
  refine ⟨fun j => (1/6 : K) * ∑ i, w i j, ?_⟩
  have h6 (j : I) : D j (6 : K) = 0 := by simpa using (D j).map_natCast 6
  have hconst (j : I) : D j (1/6 : K) = 0 := by
    rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, h6]
    simp
  rw [fieldDivergence_smul, fieldDivergence_sum D w]
  simp only [hw, ← Finset.sum_mul, hl, hconst, mul_zero, Finset.sum_const_zero, zero_add]
  ring

end TripleDeckDP
