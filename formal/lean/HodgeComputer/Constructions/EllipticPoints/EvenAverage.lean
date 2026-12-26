import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Support after averaging the two signs of the fibre coordinate

Write ε = 1/d and t = ε². The even part of a rational function of ε is
rational in t. After subtracting the possible term at infinity, the only
denominator roots are images of roots of S and, when the fibre degree drops,
possibly zero. This algebraic form of §§7–8 allows arbitrary multiplicities.
-/

noncomputable section
namespace EllipticPoints.EvenAverage
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

/-- The allowed pole locations in the t coordinate, before mapping to E. -/
def Supported (S : K[X]) (n : ℕ) (t w : Ω) : Prop :=
  ∃ p q : K[X], w = aeval t p / aeval t q ∧
    ∀ b : K, q.eval b = 0 → (b = 0 ∧ S.natDegree < n) ∨
      ∃ ξ : K, ξ ≠ 0 ∧ S.eval ξ = 0 ∧ 1 / ξ^2 = b

private theorem split (p : K[X]) :
    ∃ a b : K[X], p = a.comp (X^2) + X * b.comp (X^2) := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨u,v,rfl⟩ := hq
    exact ⟨a+u,b+v,by rw [add_comp,add_comp]; ring⟩
  | monomial n c ih =>
    obtain ⟨a,b,h⟩ := ih
    exact ⟨b * X, a, by rw [pow_succ, ← mul_assoc, h, mul_X_comp]; ring⟩

private theorem rationalize (N D : K[X]) :
    ∃ p q : K[X],
      (∀ x : Ω,
        aeval (x^2) p * 2 =
          aeval x N * aeval (-x) D + aeval (-x) N * aeval x D) ∧
      (∀ x : Ω, aeval (x^2) q = aeval x D * aeval (-x) D) ∧
      (∀ x : K, q.eval (x^2) = D.eval x * D.eval (-x)) ∧
      p.eval 0 = N.eval 0 * D.eval 0 := by
  obtain ⟨a,b,rfl⟩ := split N
  obtain ⟨c,e,rfl⟩ := split D
  refine ⟨a*c - X*b*e, c^2 - X*e^2, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [map_sub, map_add, map_mul, aeval_X, aeval_comp, map_pow, neg_sq]
    ring
  · intro x
    simp only [map_sub, map_add, map_mul, aeval_X, aeval_comp, map_pow, neg_sq]
    ring
  · intro x
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_comp, eval_pow, neg_sq]
    ring
  · simp [eval_comp]

private theorem at_zero (p : K[X]) (n : ℕ) :
    (reflect n p).eval 0 = p.coeff n := by
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]

private theorem reverse_eval (p : K[X]) (n : ℕ) (x : Ω) (hx : x ≠ 0) (h : p.natDegree ≤ n) :
    aeval x p = aeval x⁻¹ (reflect n p) * x^n := by
  let := invertibleOfNonzero hx
  rw [aeval_def, aeval_def, ← eval₂_reflect_mul_pow (algebraMap K Ω) x n p h, invOf_eq_inv]

private theorem reverse_ne (p : K[X]) (n : ℕ) (x : Ω) (hx : x ≠ 0) (h : p.natDegree ≤ n)
    (hp : aeval x p ≠ 0) : aeval x⁻¹ (reflect n p) ≠ 0 := by
  rw [reverse_eval p n x hx h] at hp
  exact left_ne_zero_of_mul hp

private theorem reverse_root (p : K[X]) (n : ℕ) (x : K) (hx : x ≠ 0) (h : p.natDegree ≤ n)
    (hp : (reflect n p).eval x = 0) : p.eval x⁻¹ = 0 := by
  have he := reverse_eval p n x⁻¹ (inv_ne_zero hx) h
  simpa [hp] using he

private theorem roots [IsAlgClosed K] (S q : K[X]) (n : ℕ)
    (h : S.natDegree ≤ n) (hs : S ≠ 0)
    (hq : ∀ x : K, q.eval (x^2) =
      ((reflect n S)^2).eval x * ((reflect n S)^2).eval (-x))
    (b : K) (hb : q.eval b = 0) :
    (b = 0 ∧ S.natDegree < n) ∨
      ∃ ξ : K, ξ ≠ 0 ∧ S.eval ξ = 0 ∧ 1 / ξ^2 = b := by
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  rw [hq, eval_pow, eval_pow] at hb
  by_cases hx : x = 0
  · left
    refine ⟨by simp [hx], lt_of_le_of_ne h ?_⟩
    intro e
    subst n
    simp [hx, at_zero, leadingCoeff_ne_zero.mpr hs] at hb
  right
  rcases mul_eq_zero.mp hb with h₁|h₁
  · exact ⟨x⁻¹, inv_ne_zero hx, reverse_root S n x hx h (eq_zero_of_pow_eq_zero h₁), by simp⟩
  · exact ⟨(-x)⁻¹, inv_ne_zero (neg_ne_zero.mpr hx),
      reverse_root S n (-x) (neg_ne_zero.mpr hx) h (eq_zero_of_pow_eq_zero h₁), by simp⟩

variable [CharZero Ω]

private theorem ratio_identity (a b A B : Ω) (hA : A ≠ 0) (hB : B ≠ 0) :
    (a/A + b/B)/2 = ((a*B+b*A)/2)/(A*B) := by
  field_simp

/-- The numerator of the even part after subtracting the constant term is
divisible by t. This also works when the reversed denominator vanishes at zero. -/
private theorem averaged [IsAlgClosed K] (N S : K[X]) (n : ℕ) (x : Ω)
    (h : S.natDegree ≤ n) (hs : S ≠ 0)
    (hx : x ≠ 0) (hp : aeval x (reflect n S) ≠ 0) (hm : aeval (-x) (reflect n S) ≠ 0) :
    Supported S n (x^2) ((aeval x N / aeval x (reflect n S)^2 / x^2 +
      aeval (-x) N / aeval (-x) (reflect n S)^2 / x^2)/2 -
      algebraMap K Ω (N.eval 0 / S.coeff n ^ 2) / x^2) := by
  let D := (reflect n S)^2
  have h₀ : D.eval 0 = S.coeff n ^2 := by simp only [D, eval_pow, at_zero]
  obtain ⟨p,q,hp₂,hq,hq',hp₀⟩ := rationalize (Ω := Ω) N D
  let c := N.eval 0 / S.coeff n ^ 2
  have hq₀ : q.eval 0 = D.eval 0 * D.eval 0 := by simpa using hq' 0
  have hd : X ∣ p - C c * q := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C, hp₀, hq₀, h₀]
    dsimp only [c]
    by_cases hS : S.coeff n = 0
    · simp [hS]
    · field_simp; ring
  obtain ⟨p',hp'⟩ := hd
  refine ⟨p',q,?_,roots S q n h hs hq'⟩
  have hh : aeval (x^2) q ≠ 0 := by
    rw [hq]
    simp [D, hp, hm]
  have eq := congrArg (aeval (x^2)) hp'
  simp only [map_sub, map_mul, aeval_X, aeval_C] at eq
  have havg :
      (aeval x N / aeval x (reflect n S)^2 + aeval (-x) N / aeval (-x) (reflect n S)^2)/2 =
      aeval (x^2) p / aeval (x^2) q := by
    rw [ratio_identity _ _ _ _ (pow_ne_zero _ hp) (pow_ne_zero _ hm), hq]
    have e := hp₂ x
    simp only [D, map_pow] at e ⊢
    rw [← e, mul_div_cancel_right₀ _ (by norm_num)]
  rw [← add_div, div_right_comm _ (x^2) 2, havg]
  change _ - algebraMap K Ω c / _ = _
  field_simp
  linear_combination eq

omit [CharZero Ω] in
private theorem term (S U : K[X]) (n : ℕ) (d : Ω) (k : K)
    (hS : S.natDegree ≤ n) (hU : U.natDegree ≤ 2*n+3) (hd : d ≠ 0) :
    (1-algebraMap K Ω k/d)*(aeval d U / aeval d S^2) / d =
      aeval d⁻¹ ((1 - C k * X) * reflect (2*n+3) U) /
        aeval d⁻¹ (reflect n S)^2 / (d⁻¹)^2 := by
  rw [reverse_eval U _ _ hd hU, reverse_eval S _ _ hd hS]
  rw [pow_add, mul_comm 2 n, pow_mul, mul_pow, mul_comm ((d ^ n) ^ 2), ← mul_assoc,
    mul_div_mul_right _ _ (pow_ne_zero 2 (pow_ne_zero n hd))]
  simp only [map_mul, map_sub, map_one, aeval_C, aeval_X, div_eq_mul_inv, inv_pow, inv_inv]
  field_simp

variable [IsAlgClosed K]

/-- The even part of the base component with optional factor 1 − k/d,
after removal of the possible pole at t = 0. -/
theorem average (S U : K[X]) (n : ℕ) (d : Ω) (k : K)
    (hS : S.natDegree ≤ n) (hU : U.natDegree ≤ 2*n+3) (hd : d ≠ 0)
    (hp : aeval d S ≠ 0) (hm : aeval (-d) S ≠ 0) :
    Supported S n (1/d^2)
      (((1-algebraMap K Ω k/d)*(aeval d U / aeval d S^2)/d +
        (1-algebraMap K Ω k/(-d))*(aeval (-d) U / aeval (-d) S^2)/(-d))/2 -
        algebraMap K Ω (U.coeff (2*n+3) / S.coeff n ^2)/(1/d^2)) := by
  have hs : S ≠ 0 := fun e => hp (by simp [e])
  have hneg := reverse_ne S n (-d) (neg_ne_zero.mpr hd) hS hm
  rw [inv_neg] at hneg
  have h := averaged ((1 - C k * X) * reflect (2*n+3) U) S n d⁻¹ hS hs
    (inv_ne_zero hd) (reverse_ne S n d hd hS hp) hneg
  rw [term S U n d k hS hU hd, term S U n (-d) k hS hU (neg_ne_zero.mpr hd), inv_neg, neg_sq]
  simpa only [inv_pow, one_div, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_zero, sub_zero,
    one_mul, at_zero] using h

/-- The b component with the leading term removed. -/
theorem average_u (S U : K[X]) (n : ℕ) (d : Ω)
    (hS : S.natDegree ≤ n) (hU : U.natDegree ≤ 2*n+3) (hd : d ≠ 0)
    (hp : aeval d S ≠ 0) (hm : aeval (-d) S ≠ 0) :
    Supported S n (1/d^2)
      ((aeval d U / aeval d S^2/d + aeval (-d) U / aeval (-d) S^2/(-d))/2 -
        algebraMap K Ω (U.coeff (2*n+3) / S.coeff n ^2)/(1/d^2)) := by
  simpa only [map_zero, zero_div, sub_zero, one_mul] using average S U n d 0 hS hU hd hp hm

/-- Both remaining base components. The stronger numerator degree bound
makes the term at infinity vanish. -/
theorem average_v (S V : K[X]) (n : ℕ) (d : Ω) (k : K)
    (hS : S.natDegree ≤ n) (hV : V.natDegree ≤ 2*n+2) (hd : d ≠ 0)
    (hp : aeval d S ≠ 0) (hm : aeval (-d) S ≠ 0) :
    Supported S n (1/d^2)
      (((1-algebraMap K Ω k/d)*(aeval d V / aeval d S^2)/d +
        (1-algebraMap K Ω k/(-d))*(aeval (-d) V / aeval (-d) S^2)/(-d))/2) := by
  have h : V.natDegree < 2*n+3 := Nat.lt_succ_of_le hV
  simpa only [coeff_eq_zero_of_natDegree_lt h, zero_div, map_zero, sub_zero] using
    average S V n d k hS h.le hd hp hm

end EllipticPoints.EvenAverage
