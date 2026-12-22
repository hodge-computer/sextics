import Proposal.Sheet
import Proposal.PlaneEncoding

/-!
Clear the monomial denominators of the affine chart as we descend the Horner tree.
The exponents belong respectively to 2, −z, −x⁶, y, w, a, b and R.
At each leaf we check nonnegativity, total weight and specialization at base.

Prepared with OpenAI ChatGPT assistance.
-/

noncomputable section
namespace Reflection408
open HodgeComputer MvPolynomial Plane408

structure Powers where
  two : ℤ
  z : ℕ
  x : ℕ
  y : ℤ
  w : ℤ
  a : ℤ
  b : ℤ
  r : ℤ

namespace Powers

def step (e : Powers) (i n : ℕ) : Powers :=
  match i with
  | 0 => {e with two := e.two-n, z := e.z+n, w := e.w-n, a := e.a-n, b := e.b-n, r := e.r-n}
  | 1 => {e with y := e.y+↑(3*n), w := e.w+↑(3*n), a := e.a-↑(3*n), b := e.b-↑(3*n)}
  | 2 => {e with two := e.two-↑(2*n), x := e.x+n, a := e.a+n, b := e.b+n,
                 r := e.r-↑(2*n), y := e.y-n, w := e.w-n}
  | _ => {e with a := e.a+↑(4*n), b := e.b-↑(2*n), w := e.w-↑(2*n)}

variable {K : Type*} [Field K] [CharZero K]

def Z (x y a b r : K) := 2*r^2 - x^3*(a*b)*y - 2*r*y^3

def val (e : Powers) (x y w a b r : K) :=
  (2 : K)^e.two * (Z x y a b r)^e.z * (-(x^6))^e.x *
    y^e.y * w^e.w * a^e.a * b^e.b * r^e.r

def aff (x y w a b r : K) :=
  point (Z x y a b r/(2*r*w*(a*b))) ((y*w/(a*b))^3)
    (-(x^6)*(a*b)/(4*r^2*y*w)) (a^4/(b^2*w^2))

theorem shift_val (e : Powers) (i n : ℕ) (hi : i < 4)
    (x y w a b r : K) (hy : y ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) :
    (e.step i n).val x y w a b r = e.val x y w a b r * (aff x y w a b r i)^n := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  interval_cases i <;>
    simp only [val, step, aff, point, zpow_add₀ hy, zpow_add₀ hw, zpow_add₀ ha, zpow_add₀ hb,
      zpow_sub₀ h2, zpow_sub₀ hr, zpow_sub₀ hy, zpow_sub₀ hw, zpow_sub₀ ha, zpow_sub₀ hb,
      zpow_natCast, pow_add, show (4 : K) = 2^2 by norm_num, pow_mul, mul_pow, div_pow] <;>
    ring

def ok (e : Powers) (d : ℤ) : Bool :=
  decide (0 ≤ e.two ∧ 0 ≤ e.y ∧ 0 ≤ e.w ∧ 0 ≤ e.a ∧ 0 ≤ e.b ∧ 0 ≤ e.r ∧
    6 * ↑e.z + 6 * ↑e.x + e.y + e.w + e.a + e.b + 3 * e.r = d ∧
    (0 < e.x ∨ 0 < e.y ∨ 0 < e.w ∨ 0 < e.a ∨ (e.two = 12 ∧ e.z = 28 ∧ e.r = 6)))

def test (e : Powers) : ℤ :=
  if 0 < e.x ∨ 0 < e.y ∨ 0 < e.w ∨ 0 < e.a then 0 else 2^40

variable (φ : Poly →+* K)

omit [CharZero K] in
theorem sheetZ : Sheet φ 6 (fun r => Z (φ (X 0)) (φ (X 1)) (φ (X 3)) (φ (X 4)) r)
    (fun _ => 2) := by
  have minus : Sheet φ 0 (fun _ => -1) (fun _ => -1) := by
    simpa using Sheet.int φ (-1)
  have two : Sheet φ 0 (fun _ => 2) (fun _ => 2) := by simpa using Sheet.int φ 2
  have u := (two.mul ((Sheet.root φ).pow 2)).add
    (minus.mul (((((Sheet.var φ 0).pow 3).mul (Sheet.var φ 3)).mul (Sheet.var φ 4)).mul (Sheet.var φ 1)))
  refine (u.add (minus.mul ((two.mul (Sheet.root φ)).mul ((Sheet.var φ 1).pow 3)))).transfer ?_ ?_
  · intro r _; simp only [Z, id]; ring
  · intro r hr; simp [id, base, hr]

def value (e : Powers) (r : K) :=
  e.val (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) (φ (X 4)) r

omit [CharZero K] in
theorem sheet (e : Powers) (d : ℤ) (ho : e.ok d) :
    Sheet φ d (value φ e) (fun _ => (e.test : ℂ)) := by
  obtain ⟨h2,hy,hw,ha,hb,hr,hd,ht⟩ := of_decide_eq_true ho
  have minus : Sheet φ 0 (fun _ => -1) (fun _ => -1) := by
    simpa using Sheet.int φ (-1)
  have two : Sheet φ 0 (fun _ => 2) (fun _ => 2) := by simpa using Sheet.int φ 2
  have S := ((two.pow e.two.toNat).mul ((sheetZ φ).pow e.z)).mul
    ((minus.mul ((Sheet.var φ 0).pow 6)).pow e.x)
  have T := (((S.mul ((Sheet.var φ 1).pow e.y.toNat)).mul
    ((Sheet.var φ 2).pow e.w.toNat)).mul ((Sheet.var φ 3).pow e.a.toNat)).mul
    ((Sheet.var φ 4).pow e.b.toNat)
  have U := T.mul ((Sheet.root φ).pow e.r.toNat)
  have eq : 0 * (e.two.toNat : ℤ) + 6 * e.z + (0+1*↑(6 : ℕ))*e.x + 1*e.y.toNat + 1*e.w.toNat
      + 1*e.a.toNat + 1*e.b.toNat + 3*e.r.toNat = d := by omega
  rw [eq] at U
  refine U.transfer ?_ ?_
  · intro r _
    have aux (x : K) (n : ℤ) (hn : 0 ≤ n) : x ^ n.toNat = x ^ n := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hn]
    simp only [value, val, id, neg_one_mul, aux _ _ h2, aux _ _ hy, aux _ _ hw, aux _ _ ha, aux _ _ hb, aux _ _ hr]
  · intro r hr'
    unfold test
    split
    next h =>
      rcases h with h|h|h|h
      · simp [base, zero_pow h.ne']
      · simp [base, zero_pow (show e.y.toNat ≠ 0 by omega)]
      · simp [base, zero_pow (show e.w.toNat ≠ 0 by omega)]
      · simp [base, zero_pow (show e.a.toNat ≠ 0 by omega)]
    next h =>
      have ⟨htwo,hz,hr6⟩ : e.two = 12 ∧ e.z = 28 ∧ e.r = 6 := by omega
      have h6 : r^6 = 1 := by rw [show 6 = 2*3 by decide, pow_mul, hr', one_pow]
      norm_num [base, htwo, hz, hr6, show e.x = 0 by omega, show e.y = 0 by omega,
        show e.w = 0 by omega, show e.a = 0 by omega, id, h6]

def valid (d : ℤ) (e : Powers) : Form → Bool
  | .coeff _ => e.ok d
  | .plus f g => valid d e f && valid d e g
  | .shift i n f => decide (i < 4) && valid d (e.step i n) f

def atBase (e : Powers) : Form → ℤ
  | .coeff c => e.test * c
  | .plus f g => atBase e f + atBase e g
  | .shift i n f => atBase (e.step i n) f

def liftForm (e : Powers) (f : Form) (r : K) :=
  let v := aff (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) (φ (X 4)) r
  value φ e r * f.eval (v 0) (v 1) (v 2) (v 3)

theorem lift_sheet (hinj : Function.Injective φ) (e : Powers) (d : ℤ) (f : Form)
    (h : valid d e f) : Sheet φ d (liftForm φ e f) (fun _ => (atBase e f : ℂ)) := by
  have hx (i : Fin 6) : φ (X i) ≠ 0 := (map_ne_zero_iff φ hinj).mpr (X_ne_zero i)
  induction f generalizing e with
  | coeff c =>
    have hc := (sheet φ e d h).mul (Sheet.int φ c)
    rw [add_zero] at hc
    refine hc.transfer ?_ ?_
    · intro r _; rfl
    · intro r _; simp [atBase]
  | plus f₁ f₂ ih₁ ih₂ =>
    have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    refine ((ih₁ e h₁).add (ih₂ e h₂)).transfer ?_ ?_
    · intro r _; exact mul_add _ _ _
    · intro r _; simp [atBase]
  | shift i n f ih =>
    have ⟨hi,hf⟩ := Bool.and_eq_true_iff.mp h
    refine (ih (e.step i n) hf).transfer ?_ (fun _ _ => rfl)
    intro r hr
    have hr' : r ≠ 0 := by
      intro hzero
      have hzero' : φ g = 0 := by simpa [hzero, eq_comm] using hr
      have hg' := congrArg (eval base) ((map_eq_zero_iff φ hinj).mp hzero')
      simp [base_g] at hg'
    dsimp only [liftForm, value]
    rw [shift_val e i n (of_decide_eq_true hi) _ _ _ _ _ r (hx _) (hx _) (hx _) (hx _) hr', mul_assoc]
    rfl

end Powers
end Reflection408
