import Proposal.PlaneData
import Mathlib.Tactic.FinCases

/-!
The four-variable chart calculation. Let q be the affine quartic
multiplied by k. The directional identity uses its z-partial, its
logarithmic y-partial and its ξ-partial from Euler's identity. In the
divergence identity the degree-28 radial contributions cancel. Multiplying
by z permits logarithmic derivatives throughout.

Prepared with OpenAI ChatGPT assistance.
-/

noncomputable section
namespace Plane408

open Lean.Grind.CommRing (Expr)
open PolynomialEncoding.KroneckerCheck

private def correction (a b : Form) : Expr :=
  .sub (.mul (.var 0) a.code) (.mul (.var 3) b.code)

private def dirL (a b c : Form) : Expr :=
  let z : Expr := .var 0
  let p : Expr := .var 1
  let u : Expr := .var 2
  let k : Expr := .var 3
  let disc := Expr.sub (.pow z 2) k
  let q := Expr.add (.sub (.mul k (.pow disc 2)) (.natCast 4))
    (.mul (.mul k p) (.add (.sub (.mul (.natCast 8) z) (.natCast 4)) (.mul (.natCast 4) u)))
  let qz := Expr.add (.mul (.mul (.mul (.natCast 4) k) z) disc) (.mul (.mul (.natCast 8) k) p)
  let qy := Expr.mul (.mul k p) (.add (.sub (.mul (.natCast 24) z) (.natCast 12)) (.mul (.natCast 8) u))
  let qξ := Expr.sub (.sub (.mul (.natCast 4) q) (.mul z qz)) qy
  .add (.add (.mul a.code qz) (.mul b.code qξ)) (.mul c.code qy)

private def dirR (h : Form) : Expr :=
  .mul (.mul (.natCast 48) (.var 3)) h.code

private def divL (h a b c : Form) : Expr :=
  let z : Expr := .var 0
  let v := Expr.sub (.sub (.add (.mul (.natCast 2) c.code) (c.mark yWeight 0)) b.code)
    (b.mark yWeight 0)
  .mul h.code (.add (.sub (a.mark zWeight 0) (.mul z (b.mark zWeight 0))) (.mul z v))

private def divR (h a b c : Form) : Expr :=
  let z : Expr := .var 0
  .add (.mul (.sub a.code (.mul z b.code)) (h.mark zWeight 0))
    (.mul (.mul z (.sub c.code b.code)) (h.mark yWeight 0))

private theorem trivial_mark (f : Form) : f.code = f.mark (fun _ => 0) 1 := by
  induction f <;> simp_all [Form.code, Form.mark]

/-- In the divergence check the integers have tens of millions of bits.
Multiplication by a variable power is just a shift by its assigned offset
times the exponent. -/
private def Form.packed (d : ℕ → ℕ) (w : ℕ → ℤ) (m : ℤ) : Form → ℤ
  | .coeff c => Int.mul m c
  | .plus f g => Int.add (f.packed d w m) (g.packed d w m)
  | .shift i n f =>
    let v := f.packed d w (Int.add m (Int.mul (Int.ofNat n) (w i)))
    Int.shiftLeft v (Nat.mul (d i) n)

private theorem packed_mark {l : ℕ} (d : Packing l) (w : ℕ → ℤ) (m : ℤ) (f : Form) :
    fastEvalZ d.point (f.mark w m) = f.packed d.offset w m := by
  induction f generalizing m with
  | coeff c => rfl
  | plus f g ih₁ ih₂ => simp only [Form.mark, fastEvalZ, Form.packed, ih₁, ih₂]
  | shift i n f ih =>
    simp only [Form.mark, fastEvalZ, Form.packed, ih, Packing.point_eq]
    generalize f.packed d.offset w (m + n * w i) = t
    change (2 ^ d.offset i : ℤ)^n * t = t <<< (d.offset i * n)
    rw [Int.shiftLeft_eq, pow_mul, mul_comm]

private theorem packed_code {l : ℕ} (d : Packing l) (f : Form) :
    fastEvalZ d.point f.code = f.packed d.offset (fun _ => 0) 1 := by
  rw [trivial_mark, packed_mark]

private def extraPacking : Packing 4 := ⟨![28, 10, 9, 25], 42⟩
private def dirPacking : Packing 4 := ⟨![32, 11, 10, 27], 50⟩
private def divPacking : Packing 4 := ⟨![57, 20, 18, 49], 86⟩

private theorem extra_checked : extraPacking.Certifies ND.code (correction NA NB) := by
  constructor
  case leftDeg => intro i; fin_cases i <;> decide +kernel
  case rightDeg => intro i; fin_cases i <;> decide +kernel
  all_goals decide +kernel

private theorem dir_checked : dirPacking.Certifies (dirL NA NB NC) (dirR H) := by
  constructor
  case leftDeg => intro i; fin_cases i <;> decide +kernel
  case rightDeg => intro i; fin_cases i <;> decide +kernel
  all_goals decide +kernel

private theorem div_checked : divPacking.Certifies (divL H NA NB NC) (divR H NA NB NC) := by
  constructor
  case eval =>
    simp only [divL, divR, fastEvalZ, packed_mark, packed_code]
    decide +kernel
  case leftDeg => intro i; fin_cases i <;> decide +kernel
  case rightDeg => intro i; fin_cases i <;> decide +kernel
  all_goals decide +kernel

variable {R : Type*} [CommRing R]

theorem extra (z p u k : R) :
    ND.eval z p u k = z * NA.eval z p u k - k * NB.eval z p u k :=
  extra_checked.sound (point z p u k)

theorem directional (z p u k : R) :
    NA.eval z p u k * (4*k*z*(z^2-k)+8*k*p) +
    NB.eval z p u k * (4*(k*(z^2-k)^2-4+k*p*(8*z-4+4*u))-z*(4*k*z*(z^2-k)+8*k*p)
      -k*p*(24*z-12+8*u)) + NC.eval z p u k * (k*p*(24*z-12+8*u)) = 48*k*H.eval z p u k :=
  dir_checked.sound (point z p u k)

theorem divergence (z p u k : R) :
    H.eval z p u k * (NA.dz z p u k - z * NB.dz z p u k +
      z * (2 * NC.eval z p u k + NC.dy z p u k - NB.eval z p u k - NB.dy z p u k)) =
    (NA.eval z p u k - z * NB.eval z p u k) * H.dz z p u k +
      z * (NC.eval z p u k - NB.eval z p u k) * H.dy z p u k :=
  div_checked.sound (point z p u k)

end Plane408
