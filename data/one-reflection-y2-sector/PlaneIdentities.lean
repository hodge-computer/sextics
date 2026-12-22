import Proposal.PlaneData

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

private theorem extra_bound (NA NB ND : Form)
    (size_NA : size NA.code = ⟨true, 26, 9, 8, 24, (252039205704, 252138868512)⟩)
    (size_NB : size NB.code = ⟨true, 27, 9, 8, 23, (330263351502, 330063869778)⟩)
    (size_ND : size ND.code = ⟨true, 26, 9, 8, 23, (427400213556, 427699358088)⟩) :
    fits 28 10 9 25 (2^42) (size ND.code) (size (correction NA NB)) = true := by
  simp only [correction, size_sub, size_mul, size_ND, size_NA, size_NB]
  decide +kernel

private theorem dir_bound (H NA NB NC : Form)
    (size_H : size H.code = ⟨true, 28, 10, 9, 24, (357205817756, 357285751075)⟩)
    (size_NA : size NA.code = ⟨true, 26, 9, 8, 24, (252039205704, 252138868512)⟩)
    (size_NB : size NB.code = ⟨true, 27, 9, 8, 23, (330263351502, 330063869778)⟩)
    (size_NC : size NC.code = ⟨true, 27, 9, 8, 23, (273876356112, 273908641920)⟩) :
    fits 32 11 10 27 (2^50) (size (dirL NA NB NC)) (size (dirR H)) = true := by
  simp only [dirL, dirR, size_add, size_sub, size_mul, size_H, size_NA, size_NB, size_NC]
  decide +kernel

private theorem div_bound (H NA NB NC : Form)
    (size_H : size H.code = ⟨true, 28, 10, 9, 24, (357205817756, 357285751075)⟩)
    (size_Hz : size (H.mark zWeight 0) = ⟨true, 28, 10, 9, 24, (1662700544864, 1663313247094)⟩)
    (size_Hy : size (H.mark yWeight 0) = ⟨true, 28, 10, 9, 24, (4823040496841, 4824148283436)⟩)
    (size_NA : size NA.code = ⟨true, 26, 9, 8, 24, (252039205704, 252138868512)⟩)
    (size_NAz : size (NA.mark zWeight 0) = ⟨true, 26, 9, 8, 24, (1131269750700, 1131892134900)⟩)
    (size_NB : size NB.code = ⟨true, 27, 9, 8, 23, (330263351502, 330063869778)⟩)
    (size_NBz : size (NB.mark zWeight 0) = ⟨true, 27, 9, 8, 23, (1495558764528, 1493825336592)⟩)
    (size_NBy : size (NB.mark yWeight 0) = ⟨true, 27, 9, 8, 23, (4032741843486, 4030288901538)⟩)
    (size_NC : size NC.code = ⟨true, 27, 9, 8, 23, (273876356112, 273908641920)⟩)
    (size_NCy : size (NC.mark yWeight 0) = ⟨true, 27, 9, 8, 23, (3098599965486, 3099032190162)⟩) :
    fits 57 20 18 49 (2^86) (size (divL H NA NB NC)) (size (divR H NA NB NC)) = true := by
  simp only [divL, divR, size_add, size_sub, size_mul, size_H, size_NA, size_NB, size_NC,
    size_Hz, size_Hy, size_NAz, size_NBz, size_NBy, size_NCy]
  decide +kernel

/-- Compute all six entries in a single traversal, sharing the variable powers
between the ordinary and differentiated tables. -/
private def Form.summary (w : ℕ → ℤ) (m : ℤ) : Form → Size
  | .coeff c => size (.intCast (m * c))
  | .plus f g => (f.summary w m).plus (g.summary w m)
  | .shift i n f => (size (.pow (.var i) n)).times (f.summary w (m + n * w i))

private theorem summary_mark (w : ℕ → ℤ) (m : ℤ) (f : Form) :
    size (f.mark w m) = f.summary w m := by
  induction f generalizing m <;> simp_all only [Form.summary, Form.mark, size_mul, size_add]

private theorem trivial_mark (f : Form) : f.code = f.mark (fun _ => 0) 1 := by
  induction f <;> simp_all [Form.code, Form.mark]

private theorem summary_code (f : Form) : size f.code = f.summary (fun _ => 0) 1 := by
  rw [trivial_mark, summary_mark]

/-- The Kronecker point is a tuple of powers of two. A shift of the
corresponding number of bits avoids multiplying each Horner block by an
integer with millions of zero digits. -/
private def bits (d₀ d₁ d₂ r : ℕ) : ℕ → ℕ
  | 0 => r
  | 1 => r*d₀
  | 2 => r*(d₀*d₁)
  | 3 => r*(d₀*(d₁*d₂))
  | _ => 0

private theorem bigVal_bits (d₀ d₁ d₂ r i : ℕ) (hi : i < 4) :
    bigVal d₀ d₁ d₂ (2^r) i = 2 ^ bits d₀ d₁ d₂ r i := by
  match i with
  | 0 => simp [bigVal, bits]
  | 1 => simp [bigVal, bits, Nat.pow_eq, pow_mul]
  | 2 => simp [bigVal, bits, Nat.pow_eq, pow_mul]
  | 3 => simp [bigVal, bits, Nat.pow_eq, pow_mul]

private def Form.packed (d : ℕ → ℕ) (w : ℕ → ℤ) (m : ℤ) : Form → ℤ
  | .coeff c => Int.mul m c
  | .plus f g => Int.add (f.packed d w m) (g.packed d w m)
  | .shift i n f =>
    let v := f.packed d w (Int.add m (Int.mul (Int.ofNat n) (w i)))
    if i < 4 then Int.shiftLeft v (Nat.mul (d i) n) else Int.mul (Int.pow 0 n) v

private theorem packed_mark (d₀ d₁ d₂ r : ℕ) (w : ℕ → ℤ) (m : ℤ) (f : Form) :
    fastEvalZ (bigVal d₀ d₁ d₂ (2^r)) (f.mark w m) = f.packed (bits d₀ d₁ d₂ r) w m := by
  induction f generalizing m with
  | coeff c => rfl
  | plus f g ih₁ ih₂ => simp only [Form.mark, fastEvalZ, Form.packed, ih₁, ih₂]
  | shift i n f ih =>
    simp only [Form.mark, fastEvalZ, Form.packed, ih]
    by_cases hi : i < 4
    · rw [ite_eq_left hi, bigVal_bits _ _ _ _ _ hi]
      generalize bits d₀ d₁ d₂ r = d
      generalize d i = j
      generalize f.packed d w (m + n * w i) = t
      change (2 ^ j : ℤ)^n * t = t <<< (j * n)
      rw [Int.shiftLeft_eq, pow_mul, mul_comm]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      rw [ite_eq_right hi, hk, Nat.add_comm 4 k]
      rfl

private theorem packed_code (d₀ d₁ d₂ r : ℕ) (f : Form) :
    fastEvalZ (bigVal d₀ d₁ d₂ (2^r)) f.code = f.packed (bits d₀ d₁ d₂ r) (fun _ => 0) 1 := by
  rw [trivial_mark, packed_mark]

private theorem div_num (d₀ d₁ d₂ r : ℕ) (h a b c : Form) :
    (let d := bits d₀ d₁ d₂ r
     let A := a.packed d (fun _ => 0) 1
     let B := b.packed d (fun _ => 0) 1
     let C := c.packed d (fun _ => 0) 1
     let D := h.packed d (fun _ => 0) 1
     let z := bigVal d₀ d₁ d₂ (2^r) 0
     D*(a.packed d zWeight 0-z*b.packed d zWeight 0+
         z*(2*C+c.packed d yWeight 0-B-b.packed d yWeight 0)) =
       (A-z*B)*h.packed d zWeight 0+z*(C-B)*h.packed d yWeight 0) →
    num d₀ d₁ d₂ (2^r) (divL h a b c) (divR h a b c) := by
  simp only [num, divL, divR, fastEvalZ, packed_mark, packed_code]
  exact id

private theorem size_H : size H.code =
    ⟨true, 28, 10, 9, 24, (357205817756, 357285751075)⟩ := by
  rw [summary_code]
  decide +kernel

private theorem size_Hz : size (H.mark zWeight 0) =
    ⟨true, 28, 10, 9, 24, (1662700544864, 1663313247094)⟩ := by
  rw [summary_mark]
  decide +kernel

private theorem size_Hy : size (H.mark yWeight 0) =
    ⟨true, 28, 10, 9, 24, (4823040496841, 4824148283436)⟩ := by
  rw [summary_mark]
  decide +kernel

private theorem size_NA : size NA.code =
    ⟨true, 26, 9, 8, 24, (252039205704, 252138868512)⟩ := by
  rw [summary_code]
  decide +kernel

private theorem size_NAz : size (NA.mark zWeight 0) =
    ⟨true, 26, 9, 8, 24, (1131269750700, 1131892134900)⟩ := by
  rw [summary_mark]
  decide +kernel

private theorem size_NB : size NB.code =
    ⟨true, 27, 9, 8, 23, (330263351502, 330063869778)⟩ := by
  rw [summary_code]
  decide +kernel

private theorem size_NBz : size (NB.mark zWeight 0) =
    ⟨true, 27, 9, 8, 23, (1495558764528, 1493825336592)⟩ := by
  rw [summary_mark]
  decide +kernel

private theorem size_NBy : size (NB.mark yWeight 0) =
    ⟨true, 27, 9, 8, 23, (4032741843486, 4030288901538)⟩ := by
  rw [summary_mark]
  decide +kernel

private theorem size_NC : size NC.code =
    ⟨true, 27, 9, 8, 23, (273876356112, 273908641920)⟩ := by
  rw [summary_code]
  decide +kernel

private theorem size_NCy : size (NC.mark yWeight 0) =
    ⟨true, 27, 9, 8, 23, (3098599965486, 3099032190162)⟩ := by
  rw [summary_mark]
  decide +kernel

private theorem size_ND : size ND.code =
    ⟨true, 26, 9, 8, 23, (427400213556, 427699358088)⟩ := by
  rw [summary_code]
  decide +kernel

private theorem extra_checked : num 28 10 9 (2^42) ND.code (correction NA NB) := by
  unfold num
  decide +kernel

private theorem dir_checked : num 32 11 10 (2^50) (dirL NA NB NC) (dirR H) := by
  unfold num
  decide +kernel

private theorem div_checked : num 57 20 18 (2^86) (divL H NA NB NC) (divR H NA NB NC) := by
  apply div_num
  decide +kernel

variable {R : Type*} [CommRing R]

theorem extra (z p u k : R) :
    ND.eval z p u k = z * NA.eval z p u k - k * NB.eval z p u k :=
  check_sound (point z p u k) _ _ _ _ (2^42) (by decide) _ _
    (extra_bound NA NB ND size_NA size_NB size_ND) extra_checked

theorem directional (z p u k : R) :
    NA.eval z p u k * (4*k*z*(z^2-k)+8*k*p) +
    NB.eval z p u k * (4*(k*(z^2-k)^2-4+k*p*(8*z-4+4*u))-z*(4*k*z*(z^2-k)+8*k*p)
      -k*p*(24*z-12+8*u)) + NC.eval z p u k * (k*p*(24*z-12+8*u)) = 48*k*H.eval z p u k :=
  check_sound (point z p u k) _ _ _ _ (2^50) (by decide) _ _
    (dir_bound H NA NB NC size_H size_NA size_NB size_NC) dir_checked

theorem divergence (z p u k : R) :
    H.eval z p u k * (NA.dz z p u k - z * NB.dz z p u k +
      z * (2 * NC.eval z p u k + NC.dy z p u k - NB.eval z p u k - NB.dy z p u k)) =
    (NA.eval z p u k - z * NB.eval z p u k) * H.dz z p u k +
      z * (NC.eval z p u k - NB.eval z p u k) * H.dy z p u k :=
  check_sound (point z p u k) _ _ _ _ (2^86) (by decide) _ _
    (div_bound H NA NB NC size_H size_Hz size_Hy size_NA size_NAz size_NB
      size_NBz size_NBy size_NC size_NCy) div_checked

end Plane408
