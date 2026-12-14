import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# A normal primitive at every polynomial pole order

For a derivation `D` satisfying `D f = 1`, a finite rational correction
reduces the factorial-normalized pole `k! * φ / f^(k+1)` to the simple
pole `D^[k] φ / f`. No logarithm, integration operation, or division by a
factorial enters the correction.

The ring version only needs a specified inverse of `f`, so it applies
in the ambient localization where `f` and its normal derivative are
invertible. On the actual weighted chart the substitution is `φ = P / n`
and `D = n⁻¹ • ∂₀`, where `n = ∂₀ f`. Wedging with `df` and the ordered
volume of the three free coordinates gives the local residue comparison.
This scalar identity does not construct a global residue map or prove
that the supported correspondence lies in the weighted frame.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false

namespace CycleQ2NormalPolePrimitive

section Ring

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A finite rational correction. The successor removes the leading pole
and applies the previous correction to the differentiated coefficient.
The input `s` is the specified inverse of the defining equation. -/
def inverseCorrection (D : Derivation R A A) (s : A) : ℕ → A → A
  | 0, _ => 0
  | k + 1, φ => inverseCorrection D s k (D φ) - (k.factorial : A) * φ * s ^ (k + 1)

@[simp] theorem inverseCorrection_zero (D : Derivation R A A) (s φ : A) :
    inverseCorrection D s 0 φ = 0 := rfl

theorem inverseCorrection_succ (D : Derivation R A A) (s φ : A) (k : ℕ) :
    inverseCorrection D s (k + 1) φ =
      inverseCorrection D s k (D φ) - (k.factorial : A) * φ * s ^ (k + 1) := rfl

private theorem derivative_inverse (D : Derivation R A A) (f s : A)
    (hfs : f * s = 1) (hD : D f = 1) : D s = -s ^ 2 := by
  have h := D.leibniz f s
  rw [hfs, Derivation.map_one_eq_zero, hD] at h
  simp only [smul_eq_mul, mul_one] at h
  calc
    D s = (s * f) * D s := by rw [mul_comm s f, hfs, one_mul]
    _ = s * (f * D s + s) - s ^ 2 := by ring
    _ = -s ^ 2 := by rw [← h]; ring

private theorem derivative_pole (D : Derivation R A A) (s φ : A)
    (hDs : D s = -s ^ 2) (k : ℕ) :
    D ((k.factorial : A) * φ * s ^ (k + 1)) =
      (k.factorial : A) * D φ * s ^ (k + 1) -
        ((k + 1).factorial : A) * φ * s ^ (k + 2) := by
  simp only [Derivation.leibniz, Derivation.map_natCast,
    Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hDs, mul_zero, add_zero,
    Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [pow_add, pow_one, pow_two]
  ring

/-- The exact normalized reduction in a ring with the specified inverse.
It therefore holds before passing to any function field. -/
theorem reduce_of_mul_eq_one (D : Derivation R A A) (f s φ : A)
    (hfs : f * s = 1) (hD : D f = 1) (k : ℕ) :
    (k.factorial : A) * φ * s ^ (k + 1) =
      D (inverseCorrection D s k φ) + D^[k] φ * s := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
      rw [inverseCorrection_succ, map_sub,
        derivative_pole D s φ (derivative_inverse D f s hfs hD) k,
        Function.iterate_succ_apply]
      rw [ih (D φ)]
      ring

end Ring

section Field

variable {R A : Type*} [CommRing R] [Field A] [Algebra R A]

/-- The same correction in ordinary fraction notation. -/
def correction (D : Derivation R A A) (f : A) (k : ℕ) (φ : A) : A :=
  inverseCorrection D f⁻¹ k φ

/-- The normalized simple-pole coefficient is the iterated normal
derivative, with no further factorial or sign. -/
theorem reduce (D : Derivation R A A) (f φ : A)
    (hf : f ≠ 0) (hD : D f = 1) (k : ℕ) :
    (k.factorial : A) * φ / f ^ (k + 1) =
      D (correction D f k φ) + D^[k] φ / f := by
  simpa only [correction, div_eq_mul_inv, inv_pow] using
    reduce_of_mul_eq_one D f f⁻¹ φ (mul_inv_cancel₀ hf) hD k

/-- The unnormalized triple-pole identity used by the protected source,
now obtained from the all-order construction. -/
theorem reduce_triple [CharZero A] (D : Derivation R A A) (f φ : A)
    (hf : f ≠ 0) (hD : D f = 1) :
    φ / f ^ 3 =
      D (-(φ / (2 * f ^ 2)) - D φ / (2 * f)) + (D (D φ) / 2) / f := by
  have hd (ψ : A) : D (ψ / 2) = D ψ / 2 := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      D.leibniz_div_const ψ 2 (D.map_natCast 2)
  have hc : correction D f 2 (φ / 2) = -(φ / (2 * f ^ 2)) - D φ / (2 * f) := by
    simp only [correction, inverseCorrection, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, one_mul, zero_sub, hd]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have h := reduce D f (φ / 2) hf hD 2
  change (2 : A) * (φ / 2) / f ^ 3 =
    D (correction D f 2 (φ / 2)) + D (D (φ / 2)) / f at h
  rw [hc, hd, hd] at h
  have hs : (2 : A) * (φ / 2) = φ := by
    calc
      (2 : A) * (φ / 2) = (2 * (2 : A)⁻¹) * φ := by rw [div_eq_mul_inv]; ring
      _ = φ := by rw [mul_inv_cancel₀ two_ne_zero, one_mul]
  simpa only [hs] using h

end Field

#print axioms reduce_of_mul_eq_one
#print axioms reduce
#print axioms reduce_triple

end CycleQ2NormalPolePrimitive
