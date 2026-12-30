import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Noncubes in the skew pencil

For §3 of Diamond and Burns, *A Moving-Point Criterion for Rational Exactness
on a Skew Sextic*. Over a coefficient field containing c, put b = X.
A nonconstant squarefree polynomial in b cannot be a higher power in K(b).
This handles A and the cubic obtained by specializing λ = 0.
-/

noncomputable section
namespace EllipticPoints.Noncube
open Polynomial
variable {K : Type} [Field K]

/-- An integral root of a monic polynomial over K[b] which lies in K(b)
already belongs to K[b]. This rules out powers of a nonconstant squarefree polynomial. -/
theorem no_power {p : K[X]} (hs : Squarefree p) (hd : 0 < p.natDegree)
    {n : ℕ} (hn : 1 < n) (u : RatFunc K) :
    u^n ≠ algebraMap K[X] (RatFunc K) p := by
  intro hu
  have hi : IsIntegral K[X] (u^n) := hu.symm ▸ isIntegral_algebraMap
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (Nat.zero_lt_of_lt hn) hi
  have he : f^n = p := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_pow, hf, hu]
  have hnu : ¬IsUnit f := by
    intro h
    exact not_isUnit_of_natDegree_pos p hd (he ▸ h.pow n)
  rw [← he] at hs
  have := hs.eq_zero_or_one_of_pow_of_not_isUnit hnu
  omega

variable [CharZero K]

/-- Any nonzero constant multiple of A remains a noncube. -/
theorem multiple (c : K) (hc : 1 + c^6 ≠ 0) (a : K) (ha : a ≠ 0) (u : RatFunc K) :
    u^3 ≠ (1 + RatFunc.X^6 + RatFunc.C (c^6)) * RatFunc.C a := by
  let f := X^6 - C (-(1+c^6))
  have hs : f.Separable :=
    (X_pow_sub_C_separable_iff (by decide : 0 < 6) (neg_ne_zero.mpr hc)).mpr (by norm_num)
  have ht : Squarefree (f * C a) :=
    (associated_mul_unit_left f (C a) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))).squarefree_iff.mpr
      hs.squarefree
  have hd : 0 < (f * C a).natDegree := by
    rw [mul_comm, natDegree_C_mul ha, natDegree_X_pow_sub_C]
    decide
  have he : algebraMap K[X] (RatFunc K) (f * C a) =
      (1 + RatFunc.X^6 + RatFunc.C (c^6)) * RatFunc.C a := by
    simp only [f, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_neg,
      map_add, map_one]
    ring
  rw [← he]
  exact no_power ht hd (by decide : 1 < 3) u

theorem noncube (c : K) (hc : 1 + c^6 ≠ 0) (u : RatFunc K) :
    u^3 ≠ 1 + RatFunc.X^6 + RatFunc.C (c^6) := by
  simpa only [map_one, mul_one] using multiple c hc 1 one_ne_zero u

/-- The cubic factor of the specialized quartic has no rational root. -/
theorem no_root (c : K) (hc : 1 + c^6 ≠ 0) (u : RatFunc K) :
    u^3 ≠ -4 / (1 + RatFunc.X^6 + RatFunc.C (c^6)) := by
  intro he
  apply multiple c hc (-4)⁻¹ (by norm_num) u⁻¹
  rw [inv_pow, he, inv_div, map_inv₀, map_neg, map_ofNat, div_eq_mul_inv]

end EllipticPoints.Noncube
