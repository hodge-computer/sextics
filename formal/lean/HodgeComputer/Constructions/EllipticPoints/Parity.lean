import HodgeComputer.Constructions.EllipticPoints.Statements
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# The elliptic function field and parity

Write functions on y² = x³ + 1 as A(x) + y B(x). In the coordinate form
of (16) of Diamond and Burns, the source belongs to K. Projection to the
even summand hence preserves the source and the base derivatives. The
elliptic derivative reverses parity, so only its action on y B(x) is needed.
-/

noncomputable section
namespace EllipticPoints
open RatFunc (X C intDegree intDegree_polynomial intDegree_mul)
variable {K : Type} [Field K]

/-- The pole order at infinity is odd. Thus adjoining y gives a field. -/
theorem nonsquare_cubic : ¬ IsSquare ((X : RatFunc K) ^ 3 + 1) := by
  have deg : intDegree ((X : RatFunc K) ^ 3 + 1) = 3 := by
    simpa using (intDegree_polynomial
      (p := (Polynomial.X : Polynomial K) ^ 3 + Polynomial.C 1)).trans
      (congrArg (Nat.cast : ℕ → ℤ) Polynomial.natDegree_X_pow_add_C)
  rintro ⟨r, hr⟩
  rw [hr] at deg
  by_cases zero : r = 0
  · simp [zero] at deg
  rw [intDegree_mul zero zero] at deg
  omega

/-- The function field K(E). The two projections are the unique coefficients
in the basis 1, y over K(x). -/
abbrev Elliptic (K : Type) [Field K] :=
  QuadraticAlgebra (RatFunc K) (X ^ 3 + 1) 0

instance ellipticField : Field (Elliptic K) := by
  letI : Fact (¬ IsSquare ((X : RatFunc K) ^ 3 + 1)) := ⟨nonsquare_cubic⟩
  exact inferInstanceAs (Field (QuadraticAlgebra (RatFunc K) (X ^ 3 + 1) 0))

namespace Elliptic

def x : Elliptic K := ⟨X, 0⟩
def y : Elliptic K := ⟨0, 1⟩

theorem equation : (y : Elliptic K) ^ 2 = x ^ 3 + 1 := by
  ext <;> simp [x, y, pow_succ]

theorem coordinates (u : Elliptic K) :
    u = algebraMap (RatFunc K) _ u.re + y * algebraMap (RatFunc K) _ u.im := by
  ext <;> simp [y]

variable [CharZero K]

/-- Elliptic differentiation D, dual to dx / (2y). -/
def vertical (dx : Derivation ℚ (RatFunc K) (RatFunc K)) (hx : dx X = 1) :
    Derivation ℚ (Elliptic K) (Elliptic K) where
  toFun u := ⟨op dx u.im, 2 * dx u.re⟩
  map_add' u v := by
    ext <;> simp [op, mul_add]
    ring
  map_smul' q u := by
    ext <;> simp [op, smul_add]
  map_one_eq_zero' := by
    ext <;> simp [op, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  leibniz' u v := by
    ext <;> simp [op, smul_eq_mul, hx, nsmul_eq_mul] <;> ring

/-- Differentiation on the base, keeping x and y fixed. -/
def horizontal (B : Derivation ℚ (RatFunc K) (RatFunc K)) (hb : B X = 0) :
    Derivation ℚ (Elliptic K) (Elliptic K) where
  toFun u := ⟨B u.re, B u.im⟩
  map_add' u v := by ext <;> simp
  map_smul' q u := by ext <;> simp
  map_one_eq_zero' := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  leibniz' u v := by
    ext <;> simp [smul_eq_mul, hb] <;> ring

variable (dx : Derivation ℚ (RatFunc K) (RatFunc K)) (hx : dx X = 1)
  (B : Derivation ℚ (RatFunc K) (RatFunc K)) (hb : B X = 0)

theorem vertical_scalar (u : RatFunc K) :
    vertical dx hx (algebraMap (RatFunc K) (Elliptic K) u) =
      2 * y * algebraMap (RatFunc K) (Elliptic K) (dx u) := by
  ext <;> simp [vertical, op, y, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

theorem horizontal_scalar (u : RatFunc K) :
    horizontal B hb (algebraMap (RatFunc K) (Elliptic K) u) =
      algebraMap (RatFunc K) (Elliptic K) (B u) := by
  ext <;> simp [horizontal]

theorem vertical_x : vertical dx hx x = 2 * y := by
  ext <;> simp [x, y, vertical, op, hx, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

theorem vertical_y : vertical dx hx y = 3 * x ^ 2 := by
  ext <;> simp [x, y, vertical, op, pow_two, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

theorem horizontal_x : horizontal B hb x = 0 := by
  ext <;> simp [x, horizontal, hb]

theorem horizontal_y : horizontal B hb y = 0 := by
  ext <;> simp [y, horizontal]

end Elliptic

open Elliptic
variable [CharZero K] {I : Type} [Fintype I]
  (dx : Derivation ℚ (RatFunc K) (RatFunc K))
  (B : I → Derivation ℚ (RatFunc K) (RatFunc K))
  (hx : dx X = 1) (hb : ∀ i, B i X = 0) (f : K)

/-- Equation (16) in contraction coordinates on the full elliptic field. -/
def EllipticExact : Prop :=
  ∃ (H : Elliptic K) (s : I → Elliptic K),
    algebraMap (RatFunc K) (Elliptic K) (C f) =
      vertical dx hx H + ∑ i, horizontal (B i) (hb i) (s i)

/-- Necessity projects to even functions. Conversely take H = y h and
keep the base components in K(x). -/
theorem ellipticExact_iff : EllipticExact dx B hx hb f ↔ EvenExact dx B f := by
  let π := QuadraticAlgebra.reₗ ((X : RatFunc K) ^ 3 + 1) 0
  constructor
  · rintro ⟨H, s, h⟩
    refine ⟨H.im, fun i => (s i).re, ?_⟩
    have h' := congrArg π h
    rw [map_add, map_sum] at h'
    exact h'
  · rintro ⟨h, s, e⟩
    refine ⟨⟨0, h⟩, fun i => ⟨s i, 0⟩, ?_⟩
    rw [e, map_add, map_sum]
    congr 1
    · ext <;> simp [vertical]
    · apply Finset.sum_congr rfl
      intro i _
      ext <;> simp [horizontal]

end EllipticPoints
