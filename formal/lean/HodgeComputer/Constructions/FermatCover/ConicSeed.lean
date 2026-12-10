import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import HodgeComputer.Constructions.FermatCover.FermatBase

/-!
Shared conic-family polynomials and the coupling-parameterized abstract seed
interface `ConicSeed c` for the Fermat-cover moving-conic construction.

The conic family, its coefficient relations, and its two Jacobian polynomials
(`gEven`, `gOdd`) are due to `fqlx` (with OpenAI ChatGPT assistance). The
coupling-parameterized interface unifies the split coupling (`Coupling.split`)
and the paired coupling (`Coupling.paired`, adapted by `DiamondJM` with Claude
Code assistance).
-/

noncomputable section

namespace FermatCover.Seed

def m (r : ℝ) : ℝ := r ^ 4 - 4 * r ^ 3 + 5 * r ^ 2 + r - 2

def gEven (r : ℝ) : ℝ :=
  16 * r ^ 11 - 80 * r ^ 10 + 96 * r ^ 9 + 144 * r ^ 8 - 380 * r ^ 7 + 240 * r ^ 6 +
  84 * r ^ 5 - 178 * r ^ 4 + 63 * r ^ 3 + 9 * r ^ 2 - 8 * r + 1

def gOdd (r : ℝ) : ℝ :=
  8 * r ^ 11 - 48 * r ^ 10 + 112 * r ^ 9 - 16 * r ^ 8 - 224 * r ^ 7 + 352 * r ^ 6 -
  275 * r ^ 5 + 101 * r ^ 4 + 11 * r ^ 3 - 24 * r ^ 2 + 8 * r - 1

def R (r : ℝ) : ℝ := r * (1 - r - r ^ 2) / (1 - r)
def M (r : ℝ) : ℝ := r ^ 2 * m r / (r - 1) ^ 2
def a (r : ℝ) : ℝ := 3 * (1 - 2 * r) / (1 - r)
def b (r : ℝ) : ℝ := 3 * (1 - 2 * r)

theorem coefficient_relations {r : ℝ} (hr1 : r ≠ 1) :
    a r * r + 3 * r ^ 2 - 3 * R r = 0 ∧
    a r + 3 * r ^ 2 + 6 * r - 3 * R r - 3 = 0 ∧
    M r + b r * r + 3 * r ^ 2 + 6 * r * R r - (R r) ^ 2 - 3 * R r = 0 ∧
    b r + 6 * r - 3 = 0 := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have h2 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  unfold a b M R m
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  · ring

def evalH (alpha beta x0 x1 x2 S P : ℂ) : ℂ :=
  x0 ^ 6 + x1 ^ 6 + x2 ^ 6 + P * (alpha * x0 ^ 3 * x1 + beta * x1 ^ 3 * x2) + S ^ 3 - 3 * S * P ^ 2

def scaledH (_r z x0 x1 x2 S Q : ℂ) (mm aa bb : ℂ) : ℂ :=
  z * (x0 ^ 6 + x2 ^ 6 + S ^ 3) + mm * x1 ^ 6 + aa * x0 ^ 3 * x1 * Q + bb * x1 ^ 3 * x2 * Q -
    3 * S * Q ^ 2

theorem scaled_curve_identity (r z mm aa bb : ℂ)
    (h2 : aa * r + 3 * r ^ 2 - 3 * z ^ 2 = 0)
    (h4 : aa + 3 * r ^ 2 + 6 * r - 3 * z ^ 2 - 3 = 0)
    (h6 : mm + bb * r + 3 * r ^ 2 + 6 * r * z ^ 2 - z ^ 4 - 3 * z ^ 2 = 0)
    (h8 : bb + 6 * r - 3 = 0) (s t : ℂ) :
    scaledH r z (s ^ 2) (s * t) (t ^ 2)
      (-(s ^ 4 + z * s ^ 2 * t ^ 2 + t ^ 4)) (r * s ^ 3 * t + z * s * t ^ 3) mm aa bb = 0 := by
  unfold scaledH
  linear_combination s ^ 10 * t ^ 2 * h2 + z * s ^ 8 * t ^ 4 * h4 +
    s ^ 6 * t ^ 6 * h6 + z * s ^ 4 * t ^ 8 * h8

/-- An exact characteristic-zero conic seed for coupling `c`.
The base point `(alpha, baseBeta)` lies on the Fermat curve `α⁶ + β⁶ = 1`, while
the conic lies on the quotient hypersurface with coupling parameters
`(alpha, c.secondFactor alpha baseBeta)`. -/
structure ConicSeed (c : Coupling) where
  r : ℝ
  r_ne_zero : r ≠ 0
  r_ne_one : r ≠ 1
  gEven_ne_zero : gEven r ≠ 0
  gOdd_ne_zero : gOdd r ≠ 0
  q : ℂ
  k : ℂ
  q_ne_zero : q ≠ 0
  k_ne_zero : k ≠ 0
  q_power : q ^ 4 = (R r : ℂ)
  k_power : k ^ 6 = (M r : ℂ) / q ^ 2
  baseBeta : ℂ
  base_relation : ((a r : ℂ) / (k * q)) ^ 6 + baseBeta ^ 6 = 1
  second_eq : c.secondFactor ((a r : ℂ) / (k * q)) baseBeta = (b r : ℂ) / (k ^ 3 * q)

def ConicSeed.alpha {c : Coupling} (p : ConicSeed c) : ℂ :=
  (a p.r : ℂ) / (p.k * p.q)

def ConicSeed.second {c : Coupling} (p : ConicSeed c) : ℂ :=
  c.secondFactor p.alpha p.baseBeta

theorem ConicSeed.alpha_base_relation {c : Coupling} (p : ConicSeed c) :
    p.alpha ^ 6 + p.baseBeta ^ 6 = 1 :=
  p.base_relation

theorem ConicSeed.second_value {c : Coupling} (p : ConicSeed c) :
    p.second = (b p.r : ℂ) / (p.k ^ 3 * p.q) :=
  p.second_eq

theorem ConicSeed.scaled_curve {c : Coupling} (p : ConicSeed c) (s t : ℂ) :
    scaledH (p.r : ℂ) (p.q ^ 2) (s ^ 2) (s * t) (t ^ 2)
      (-(s ^ 4 + p.q ^ 2 * s ^ 2 * t ^ 2 + t ^ 4))
      ((p.r : ℂ) * s ^ 3 * t + p.q ^ 2 * s * t ^ 3)
      (M p.r : ℂ) (a p.r : ℂ) (b p.r : ℂ) = 0 := by
  obtain ⟨h2, h4, h6, h8⟩ := coefficient_relations p.r_ne_one
  have hqq : (p.q ^ 2) ^ 2 = (R p.r : ℂ) := by
    rw [← pow_mul, show 2 * 2 = 4 by decide, p.q_power]
  apply scaled_curve_identity
  · rw [hqq]; exact_mod_cast h2
  · rw [hqq]; exact_mod_cast h4
  · rw [show (p.q ^ 2) ^ 4 = ((p.q ^ 2) ^ 2) ^ 2 by ring, hqq]
    exact_mod_cast h6
  · exact_mod_cast h8

theorem ConicSeed.curve {c : Coupling} (p : ConicSeed c) (s t : ℂ) :
    evalH p.alpha p.second (s ^ 2) (p.k * s * t) (t ^ 2)
      (-(s ^ 4 + p.q ^ 2 * s ^ 2 * t ^ 2 + t ^ 4))
      (((p.r : ℂ) / p.q) * s ^ 3 * t + p.q * s * t ^ 3) = 0 := by
  have hq := p.q_ne_zero
  have hk := p.k_ne_zero
  have hc := p.scaled_curve s t
  have hm : p.k ^ 6 * p.q ^ 2 = (M p.r : ℂ) := by
    rw [p.k_power]
    field_simp
  have he : p.q ^ 2 * evalH p.alpha p.second (s ^ 2) (p.k * s * t) (t ^ 2)
      (-(s ^ 4 + p.q ^ 2 * s ^ 2 * t ^ 2 + t ^ 4))
      (((p.r : ℂ) / p.q) * s ^ 3 * t + p.q * s * t ^ 3) =
    scaledH (p.r : ℂ) (p.q ^ 2) (s ^ 2) (s * t) (t ^ 2)
      (-(s ^ 4 + p.q ^ 2 * s ^ 2 * t ^ 2 + t ^ 4))
      ((p.r : ℂ) * s ^ 3 * t + p.q ^ 2 * s * t ^ 3)
      (M p.r : ℂ) (a p.r : ℂ) (b p.r : ℂ) := by
    rw [p.second_value]
    unfold evalH scaledH ConicSeed.alpha
    field_simp
    linear_combination s ^ 6 * t ^ 6 * hm
  rw [hc] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

end FermatCover.Seed
end
