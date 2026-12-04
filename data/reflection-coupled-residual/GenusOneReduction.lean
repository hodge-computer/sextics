import HodgeComputer.Constructions.HoldoutCover.Piola
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Exact algebraic differential-field identities on the depressed genus-one cover
`w^2 = U(x) = x^4 + p x^2 + q x + r`, the radial covariant Euler operator, and
the incidence curve.

Every theorem in this module is proved with zero `sorry` over an arbitrary
characteristic-zero field `L`:
1. The `1/w`-weighted five-divergence identity `div_5(C / w) = twistedDiv5(C) / (2 U w)`.
2. `fqlx`'s Reply 1.1 rolling-wheel identity: `div_5((h T + k W) / w) = (T(h) + V(k)) / w`.
3. The weighted Euler scaling identity `div_5(k S_E / w) = (E_{pqr}(k) + 8 k) / w`,
   giving an explicit primitive away from the unique resonance weight `-8`.
4. An explicit polynomial Gauss-Manin second-kind elimination current `Z` that
   constructively reduces any two-coefficient compact remainder
   `(c_0 + c_1 (x^2 + p/6)) / w` (`fqlx` C1) to a single time-constant
   holomorphic coefficient `R_* / w` (`fqlx` R1).
5. `benediamond`'s Reply 1.2 covariant radial Euler primitive theorem, weight-2 vs.
   weight-0 obstruction, and rational-multiplier parity criterion `D φ = (D r / (2 r)) φ`.
6. `benediamond`'s Comment 2 incidence-curve cofactor integration identity
   `∂_z (f / δ) = N / δ^3 ↔ δ T(f) - T(δ) f = N`.
-/

set_option autoImplicit false
noncomputable section

namespace ReflectionCoupledResidual

open scoped BigOperators

section GenusOneCalculus

variable {L : Type*} [Field L]

/-- Depressed monic quartic `U(x) = x^4 + p x^2 + q x + r` in `fqlx` R1 coordinates. -/
def depressedQuartic (p q r x : L) : L :=
  x ^ 4 + p * x ^ 2 + q * x + r

/-- The 5x5 coordinate-derivation table for depressed quartic parameters
`(a, p, q, r, x)` indexed by `0, 1, 2, 3, 4`. -/
structure DepressedQuarticDerivations (D : Fin 5 → Derivation ℤ L L)
    (a p q r x : L) : Prop where
  da : ∀ i : Fin 5, D i a = if i = 0 then 1 else 0
  dp : ∀ i : Fin 5, D i p = if i = 1 then 1 else 0
  dq : ∀ i : Fin 5, D i q = if i = 2 then 1 else 0
  dr : ∀ i : Fin 5, D i r = if i = 3 then 1 else 0
  dx : ∀ i : Fin 5, D i x = if i = 4 then 1 else 0

/-- The cleared `1/w`-twisted five-divergence `∑_α (2 U D_α C_α - (D_α U) C_α)`
from `fqlx` C1. -/
def twistedDiv5 (D : Fin 5 → Derivation ℤ L L) (U : L) (C : Fin 5 → L) : L :=
  ∑ α : Fin 5, (2 * U * D α (C α) - D α U * C α)

theorem twistedDiv5_add (D : Fin 5 → Derivation ℤ L L) (U : L) (C₁ C₂ : Fin 5 → L) :
    twistedDiv5 D U (fun α => C₁ α + C₂ α) = twistedDiv5 D U C₁ + twistedDiv5 D U C₂ := by
  simp only [twistedDiv5, map_add, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  ring

theorem derivation_ofNat (D : Derivation ℤ L L) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n)) = 0 := by
  have h : (no_index (OfNat.ofNat n) : L) = (n : L) := (Nat.cast_ofNat (R := L) (n := n)).symm
  rw [h]
  exact D.map_natCast n

theorem derivation_div_ofNat (D : Derivation ℤ L L) (f : L) (n : ℕ) [n.AtLeastTwo] :
    D (f / no_index (OfNat.ofNat n)) = D f / no_index (OfNat.ofNat n) := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, derivation_ofNat]
  simp only [smul_eq_mul, mul_zero, zero_add, div_eq_mul_inv]
  ring

/-- Chain rule for a square root `w^2 = U` in characteristic zero. -/
theorem derivation_sqrt [CharZero L] (D : Derivation ℤ L L) {U w : L}
    (hw : w ≠ 0) (hsq : w ^ 2 = U) :
    D w = D U / (2 * w) := by
  have h2 : (2 : L) ≠ 0 := by norm_num
  have hd := congrArg D hsq
  rw [Derivation.leibniz_pow] at hd
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at hd
  rw [eq_div_iff (mul_ne_zero h2 hw)]
  linear_combination hd

/-- Exact algebraic cover identity linking `div_5(C / w)` to `twistedDiv5 D U C`. -/
theorem div5_div_w [CharZero L] (D : Fin 5 → Derivation ℤ L L) {U w : L}
    (hw : w ≠ 0) (hsq : w ^ 2 = U) (C : Fin 5 → L) :
    HoldoutConstruction.fieldDivergence D (fun α => C α / w) =
      twistedDiv5 D U C / (2 * U * w) := by
  have hU : U ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hw
  have h2 : (2 : L) ≠ 0 := by norm_num
  unfold HoldoutConstruction.fieldDivergence twistedDiv5
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro α _
  have hdw : D α w = D α U / (2 * w) := derivation_sqrt (D α) hw hsq
  rw [Derivation.leibniz_div, hdw]
  simp only [smul_eq_mul]
  field_simp [hw, hU, h2]
  linear_combination C α * D α U * hsq

theorem depressedQuartic_derivs (D : Fin 5 → Derivation ℤ L L) {a p q r x : L}
    (hD : DepressedQuarticDerivations D a p q r x) :
    D 0 (depressedQuartic p q r x) = 0 ∧
    D 1 (depressedQuartic p q r x) = x ^ 2 ∧
    D 2 (depressedQuartic p q r x) = x ∧
    D 3 (depressedQuartic p q r x) = 1 ∧
    D 4 (depressedQuartic p q r x) = 4 * x ^ 3 + 2 * p * x + q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [depressedQuartic, hD.dp, hD.dq, hD.dr, hD.dx]
  · simp [depressedQuartic, hD.dp, hD.dq, hD.dr, hD.dx]
  · simp [depressedQuartic, hD.dp, hD.dq, hD.dr, hD.dx]
  · simp [depressedQuartic, hD.dp, hD.dq, hD.dr, hD.dx]
  · simp [depressedQuartic, hD.dp, hD.dq, hD.dr, hD.dx]; ring

/-- The translation derivation `T = ∂_a` from `fqlx` R1. -/
def T_deriv (D : Fin 5 → Derivation ℤ L L) (h : L) : L := D 0 h

/-- The rolling-wheel parameter derivation `V = 6 q ∂_p + (8 r - 2 p^2) ∂_q - p q ∂_r`
from `fqlx` R1. -/
def V_deriv (D : Fin 5 → Derivation ℤ L L) (p q r k : L) : L :=
  6 * q * D 1 k + (8 * r - 2 * p ^ 2) * D 2 k - p * q * D 3 k

/-- The five-component rolling-wheel current `h T + k (V + (p + 2 x^2) ∂_x)`
from `fqlx` R1. -/
def rollingWheelField (p q r x h k : L) : Fin 5 → L :=
  ![h, 6 * q * k, (8 * r - 2 * p ^ 2) * k, -(p * q) * k, (p + 2 * x ^ 2) * k]

/-- Exact cleared rolling-wheel identity (`fqlx` R1):
`twistedDiv5 D U (h T + k W) = 2 U (T(h) + V(k))` whenever `D_x h = D_x k = 0`. -/
theorem rollingWheel_twistedDiv5 (D : Fin 5 → Derivation ℤ L L) {a p q r x : L}
    (hD : DepressedQuarticDerivations D a p q r x)
    {h k : L} (hk : D 4 k = 0) :
    twistedDiv5 D (depressedQuartic p q r x) (rollingWheelField p q r x h k) =
      2 * depressedQuartic p q r x * (T_deriv D h + V_deriv D p q r k) := by
  have ⟨hU0, hU1, hU2, hU3, hU4⟩ := depressedQuartic_derivs D hD
  simp only [twistedDiv5, Fin.sum_univ_five, rollingWheelField, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hU0, hU1, hU2, hU3, hU4]
  simp only [map_neg, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    derivation_ofNat, smul_eq_mul, nsmul_eq_mul, hD.dp, hD.dq, hD.dr, hD.dx, hk]
  norm_num [depressedQuartic, T_deriv, V_deriv]
  ring

/-- Exact cover rolling-wheel identity (`fqlx` R1):
`div_5((h T + k W) / w) = (T(h) + V(k)) / w`. -/
theorem rollingWheel_div5_div_w [CharZero L] (D : Fin 5 → Derivation ℤ L L)
    {a p q r x w : L} (hD : DepressedQuarticDerivations D a p q r x)
    (hw : w ≠ 0) (hsq : w ^ 2 = depressedQuartic p q r x)
    {h k : L} (hk : D 4 k = 0) :
    HoldoutConstruction.fieldDivergence D
        (fun α => rollingWheelField p q r x h k α / w) =
      (T_deriv D h + V_deriv D p q r k) / w := by
  have hU : depressedQuartic p q r x ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hw
  have h2 : (2 : L) ≠ 0 := by norm_num
  rw [div5_div_w D hw hsq, rollingWheel_twistedDiv5 D hD hk]
  field_simp [hw, hU, h2]

/-- Weighted Euler derivation `E_{pqr} = 2 p ∂_p + 3 q ∂_q + 4 r ∂_r` on `(p, q, r)`. -/
def eulerPQR (D : Fin 5 → Derivation ℤ L L) (p q r k : L) : L :=
  2 * p * D 1 k + 3 * q * D 2 k + 4 * r * D 3 k

/-- Weighted Euler scaling current `k (2 p ∂_p + 3 q ∂_q + 4 r ∂_r + x ∂_x)`. -/
def scalingField (p q r x k : L) : Fin 5 → L :=
  ![0, 2 * p * k, 3 * q * k, 4 * r * k, x * k]

/-- Exact cleared weighted-Euler scaling identity:
`twistedDiv5 D U (k S_E) = 2 U (E_{pqr}(k) + 8 k)` whenever `D_x k = 0`. -/
theorem scalingField_twistedDiv5 (D : Fin 5 → Derivation ℤ L L) {a p q r x : L}
    (hD : DepressedQuarticDerivations D a p q r x) {k : L} (hk : D 4 k = 0) :
    twistedDiv5 D (depressedQuartic p q r x) (scalingField p q r x k) =
      2 * depressedQuartic p q r x * (eulerPQR D p q r k + 8 * k) := by
  have ⟨hU0, hU1, hU2, hU3, hU4⟩ := depressedQuartic_derivs D hD
  simp only [twistedDiv5, Fin.sum_univ_five, scalingField, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hU0, hU1, hU2, hU3, hU4]
  simp only [map_zero, Derivation.leibniz, derivation_ofNat, smul_eq_mul,
    hD.dp, hD.dq, hD.dr, hD.dx, hk]
  norm_num [depressedQuartic, eulerPQR]
  ring

/-- Exact cover Euler scaling identity:
`div_5(k S_E / w) = (E_{pqr}(k) + 8 k) / w`. -/
theorem scalingField_div5_div_w [CharZero L] (D : Fin 5 → Derivation ℤ L L)
    {a p q r x w : L} (hD : DepressedQuarticDerivations D a p q r x)
    (hw : w ≠ 0) (hsq : w ^ 2 = depressedQuartic p q r x)
    {k : L} (hk : D 4 k = 0) :
    HoldoutConstruction.fieldDivergence D
        (fun α => scalingField p q r x k α / w) =
      (eulerPQR D p q r k + 8 * k) / w := by
  have hU : depressedQuartic p q r x ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hw
  have h2 : (2 : L) ≠ 0 := by norm_num
  rw [div5_div_w D hw hsq, scalingField_twistedDiv5 D hD hk]
  field_simp [hw, hU, h2]

/-- Non-resonant Euler primitive: any `x`-constant holomorphic coefficient `k`
of weighted `(p, q, r)`-degree `d ≠ -8` admits an immediate explicit scaling
primitive `k S_E / ((d + 8) w)`. Only the Euler resonance `d = -8` escapes. -/
theorem scalingField_primitive_of_nonresonant [CharZero L] (D : Fin 5 → Derivation ℤ L L)
    {a p q r x w : L} (hD : DepressedQuarticDerivations D a p q r x)
    (hw : w ≠ 0) (hsq : w ^ 2 = depressedQuartic p q r x)
    {k d : L} (hk : D 4 k = 0) (hd_const : ∀ i : Fin 5, D i d = 0)
    (heuler : eulerPQR D p q r k = d * k) (hnonres : d + 8 ≠ 0) :
    HoldoutConstruction.fieldDivergence D
        (fun α => scalingField p q r x (k / (d + 8)) α / w) =
      k / w := by
  have hd8 : ∀ i : Fin 5, D i (d + 8) = 0 := by
    intro i
    rw [map_add, hd_const i, derivation_ofNat, add_zero]
  have hdivD (i : Fin 5) : D i (k / (d + 8)) = D i k / (d + 8) := by
    rw [Derivation.leibniz_div, hd8 i]
    simp only [smul_eq_mul]
    field_simp [hnonres]
    ring
  have hk' : D 4 (k / (d + 8)) = 0 := by rw [hdivD 4, hk, zero_div]
  rw [scalingField_div5_div_w D hD hw hsq hk']
  have heq : eulerPQR D p q r (k / (d + 8)) + 8 * (k / (d + 8)) =
      (eulerPQR D p q r k + 8 * k) / (d + 8) := by
    simp only [eulerPQR, hdivD]
    field_simp [hnonres]
  rw [heq, heuler]
  field_simp [hnonres, hw]

/-- Explicit polynomial Gauss-Manin second-kind elimination current
`(c_1 / 4) * Z` where `Z = (0, 16 r, -2 p q, 8 p r - 3 q^2, 4 x^3 + 4 p x + 3 q)`. -/
def secondKindField (p q r x c1 : L) : Fin 5 → L :=
  ![0,
    4 * r * c1,
    -(p * q * c1) / 2,
    (2 * p * r - 3 * q ^ 2 / 4) * c1,
    (x ^ 3 + p * x + 3 * q / 4) * c1]

/-- The holomorphic shift produced when eliminating `c_1 x^2 / w` via `secondKindField`. -/
def secondKindShift (D : Fin 5 → Derivation ℤ L L) (p q r c1 : L) : L :=
  (3 / 2 : L) * p * c1 + 4 * r * D 1 c1 - (1 / 2 : L) * p * q * D 2 c1 +
    (2 * p * r - (3 / 4 : L) * q ^ 2) * D 3 c1

/-- The resulting single time-constant holomorphic remainder `R_*` after eliminating
the second-kind term `c_1 (x^2 + p/6) / w` from `fqlx` C1's two-coefficient form. -/
def reducedHolomorphicCoeff (D : Fin 5 → Derivation ℤ L L) (p q r c0 c1 : L) : L :=
  c0 + (1 / 6 : L) * p * c1 - secondKindShift D p q r c1

/-- Exact cleared Gauss-Manin identity:
`twistedDiv5 D U (secondKindField p q r x c1) = 2 U (c1 * x^2 + secondKindShift)`. -/
theorem secondKind_twistedDiv5 [CharZero L] (D : Fin 5 → Derivation ℤ L L) {a p q r x : L}
    (hD : DepressedQuarticDerivations D a p q r x) {c1 : L} (hc1 : D 4 c1 = 0) :
    twistedDiv5 D (depressedQuartic p q r x) (secondKindField p q r x c1) =
      2 * depressedQuartic p q r x * (c1 * x ^ 2 + secondKindShift D p q r c1) := by
  have ⟨hU0, hU1, hU2, hU3, hU4⟩ := depressedQuartic_derivs D hD
  have hdiv2 : ∀ (i : Fin 5) (f : L), D i (f / 2) = D i f / 2 :=
    fun i f => derivation_div_ofNat (D i) f 2
  have hdiv4 : ∀ (i : Fin 5) (f : L), D i (f / 4) = D i f / 4 :=
    fun i f => derivation_div_ofNat (D i) f 4
  simp only [twistedDiv5, Fin.sum_univ_five, secondKindField, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hU0, hU1, hU2, hU3, hU4]
  simp only [map_zero, map_neg, map_add, map_sub, hdiv2, hdiv4, Derivation.leibniz,
    Derivation.leibniz_pow, derivation_ofNat, smul_eq_mul, nsmul_eq_mul,
    hD.dp, hD.dq, hD.dr, hD.dx, hc1]
  norm_num [depressedQuartic, secondKindShift]
  ring

/-- Constructive `fqlx` C1 → R1 reduction: any two-coefficient compact differential
`(c_0 + c_1 (x^2 + p/6)) / w` splits explicitly into `div_5(secondKindField / w)`
plus a single holomorphic term `R_* / w`. -/
theorem secondKind_reduction_div_w [CharZero L] (D : Fin 5 → Derivation ℤ L L)
    {a p q r x w : L} (hD : DepressedQuarticDerivations D a p q r x)
    (hw : w ≠ 0) (hsq : w ^ 2 = depressedQuartic p q r x)
    {c0 c1 : L} (hc1 : D 4 c1 = 0) :
    (c0 + c1 * (x ^ 2 + p / 6)) / w =
      HoldoutConstruction.fieldDivergence D
          (fun α => secondKindField p q r x c1 α / w) +
        reducedHolomorphicCoeff D p q r c0 c1 / w := by
  have hU : depressedQuartic p q r x ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hw
  have h2 : (2 : L) ≠ 0 := by norm_num
  rw [div5_div_w D hw hsq, secondKind_twistedDiv5 D hD hc1]
  unfold reducedHolomorphicCoeff
  field_simp [hw, hU, h2]
  ring

/-- When the five coordinate derivations commute, the reduced holomorphic coefficient
`R_*` remains strictly time-constant (`D_x R_* = 0`). -/
theorem reducedHolomorphicCoeff_time_constant
    (D : Fin 5 → Derivation ℤ L L) (hcomm : ∀ i j : Fin 5, Function.Commute (D i) (D j))
    {a p q r x : L} (hD : DepressedQuarticDerivations D a p q r x)
    {c0 c1 : L} (hc0 : D 4 c0 = 0) (hc1 : D 4 c1 = 0) :
    D 4 (reducedHolomorphicCoeff D p q r c0 c1) = 0 := by
  have hD4_div : ∀ (n : ℕ) [n.AtLeastTwo], D 4 ((1 : L) / OfNat.ofNat n) = 0 := by
    intro n _
    rw [derivation_div_ofNat (D 4) 1 n, Derivation.map_one_eq_zero, zero_div]
  have hD4_32 : D 4 ((3 / 2 : L)) = 0 := by
    rw [derivation_div_ofNat (D 4) 3 2, derivation_ofNat, zero_div]
  have hD4_34 : D 4 ((3 / 4 : L)) = 0 := by
    rw [derivation_div_ofNat (D 4) 3 4, derivation_ofNat, zero_div]
  have hcomm1 : D 4 (D 1 c1) = 0 := by rw [hcomm 4 1 c1, hc1, map_zero]
  have hcomm2 : D 4 (D 2 c1) = 0 := by rw [hcomm 4 2 c1, hc1, map_zero]
  have hcomm3 : D 4 (D 3 c1) = 0 := by rw [hcomm 4 3 c1, hc1, map_zero]
  unfold reducedHolomorphicCoeff secondKindShift
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    derivation_ofNat, smul_eq_mul, nsmul_eq_mul,
    hD4_div 6, hD4_div 2, hD4_32, hD4_34,
    hD.dp 4, hD.dq 4, hD.dr 4, hc0, hc1, hcomm1, hcomm2, hcomm3]
  norm_num

end GenusOneCalculus

section RadialAuditAndIncidenceCurve

variable {L : Type*} [Field L]

/-- Covariant divergence on a rank-2 compact cohomology bundle (`benediamond` R2). -/
def covariantDiv {ι : Type*} [Fintype ι] (D : ι → Derivation ℤ L L)
    (Γ : ι → Matrix (Fin 2) (Fin 2) L) (C : ι → Fin 2 → L) : Fin 2 → L :=
  fun a => ∑ j : ι, (D j (C j a) + ∑ b : Fin 2, Γ j a b * C j b)

/-- Radial covariant operator `D_S f = S(f) + (div S) f + Γ_S f` (`benediamond` R2). -/
def radialCovariantOp {ι : Type*} [Fintype ι] (D : ι → Derivation ℤ L L)
    (Γ : ι → Matrix (Fin 2) (Fin 2) L) (S : ι → L) (f : Fin 2 → L) : Fin 2 → L :=
  fun a =>
    (∑ j : ι, S j * D j (f a)) +
    (∑ j : ι, D j (S j)) * f a +
    ∑ j : ι, ∑ b : Fin 2, S j * Γ j a b * f b

/-- Covariant Euler identity (`benediamond` R2):
if `D_S f = m f` with nonzero constant weight `m`, then `Div_∇(S^j f / m) = f`. -/
theorem covariantEuler_primitive {ι : Type*} [Fintype ι] (D : ι → Derivation ℤ L L)
    (Γ : ι → Matrix (Fin 2) (Fin 2) L) (S : ι → L) (f : Fin 2 → L)
    {m : L} (hm : m ≠ 0) (hm_const : ∀ j : ι, D j m = 0)
    (heigen : radialCovariantOp D Γ S f = fun a => m * f a) :
    covariantDiv D Γ (fun j a => (m⁻¹ * S j) * f a) = f := by
  have hinv (j : ι) : D j m⁻¹ = 0 := by
    rw [Derivation.leibniz_inv, hm_const j]
    simp
  funext a
  have ha := congrFun heigen a
  simp only [covariantDiv, radialCovariantOp] at ha ⊢
  have hterm (j : ι) :
      D j ((m⁻¹ * S j) * f a) + ∑ b : Fin 2, Γ j a b * ((m⁻¹ * S j) * f b) =
        m⁻¹ * (S j * D j (f a) + D j (S j) * f a + ∑ b : Fin 2, S j * Γ j a b * f b) := by
    simp only [Derivation.leibniz, smul_eq_mul, hinv j, mul_zero, add_zero]
    rw [mul_add, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [ha]
  field_simp [hm]

/-- Weight-2 vs. weight-0 radial obstruction (`benediamond` R2): in characteristic
zero, no constant multiple of a weight-2 Cartan forcing (`D_S k = 2 k`) can equal
a nonzero weight-0 actual compact source (`D_S h = 0`). -/
theorem radial_weight_obstruction [CharZero L] {ι : Type*} [Fintype ι]
    (D : ι → Derivation ℤ L L) (Γ : ι → Matrix (Fin 2) (Fin 2) L) (S : ι → L)
    (k h : Fin 2 → L)
    (hk : radialCovariantOp D Γ S k = fun a => 2 * k a)
    (hh : radialCovariantOp D Γ S h = 0) (hh_ne : h ≠ 0)
    (c : L) (hc_const : ∀ j : ι, D j c = 0) :
    (fun a => c * k a) ≠ h := by
  intro heq
  have hlin : radialCovariantOp D Γ S (fun a => c * k a) =
      fun a => c * radialCovariantOp D Γ S k a := by
    funext a
    simp only [radialCovariantOp, Derivation.leibniz, smul_eq_mul, hc_const,
      mul_zero, add_zero]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro j _; ring
      · ring
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
  rw [heq, hh] at hlin
  have h2ne : (2 : L) ≠ 0 := by norm_num
  apply hh_ne
  funext a
  have ha := congrFun hlin a
  rw [hk] at ha
  simp only [Pi.zero_apply] at ha ⊢
  have h0 : 2 * (c * k a) = 0 := by linear_combination -ha
  have hck : c * k a = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
  have ha' := congrFun heq a
  rw [← ha', hck]

/-- Weight-correction multiplier criterion (`benediamond` R2):
for `R = B^4 * r` and `f = B^2 * φ`, the condition `D(f / √R) = 0` (written in
cleared form `2 R D(f) = D(R) f`) is equivalent to `2 r D(φ) = D(r) φ`
(equivalently `D(φ) = (D(r) / (2 r)) φ`). -/
theorem weight_correction_criterion (D : Derivation ℤ L L) {B r φ : L}
    (hB : B ≠ 0) :
    2 * (B ^ 4 * r) * D (B ^ 2 * φ) = D (B ^ 4 * r) * (B ^ 2 * φ) ↔
      2 * r * D φ = D r * φ := by
  have hB6 : B ^ 6 ≠ 0 := pow_ne_zero 6 hB
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hdiff :
      (2 * (B ^ 4 * r) * (B ^ 2 * D φ + φ * (2 * (B ^ (2 - 1) * D B))) -
        (B ^ 4 * D r + r * (4 * (B ^ (4 - 1) * D B))) * (B ^ 2 * φ)) =
      B ^ 6 * (2 * r * D φ - D r * φ) := by
    norm_num
    ring
  constructor
  · intro h
    have h0 : B ^ 6 * (2 * r * D φ - D r * φ) = 0 := by
      rw [← hdiff]
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hB6)
  · intro h
    have h0 : B ^ 6 * (2 * r * D φ - D r * φ) = 0 := by
      rw [sub_eq_zero.mpr h, mul_zero]
    rw [← hdiff] at h0
    linear_combination h0

/-- Incidence-curve cofactor integration identity (`benediamond` C2):
with Jacobian minor `δ ≠ 0` and cofactor tangent derivation `T = δ • ∂_z`,
the differential equation `∂_z (f / δ) = N / δ^3` is equivalent to
`δ T(f) - T(δ) f = N`. -/
theorem incidence_cofactor_integration (dz : Derivation ℤ L L) {δ f N : L} (hδ : δ ≠ 0) :
    dz (f / δ) = N / δ ^ 3 ↔ δ * (δ * dz f) - (δ * dz δ) * f = N := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  constructor
  · intro h
    have h1 := congrArg (fun x => x * δ ^ 3) h
    field_simp [hδ] at h1
    linear_combination h1
  · intro h
    field_simp [hδ]
    linear_combination h

end RadialAuditAndIncidenceCurve

end ReflectionCoupledResidual
