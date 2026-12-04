import Proposal.PhysicalCover
import Mathlib.Tactic

/-!
# Universal cubic Hermite reductions, compact Gauss-Manin connection, and twisted elliptic companion

This module proves (with zero `sorry`):
1. All five exact universal cubic Hermite reductions (`k = 0, 1, 2, 3, 4`) reducing
   `5 V^k / (6 z^11)` modulo `∂_V(· / z^5)` onto the rank-two basis `(1/z^5, V/z^5)`.
2. The complete `2 × 2` Gauss-Manin connection matrices `(M_a, M_b, M_c, M_d)` (with their
   exact Hankel identities `M_a e_0 = M_b e_1`, etc.) and physical-cover connection
   `(N_r, N_v, N_t)`.
3. The Hermite-reduced one-row residual `reducedResidualHermiteTarget` (matching
   `benediamond` Reply 6.4's `-L M_a e_1 / (36 t^2)`) together with:
   - `hasCertificate_of_reduced_residual_hermite`: lifting any fibre-dependent primitive
     of `reducedResidualHermiteTarget` to `HodgeComputer.HasCertificate`;
   - `exists_reduced_residual_hermite_of_finite_extension`: normalized-trace descent from
     any finite extension `L / SkewFunctionField`;
   - `exists_reduced_residual_hermite_of_compact_connection` and
     `hasCertificate_of_compact_connection`: lifting any base-only solution of the
     three-variable `(r, v, t)` rank-two compact Gauss-Manin system directly to
     `HodgeComputer.HasCertificate`.
4. All exact polynomial and differential identities of `fqlx`'s quartic twisted elliptic
   companion (Comment 6, §§2–3): the quartic cover `R(β) = 0`, elliptic curve equation
   `υ^2 + M(1 + a ξ^3) = 0`, differential pullback `dξ/(2υ) = -(U + L)/(6 z^5) dU`,
   and the exact pushed-source identity `C_β`.
-/

set_option autoImplicit false
noncomputable section

namespace OneReflectionSkew

open HodgeComputer HoldoutConstruction
open scoped BigOperators

/-! ## Universal cubic Hermite reductions for `k = 0, 1, 2, 3, 4` -/

section UniversalHermite

variable {K : Type*} [CommRing K]

/-- Numerator of `6 a δ m_{k,0}` in the Hermite reduction of `5 V^k / (6 z^11)`. -/
def hermiteM0 (k : Fin 5) (a b c d : K) : K :=
  match k with
  | 0 => a * (81 * a ^ 2 * d - 33 * a * b * c + 8 * b ^ 3)
  | 1 => -2 * a * (9 * a * b * d - 9 * a * c ^ 2 + 2 * b ^ 2 * c)
  | 2 => -a * (27 * a * c * d - 12 * b ^ 2 * d + b * c ^ 2)
  | 3 => 2 * a * (27 * a * d ^ 2 - 6 * b * c * d + c ^ 3)
  | 4 => -(9 * a * d - b * c) * (4 * b * d - c ^ 2)

/-- Numerator of `6 a δ m_{k,1}` in the Hermite reduction of `5 V^k / (6 z^11)`. -/
def hermiteM1 (k : Fin 5) (a b c d : K) : K :=
  match k with
  | 0 => -6 * a ^ 2 * (3 * a * c - b ^ 2)
  | 1 => 3 * a ^ 2 * (9 * a * d - b * c)
  | 2 => -6 * a ^ 2 * (3 * b * d - c ^ 2)
  | 3 => -3 * a * (3 * a * c * d - 4 * b ^ 2 * d + b * c ^ 2)
  | 4 => 2 * (54 * a ^ 2 * d ^ 2 - 30 * a * b * c * d + 7 * a * c ^ 3 +
      4 * b ^ 3 * d - b ^ 2 * c ^ 2)

/-- Constant coefficient of `6 a δ Q_k(V)` in the Hermite primitive. -/
def hermiteQ0 (k : Fin 5) (a b c d : K) : K :=
  match k with
  | 0 => 6 * a * (3 * a * b * d - 4 * a * c ^ 2 + b ^ 2 * c)
  | 1 => 12 * a * d * (3 * a * c - b ^ 2)
  | 2 => -6 * a * d * (9 * a * d - b * c)
  | 3 => 12 * a * d * (3 * b * d - c ^ 2)
  | 4 => 6 * d * (3 * a * c * d - 4 * b ^ 2 * d + b * c ^ 2)

/-- Linear coefficient of `6 a δ Q_k(V)` in the Hermite primitive. -/
def hermiteQ1 (k : Fin 5) (a b c d : K) : K :=
  match k with
  | 0 => 6 * a * (9 * a ^ 2 * d - 7 * a * b * c + 2 * b ^ 3)
  | 1 => 6 * a * (3 * a * b * d + 2 * a * c ^ 2 - b ^ 2 * c)
  | 2 => -6 * a * (3 * a * c * d + 2 * b ^ 2 * d - b * c ^ 2)
  | 3 => -6 * a * (9 * a * d ^ 2 - 7 * b * c * d + 2 * c ^ 3)
  | 4 => 6 * (6 * a * b * d ^ 2 + a * c ^ 2 * d - 4 * b ^ 2 * c * d + b * c ^ 3)

/-- Quadratic coefficient of `6 a δ Q_k(V)` in the Hermite primitive. -/
def hermiteQ2 (k : Fin 5) (a b c d : K) : K :=
  match k with
  | 0 => -12 * a ^ 2 * (3 * a * c - b ^ 2)
  | 1 => 6 * a ^ 2 * (9 * a * d - b * c)
  | 2 => -12 * a ^ 2 * (3 * b * d - c ^ 2)
  | 3 => -6 * a * (3 * a * c * d - 4 * b ^ 2 * d + b * c ^ 2)
  | 4 => -6 * (9 * a ^ 2 * d ^ 2 - 10 * a * b * c * d + 2 * a * c ^ 3 +
      4 * b ^ 3 * d - b ^ 2 * c ^ 2)

/-- Exact polynomial identity underlying all five cubic Hermite reductions (`k = 0..4`). -/
theorem hermite_poly_identity (k : Fin 5) (a b c d V : K) :
    let P := a * V ^ 3 + b * V ^ 2 + c * V + d
    let P' := 3 * a * V ^ 2 + 2 * b * V + c
    (-6 * P * (hermiteQ1 k a b c d + 2 * hermiteQ2 k a b c d * V) +
      5 * P' * (hermiteQ0 k a b c d + hermiteQ1 k a b c d * V + hermiteQ2 k a b c d * V ^ 2)) -
      6 * P * (hermiteM0 k a b c d + hermiteM1 k a b c d * V) =
      30 * a * cubicDisc a b c d * V ^ (k : ℕ) := by
  fin_cases k <;>
    simp [hermiteM0, hermiteM1, hermiteQ0, hermiteQ1, hermiteQ2, cubicDisc] <;>
    ring

end UniversalHermite

section UniversalFieldHermite

variable {K : Type*} [Field K]

/-- Rational Hermite primitive `Q_k(V) / (6 a δ z^5)` for `5 V^k / (6 z^11)`. -/
def hermitePrim (k : Fin 5) (a b c d V z : K) : K :=
  (hermiteQ0 k a b c d + hermiteQ1 k a b c d * V + hermiteQ2 k a b c d * V ^ 2) /
    (6 * a * cubicDisc a b c d * z ^ 5)

/-- Rational Hermite cohomology coefficient `m_{k, j}` (`j ∈ Fin 2`) for `5 V^k / (6 z^11)`. -/
def hermiteCoeff (k : Fin 5) (j : Fin 2) (a b c d : K) : K :=
  (if j = 0 then hermiteM0 k a b c d else hermiteM1 k a b c d) /
    (6 * a * cubicDisc a b c d)

/-- Universal `2 × 2` Gauss-Manin connection matrices `(M_d, M_c, M_b, M_a)` on `(1/z^5, V/z^5)`. -/
def gmMd (a b c d : K) (j l : Fin 2) : K :=
  hermiteCoeff (if l = 0 then 0 else 1) j a b c d

def gmMc (a b c d : K) (j l : Fin 2) : K :=
  hermiteCoeff (if l = 0 then 1 else 2) j a b c d

def gmMb (a b c d : K) (j l : Fin 2) : K :=
  hermiteCoeff (if l = 0 then 2 else 3) j a b c d

def gmMa (a b c d : K) (j l : Fin 2) : K :=
  hermiteCoeff (if l = 0 then 3 else 4) j a b c d

theorem gmMa_e0_eq_gmMb_e1 (a b c d : K) (j : Fin 2) :
    gmMa a b c d j 0 = gmMb a b c d j 1 := rfl

theorem gmMb_e0_eq_gmMc_e1 (a b c d : K) (j : Fin 2) :
    gmMb a b c d j 0 = gmMc a b c d j 1 := rfl

theorem gmMc_e0_eq_gmMd_e1 (a b c d : K) (j : Fin 2) :
    gmMc a b c d j 0 = gmMd a b c d j 1 := rfl

/-- Any field derivation killing `a, b, c, d` kills every polynomial expression in `a, b, c, d`. -/
private theorem deriv_hermite_const (D : Derivation ℤ K K) {a b c d : K}
    (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0) (k : Fin 5) :
    D (hermiteQ0 k a b c d) = 0 ∧ D (hermiteQ1 k a b c d) = 0 ∧
      D (hermiteQ2 k a b c d) = 0 ∧ D (cubicDisc a b c d) = 0 := by
  have hofNat : ∀ (n : ℕ) [n.AtLeastTwo], D (no_index (OfNat.ofNat n) : K) = 0 := fun n _ => by
    have h : (OfNat.ofNat n : K) = (n : K) := rfl
    rw [h]
    exact D.map_natCast n
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;>
      simp [hermiteQ0, Derivation.leibniz, Derivation.leibniz_pow, ha, hb, hc, hd, hofNat]
  · fin_cases k <;>
      simp [hermiteQ1, Derivation.leibniz, Derivation.leibniz_pow, ha, hb, hc, hd, hofNat]
  · fin_cases k <;>
      simp [hermiteQ2, Derivation.leibniz, Derivation.leibniz_pow, ha, hb, hc, hd, hofNat]
  · simp [cubicDisc, Derivation.leibniz, Derivation.leibniz_pow, ha, hb, hc, hd, hofNat]

/-- **Universal field-level cubic Hermite reduction** for all `k ∈ {0, 1, 2, 3, 4}`:
`5 V^k / (6 z^11) = D(hermitePrim k) + (hermiteCoeff k 0 + hermiteCoeff k 1 * V) / z^5`. -/
theorem hermite_field_reduction [CharZero K] (D : Derivation ℤ K K) (k : Fin 5)
    (a b c d V z : K) (ha0 : a ≠ 0) (hz0 : z ≠ 0) (hδ0 : cubicDisc a b c d ≠ 0)
    (hcurve : z ^ 6 + (a * V ^ 3 + b * V ^ 2 + c * V + d) = 0)
    (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0) (hV : D V = 1) :
    5 * V ^ (k : ℕ) / (6 * z ^ 11) =
      D (hermitePrim k a b c d V z) +
        (hermiteCoeff k 0 a b c d + hermiteCoeff k 1 a b c d * V) / z ^ 5 := by
  have hofNat : ∀ (n : ℕ) [n.AtLeastTwo], D (no_index (OfNat.ofNat n) : K) = 0 := fun n _ => by
    have h : (OfNat.ofNat n : K) = (n : K) := rfl
    rw [h]
    exact D.map_natCast n
  have hDz : D z = -(3 * a * V ^ 2 + 2 * b * V + c) / (6 * z ^ 5) := by
    have h0 := congrArg D hcurve
    simp only [map_add, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
      ha, hb, hc, hd, hV, smul_eq_mul, nsmul_eq_mul] at h0
    norm_num at h0
    have hz6 : (6 : K) * z ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hz0)
    rw [eq_div_iff hz6]
    linear_combination h0
  obtain ⟨hQ0, hQ1, hQ2, hDδ⟩ := deriv_hermite_const D ha hb hc hd k
  have hden0 : (6 : K) * a * cubicDisc a b c d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha0) hδ0
  have hDden : D (6 * a * cubicDisc a b c d * z ^ 5) =
      6 * a * cubicDisc a b c d * (5 * z ^ 4 * D z) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, ha, hDδ, hofNat,
      smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hDnum : D (hermiteQ0 k a b c d + hermiteQ1 k a b c d * V + hermiteQ2 k a b c d * V ^ 2) =
      hermiteQ1 k a b c d + 2 * hermiteQ2 k a b c d * V := by
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hQ0, hQ1, hQ2, hV,
      smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hpoly := hermite_poly_identity k a b c d V
  dsimp only at hpoly
  unfold hermitePrim hermiteCoeff
  simp only [Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [Derivation.leibniz_div, hDnum, hDden, hDz]
  simp only [smul_eq_mul]
  field_simp [ha0, hz0, hδ0, hden0]
  linear_combination
    -hpoly +
    (-6 * (hermiteQ1 k a b c d + 2 * hermiteQ2 k a b c d * V) -
      6 * (hermiteM0 k a b c d + hermiteM1 k a b c d * V)) * hcurve

end UniversalFieldHermite

/-! ## Physical-cover Gauss-Manin connection and compact-system lift on `SkewFunctionField` -/

/-- Physical-cover Hermite primitives `physPrim k` (`k ∈ Fin 5`). -/
def physPrim (k : Fin 5) : SkewFunctionField :=
  hermitePrim k A_phys b_phys c_phys d_phys V_cov z_cov

/-- Physical-cover Hermite cohomology coefficients `physCoeff k j`. -/
def physCoeff (k : Fin 5) (j : Fin 2) : SkewFunctionField :=
  hermiteCoeff k j A_phys b_phys c_phys d_phys

/-- Physical-cover `2 × 2` Gauss-Manin connection matrices `(M_d, M_c, M_b, M_a)`. -/
def physMd (j l : Fin 2) : SkewFunctionField := gmMd A_phys b_phys c_phys d_phys j l
def physMc (j l : Fin 2) : SkewFunctionField := gmMc A_phys b_phys c_phys d_phys j l
def physMb (j l : Fin 2) : SkewFunctionField := gmMb A_phys b_phys c_phys d_phys j l
def physMa (j l : Fin 2) : SkewFunctionField := gmMa A_phys b_phys c_phys d_phys j l

/-- Physical connection matrices `(N_r, N_v, N_t)` in `(r, v, t)` coordinates (Reply 6.4). -/
def connNr (j l : Fin 2) : SkewFunctionField := A_phys_r * physMa j l
def connNv (j l : Fin 2) : SkewFunctionField := A_phys_v * physMa j l + t_cov * physMb j l
def connNt (j l : Fin 2) : SkewFunctionField :=
  v_cov * physMb j l + ((1 - 3 * t_cov ^ 2) / 7) * physMc j l + 6 * t_cov ^ 5 * physMd j l

theorem phys_hermite (k : Fin 5) :
    5 * V_cov ^ (k : ℕ) / (6 * z_cov ^ 11) =
      DV (physPrim k) + (physCoeff k 0 + physCoeff k 1 * V_cov) / z_cov ^ 5 :=
  hermite_field_reduction DV k A_phys b_phys c_phys d_phys V_cov z_cov
    A_phys_ne_zero z_cov_ne_zero delta_phys_ne_zero physical_curve_eq
    DV_A_phys DV_b_phys DV_c_phys DV_d_phys DV_V

/-- Two-component cohomology vector `(L / (36 t^2)) M_a e_1` of the reduced one-row
residual (matching `benediamond` Reply 6.4). -/
def reducedResidualHermiteVec (j : Fin 2) : SkewFunctionField :=
  L_laurent / (36 * t_cov ^ 2) * physMa j 1

/-- Hermite-reduced one-row residual scalar `(reducedResidualHermiteVec 0 +
reducedResidualHermiteVec 1 * V) / z^5` in `SkewFunctionField`. -/
def reducedResidualHermiteTarget : SkewFunctionField :=
  (reducedResidualHermiteVec 0 + reducedResidualHermiteVec 1 * V_cov) / z_cov ^ 5

/-- Exact fibre-exact relation between `reducedResidualSource` (`5 L V^4 / (216 t^2 z^11)`)
and `reducedResidualHermiteTarget` (`(L / (36 t^2)) (M_a e_1) / z^5`). -/
theorem reducedResidualSource_eq_hermite :
    reducedResidualSource =
      DV (L_laurent / (36 * t_cov ^ 2) * physPrim 4) + reducedResidualHermiteTarget := by
  have hconst : DV (L_laurent / (36 * t_cov ^ 2)) = 0 := by
    apply deriv_rat_div DV _ _ DV_L_laurent
    simp [Derivation.leibniz, Derivation.leibniz_pow]
  rw [Derivation.leibniz, hconst]
  simp only [smul_eq_mul, mul_zero, add_zero]
  have h4 := phys_hermite 4
  have hsrc : reducedResidualSource =
      L_laurent / (36 * t_cov ^ 2) * (5 * V_cov ^ 4 / (6 * z_cov ^ 11)) := by
    unfold reducedResidualSource
    field_simp [t_cov_ne_zero, z_cov_ne_zero]
    ring
  rw [hsrc]
  change L_laurent / (36 * t_cov ^ 2) * (5 * V_cov ^ (4 : Fin 5).val / (6 * z_cov ^ 11)) = _
  rw [h4]
  unfold reducedResidualHermiteTarget reducedResidualHermiteVec physMa gmMa physCoeff
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
  ring

/-- **Hermite-reduced residual to certificate bridge**: any four-tuple `(pV, pr, pv, pt)`
in `SkewFunctionField` cancelling `reducedResidualHermiteTarget` yields
`HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. -/
theorem hasCertificate_of_reduced_residual_hermite (pV pr pv pt : SkewFunctionField)
    (hres : DV pV + Dr pr + Dv pv + Dt pt = reducedResidualHermiteTarget) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply hasCertificate_of_reduced_residual
    (pV + L_laurent / (36 * t_cov ^ 2) * physPrim 4) pr pv pt
  rw [map_add, reducedResidualSource_eq_hermite]
  linear_combination hres

/-- **Finite-extension descent for the Hermite-reduced residual**: a solution in any
finite field extension `L / SkewFunctionField` (e.g. `fqlx`'s quartic twisted-companion
cover) descends via `Algebra.normalizedTrace` to `SkewFunctionField`. -/
theorem exists_reduced_residual_hermite_of_finite_extension
    {L : Type*} [Field L] [Algebra SkewFunctionField L]
    [FiniteDimensional SkewFunctionField L]
    (DV' Dr' Dv' Dt' : Derivation ℤ L L)
    (hV : ∀ x, DV' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (DV x))
    (hr : ∀ x, Dr' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (Dr x))
    (hv : ∀ x, Dv' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (Dv x))
    (ht : ∀ x, Dt' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (Dt x))
    (pV pr pv pt : L)
    (hres : DV' pV + Dr' pr + Dv' pv + Dt' pt =
      algebraMap SkewFunctionField L reducedResidualHermiteTarget) :
    ∃ qV qr qv qt : SkewFunctionField,
      DV qV + Dr qr + Dv qv + Dt qt = reducedResidualHermiteTarget := by
  refine ⟨Algebra.normalizedTrace SkewFunctionField L pV,
    Algebra.normalizedTrace SkewFunctionField L pr,
    Algebra.normalizedTrace SkewFunctionField L pv,
    Algebra.normalizedTrace SkewFunctionField L pt, ?_⟩
  rw [← finiteNormalizedTrace_derivation DV DV' hV pV,
    ← finiteNormalizedTrace_derivation Dr Dr' hr pr,
    ← finiteNormalizedTrace_derivation Dv Dv' hv pv,
    ← finiteNormalizedTrace_derivation Dt Dt' ht pt,
    ← map_add, ← map_add, ← map_add, hres,
    Algebra.normalizedTrace_algebraMap_apply_eq_self]

/-- **Compact Gauss-Manin reduction**: any base-only horizontal current `(fr, fv, ft)`
(`DV`-constant) solving the two-row compact Gauss-Manin divergence equation in `(r, v, t)`
explicitly constructs a vertical primitive `pV` via `physPrim 0..4` and solves the
Hermite-reduced residual equation on `SkewFunctionField`. -/
theorem exists_reduced_residual_hermite_of_compact_connection
    (fr fv ft : Fin 2 → SkewFunctionField)
    (hfr : ∀ j, DV (fr j) = 0) (hfv : ∀ j, DV (fv j) = 0) (hft : ∀ j, DV (ft j) = 0)
    (hgm : ∀ j : Fin 2,
      (Dr (fr j) + ∑ l : Fin 2, connNr j l * fr l) +
      (Dv (fv j) + ∑ l : Fin 2, connNv j l * fv l) +
      (Dt (ft j) + ∑ l : Fin 2, connNt j l * ft l) = reducedResidualHermiteVec j) :
    ∃ pV pr pv pt : SkewFunctionField,
      DV pV + Dr pr + Dv pv + Dt pt = reducedResidualHermiteTarget := by
  let ct_coeff : SkewFunctionField := (1 - 3 * t_cov ^ 2) / 7
  let dt_coeff : SkewFunctionField := 6 * t_cov ^ 5
  let c0 : SkewFunctionField := dt_coeff * ft 0
  let c1 : SkewFunctionField := ct_coeff * ft 0 + dt_coeff * ft 1
  let c2 : SkewFunctionField := t_cov * fv 0 + v_cov * ft 0 + ct_coeff * ft 1
  let c3 : SkewFunctionField := A_phys_r * fr 0 + A_phys_v * fv 0 + t_cov * fv 1 + v_cov * ft 1
  let c4 : SkewFunctionField := A_phys_r * fr 1 + A_phys_v * fv 1
  have hct : DV ct_coeff = 0 := by
    dsimp [ct_coeff]
    apply deriv_rat_div DV _ _ _ (deriv_ofNat DV 7)
    simp [Derivation.leibniz, Derivation.leibniz_pow]
  have hdt : DV dt_coeff = 0 := by
    dsimp [dt_coeff]
    simp [Derivation.leibniz, Derivation.leibniz_pow]
  have hc0 : DV c0 = 0 := by
    dsimp [c0]; simp [Derivation.leibniz, hdt, hft]
  have hc1 : DV c1 = 0 := by
    dsimp [c1]; simp [Derivation.leibniz, hct, hdt, hft]
  have hc2 : DV c2 = 0 := by
    dsimp [c2]; simp [Derivation.leibniz, hct, hfv, hft]
  have hc3 : DV c3 = 0 := by
    dsimp [c3]; simp [Derivation.leibniz, hfr, hfv, hft]
  have hc4 : DV c4 = 0 := by
    dsimp [c4]; simp [Derivation.leibniz, hfr, hfv]
  let pV : SkewFunctionField :=
    -(c0 * physPrim 0 + c1 * physPrim 1 + c2 * physPrim 2 + c3 * physPrim 3 + c4 * physPrim 4)
  let pr : SkewFunctionField := (fr 0 + fr 1 * V_cov) / z_cov ^ 5
  let pv : SkewFunctionField := (fv 0 + fv 1 * V_cov) / z_cov ^ 5
  let pt : SkewFunctionField := (ft 0 + ft 1 * V_cov) / z_cov ^ 5
  refine ⟨pV, pr, pv, pt, ?_⟩
  have hDV_pV : DV pV =
      -(c0 * DV (physPrim 0) + c1 * DV (physPrim 1) + c2 * DV (physPrim 2) +
        c3 * DV (physPrim 3) + c4 * DV (physPrim 4)) := by
    dsimp [pV]
    simp only [map_neg, map_add, Derivation.leibniz, hc0, hc1, hc2, hc3, hc4,
      smul_eq_mul, mul_zero, add_zero]
  have hDr_pr : Dr pr =
      (Dr (fr 0) + Dr (fr 1) * V_cov) / z_cov ^ 5 +
        (A_phys_r * fr 0) * (5 * V_cov ^ 3 / (6 * z_cov ^ 11)) +
        (A_phys_r * fr 1) * (5 * V_cov ^ 4 / (6 * z_cov ^ 11)) := by
    dsimp [pr]
    rw [Derivation.leibniz_div, map_add, Derivation.leibniz, Dr_V, Derivation.leibniz_pow, Dr_z_cov]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    field_simp [z_cov_ne_zero]
    ring
  have hDv_pv : Dv pv =
      (Dv (fv 0) + Dv (fv 1) * V_cov) / z_cov ^ 5 +
        (t_cov * fv 0) * (5 * V_cov ^ 2 / (6 * z_cov ^ 11)) +
        (A_phys_v * fv 0 + t_cov * fv 1) * (5 * V_cov ^ 3 / (6 * z_cov ^ 11)) +
        (A_phys_v * fv 1) * (5 * V_cov ^ 4 / (6 * z_cov ^ 11)) := by
    dsimp [pv]
    rw [Derivation.leibniz_div, map_add, Derivation.leibniz, Dv_V, Derivation.leibniz_pow, Dv_z_cov]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    field_simp [z_cov_ne_zero]
    ring
  have hDt_pt : Dt pt =
      (Dt (ft 0) + Dt (ft 1) * V_cov) / z_cov ^ 5 +
        (dt_coeff * ft 0) * (5 / (6 * z_cov ^ 11)) +
        (ct_coeff * ft 0 + dt_coeff * ft 1) * (5 * V_cov / (6 * z_cov ^ 11)) +
        (v_cov * ft 0 + ct_coeff * ft 1) * (5 * V_cov ^ 2 / (6 * z_cov ^ 11)) +
        (v_cov * ft 1) * (5 * V_cov ^ 3 / (6 * z_cov ^ 11)) := by
    dsimp [pt, ct_coeff, dt_coeff]
    rw [Derivation.leibniz_div, map_add, Derivation.leibniz, Dt_V, Derivation.leibniz_pow, Dt_z_cov]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    field_simp [z_cov_ne_zero]
    ring
  have h0 := phys_hermite 0
  have h1 := phys_hermite 1
  have h2 := phys_hermite 2
  have h3 := phys_hermite 3
  have h4 := phys_hermite 4
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two] at h0 h1 h2
  change 5 * V_cov ^ 3 / (6 * z_cov ^ 11) = _ at h3
  change 5 * V_cov ^ 4 / (6 * z_cov ^ 11) = _ at h4
  have hgm0 := hgm 0
  have hgm1 := hgm 1
  simp only [Fin.sum_univ_two, connNr, connNv, connNt, physMa, physMb, physMc, physMd,
    gmMa, gmMb, gmMc, gmMd, show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false] at hgm0 hgm1
  change (Dr (fr 0) + (A_phys_r * physCoeff 3 0 * fr 0 + A_phys_r * physCoeff 4 0 * fr 1)) +
    (Dv (fv 0) + ((A_phys_v * physCoeff 3 0 + t_cov * physCoeff 2 0) * fv 0 +
      (A_phys_v * physCoeff 4 0 + t_cov * physCoeff 3 0) * fv 1)) +
    (Dt (ft 0) + ((v_cov * physCoeff 2 0 + ct_coeff * physCoeff 1 0 + dt_coeff * physCoeff 0 0) * ft 0 +
      (v_cov * physCoeff 3 0 + ct_coeff * physCoeff 2 0 + dt_coeff * physCoeff 1 0) * ft 1)) =
    reducedResidualHermiteVec 0 at hgm0
  change (Dr (fr 1) + (A_phys_r * physCoeff 3 1 * fr 0 + A_phys_r * physCoeff 4 1 * fr 1)) +
    (Dv (fv 1) + ((A_phys_v * physCoeff 3 1 + t_cov * physCoeff 2 1) * fv 0 +
      (A_phys_v * physCoeff 4 1 + t_cov * physCoeff 3 1) * fv 1)) +
    (Dt (ft 1) + ((v_cov * physCoeff 2 1 + ct_coeff * physCoeff 1 1 + dt_coeff * physCoeff 0 1) * ft 0 +
      (v_cov * physCoeff 3 1 + ct_coeff * physCoeff 2 1 + dt_coeff * physCoeff 1 1) * ft 1)) =
    reducedResidualHermiteVec 1 at hgm1
  rw [hDV_pV, hDr_pr, hDv_pv, hDt_pt, reducedResidualHermiteTarget]
  linear_combination
    c0 * h0 + c1 * h1 + c2 * h2 + c3 * h3 + c4 * h4 +
    (1 / z_cov ^ 5) * hgm0 + (V_cov / z_cov ^ 5) * hgm1

/-- **Compact Gauss-Manin system to certificate bridge**: solving the three-variable
`(r, v, t)` rank-two compact Gauss-Manin divergence system yields
`HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. -/
theorem hasCertificate_of_compact_connection
    (fr fv ft : Fin 2 → SkewFunctionField)
    (hfr : ∀ j, DV (fr j) = 0) (hfv : ∀ j, DV (fv j) = 0) (hft : ∀ j, DV (ft j) = 0)
    (hgm : ∀ j : Fin 2,
      (Dr (fr j) + ∑ l : Fin 2, connNr j l * fr l) +
      (Dv (fv j) + ∑ l : Fin 2, connNv j l * fv l) +
      (Dt (ft j) + ∑ l : Fin 2, connNt j l * ft l) = reducedResidualHermiteVec j) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨pV, pr, pv, pt, hres⟩ :=
    exists_reduced_residual_hermite_of_compact_connection fr fv ft hfr hfv hft hgm
  exact hasCertificate_of_reduced_residual_hermite pV pr pv pt hres

/-! ## `fqlx` Comment 6, §§2–3: Twisted elliptic companion identities -/

section TwistedCompanion

variable {K : Type*} [Field K] [CharZero K]

/-- Quartic cover polynomial `R(β) = 3 a^2 β^4 - 4 a b β^3 + 6 a c β^2 - 12 a d β + 4 b d - c^2`. -/
def quarticR (a b c d β : K) : K :=
  3 * a ^ 2 * β ^ 4 - 4 * a * b * β ^ 3 + 6 * a * c * β ^ 2 - 12 * a * d * β + 4 * b * d - c ^ 2

/-- Derivative `R'(β)` with respect to `β`. -/
def quarticRDeriv (a b c d β : K) : K :=
  12 * a ^ 2 * β ^ 3 - 12 * a * b * β ^ 2 + 12 * a * c * β - 12 * a * d

/-- Twisted companion invariants `M, N, k, L` of `fqlx` Comment 6 §2. -/
def twistM (a b β : K) : K := b - 3 * a * β
def twistN (a c β : K) : K := (c - 3 * a * β ^ 2) / 2
def twistK (a b c β : K) : K := twistN a c β - twistM a b β * β
def twistL (a b c β : K) : K := β + 3 * twistK a b c β / twistM a b β

/-- Hermite source numerators `H_0, H_1` of `fqlx` Comment 6 §1. -/
def hermiteH0 (a b c d : K) : K := 12 * b ^ 2 * d - b * c ^ 2 - 27 * a * c * d
def hermiteH1 (a b c d : K) : K := 6 * a * (c ^ 2 - 3 * b * d)

theorem twisted_quartic_identity (a b c d β : K) :
    quarticR a b c d β =
      4 * (twistM a b β * (d - a * β ^ 3) - twistN a c β ^ 2) := by
  unfold quarticR twistM twistN
  ring

theorem twisted_quartic_deriv_identity (a b c d β : K) :
    twistM a b β * quarticRDeriv a b c d β + 12 * a * twistK a b c β ^ 2 =
      -3 * a * quarticR a b c d β := by
  unfold quarticR quarticRDeriv twistK twistM twistN
  ring

theorem twisted_cubic_weierstrass_identity (a b c d U β : K) :
    4 * twistM a b β * (a * U ^ 3 + b * U ^ 2 + c * U + d) =
      4 * twistM a b β * a * (U + β) ^ 3 +
        4 * (twistM a b β * U + twistN a c β) ^ 2 + quarticR a b c d β := by
  unfold quarticR twistM twistN
  ring

/-- When `R(β) = 0` and `z^6 + P(U) = 0`, the degree-3 map
`ξ = (U + β)/z^2, υ = (M U + N)/z^3` lands on the twisted elliptic curve
`E_β : υ^2 + M(1 + a ξ^3) = 0`. -/
theorem twisted_elliptic_equation (a b c d U z β : K) (hz : z ≠ 0)
    (hcurve : z ^ 6 + (a * U ^ 3 + b * U ^ 2 + c * U + d) = 0)
    (hR : quarticR a b c d β = 0) :
    let ξ := (U + β) / z ^ 2
    let υ := (twistM a b β * U + twistN a c β) / z ^ 3
    υ ^ 2 + twistM a b β * (1 + a * ξ ^ 3) = 0 := by
  dsimp only
  field_simp [hz]
  have hw := twisted_cubic_weierstrass_identity a b c d U β
  linear_combination -(1 / 4 : K) * hw - (1 / 4 : K) * hR + twistM a b β * hcurve

/-- Exact differential pullback `ϕ_β^* (dξ / (2 υ)) = -(U + L) / (6 z^5) dU` on `E_β`
(Comment 6, §3). -/
theorem twisted_elliptic_pullback (D : Derivation ℤ K K) (a b c d U z β : K)
    (hz : z ≠ 0) (hM : twistM a b β ≠ 0) (hMU : twistM a b β * U + twistN a c β ≠ 0)
    (hcurve : z ^ 6 + (a * U ^ 3 + b * U ^ 2 + c * U + d) = 0)
    (hR : quarticR a b c d β = 0)
    (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0)
    (hβ : D β = 0) (hU : D U = 1) :
    let ξ := (U + β) / z ^ 2
    let υ := (twistM a b β * U + twistN a c β) / z ^ 3
    D ξ / (2 * υ) = -(U + twistL a b c β) / (6 * z ^ 5) := by
  have hDz : D z = -(3 * a * U ^ 2 + 2 * b * U + c) / (6 * z ^ 5) := by
    have h0 := congrArg D hcurve
    simp only [map_add, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
      ha, hb, hc, hd, hU, smul_eq_mul, nsmul_eq_mul] at h0
    norm_num at h0
    have hz6 : (6 : K) * z ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hz)
    rw [eq_div_iff hz6]
    linear_combination h0
  have hDξ : D ((U + β) / z ^ 2) =
      (z ^ 6 - 2 * (U + β) * (-(3 * a * U ^ 2 + 2 * b * U + c) / 6)) / z ^ 8 := by
    rw [Derivation.leibniz_div, map_add, hU, hβ, add_zero, Derivation.leibniz_pow, hDz]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hz]
  have hnum :
      (-3 * (a * U ^ 3 + b * U ^ 2 + c * U + d) +
        (U + β) * (3 * a * U ^ 2 + 2 * b * U + c)) * twistM a b β +
      (twistM a b β * U + twistM a b β * β + 3 * twistK a b c β) *
        (twistM a b β * U + twistN a c β) +
      (3 / 4 : K) * quarticR a b c d β = 0 := by
    unfold twistK twistM twistN quarticR
    ring
  dsimp only
  rw [hDξ]
  unfold twistL
  have hden1 : 2 * ((twistM a b β * U + twistN a c β) / z ^ 3) ≠ 0 :=
    mul_ne_zero (by norm_num) (div_ne_zero hMU (pow_ne_zero 3 hz))
  have hden2 : (6 : K) * z ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hz)
  rw [div_eq_div_iff hden1 hden2]
  field_simp [hz, hM]
  linear_combination 2 * hnum - (3 / 2 : K) * hR + 6 * twistM a b β * hcurve

/-- Exact pushed-source simplification `C_β = M(β H_1 - H_0)/(12 δ k) =
M^2 (3 a β^2 k - 2 N^2)/(12 a k^4)` modulo `R(β) = 0` (Comment 6, §3). -/
theorem twisted_pushed_source_identity (a b c d β : K)
    (ha : a ≠ 0) (hδ : cubicDisc a b c d ≠ 0) (hk : twistK a b c β ≠ 0)
    (hR : quarticR a b c d β = 0) :
    twistM a b β * (β * hermiteH1 a b c d - hermiteH0 a b c d) /
        (12 * cubicDisc a b c d * twistK a b c β) =
      twistM a b β ^ 2 * (3 * a * β ^ 2 * twistK a b c β - 2 * twistN a c β ^ 2) /
        (12 * a * twistK a b c β ^ 4) := by
  have hpoly :
      a * twistK a b c β ^ 3 * (β * hermiteH1 a b c d - hermiteH0 a b c d) -
        cubicDisc a b c d * twistM a b β *
          (3 * a * β ^ 2 * twistK a b c β - 2 * twistN a c β ^ 2) =
      -((162 * a ^ 3 * b * β ^ 3 * d - 54 * a ^ 3 * β ^ 3 * c ^ 2 -
          243 * a ^ 3 * β ^ 2 * c * d + 27 * a ^ 2 * b * β ^ 2 * c ^ 2 +
          54 * a ^ 2 * β * c ^ 3 + 27 * a ^ 2 * c ^ 2 * d -
          18 * a * b ^ 2 * β * c ^ 2 - 15 * a * b * c ^ 3 + 4 * b ^ 3 * c ^ 2) / 8) *
        quarticR a b c d β := by
    unfold twistK twistM twistN hermiteH0 hermiteH1 cubicDisc quarticR
    ring
  field_simp [ha, hδ, hk]
  linear_combination twistM a b β * hpoly -
    twistM a b β * ((162 * a ^ 3 * b * β ^ 3 * d - 54 * a ^ 3 * β ^ 3 * c ^ 2 -
      243 * a ^ 3 * β ^ 2 * c * d + 27 * a ^ 2 * b * β ^ 2 * c ^ 2 +
      54 * a ^ 2 * β * c ^ 3 + 27 * a ^ 2 * c ^ 2 * d -
      18 * a * b ^ 2 * β * c ^ 2 - 15 * a * b * c ^ 3 + 4 * b ^ 3 * c ^ 2) / 8) * hR

end TwistedCompanion

end OneReflectionSkew
