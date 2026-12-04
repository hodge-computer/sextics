import HodgeTarget
import HodgeComputer.Verify
import Mathlib.Data.ZMod.Basic

/-!
# Target geometry and algebraic normal forms for `quadric-contact-residual`

This module defines structured presentations of the protected sextic fourfold
`HodgeSubmission.F` and target numerator `HodgeSubmission.A = X0^3 * Y0^3`,
proves exact target binding, homogeneity, nonvanishing, conic-bundle and
`Gamma_192`-linearized normal forms, the degree-8 non-Jacobian E1 generator `D8_star`,
good smooth reduction modulo 5 to the Fermat sextic, and the explicit Fermat socle
functional `socFermat`.
-/

set_option autoImplicit false

noncomputable section

namespace QuadricContactResidual

open MvPolynomial
open scoped BigOperators

/-- Six-variable ambient polynomials over `ℂ`, ordered `(X0, X1, X2, Y0, Y1, Y2)`. -/
abbrev Poly := HodgeComputer.AmbientPoly 5

/-- Coordinate variables matching `instance.rec` and `HodgeTarget`. -/
def X0 : Poly := MvPolynomial.X 0
def X1 : Poly := MvPolynomial.X 1
def X2 : Poly := MvPolynomial.X 2
def Y0 : Poly := MvPolynomial.X 3
def Y1 : Poly := MvPolynomial.X 4
def Y2 : Poly := MvPolynomial.X 5

/-- The Fermat sextic over an arbitrary commutative coefficient ring. -/
def F_fermat_poly (K : Type*) [CommRing K] : MvPolynomial (Fin 6) K :=
  ∑ i : Fin 6, MvPolynomial.X i ^ 6

/-- The complex Fermat sextic `∑ (X_i^6 + Y_i^6)`. -/
def F_fermat : Poly :=
  X0 ^ 6 + X1 ^ 6 + X2 ^ 6 + Y0 ^ 6 + Y1 ^ 6 + Y2 ^ 6

theorem F_fermat_eq_sum : F_fermat = F_fermat_poly ℂ := by
  simp only [F_fermat, F_fermat_poly, X0, X1, X2, Y0, Y1, Y2, Fin.sum_univ_six]

/-- The coefficient-5 cross-term summand of `targetF`. -/
def Q_cross : Poly :=
  (X0 ^ 2 + Y0 ^ 2) *
    (X0 ^ 2 * Y0 ^ 2 + X1 ^ 2 * Y1 ^ 2 + X1 * X2 * Y1 * Y2 + X2 ^ 2 * Y2 ^ 2)

/-- The coefficient-`5/7` mixed summand of `targetF`. -/
def Q_mix : Poly :=
  X0 * X1 * Y0 * Y1 * (X2 ^ 2 + C 2 * Y2 ^ 2)

/-- Structured form of the protected sextic fourfold `quadric-contact-residual`. -/
def targetF : Poly :=
  F_fermat + C 5 * Q_cross + C (5 / 7 : ℂ) * Q_mix

/-- The protected target numerator `A = X0^3 * Y0^3`. -/
def targetA : Poly :=
  X0 ^ 3 * Y0 ^ 3

theorem targetF_eq : targetF = HodgeSubmission.F := by
  have h57 : (5 / 7 : ℂ) = 5 * (1 / 7 : ℂ) := by ring
  simp only [targetF, F_fermat, Q_cross, Q_mix, X0, X1, X2, Y0, Y1, Y2,
    HodgeSubmission.F, h57, map_mul, map_ofNat]
  ring

theorem targetA_eq : targetA = HodgeSubmission.A := by
  simp only [targetA, X0, Y0, HodgeSubmission.A]

theorem targetq_eq : (1 : ℕ) = HodgeSubmission.q := rfl

private theorem isHomogeneous_X_pow (i : Fin 6) (k : ℕ) :
    (MvPolynomial.X (R := ℂ) i ^ k).IsHomogeneous k := by
  simpa using (isHomogeneous_X ℂ i).pow k

private theorem isHomogeneous_C_mul_self {P : Poly} {k : ℕ} (c : ℂ)
    (h : P.IsHomogeneous k) : (C c * P).IsHomogeneous k := by
  simpa using (isHomogeneous_C (Fin 6) c).mul h

theorem F_fermat_isHomogeneous : F_fermat.IsHomogeneous 6 := by
  unfold F_fermat X0 X1 X2 Y0 Y1 Y2
  exact (((((isHomogeneous_X_pow 0 6).add (isHomogeneous_X_pow 1 6)).add
    (isHomogeneous_X_pow 2 6)).add (isHomogeneous_X_pow 3 6)).add
    (isHomogeneous_X_pow 4 6)).add (isHomogeneous_X_pow 5 6)

theorem Q_cross_isHomogeneous : Q_cross.IsHomogeneous 6 := by
  unfold Q_cross X0 X1 X2 Y0 Y1 Y2
  have h1 : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 2 +
      MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 3 2)
  have h2a : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 2 *
      MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 2).IsHomogeneous 4 :=
    (isHomogeneous_X_pow 0 2).mul (isHomogeneous_X_pow 3 2)
  have h2b : (MvPolynomial.X (R := ℂ) (1 : Fin 6) ^ 2 *
      MvPolynomial.X (R := ℂ) (4 : Fin 6) ^ 2).IsHomogeneous 4 :=
    (isHomogeneous_X_pow 1 2).mul (isHomogeneous_X_pow 4 2)
  have h2c : (MvPolynomial.X (R := ℂ) (1 : Fin 6) *
      MvPolynomial.X (R := ℂ) (2 : Fin 6) *
      MvPolynomial.X (R := ℂ) (4 : Fin 6) *
      MvPolynomial.X (R := ℂ) (5 : Fin 6)).IsHomogeneous 4 :=
    (((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2)).mul
      (isHomogeneous_X ℂ 4)).mul (isHomogeneous_X ℂ 5)
  have h2d : (MvPolynomial.X (R := ℂ) (2 : Fin 6) ^ 2 *
      MvPolynomial.X (R := ℂ) (5 : Fin 6) ^ 2).IsHomogeneous 4 :=
    (isHomogeneous_X_pow 2 2).mul (isHomogeneous_X_pow 5 2)
  exact h1.mul (((h2a.add h2b).add h2c).add h2d)

theorem Q_mix_isHomogeneous : Q_mix.IsHomogeneous 6 := by
  unfold Q_mix X0 X1 X2 Y0 Y1 Y2
  have h1 : (MvPolynomial.X (R := ℂ) (0 : Fin 6) *
      MvPolynomial.X (R := ℂ) (1 : Fin 6) *
      MvPolynomial.X (R := ℂ) (3 : Fin 6) *
      MvPolynomial.X (R := ℂ) (4 : Fin 6)).IsHomogeneous 4 :=
    (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul
      (isHomogeneous_X ℂ 3)).mul (isHomogeneous_X ℂ 4)
  have h2 : (MvPolynomial.X (R := ℂ) (2 : Fin 6) ^ 2 +
      C 2 * MvPolynomial.X (R := ℂ) (5 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 2 2).add (isHomogeneous_C_mul_self 2 (isHomogeneous_X_pow 5 2))
  exact h1.mul h2

theorem targetF_isHomogeneous : targetF.IsHomogeneous 6 := by
  unfold targetF
  exact (F_fermat_isHomogeneous.add (isHomogeneous_C_mul_self 5 Q_cross_isHomogeneous)).add
    (isHomogeneous_C_mul_self (5 / 7 : ℂ) Q_mix_isHomogeneous)

theorem targetF_ne_zero : targetF ≠ 0 := by
  intro hz
  have hval := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0, 0]) hz
  simp only [targetF, F_fermat, Q_cross, Q_mix, X0, X1, X2, Y0, Y1, Y2,
    map_add, map_mul, map_pow, eval_X, eval_C, map_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hval
  norm_num at hval

theorem targetF_totalDegree : targetF.totalDegree = 6 :=
  targetF_isHomogeneous.totalDegree targetF_ne_zero

theorem targetA_isHomogeneous : targetA.IsHomogeneous 6 := by
  unfold targetA X0 Y0
  exact (isHomogeneous_X_pow 0 3).mul (isHomogeneous_X_pow 3 3)

theorem targetA_homogeneous : HodgeComputer.Homogeneous targetA 6 :=
  HodgeComputer.Homogeneous.of_isHomogeneous targetA_isHomogeneous

theorem HodgeSubmission_F_isHomogeneous : HodgeSubmission.F.IsHomogeneous 6 := by
  rw [← targetF_eq]
  exact targetF_isHomogeneous

theorem HodgeSubmission_F_ne_zero : HodgeSubmission.F ≠ 0 := by
  rw [← targetF_eq]
  exact targetF_ne_zero

theorem HodgeSubmission_F_totalDegree : HodgeSubmission.F.totalDegree = 6 := by
  rw [← targetF_eq]
  exact targetF_totalDegree

theorem HodgeSubmission_A_homogeneous : HodgeComputer.Homogeneous HodgeSubmission.A 6 := by
  rw [← targetA_eq]
  exact targetA_homogeneous

/-! ### Conic-bundle invariants and `Gamma_192`-linearized presentation -/

/-- Quadratic `H^+`-invariant coordinates `(u0, p0, u1, p1, u2, v2, t2)`. -/
def u0 : Poly := X0 ^ 2 + Y0 ^ 2
def p0 : Poly := X0 * Y0
def u1 : Poly := X1 ^ 2 + Y1 ^ 2
def p1 : Poly := X1 * Y1
def u2 : Poly := X2 ^ 2
def v2 : Poly := Y2 ^ 2
def t2 : Poly := X2 * Y2

/-- The degree-6 `Gamma_192`-invariant `w1 = X1^6 + Y1^6`. -/
def w1 : Poly := X1 ^ 6 + Y1 ^ 6

theorem t2_sq : t2 ^ 2 = u2 * v2 := by
  simp only [t2, u2, v2]
  ring

theorem targetF_conic_bundle :
    targetF =
      u0 ^ 3 + C 2 * u0 * p0 ^ 2 + u1 ^ 3 - C 3 * u1 * p1 ^ 2 + u2 ^ 3 + v2 ^ 3 +
        C 5 * u0 * (p1 ^ 2 + p1 * t2 + t2 ^ 2) +
        C (5 / 7 : ℂ) * p0 * p1 * (u2 + C 2 * v2) := by
  simp only [targetF, F_fermat, Q_cross, Q_mix, u0, p0, u1, p1, u2, v2, t2, map_ofNat]
  ring

theorem targetF_gamma192_linear :
    targetF =
      w1 + (u0 ^ 3 + C 2 * u0 * p0 ^ 2 + u2 ^ 3 + v2 ^ 3 +
        C 5 * u0 * (p1 ^ 2 + p1 * t2 + t2 ^ 2) +
        C (5 / 7 : ℂ) * p0 * p1 * (u2 + C 2 * v2)) := by
  rw [targetF_conic_bundle]
  simp only [w1, u1, p1, map_ofNat]
  ring

/-! ### Broken-reflection partials, the octic E1 generator `D8_star`, and `(X1, Y1)` identity -/

/-- Partial derivative `∂F / ∂u0` in the symmetric coordinates `(u0, p0)`. -/
def G_S : Poly :=
  C 3 * u0 ^ 2 + C 2 * p0 ^ 2 + C 5 * (p1 ^ 2 + p1 * t2 + t2 ^ 2)

/-- Partial derivative `∂F / ∂p0` in the symmetric coordinates `(u0, p0)`. -/
def G_P : Poly :=
  C 4 * u0 * p0 + C (5 / 7 : ℂ) * p1 * (u2 + C 2 * v2)

/-- The unique degree-8 non-Jacobian E1 colon generator `D_8^* = 4 G_S^2 - G_P^2`. -/
def D8_star : Poly :=
  C 4 * G_S ^ 2 - G_P ^ 2

/-- The explicit non-Jacobian E1 vector field satisfying `directional targetF N_D8 = targetA * D8_star`. -/
def N_D8 : Fin 6 → Poly
  | ⟨0, _⟩ => C (1 / 2 : ℂ) * X0 ^ 2 * Y0 ^ 2 * (C 2 * Y0 * G_S - X0 * G_P)
  | ⟨3, _⟩ => C (1 / 2 : ℂ) * X0 ^ 2 * Y0 ^ 2 * (C 2 * X0 * G_S - Y0 * G_P)
  | _ => 0

theorem pderiv_X0_targetF : pderiv 0 targetF = C 2 * X0 * G_S + Y0 * G_P := by
  simp only [targetF, F_fermat, Q_cross, Q_mix, G_S, G_P, u0, p0, p1, u2, v2, t2,
    X0, X1, X2, Y0, Y1, Y2, map_add, pderiv_mul, pderiv_pow, pderiv_C]
  simp only [map_ofNat]
  norm_num
  ring

theorem pderiv_Y0_targetF : pderiv 3 targetF = C 2 * Y0 * G_S + X0 * G_P := by
  simp only [targetF, F_fermat, Q_cross, Q_mix, G_S, G_P, u0, p0, p1, u2, v2, t2,
    X0, X1, X2, Y0, Y1, Y2, map_add, pderiv_mul, pderiv_pow, pderiv_C]
  simp only [map_ofNat]
  norm_num
  ring

theorem directional_targetF_N_D8 :
    HodgeTestbed.directional targetF N_D8 = targetA * D8_star := by
  rw [HodgeTestbed.directional, Fin.sum_univ_six]
  simp only [N_D8, pderiv_X0_targetF, pderiv_Y0_targetF, targetA, D8_star, mul_zero,
    add_zero]
  have h12 : C (1 / 2 : ℂ) * C 2 = (1 : Poly) := by
    rw [← map_mul]
    norm_num
  calc
    (C 2 * X0 * G_S + Y0 * G_P) *
        (C (1 / 2 : ℂ) * X0 ^ 2 * Y0 ^ 2 * (C 2 * Y0 * G_S - X0 * G_P)) +
      (C 2 * Y0 * G_S + X0 * G_P) *
        (C (1 / 2 : ℂ) * X0 ^ 2 * Y0 ^ 2 * (C 2 * X0 * G_S - Y0 * G_P))
      = (C (1 / 2 : ℂ) * C 2) * (X0 ^ 3 * Y0 ^ 3 * (C 4 * G_S ^ 2 - G_P ^ 2)) := by
          simp only [map_ofNat]
          ring
    _ = X0 ^ 3 * Y0 ^ 3 * (C 4 * G_S ^ 2 - G_P ^ 2) := by
          rw [h12, one_mul]

theorem G_S_isHomogeneous : G_S.IsHomogeneous 4 := by
  unfold G_S u0 p0 p1 t2 X0 X1 X2 Y0 Y1 Y2
  have hu0 : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 2 +
      MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 3 2)
  have hp0 : (MvPolynomial.X (R := ℂ) (0 : Fin 6) *
      MvPolynomial.X (R := ℂ) (3 : Fin 6)).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 3)
  have hp1 : (MvPolynomial.X (R := ℂ) (1 : Fin 6) *
      MvPolynomial.X (R := ℂ) (4 : Fin 6)).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 4)
  have ht2 : (MvPolynomial.X (R := ℂ) (2 : Fin 6) *
      MvPolynomial.X (R := ℂ) (5 : Fin 6)).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 2).mul (isHomogeneous_X ℂ 5)
  have hp1_sq : ((MvPolynomial.X (R := ℂ) (1 : Fin 6) *
      MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ 2).IsHomogeneous 4 := by
    simpa using hp1.pow 2
  have ht2_sq : ((MvPolynomial.X (R := ℂ) (2 : Fin 6) *
      MvPolynomial.X (R := ℂ) (5 : Fin 6)) ^ 2).IsHomogeneous 4 := by
    simpa using ht2.pow 2
  exact ((isHomogeneous_C_mul_self 3 (by simpa using hu0.pow 2)).add
    (isHomogeneous_C_mul_self 2 (by simpa using hp0.pow 2))).add
    (isHomogeneous_C_mul_self 5 ((hp1_sq.add (hp1.mul ht2)).add ht2_sq))

theorem G_P_isHomogeneous : G_P.IsHomogeneous 4 := by
  unfold G_P u0 p0 p1 u2 v2 X0 X1 X2 Y0 Y1 Y2
  have hu0 : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 2 +
      MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 3 2)
  have hp0 : (MvPolynomial.X (R := ℂ) (0 : Fin 6) *
      MvPolynomial.X (R := ℂ) (3 : Fin 6)).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 3)
  have hp1 : (MvPolynomial.X (R := ℂ) (1 : Fin 6) *
      MvPolynomial.X (R := ℂ) (4 : Fin 6)).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 4)
  have huv : (MvPolynomial.X (R := ℂ) (2 : Fin 6) ^ 2 +
      C 2 * MvPolynomial.X (R := ℂ) (5 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 2 2).add (isHomogeneous_C_mul_self 2 (isHomogeneous_X_pow 5 2))
  have h1 : (C 4 * (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 2 +
      MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 2) *
      (MvPolynomial.X (R := ℂ) (0 : Fin 6) *
      MvPolynomial.X (R := ℂ) (3 : Fin 6))).IsHomogeneous 4 := by
    rw [mul_assoc]
    exact isHomogeneous_C_mul_self 4 (hu0.mul hp0)
  have h2 : (C (5 / 7 : ℂ) * (MvPolynomial.X (R := ℂ) (1 : Fin 6) *
      MvPolynomial.X (R := ℂ) (4 : Fin 6)) *
      (MvPolynomial.X (R := ℂ) (2 : Fin 6) ^ 2 +
      C 2 * MvPolynomial.X (R := ℂ) (5 : Fin 6) ^ 2)).IsHomogeneous 4 := by
    rw [mul_assoc]
    exact isHomogeneous_C_mul_self (5 / 7 : ℂ) (hp1.mul huv)
  exact h1.add h2

theorem D8_star_isHomogeneous : D8_star.IsHomogeneous 8 := by
  unfold D8_star
  exact (isHomogeneous_C_mul_self 4 (by simpa using G_S_isHomogeneous.pow 2)).sub
    (by simpa using G_P_isHomogeneous.pow 2)

/-- Exact `(X1, Y1)` second-order differential identity reflecting `Gamma_192`-invariance:
`X1^2 ∂_{X1}^2 F - Y1^2 ∂_{Y1}^2 F = 5 (X1 ∂_{X1} F - Y1 ∂_{Y1} F)`. -/
theorem pderiv_X1_Y1_identity :
    X1 ^ 2 * pderiv 1 (pderiv 1 targetF) - Y1 ^ 2 * pderiv 4 (pderiv 4 targetF) =
      C 5 * (X1 * pderiv 1 targetF - Y1 * pderiv 4 targetF) := by
  have hd1 : pderiv 1 targetF =
      C 6 * X1 ^ 5 + C 5 * u0 * (C 2 * X1 * Y1 ^ 2 + X2 * Y1 * Y2) +
        C (5 / 7 : ℂ) * X0 * Y0 * Y1 * (X2 ^ 2 + C 2 * Y2 ^ 2) := by
    simp only [targetF, F_fermat, Q_cross, Q_mix, u0, X0, X1, X2, Y0, Y1, Y2,
      map_add, pderiv_mul, pderiv_pow, pderiv_C]
    simp only [map_ofNat]
    norm_num
    ring
  have hd4 : pderiv 4 targetF =
      C 6 * Y1 ^ 5 + C 5 * u0 * (C 2 * X1 ^ 2 * Y1 + X1 * X2 * Y2) +
        C (5 / 7 : ℂ) * X0 * X1 * Y0 * (X2 ^ 2 + C 2 * Y2 ^ 2) := by
    simp only [targetF, F_fermat, Q_cross, Q_mix, u0, X0, X1, X2, Y0, Y1, Y2,
      map_add, pderiv_mul, pderiv_pow, pderiv_C]
    simp only [map_ofNat]
    norm_num
    ring
  rw [hd1, hd4]
  simp only [u0, X0, X1, X2, Y0, Y1, Y2, map_add, pderiv_mul, pderiv_pow, pderiv_C]
  simp only [map_ofNat]
  norm_num
  ring

/-! ### Integer model, mod-5 reduction to Fermat, smoothness, and Fermat socle -/

/-- Smoothness of a homogeneous hypersurface in `ℙ^5`: the Jacobian vanishes only at `0`. -/
def IsSmoothHypersurface {K : Type*} [CommRing K] (F : MvPolynomial (Fin 6) K) : Prop :=
  ∀ z : Fin 6 → K, (∀ i : Fin 6, MvPolynomial.eval z (pderiv i F) = 0) → z = 0

/-- The Jacobian ideal of a six-variable complex polynomial. -/
def jacobianIdeal (F : Poly) : Ideal Poly :=
  Ideal.span (Set.range fun i : Fin 6 => pderiv i F)

theorem pderiv_F_fermat_poly {K : Type*} [CommRing K] (i : Fin 6) :
    pderiv i (F_fermat_poly K) = C (6 : K) * MvPolynomial.X i ^ 5 := by
  unfold F_fermat_poly
  rw [map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
    simp [map_ofNat]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

theorem F_fermat_poly_isSmooth {K : Type*} [CommRing K] [IsDomain K] (h6 : (6 : K) ≠ 0) :
    IsSmoothHypersurface (F_fermat_poly K) := by
  intro z hz
  funext i
  have hi := hz i
  rw [pderiv_F_fermat_poly i, map_mul, eval_C, map_pow, eval_X] at hi
  have hpow : z i ^ 5 = 0 := (mul_eq_zero.mp hi).resolve_left h6
  exact eq_zero_of_pow_eq_zero hpow

theorem F_fermat_isSmooth : IsSmoothHypersurface F_fermat := by
  rw [F_fermat_eq_sum]
  exact F_fermat_poly_isSmooth (by norm_num)

/-- The Fermat sextic over `ZMod 5`. -/
def F_fermat_mod5 : MvPolynomial (Fin 6) (ZMod 5) :=
  F_fermat_poly (ZMod 5)

theorem F_fermat_mod5_isSmooth : IsSmoothHypersurface F_fermat_mod5 := by
  intro z hz
  funext i
  have hi := hz i
  rw [F_fermat_mod5, pderiv_F_fermat_poly i, map_mul, eval_C, map_pow, eval_X] at hi
  have hstep : ∀ x : ZMod 5, (6 : ZMod 5) * x ^ 5 = 0 → x = 0 := by decide
  exact hstep (z i) hi

/-- Integer polynomial representing `7 * targetF`. -/
def targetF_num_Z : MvPolynomial (Fin 6) ℤ :=
  C 7 * F_fermat_poly ℤ +
    C 35 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 3 ^ 2) *
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 ^ 2 +
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 ^ 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 * MvPolynomial.X 5 +
        MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5 ^ 2) +
    C 5 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 *
      (MvPolynomial.X 2 ^ 2 + C 2 * MvPolynomial.X 5 ^ 2)

theorem map_targetF_num_Z_complex :
    MvPolynomial.map (Int.castRingHom ℂ) targetF_num_Z = C 7 * targetF := by
  have hC75 : (C (7 : ℂ) : Poly) * C (5 / 7 : ℂ) = C (5 : ℂ) := by
    rw [← map_mul]
    norm_num
  simp only [targetF_num_Z, F_fermat_poly, targetF, F_fermat, Q_cross, Q_mix,
    X0, X1, X2, Y0, Y1, Y2, Fin.sum_univ_six, map_add, map_mul, map_pow, map_C, map_X,
    Int.coe_castRingHom, Int.cast_ofNat]
  conv_rhs =>
    rw [mul_add, mul_add, ← mul_assoc (C (7 : ℂ)) (C (5 / 7 : ℂ)), hC75]
  simp only [map_ofNat]
  ring

theorem map_targetF_num_Z_mod5 :
    MvPolynomial.map (Int.castRingHom (ZMod 5)) targetF_num_Z =
      C (7 : ZMod 5) * F_fermat_mod5 := by
  have h35 : ((35 : ℤ) : ZMod 5) = 0 := by decide
  have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
  simp only [targetF_num_Z, F_fermat_mod5, F_fermat_poly, map_add, map_mul, map_pow,
    map_C, map_X, map_sum, Int.coe_castRingHom, h35, h5, map_zero, zero_mul, add_zero]
  rfl

/-- An integral model certifying good reduction modulo 5 to the smooth Fermat sextic. -/
def HasMod5FermatReduction (F : Poly) : Prop :=
  ∃ (c : ℤ) (F_Z : MvPolynomial (Fin 6) ℤ),
    (c : ℂ) ≠ 0 ∧
    (c : ZMod 5) ≠ 0 ∧
    MvPolynomial.map (Int.castRingHom ℂ) F_Z = C (c : ℂ) * F ∧
    MvPolynomial.map (Int.castRingHom (ZMod 5)) F_Z = C (c : ZMod 5) * F_fermat_mod5

theorem targetF_hasMod5FermatReduction : HasMod5FermatReduction targetF := by
  refine ⟨7, targetF_num_Z, by norm_num, by decide, ?_, ?_⟩
  · simpa using map_targetF_num_Z_complex
  · simpa using map_targetF_num_Z_mod5

/-- The socle exponent `(4, 4, 4, 4, 4, 4)` of the Fermat Jacobian ring `R(F_0)`. -/
def fermatSocleMonom : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 4)

/-- The explicit socle functional of `R(F_0)`, extracting the coefficient of `(∏ Z_i)^4`. -/
def socFermat : Poly →ₗ[ℂ] ℂ :=
  MvPolynomial.lcoeff ℂ fermatSocleMonom

theorem fermatSocleMonom_apply (i : Fin 6) : fermatSocleMonom i = 4 := rfl

theorem pderiv_F_fermat (i : Fin 6) :
    pderiv i F_fermat = C (6 : ℂ) * MvPolynomial.X i ^ 5 := by
  rw [F_fermat_eq_sum]
  exact pderiv_F_fermat_poly i

theorem coeff_mem_jacobianIdeal_F_fermat_eq_zero {P : Poly}
    (hP : P ∈ jacobianIdeal F_fermat) (m : Fin 6 →₀ ℕ) (hm : ∀ i : Fin 6, m i ≤ 4) :
    P.coeff m = 0 := by
  revert m
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨i, rfl⟩ m hm
    dsimp only
    rw [pderiv_F_fermat i, coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
    have hne : Finsupp.single i 5 ≠ m := by
      intro heq
      have h5 := congrArg (fun f => f i) heq
      have hle := hm i
      simp at h5
      omega
    simp [hne]
  · intro m _
    simp
  · intro x y _ _ hx hy m hm
    have hadd : (x + y).coeff m = x.coeff m + y.coeff m :=
      congrArg (fun f : (Fin 6 →₀ ℕ) →₀ ℂ => f m) (AddMonoidAlgebra.coeff_add x y)
    rw [hadd, hx m hm, hy m hm, add_zero]
  · intro Q x _ hx m hm
    change (Q * x).coeff m = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    have hle : ∀ i : Fin 6, ab.2 i ≤ 4 := by
      intro i
      have hi : ab.1 i + ab.2 i = m i := by
        simpa using congrArg (fun f => f i) hsum
      have hmi := hm i
      omega
    rw [hx ab.2 hle, mul_zero]

theorem socFermat_mem_jacobianIdeal_eq_zero {P : Poly} (hP : P ∈ jacobianIdeal F_fermat) :
    socFermat P = 0 :=
  coeff_mem_jacobianIdeal_F_fermat_eq_zero hP fermatSocleMonom (fun _ => le_rfl)

theorem socFermat_top_monomial :
    socFermat (X0 ^ 4 * X1 ^ 4 * X2 ^ 4 * Y0 ^ 4 * Y1 ^ 4 * Y2 ^ 4) = 1 := by
  have hprod : X0 ^ 4 * X1 ^ 4 * X2 ^ 4 * Y0 ^ 4 * Y1 ^ 4 * Y2 ^ 4 =
      monomial fermatSocleMonom (1 : ℂ) := by
    simp only [X0, X1, X2, Y0, Y1, Y2, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    apply congrArg (fun d => monomial d (1 : ℂ))
    ext i
    fin_cases i <;> simp [fermatSocleMonom_apply]
  change (X0 ^ 4 * X1 ^ 4 * X2 ^ 4 * Y0 ^ 4 * Y1 ^ 4 * Y2 ^ 4).coeff fermatSocleMonom = 1
  rw [hprod, coeff_monomial]
  simp

end QuadricContactResidual
