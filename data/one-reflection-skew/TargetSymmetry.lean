import HodgeComputer.Sextic
import HodgeComputer.CoordinateChanges
import HodgeComputer.Constructions.HoldoutCover.HypersurfaceDomain
import HodgeTarget
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Target properties, irreducibility, and `G_24` symmetries for `one-reflection-skew`

This module proves (with zero `sorry`) all structural properties of the protected
skew-coupled sextic `HodgeSubmission.F` and target `HodgeSubmission.A = X0^3 * Y0^3`:
- Homogeneity (`IsHomogeneous 6`), nonvanishing, and `totalDegree = 6`.
- Exact univariate monic presentation `Y2^6 + skewBase(X0, X1, X2, Y0, Y1)`.
- Irreducibility and primality of `HodgeSubmission.F` over `ℂ`, and non-divisibility
  of its normal derivative `∂_{Y2} F = 6 * Y2^5`.
- Full `G_24 = ⟨τ, s_1, r_6⟩` diagonal symmetry action on `F` and `A`, exact
  breaking of the unskewed hidden exchange `Y0 ↔ Y1`, and the `s_1`-sector reduction
  `A = A_+ + A_-` (`certificate_of_Aplus`).
-/

set_option autoImplicit false
noncomputable section

namespace OneReflectionSkew

open MvPolynomial HodgeComputer HodgeComputer.Sextic

/-- The five-variable base polynomial `f(X0, X1, X2, Y0, Y1)` such that
`HodgeSubmission.F = f + Y2^6`. -/
def skewBase : Coeff :=
  X 0 ^ 6 + X 0 ^ 3 * X 1 * X 3 * X 4 +
    X 0 * X 1 * X 3 ^ 3 * X 4 * C (1 / 7 : ℂ) -
    X 0 * X 1 * X 3 * X 4 ^ 3 * C (1 / 7 : ℂ) +
    X 1 ^ 6 + X 1 ^ 3 * X 2 * X 3 * X 4 +
    X 2 ^ 6 + X 3 ^ 6 + X 4 ^ 6

/-- The protected sextic viewed as a monic degree-6 polynomial in `Y2` over
`ℂ[X0, X1, X2, Y0, Y1]`. -/
def skewUniPoly : Polynomial Coeff :=
  Polynomial.X ^ 6 + Polynomial.C skewBase

/-- Coordinate cycle sending `Y2` (index `5`) to index `0` and shifting
`(X0, X1, X2, Y0, Y1)` to indices `(1, 2, 3, 4, 5)`. -/
def cycleY2 : Fin 6 ≃ Fin 6 where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases 5 Fin.castSucc
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Ring equivalence presenting `ℂ[X0, X1, X2, Y0, Y1, Y2]` as
`ℂ[X0, X1, X2, Y0, Y1][Y2]`. -/
def skewToUni : Poly ≃+* Polynomial Coeff :=
  (MvPolynomial.renameEquiv ℂ cycleY2).toRingEquiv.trans
    (MvPolynomial.finSuccEquiv ℂ 5).toRingEquiv

@[simp] theorem skewToUni_C (c : ℂ) :
    skewToUni (C c) = Polynomial.C (C c) := by
  change MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.rename cycleY2 (C c)) = _
  simp [MvPolynomial.finSuccEquiv_apply]

@[simp] theorem skewToUni_X_castSucc (i : Fin 5) :
    skewToUni (X i.castSucc) = Polynomial.C (X i) := by
  change MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.rename cycleY2 (X i.castSucc)) = _
  have hcyc : cycleY2 i.castSucc = i.succ := by
    simp [cycleY2]
  rw [MvPolynomial.rename_X, hcyc, MvPolynomial.finSuccEquiv_X_succ]

@[simp] theorem skewToUni_X_last :
    skewToUni (X (5 : Fin 6)) = Polynomial.X := by
  change MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.rename cycleY2 (X (5 : Fin 6))) = _
  have hcyc : cycleY2 (5 : Fin 6) = 0 := rfl
  rw [MvPolynomial.rename_X, hcyc, MvPolynomial.finSuccEquiv_X_zero]

theorem skewToUni_X0 : skewToUni (X (0 : Fin 6)) = Polynomial.C (X (0 : Fin 5)) :=
  skewToUni_X_castSucc 0

theorem skewToUni_X1 : skewToUni (X (1 : Fin 6)) = Polynomial.C (X (1 : Fin 5)) :=
  skewToUni_X_castSucc 1

theorem skewToUni_X2 : skewToUni (X (2 : Fin 6)) = Polynomial.C (X (2 : Fin 5)) :=
  skewToUni_X_castSucc 2

theorem skewToUni_X3 : skewToUni (X (3 : Fin 6)) = Polynomial.C (X (3 : Fin 5)) :=
  skewToUni_X_castSucc 3

theorem skewToUni_X4 : skewToUni (X (4 : Fin 6)) = Polynomial.C (X (4 : Fin 5)) :=
  skewToUni_X_castSucc 4

theorem skewToUni_F : skewToUni HodgeSubmission.F = skewUniPoly := by
  simp only [HodgeSubmission.F, skewUniPoly, skewBase, map_add, map_sub, map_mul, map_pow,
    skewToUni_C, skewToUni_X0, skewToUni_X1, skewToUni_X2, skewToUni_X3, skewToUni_X4,
    skewToUni_X_last]
  ring

theorem skewUniPoly_monic : skewUniPoly.Monic :=
  Polynomial.monic_X_pow_add_C skewBase (by decide)

theorem skewUniPoly_natDegree : skewUniPoly.natDegree = 6 :=
  Polynomial.natDegree_X_pow_add_C

/-- Specialization `(X0, X1, X2, Y0, Y1) ↦ (T + 1, 0, 0, I, 0)` sending
`skewBase` to `(T + 1)^6 - 1`, for the Eisenstein irreducibility test. -/
def skewBaseSpec : Coeff →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X + 1, 0, 0, Polynomial.C Complex.I, 0]

theorem skewBaseSpec_apply :
    skewBaseSpec skewBase = (Polynomial.X + 1 : Polynomial ℂ) ^ 6 - 1 := by
  have hi : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hCi : (Polynomial.C Complex.I : Polynomial ℂ) ^ 6 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  simp only [skewBase, skewBaseSpec, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hCi]
  ring

theorem skewUniPoly_irreducible : Irreducible skewUniPoly := by
  apply skewUniPoly_monic.irreducible_of_irreducible_map skewBaseSpec
  have hmap : skewUniPoly.map skewBaseSpec =
      (Polynomial.X : Polynomial (Polynomial ℂ)) ^ 6 +
        Polynomial.C ((Polynomial.X + 1 : Polynomial ℂ) ^ 6 - 1) := by
    simp [skewUniPoly, skewBaseSpec_apply]
  rw [hmap]
  exact HoldoutConstruction.irreducible_power_add_constant
    ((Polynomial.X + 1 : Polynomial ℂ) ^ 6 - 1)
    (by simp [Polynomial.coeff_X_add_one_pow])
    (by norm_num [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_one])
    6 (by decide)

theorem skewF_irreducible : Irreducible HodgeSubmission.F := by
  apply (MulEquiv.irreducible_iff skewToUni.toMulEquiv).mp
  change Irreducible (skewToUni HodgeSubmission.F)
  rw [skewToUni_F]
  exact skewUniPoly_irreducible

theorem skewF_prime : Prime HodgeSubmission.F :=
  skewF_irreducible.prime

theorem skewF_ne_zero : HodgeSubmission.F ≠ 0 :=
  skewF_prime.ne_zero

theorem skewF_isHomogeneous : HodgeSubmission.F.IsHomogeneous 6 := by
  have hp (i : Fin 6) : (X (R := ℂ) i ^ 6).IsHomogeneous 6 :=
    isHomogeneous_X_pow i 6
  have hc (i j k l : Fin 6) :
      (X (R := ℂ) i ^ 3 * X j * X k * X l).IsHomogeneous 6 :=
    (((isHomogeneous_X_pow i 3).mul (isHomogeneous_X ℂ j)).mul
      (isHomogeneous_X ℂ k)).mul (isHomogeneous_X ℂ l)
  have hs1 :
      (X (R := ℂ) (0 : Fin 6) * X 1 * X 3 ^ 3 * X 4 * C (1 / 7 : ℂ)).IsHomogeneous 6 := by
    have h1 : (X (R := ℂ) (0 : Fin 6) * X 1 * X 3 ^ 3 * X 4).IsHomogeneous 6 :=
      ((((isHomogeneous_X ℂ (0 : Fin 6)).mul (isHomogeneous_X ℂ 1)).mul
        (isHomogeneous_X_pow 3 3)).mul (isHomogeneous_X ℂ 4))
    simpa [mul_comm] using h1.C_mul (1 / 7 : ℂ)
  have hs2 :
      (X (R := ℂ) (0 : Fin 6) * X 1 * X 3 * X 4 ^ 3 * C (1 / 7 : ℂ)).IsHomogeneous 6 := by
    have h1 : (X (R := ℂ) (0 : Fin 6) * X 1 * X 3 * X 4 ^ 3).IsHomogeneous 6 :=
      ((((isHomogeneous_X ℂ (0 : Fin 6)).mul (isHomogeneous_X ℂ 1)).mul
        (isHomogeneous_X ℂ 3)).mul (isHomogeneous_X_pow 4 3))
    simpa [mul_comm] using h1.C_mul (1 / 7 : ℂ)
  exact (((((((((hp 0).add (hc 0 1 3 4)).add hs1).sub hs2).add (hp 1)).add
    (hc 1 2 3 4)).add (hp 2)).add (hp 3)).add (hp 4)).add (hp 5)

theorem skewF_totalDegree : HodgeSubmission.F.totalDegree = 6 :=
  skewF_isHomogeneous.totalDegree skewF_ne_zero

theorem skewA_isHomogeneous : HodgeSubmission.A.IsHomogeneous 6 :=
  (isHomogeneous_X_pow (0 : Fin 6) 3).mul (isHomogeneous_X_pow (3 : Fin 6) 3)

theorem skewA_homogeneous : Homogeneous HodgeSubmission.A 6 :=
  Homogeneous.of_isHomogeneous skewA_isHomogeneous

theorem pderiv_Y2_F :
    MvPolynomial.pderiv (5 : Fin 6) HodgeSubmission.F = 6 * X (5 : Fin 6) ^ 5 := by
  simp only [HodgeSubmission.F, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C]
  norm_num [pderiv_X, Pi.single_apply, Fin.ext_iff]

theorem pderiv_Y2_pderiv_Y2_F :
    MvPolynomial.pderiv (5 : Fin 6) (MvPolynomial.pderiv (5 : Fin 6) HodgeSubmission.F) =
      30 * X (5 : Fin 6) ^ 4 := by
  rw [pderiv_Y2_F]
  have h6 : MvPolynomial.pderiv (5 : Fin 6) (6 : Poly) = 0 :=
    (MvPolynomial.pderiv (5 : Fin 6)).map_natCast 6
  rw [pderiv_mul, h6, zero_mul, zero_add, pderiv_pow, pderiv_X_self]
  ring

theorem pderiv_Y2_A :
    MvPolynomial.pderiv (5 : Fin 6) HodgeSubmission.A = 0 := by
  simp only [HodgeSubmission.A, pderiv_mul, pderiv_pow]
  norm_num [pderiv_X, Pi.single_apply, Fin.ext_iff]

/-- Restriction to the `Y2` axis `(0, 0, 0, 0, 0, T)`. -/
def y2Axis : Poly →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 0, 0, 0, Polynomial.X]

theorem y2Axis_F : y2Axis HodgeSubmission.F = Polynomial.X ^ 6 := by
  simp [y2Axis, HodgeSubmission.F]

theorem y2Axis_pderiv_Y2_F :
    y2Axis (MvPolynomial.pderiv (5 : Fin 6) HodgeSubmission.F) = 6 * Polynomial.X ^ 5 := by
  rw [pderiv_Y2_F]
  simp [y2Axis]

theorem skewF_not_dvd_pderiv_Y2 :
    ¬ HodgeSubmission.F ∣ MvPolynomial.pderiv (5 : Fin 6) HodgeSubmission.F := by
  intro hd
  have hm := map_dvd y2Axis hd
  rw [y2Axis_F, y2Axis_pderiv_Y2_F] at hm
  have hc := (Polynomial.X_pow_dvd_iff.mp hm) 5 (by decide)
  norm_num at hc

/-! ## The `G_24 = ⟨τ, s_1, r_6⟩` symmetry group and `s_1`-sector reduction -/

/-- Global `Y`-involution `τ : (X0, X1, X2, Y0, Y1, Y2) ↦ (X0, X1, X2, -Y0, -Y1, -Y2)`. -/
def signTau : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]

/-- Paired sign `s_1 : (X1, Y1) ↦ (-X1, -Y1)`. -/
def signS1 : Fin 6 → ℂ := ![1, -1, 1, 1, -1, 1]

/-- Separate `Y2`-reflection `r_{Y2} : Y2 ↦ -Y2`. -/
def signY2 : Fin 6 → ℂ := ![1, 1, 1, 1, 1, -1]

/-- Sixth-root rotation `r_6 : Y2 ↦ ζ * Y2` (for any `ζ` with `ζ^6 = 1`). -/
def signR6 (ζ : ℂ) : Fin 6 → ℂ := ![1, 1, 1, 1, 1, ζ]

/-- Simultaneous `X`-block negation `ι_X : (X0, X1, X2) ↦ (-X0, -X1, -X2)`. -/
def signXBlock : Fin 6 → ℂ := ![-1, -1, -1, 1, 1, 1]

theorem signTau_sq : ∀ i, signTau i * signTau i = 1 := by
  intro i; fin_cases i <;> norm_num [signTau]

theorem signS1_sq : ∀ i, signS1 i * signS1 i = 1 := by
  intro i; fin_cases i <;> norm_num [signS1]

theorem signY2_sq : ∀ i, signY2 i * signY2 i = 1 := by
  intro i; fin_cases i <;> norm_num [signY2]

theorem signXBlock_sq : ∀ i, signXBlock i * signXBlock i = 1 := by
  intro i; fin_cases i <;> norm_num [signXBlock]

theorem signChange_tau_F : signChange signTau HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_sub, map_mul, map_pow, signChange_X, signChange_C]
  apply MvPolynomial.funext
  intro x
  norm_num [signTau]
  ring

theorem signChange_tau_A : signChange signTau HodgeSubmission.A = -HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_mul, map_pow, signChange_X]
  apply MvPolynomial.funext
  intro x
  norm_num [signTau]
  ring

theorem signChange_s1_F : signChange signS1 HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_sub, map_mul, map_pow, signChange_X, signChange_C]
  apply MvPolynomial.funext
  intro x
  norm_num [signS1]
  ring

theorem signChange_s1_A : signChange signS1 HodgeSubmission.A = HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_mul, map_pow, signChange_X]
  apply MvPolynomial.funext
  intro x
  norm_num [signS1]

theorem signChange_y2_F : signChange signY2 HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_sub, map_mul, map_pow, signChange_X, signChange_C]
  apply MvPolynomial.funext
  intro x
  norm_num [signY2]

theorem signChange_y2_A : signChange signY2 HodgeSubmission.A = HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_mul, map_pow, signChange_X]
  apply MvPolynomial.funext
  intro x
  norm_num [signY2]

theorem signChange_r6_F (ζ : ℂ) (hζ : ζ ^ 6 = 1) :
    signChange (signR6 ζ) HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_sub, map_mul, map_pow, signChange_X, signChange_C]
  apply MvPolynomial.funext
  intro x
  simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X, signR6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow ζ (x 5) 6, hζ]
  ring

theorem signChange_r6_A (ζ : ℂ) :
    signChange (signR6 ζ) HodgeSubmission.A = HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_mul, map_pow, signChange_X]
  apply MvPolynomial.funext
  intro x
  norm_num [signR6]

theorem signChange_xBlock_F : signChange signXBlock HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_sub, map_mul, map_pow, signChange_X, signChange_C]
  apply MvPolynomial.funext
  intro x
  norm_num [signXBlock]
  ring

theorem signChange_xBlock_A : signChange signXBlock HodgeSubmission.A = -HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_mul, map_pow, signChange_X]
  apply MvPolynomial.funext
  intro x
  norm_num [signXBlock]
  ring

/-- The hidden coordinate exchange `Y0 ↔ Y1` that served the unskewed `one-reflection`
sextic, broken here by the skew coupling `(1/7) * X0 * X1 * Y0 * Y1 * (Y0^2 - Y1^2)`. -/
def swapY0Y1 : Fin 6 ≃ Fin 6 := Equiv.swap 3 4

theorem rename_swapY0Y1_sub :
    MvPolynomial.rename swapY0Y1 HodgeSubmission.F - HodgeSubmission.F =
      -C (2 / 7 : ℂ) * X 0 * X 1 * X 3 * X 4 * (X 3 ^ 2 - X 4 ^ 2) := by
  simp only [HodgeSubmission.F, map_add, map_sub, map_mul, map_pow, rename_C, rename_X]
  have h0 : swapY0Y1 0 = 0 := by decide
  have h1 : swapY0Y1 1 = 1 := by decide
  have h2 : swapY0Y1 2 = 2 := by decide
  have h3 : swapY0Y1 3 = 4 := by decide
  have h4 : swapY0Y1 4 = 3 := by decide
  have h5 : swapY0Y1 5 = 5 := by decide
  rw [h0, h1, h2, h3, h4, h5]
  apply MvPolynomial.funext
  intro x
  norm_num
  ring

theorem rename_swapY0Y1_ne :
    MvPolynomial.rename swapY0Y1 HodgeSubmission.F ≠ HodgeSubmission.F := by
  intro heq
  have hsub : MvPolynomial.rename swapY0Y1 HodgeSubmission.F - HodgeSubmission.F = 0 :=
    sub_eq_zero.mpr heq
  rw [rename_swapY0Y1_sub] at hsub
  have hev := congrArg (MvPolynomial.eval (![1, 1, 0, 2, 1, 0] : Fin 6 → ℂ)) hsub
  norm_num at hev

/-- Positive `s_1`-sector target half `A_+ = (1/2) * X0^3 * (Y0^3 + Y1^3)`. -/
def Aplus : Poly := C (1 / 2 : ℂ) * X 0 ^ 3 * (X 3 ^ 3 + X 4 ^ 3)

/-- Negative `s_1`-sector target half `A_- = (1/2) * X0^3 * (Y0^3 - Y1^3)`. -/
def Aminus : Poly := C (1 / 2 : ℂ) * X 0 ^ 3 * (X 3 ^ 3 - X 4 ^ 3)

theorem target_decomposition_s1 : HodgeSubmission.A = Aplus + Aminus := by
  apply MvPolynomial.funext
  intro x
  norm_num [HodgeSubmission.A, Aplus, Aminus]
  ring

theorem signChange_s1_Aplus : signChange signS1 Aplus = Aminus := by
  simp only [Aplus, Aminus, map_add, map_mul, map_pow, signChange_C, signChange_X]
  apply MvPolynomial.funext
  intro x
  simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X, signS1,
    Matrix.cons_val_zero, Matrix.cons_val]
  ring

/-- Because `s_1 : (X1, Y1) ↦ (-X1, -Y1)` preserves `HodgeSubmission.F` and swaps
`A_+ ↔ A_-`, a certificate for `A_+` alone yields a certificate for `A`. -/
theorem certificate_of_Aplus
    (hp : HasCertificate HodgeSubmission.F 1 Aplus) :
    HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  rw [HodgeSubmission.q, target_decomposition_s1]
  apply HasCertificate.add hp
  obtain ⟨D, N, Q, h⟩ := hp
  have hm := Verify.sign_change signS1 signS1_sq h
  rw [signChange_s1_F, signChange_s1_Aplus] at hm
  exact hm.hasCertificate

end OneReflectionSkew
