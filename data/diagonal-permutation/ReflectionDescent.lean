import HodgeTarget
import Proposal.Symmetry
import Proposal.EigenChart
import HodgeComputer.Constructions.RationalFields.CommonDenominatorSubstitution
import HodgeComputer.Constructions.HoldoutCover.Piola
import HodgeComputer.Constructions.HoldoutCover.PolynomialCalculus
import HodgeComputer.Constructions.HoldoutCover.FiniteDifferentials
import HodgeComputer.Constructions.HoldoutCover.HomogeneousCertificate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Field

/-!
# `(01)`-reflection cubic descent and Piola transport to `HasCertificate F 1 B2`

This module proves (with zero `sorry`) the complete descent bridge from a 4-variable
relative primitive on the `(01)`-reflection cubic chart `(λ, b, c, d, u)` to a verified
homogeneous complex certificate `HodgeComputer.HasCertificate HodgeSubmission.F 1 B2`:

1. **Cleared 5-variable quotient vector field**: Given `(D, C, Q)` solving the 4-variable
   relative-primitive equation `IsRelativePrimitive P_diag D C Q` with `¬ f_diag ∣ D`,
   the explicit polynomial vector field
   `M_j = -f_u^2 C_j` (`j = 0..3`), `M_u = P_diag D + f_u ∑ C_j f_j`, `D_q = f_u D`
   satisfies `directional f_diag M = P_diag * D_q`,
   `divergenceNumerator D_q M = f_diag * Q`, and `¬ f_diag ∣ D_q`.
2. **6-variable birational Piola lift**: Along the birational coordinate system
   `(s, λ, b, c, d, v)` with `X0 = s(1+v)`, `X1 = s(1-v)`, `X2 = s b`,
   `Y0 = s(c+λ v)`, `Y1 = s(c-λ v)`, `Y2 = s d` (Jacobian determinant `4 s^5 v`, where
   the blowup factor `v` cancels the double-cover ramification `du = 2 v dv`),
   `HoldoutConstruction.piola_divergence` and `HoldoutConstruction.column_directional`
   lift `M / D_q` to a rational vector field `W` on `AmbientField := FractionRing Poly6`
   solving `∑ W_j ∂_j F = B2` and `div_X W = (F / s^6) * Q / D_q^2`.
3. **Common-denominator clearing, legality, and homogenization**:
   `CommonDenominatorSubstitution.cleared` clears `(D_q, M, Q)` back to `Poly6` with
   common denominator `B_den = (X0 + X1)^2 (X0 - X1)`. Primality of `squareU f_diag`
   and `CommonDenominatorSubstitution.not_dvd_cleared` certify `IsRelPrime F D_6`, and
   `HoldoutConstruction.hasCertificate_of_normalized` extracts the homogeneous certificate
   `HasCertificate HodgeSubmission.F 1 B2`.
-/

set_option autoImplicit false

noncomputable section

namespace DiagonalPermutation.ReflectionDescent

open MvPolynomial HodgeComputer HoldoutConstruction
open DiagonalPermutation.Symmetry DiagonalPermutation.EigenChart
open scoped BigOperators Matrix

section RelativePrimitive

/-- Tangential derivation along `f = 0`: `relDeriv f j g = f_u ∂_j g - f_j ∂_u g`. -/
def relDeriv (f : Poly5) (j : Fin 4) (g : Poly5) : Poly5 :=
  pderiv 4 f * pderiv j.castSucc g - pderiv j.castSucc f * pderiv 4 g

/-- Cleared 4-variable relative-primitive equation on the `(01)`-reflection cubic chart:
`¬ f_diag ∣ D` and
`D^2 (f_u P_u - f_uu P) + f_u^2 ∑_{j=0}^3 (C_j D_j(D) - D D_j(C_j)) = f_diag * Q`. -/
def IsRelativePrimitive (P D : Poly5) (C : Fin 4 → Poly5) (Q : Poly5) : Prop :=
  ¬ f_diag ∣ D ∧
  D ^ 2 * (pderiv 4 f_diag * pderiv 4 P - pderiv 4 (pderiv 4 f_diag) * P) +
    pderiv 4 f_diag ^ 2 * ∑ j : Fin 4,
      (C j * relDeriv f_diag j D - D * relDeriv f_diag j (C j)) =
  f_diag * Q

/-- Cleared denominator `D_q = f_u * D` on the 5-variable quotient `(λ, b, c, d, u)`. -/
def qDen (D : Poly5) : Poly5 := pderiv 4 f_diag * D

/-- Cleared 5-variable quotient vector field `(M_λ, M_b, M_c, M_d, M_u)`. -/
def qVec (P D : Poly5) (C : Fin 4 → Poly5) : Fin 5 → Poly5
  | 0 => -(pderiv 4 f_diag) ^ 2 * C 0
  | 1 => -(pderiv 4 f_diag) ^ 2 * C 1
  | 2 => -(pderiv 4 f_diag) ^ 2 * C 2
  | 3 => -(pderiv 4 f_diag) ^ 2 * C 3
  | 4 => P * D + pderiv 4 f_diag * ∑ j : Fin 4, C j * pderiv j.castSucc f_diag

lemma qVec_castSucc (P D : Poly5) (C : Fin 4 → Poly5) (j : Fin 4) :
    qVec P D C j.castSucc = -(pderiv 4 f_diag) ^ 2 * C j := by
  fin_cases j <;> rfl

lemma qVec_last (P D : Poly5) (C : Fin 4 → Poly5) :
    qVec P D C 4 = P * D + pderiv 4 f_diag * ∑ j : Fin 4, C j * pderiv j.castSucc f_diag := rfl

theorem quotient_E1 (P D : Poly5) (C : Fin 4 → Poly5) :
    HodgeTestbed.directional f_diag (qVec P D C) = P * qDen D := by
  unfold HodgeTestbed.directional
  rw [Fin.sum_univ_castSucc]
  have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
  rw [hlast, qVec_last]
  simp only [qVec_castSucc, qDen]
  have hsum : (∑ j : Fin 4, pderiv j.castSucc f_diag * (-(pderiv 4 f_diag) ^ 2 * C j)) +
      pderiv 4 f_diag * (pderiv 4 f_diag * ∑ j : Fin 4, C j * pderiv j.castSucc f_diag) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    generalize pderiv j.castSucc f_diag = fj
    generalize pderiv 4 f_diag = fu
    generalize C j = cj
    ring
  generalize pderiv 4 f_diag = fu at hsum ⊢
  generalize (∑ j : Fin 4, pderiv j.castSucc f_diag * (-fu ^ 2 * C j)) = S1 at hsum ⊢
  generalize (∑ j : Fin 4, C j * pderiv j.castSucc f_diag) = S2 at hsum ⊢
  linear_combination hsum

private lemma quotient_E2_term {R : Type*} [CommRing R]
    (D Cj f_u f_uu f_j f_uj Cj_j Cj_u D_j D_u : R) :
    ((f_u * D) * (-(2 * f_u * f_uj) * Cj + (-f_u ^ 2) * Cj_j) -
      (f_uj * D + f_u * D_j) * (-f_u ^ 2 * Cj)) +
      ((f_u * D) * (f_uu * (Cj * f_j)) + (f_u * D) * (f_u * (Cj_u * f_j + Cj * f_uj)) -
        (f_uu * D + f_u * D_u) * (f_u * (Cj * f_j))) =
    f_u ^ 2 * (Cj * (f_u * D_j - f_j * D_u) - D * (f_u * Cj_j - f_j * Cj_u)) := by
  ring

private lemma quotient_E2_assemble {R : Type*} [CommRing R]
    (dq a b c d e p1 p2 s1 s2 s3 : R)
    (h1 : dq * a - b = s1)
    (h2 : dq * c - d * e = p1)
    (h3 : s1 + (dq * p2 - d * s2) = s3) :
    dq * (a + (c + p2)) - (b + d * (e + s2)) = p1 + s3 := by
  linear_combination h1 + h2 + h3

theorem quotient_E2 (P D : Poly5) (C : Fin 4 → Poly5) :
    HodgeTestbed.divergenceNumerator (qDen D) (qVec P D C) =
      D ^ 2 * (pderiv 4 f_diag * pderiv 4 P - pderiv 4 (pderiv 4 f_diag) * P) +
        pderiv 4 f_diag ^ 2 * ∑ j : Fin 4,
          (C j * relDeriv f_diag j D - D * relDeriv f_diag j (C j)) := by
  have hdiv : HodgeTestbed.divergence (qVec P D C) =
      (∑ j : Fin 4, pderiv j.castSucc (qVec P D C j.castSucc)) + pderiv 4 (qVec P D C 4) := by
    unfold HodgeTestbed.divergence
    rw [Fin.sum_univ_castSucc]
    rfl
  have hdir : HodgeTestbed.directional (qDen D) (qVec P D C) =
      (∑ j : Fin 4, pderiv j.castSucc (qDen D) * qVec P D C j.castSucc) +
        pderiv 4 (qDen D) * qVec P D C 4 := by
    unfold HodgeTestbed.directional
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [HodgeTestbed.divergenceNumerator, hdiv, hdir]
  have h4 : pderiv 4 (qVec P D C 4) =
      (pderiv 4 P * D + P * pderiv 4 D) +
        (pderiv 4 (pderiv 4 f_diag) * (∑ j : Fin 4, C j * pderiv j.castSucc f_diag) +
          pderiv 4 f_diag * ∑ j : Fin 4,
            (pderiv 4 (C j) * pderiv j.castSucc f_diag +
              C j * pderiv 4 (pderiv j.castSucc f_diag))) := by
    rw [qVec_last, map_add, Derivation.leibniz, Derivation.leibniz, map_sum]
    simp only [smul_eq_mul, Derivation.leibniz]
    have h1 : P * pderiv 4 D + D * pderiv 4 P = pderiv 4 P * D + P * pderiv 4 D := by
      generalize pderiv 4 P = x; generalize pderiv 4 D = y; ring
    have h2 : (∑ j : Fin 4, (C j * pderiv 4 (pderiv j.castSucc f_diag) +
        pderiv j.castSucc f_diag * pderiv 4 (C j))) =
        ∑ j : Fin 4, (pderiv 4 (C j) * pderiv j.castSucc f_diag +
          C j * pderiv 4 (pderiv j.castSucc f_diag)) := by
      apply Finset.sum_congr rfl
      intro j _
      generalize pderiv 4 (C j) = a; generalize pderiv j.castSucc f_diag = b
      generalize pderiv 4 (pderiv j.castSucc f_diag) = c; generalize C j = cj; ring
    rw [h1, h2]
    generalize (pderiv 4 P * D + P * pderiv 4 D) = p1
    generalize pderiv 4 f_diag = fu; generalize pderiv 4 (pderiv 4 f_diag) = fuu
    generalize (∑ j : Fin 4, C j * pderiv j.castSucc f_diag) = s1
    generalize (∑ j : Fin 4, (pderiv 4 (C j) * pderiv j.castSucc f_diag +
      C j * pderiv 4 (pderiv j.castSucc f_diag))) = s2
    ring
  have hDq4 : pderiv 4 (qDen D) =
      pderiv 4 (pderiv 4 f_diag) * D + pderiv 4 f_diag * pderiv 4 D := by
    rw [qDen, Derivation.leibniz]; simp only [smul_eq_mul]
    generalize pderiv 4 f_diag = fu; generalize pderiv 4 (pderiv 4 f_diag) = fuu
    generalize pderiv 4 D = Du; ring
  have hPpart : qDen D * (pderiv 4 P * D + P * pderiv 4 D) -
      (pderiv 4 (pderiv 4 f_diag) * D + pderiv 4 f_diag * pderiv 4 D) * (P * D) =
      D ^ 2 * (pderiv 4 f_diag * pderiv 4 P - pderiv 4 (pderiv 4 f_diag) * P) := by
    rw [qDen]
    generalize pderiv 4 f_diag = fu; generalize pderiv 4 (pderiv 4 f_diag) = fuu
    generalize pderiv 4 P = Pu; generalize pderiv 4 D = Du
    ring
  have hCpart :
      (∑ j : Fin 4, (qDen D * pderiv j.castSucc (qVec P D C j.castSucc) -
          pderiv j.castSucc (qDen D) * qVec P D C j.castSucc)) +
        (qDen D * (pderiv 4 (pderiv 4 f_diag) * (∑ j : Fin 4, C j * pderiv j.castSucc f_diag) +
            pderiv 4 f_diag * ∑ j : Fin 4,
              (pderiv 4 (C j) * pderiv j.castSucc f_diag +
                C j * pderiv 4 (pderiv j.castSucc f_diag))) -
          (pderiv 4 (pderiv 4 f_diag) * D + pderiv 4 f_diag * pderiv 4 D) *
            (pderiv 4 f_diag * ∑ j : Fin 4, C j * pderiv j.castSucc f_diag)) =
      pderiv 4 f_diag ^ 2 * ∑ j : Fin 4,
        (C j * relDeriv f_diag j D - D * relDeriv f_diag j (C j)) := by
    rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm : pderiv j.castSucc (pderiv 4 f_diag) = pderiv 4 (pderiv j.castSucc f_diag) :=
      HoldoutConstruction.pderiv_commute j.castSucc 4 f_diag
    have hMj : pderiv j.castSucc (qVec P D C j.castSucc) =
        -(2 * pderiv 4 f_diag * pderiv 4 (pderiv j.castSucc f_diag)) * C j +
          (-(pderiv 4 f_diag) ^ 2) * pderiv j.castSucc (C j) := by
      rw [qVec_castSucc, Derivation.leibniz, map_neg, Derivation.leibniz_pow, hcomm]
      simp only [smul_eq_mul, nsmul_eq_mul]
      generalize pderiv 4 f_diag = fu; generalize pderiv 4 (pderiv j.castSucc f_diag) = fuj
      generalize pderiv j.castSucc (C j) = cjj; generalize C j = cj
      ring
    have hDqj : pderiv j.castSucc (qDen D) =
        pderiv 4 (pderiv j.castSucc f_diag) * D + pderiv 4 f_diag * pderiv j.castSucc D := by
      rw [qDen, Derivation.leibniz, hcomm]; simp only [smul_eq_mul]
      generalize pderiv 4 f_diag = fu; generalize pderiv 4 (pderiv j.castSucc f_diag) = fuj
      generalize pderiv j.castSucc D = Dj; ring
    rw [hMj, hDqj, qVec_castSucc, qDen, relDeriv]
    exact quotient_E2_term D (C j) (pderiv 4 f_diag) (pderiv 4 (pderiv 4 f_diag))
      (pderiv j.castSucc f_diag) (pderiv 4 (pderiv j.castSucc f_diag))
      (pderiv j.castSucc (C j)) (pderiv 4 (C j)) (pderiv j.castSucc D) (pderiv 4 D)
  have hsum1 : qDen D * (∑ j : Fin 4, pderiv j.castSucc (qVec P D C j.castSucc)) -
      (∑ j : Fin 4, pderiv j.castSucc (qDen D) * qVec P D C j.castSucc) =
      ∑ j : Fin 4, (qDen D * pderiv j.castSucc (qVec P D C j.castSucc) -
        pderiv j.castSucc (qDen D) * qVec P D C j.castSucc) := by
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h4, hDq4, qVec_last]
  exact quotient_E2_assemble _ _ _ _ _ _ _ _ _ _ _ hsum1 hPpart hCpart

theorem quotient_legal {D : Poly5} (hD : ¬ f_diag ∣ D) : ¬ f_diag ∣ qDen D := by
  intro hd
  rcases f_diag_prime.dvd_or_dvd hd with h1 | h2
  · exact f_diag_not_dvd_fu h1
  · exact hD h2

end RelativePrimitive

section AbstractJacobian

variable {K : Type*} [Field K] [CharZero K]

def mJac6 (s l b c d v : K) : Matrix (Fin 6) (Fin 6) K := fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => 1 + v | 5 => s | _ => 0
  | 1 => match j.val with | 0 => 1 - v | 5 => -s | _ => 0
  | 2 => match j.val with | 0 => b | 2 => s | _ => 0
  | 3 => match j.val with | 0 => c + l * v | 1 => s * v | 3 => s | 5 => l * s | _ => 0
  | 4 => match j.val with | 0 => c - l * v | 1 => -(s * v) | 3 => s | 5 => -(l * s) | _ => 0
  | _ => match j.val with | 0 => d | 4 => s | _ => 0

def nJac6 (s l b c d v : K) : Matrix (Fin 6) (Fin 6) K := fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => 1 / 2 | 1 => 1 / 2 | _ => 0
  | 1 => match j.val with
    | 0 => -l / (2 * s * v) | 1 => l / (2 * s * v)
    | 3 => 1 / (2 * s * v) | 4 => -1 / (2 * s * v) | _ => 0
  | 2 => match j.val with | 0 => -b / (2 * s) | 1 => -b / (2 * s) | 2 => 1 / s | _ => 0
  | 3 => match j.val with
    | 0 => -c / (2 * s) | 1 => -c / (2 * s)
    | 3 => 1 / (2 * s) | 4 => 1 / (2 * s) | _ => 0
  | 4 => match j.val with | 0 => -d / (2 * s) | 1 => -d / (2 * s) | 5 => 1 / s | _ => 0
  | _ => match j.val with | 0 => (1 - v) / (2 * s) | 1 => -(1 + v) / (2 * s) | _ => 0

lemma mJac6_mul_nJac6 (s l b c d v : K) (hs : s ≠ 0) (hv : v ≠ 0) :
    mJac6 s l b c d v * nJac6 s l b c d v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six];
     dsimp [mJac6, nJac6];
     simp only [mul_zero, zero_mul, add_zero, zero_add]) <;>
    field

lemma nJac6_mul_mJac6 (s l b c d v : K) (hs : s ≠ 0) (hv : v ≠ 0) :
    nJac6 s l b c d v * mJac6 s l b c d v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six];
     dsimp [mJac6, nJac6];
     simp only [mul_zero, zero_mul, add_zero, zero_add]) <;>
    field

private def fin6Split : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun i := if h : i.val < 3 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 3, by omega⟩
  invFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val + 3, by omega⟩)
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private def linBlock3 (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K := fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => 1 | 1 => 1 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => -1 | _ => 0
  | _ => match j.val with | 2 => 1 | _ => 0

private def mLin6 (K : Type*) [Field K] : Matrix (Fin 6) (Fin 6) K := fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => 1 | 1 => 1 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => -1 | _ => 0
  | 2 => match j.val with | 2 => 1 | _ => 0
  | 3 => match j.val with | 3 => 1 | 4 => 1 | _ => 0
  | 4 => match j.val with | 3 => 1 | 4 => -1 | _ => 0
  | _ => match j.val with | 5 => 1 | _ => 0

private lemma mLin6_eq_reindex (K : Type*) [Field K] :
    mLin6 K =
      (Matrix.fromBlocks (linBlock3 K) 0 0 (linBlock3 K)).reindex fin6Split.symm fin6Split.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def mMid6 (s l b c d v : K) : Matrix (Fin 6) (Fin 6) K := fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => 1 | _ => 0
  | 1 => match j.val with | 0 => v | 5 => s | _ => 0
  | 2 => match j.val with | 0 => b | 2 => s | _ => 0
  | 3 => match j.val with | 0 => c | 3 => s | _ => 0
  | 4 => match j.val with | 0 => l * v | 1 => s * v | 5 => l * s | _ => 0
  | _ => match j.val with | 0 => d | 4 => s | _ => 0

private def colPerm : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![0, 5, 2, 3, 1, 4] (by decide)

omit [CharZero K] in
lemma mJac6_det (s l b c d v : K) : (mJac6 s l b c d v).det = 4 * s ^ 5 * v := by
  have hfac : mJac6 s l b c d v = mLin6 K * mMid6 s l b c d v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_six];
       dsimp [mJac6, mLin6, mMid6];
       simp only [mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add]) <;>
      ring
  have hlin : (mLin6 K).det = 4 := by
    rw [mLin6_eq_reindex, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    have h3 : (linBlock3 K).det = -2 := by
      simp [linBlock3, Matrix.det_fin_three]; ring
    rw [h3]; norm_num
  have hmid : (mMid6 s l b c d v).det = s ^ 5 * v := by
    let T : Matrix (Fin 6) (Fin 6) K := (mMid6 s l b c d v).submatrix id colPerm
    have hlt : T.IsLowerTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | rfl
    have hdetT : T.det = s ^ 5 * v := by
      rw [Matrix.det_of_isLowerTriangular T hlt, Fin.prod_univ_six]
      change 1 * s * s * s * (s * v) * s = s ^ 5 * v
      ring
    have hperm : T.det = (Equiv.Perm.sign colPerm : ℤ) * (mMid6 s l b c d v).det := by
      simpa [T, Matrix.submatrix_id_id] using Matrix.det_permute' colPerm (mMid6 s l b c d v)
    have hsgn : Equiv.Perm.sign colPerm = 1 := by decide
    rw [hsgn, Units.val_one, Int.cast_one, one_mul] at hperm
    exact hperm.symm.trans hdetT
  rw [hfac, Matrix.det_mul, hlin, hmid]; ring

end AbstractJacobian

abbrev AmbientField := FractionRing Poly6

def toAmb : Poly6 →+* AmbientField := algebraMap Poly6 AmbientField

instance : CharZero AmbientField :=
  charZero_of_injective_ringHom (f := toAmb.comp MvPolynomial.C)
    ((IsFractionRing.injective Poly6 AmbientField).comp (MvPolynomial.C_injective (Fin 6) ℂ))

local instance : Algebra ℤ AmbientField := Ring.toIntAlgebra AmbientField

section AmbientPiola

def D_amb (k : Fin 6) : Derivation ℤ AmbientField AmbientField :=
  HoldoutConstruction.extendRingDerivation (P := Poly6) (L := AmbientField)
    (HoldoutConstruction.integerPartial k)

lemma D_amb_toAmb (k : Fin 6) (p : Poly6) :
    D_amb k (toAmb p) = toAmb (pderiv k p) :=
  HoldoutConstruction.extendRingDerivation_apply _ p

lemma D_amb_const (k : Fin 6) (c : ℂ) : D_amb k (toAmb (C c)) = 0 := by
  rw [D_amb_toAmb, pderiv_C, map_zero]

def X0p1 : Poly6 := X 0 + X 1
def X0m1 : Poly6 := X 0 - X 1

private def e0Eval : Fin 6 → ℂ
  | 0 => 1
  | _ => 0

lemma X0p1_ne_zero : X0p1 ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval e0Eval) h
  simp [X0p1, e0Eval] at he

lemma X0m1_ne_zero : X0m1 ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval e0Eval) h
  simp [X0m1, e0Eval] at he

lemma toAmb_X0p1_ne : toAmb X0p1 ≠ 0 :=
  fun h => X0p1_ne_zero (IsFractionRing.injective Poly6 AmbientField (by simpa [toAmb] using h))

lemma toAmb_X0m1_ne : toAmb X0m1 ≠ 0 :=
  fun h => X0m1_ne_zero (IsFractionRing.injective Poly6 AmbientField (by simpa [toAmb] using h))

/-- Birational coordinates `(s, λ, b, c, d, v)` on `AmbientField = Frac(ℂ[X0..Y2])`. -/
def s_A : AmbientField := toAmb X0p1 / 2
def lam_A : AmbientField := toAmb (X 3 - X 4) / toAmb X0m1
def b_A : AmbientField := 2 * toAmb (X 2) / toAmb X0p1
def c_A : AmbientField := toAmb (X 3 + X 4) / toAmb X0p1
def d_A : AmbientField := 2 * toAmb (X 5) / toAmb X0p1
def v_A : AmbientField := toAmb X0m1 / toAmb X0p1

lemma s_A_ne : s_A ≠ 0 := div_ne_zero toAmb_X0p1_ne (by norm_num)
lemma v_A_ne : v_A ≠ 0 := div_ne_zero toAmb_X0m1_ne toAmb_X0p1_ne

def z_A (i : Fin 6) : AmbientField :=
  match i.val with
  | 0 => s_A
  | 1 => lam_A
  | 2 => b_A
  | 3 => c_A
  | 4 => d_A
  | _ => v_A

def coord5_A (i : Fin 5) : AmbientField :=
  match i.val with
  | 0 => lam_A
  | 1 => b_A
  | 2 => c_A
  | 3 => d_A
  | _ => v_A ^ 2

def coord5v_A (i : Fin 5) : AmbientField :=
  match i.val with
  | 0 => lam_A
  | 1 => b_A
  | 2 => c_A
  | 3 => d_A
  | _ => v_A

def eval5_amb : Poly5 →+* AmbientField :=
  MvPolynomial.eval₂Hom (toAmb.comp MvPolynomial.C) coord5_A

def scaleChart : Poly5 →+* AmbientField :=
  MvPolynomial.eval₂Hom (toAmb.comp MvPolynomial.C) coord5v_A

private lemma scaleChart_squareU (p : Poly5) : scaleChart (squareU p) = eval5_amb p := by
  have hcomp : scaleChart.comp squareU = eval5_amb := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [scaleChart, eval5_amb]
    · intro i
      fin_cases i <;>
        simp [scaleChart, eval5_amb, squareU_X, squareUMap, vLam, vB, vC, vD, vU,
          coord5_A, coord5v_A]
  exact DFunLike.congr_fun hcomp p

private lemma toAmb_X_eq_s_scale (i : Fin 6) :
    toAmb (X i) = s_A * scaleChart (chartEval (X i)) := by
  have h1 := toAmb_X0p1_ne
  have h2 := toAmb_X0m1_ne
  have hp : toAmb X0p1 = toAmb (X 0) + toAmb (X 1) := by simp [X0p1]
  have hm : toAmb X0m1 = toAmb (X 0) - toAmb (X 1) := by simp [X0m1]
  fin_cases i <;>
    (simp only [chartEval_X, chartMap, scaleChart, map_add, map_sub, map_mul, map_one,
       eval₂Hom_X', vLam, vB, vC, vD, vU, Fin.isValue];
     dsimp [coord5v_A])
  · change toAmb (X 0) = s_A * (1 + v_A)
    simp only [s_A, v_A, hp, hm] at h1 ⊢
    generalize toAmb (X 0) = x0 at h1 ⊢; generalize toAmb (X 1) = x1 at h1 ⊢; field
  · change toAmb (X 1) = s_A * (1 - v_A)
    simp only [s_A, v_A, hp, hm] at h1 ⊢
    generalize toAmb (X 0) = x0 at h1 ⊢; generalize toAmb (X 1) = x1 at h1 ⊢; field
  · change toAmb (X 2) = s_A * b_A
    simp only [s_A, b_A]
    generalize toAmb X0p1 = xp at h1 ⊢; generalize toAmb (X 2) = x2; field
  · change toAmb (X 3) = s_A * (c_A + lam_A * v_A)
    simp only [s_A, c_A, lam_A, v_A, map_add, map_sub]
    generalize toAmb X0p1 = xp at h1 ⊢; generalize toAmb X0m1 = xm at h2 ⊢
    generalize toAmb (X 3) = y0; generalize toAmb (X 4) = y1; field
  · change toAmb (X 4) = s_A * (c_A - lam_A * v_A)
    simp only [s_A, c_A, lam_A, v_A, map_add, map_sub]
    generalize toAmb X0p1 = xp at h1 ⊢; generalize toAmb X0m1 = xm at h2 ⊢
    generalize toAmb (X 3) = y0; generalize toAmb (X 4) = y1; field
  · change toAmb (X 5) = s_A * d_A
    simp only [s_A, d_A]
    generalize toAmb X0p1 = xp at h1 ⊢; generalize toAmb (X 5) = y2; field

private lemma toAmb_eq_scaleChart_of_hom6 {P : Poly6} (hP : P.IsHomogeneous 6) :
    toAmb P = s_A ^ 6 * scaleChart (chartEval P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m.sum (fun _ e => e) = 6 := by
    simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp hm)
  rw [monomial_eq, map_mul, map_mul, map_mul]
  have hC : scaleChart (chartEval (C (P.coeff m))) = toAmb (C (P.coeff m)) := by
    simp [chartEval, scaleChart]
  rw [hC]
  have hprod : toAmb (m.prod fun i e => (X i : Poly6) ^ e) =
      s_A ^ 6 * scaleChart (chartEval (m.prod fun i e => (X i : Poly6) ^ e)) := by
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      map_prod, map_prod, map_prod]
    simp_rw [map_pow, toAmb_X_eq_s_scale, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i : Fin 6, m i = 6 := by
      simpa [Finsupp.sum_of_support_subset m (Finset.subset_univ _) (fun _ e => e) (fun _ _ => rfl)]
        using hdeg
    rw [hsum]
  rw [hprod]; ring

lemma toAmb_F : toAmb HodgeSubmission.F = s_A ^ 6 * eval5_amb f_diag := by
  rw [toAmb_eq_scaleChart_of_hom6 F_isHomogeneous, chartEval_F, scaleChart_squareU]

lemma toAmb_B2 : toAmb B2 = s_A ^ 6 * eval5_amb P_diag := by
  rw [toAmb_eq_scaleChart_of_hom6 B2_isHomogeneous, chartEval_B2, scaleChart_squareU]

def M_jac : Matrix (Fin 6) (Fin 6) AmbientField := mJac6 s_A lam_A b_A c_A d_A v_A
def N_jac : Matrix (Fin 6) (Fin 6) AmbientField := nJac6 s_A lam_A b_A c_A d_A v_A

lemma M_jac_mul_N_jac : M_jac * N_jac = 1 :=
  mJac6_mul_nJac6 s_A lam_A b_A c_A d_A v_A s_A_ne v_A_ne

lemma N_jac_mul_M_jac : N_jac * M_jac = 1 :=
  nJac6_mul_mJac6 s_A lam_A b_A c_A d_A v_A s_A_ne v_A_ne

lemma M_jac_det : M_jac.det = 4 * s_A ^ 5 * v_A :=
  mJac6_det s_A lam_A b_A c_A d_A v_A

lemma M_jac_det_ne : M_jac.det ≠ 0 := by
  rw [M_jac_det]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 s_A_ne)) v_A_ne

/-- Pushforward coordinate derivations `D_z i = ∂ / ∂z_i` on `AmbientField`. -/
def D_z (i : Fin 6) : Derivation ℤ AmbientField AmbientField :=
  ∑ j : Fin 6, (M_jac j i) • D_amb j

lemma D_z_apply (i : Fin 6) (x : AmbientField) :
    D_z i x = ∑ j : Fin 6, M_jac j i * D_amb j x := by
  simp [D_z, smul_eq_mul]

lemma D_amb_eq_sum_D_z (j : Fin 6) (x : AmbientField) :
    D_amb j x = ∑ k : Fin 6, N_jac k j * D_z k x := by
  simp_rw [D_z_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (l : Fin 6) :
      (∑ k : Fin 6, N_jac k j * (M_jac l k * D_amb l x)) =
        (M_jac * N_jac) l j * D_amb l x := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _; ring
  simp_rw [hinner, M_jac_mul_N_jac, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma D_amb_z_A (k j : Fin 6) : D_amb j (z_A k) = N_jac k j := by
  have h1 := toAmb_X0p1_ne; have h2 := toAmb_X0m1_ne
  have h20 (j : Fin 6) : D_amb j (2 : AmbientField) = 0 := by
    rw [show (2 : AmbientField) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
  have hX (j a : Fin 6) : D_amb j (toAmb (X a)) = if a = j then 1 else 0 := by
    rw [D_amb_toAmb, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have hXp (j : Fin 6) : D_amb j (toAmb X0p1) = (if (0 : Fin 6) = j then 1 else 0) +
      (if (1 : Fin 6) = j then 1 else 0) := by
    simp only [X0p1, map_add, hX]
  have hXm (j : Fin 6) : D_amb j (toAmb X0m1) = (if (0 : Fin 6) = j then 1 else 0) -
      (if (1 : Fin 6) = j then 1 else 0) := by
    simp only [X0m1, map_sub, hX]
  fin_cases k <;> fin_cases j <;>
    (dsimp [z_A, N_jac, nJac6];
     simp only [s_A, lam_A, b_A, c_A, d_A, v_A,
       Derivation.leibniz_div, Derivation.leibniz, map_add, map_sub, h20, hXp, hXm, hX,
       Fin.reduceEq, ite_true, ite_false, smul_eq_mul, mul_zero, add_zero, zero_add,
       sub_zero, zero_sub, sub_self]) <;>
    (generalize toAmb X0p1 = xp at h1 ⊢; generalize toAmb X0m1 = xm at h2 ⊢;
     generalize toAmb (X 2) = x2; generalize toAmb (X 3) = y0;
     generalize toAmb (X 4) = y1; generalize toAmb (X 5) = y2;
     field)

lemma D_z_z_A (i k : Fin 6) : D_z i (z_A k) = if k = i then 1 else 0 := by
  rw [D_z_apply]
  have h := congrFun (congrFun N_jac_mul_M_jac k) i
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [D_amb_z_A, mul_comm]

lemma D_z_s_A (i : Fin 6) : D_z i s_A = if (0 : Fin 6) = i then 1 else 0 := D_z_z_A i 0
lemma D_z_lam_A (i : Fin 6) : D_z i lam_A = if (1 : Fin 6) = i then 1 else 0 := D_z_z_A i 1
lemma D_z_b_A (i : Fin 6) : D_z i b_A = if (2 : Fin 6) = i then 1 else 0 := D_z_z_A i 2
lemma D_z_c_A (i : Fin 6) : D_z i c_A = if (3 : Fin 6) = i then 1 else 0 := D_z_z_A i 3
lemma D_z_d_A (i : Fin 6) : D_z i d_A = if (4 : Fin 6) = i then 1 else 0 := D_z_z_A i 4
lemma D_z_v_A (i : Fin 6) : D_z i v_A = if (5 : Fin 6) = i then 1 else 0 := D_z_z_A i 5

private lemma D_z_mixed_aux (j i k : Fin 6) :
    D_z k (M_jac j i) =
      match j.val with
      | 0 => if (i = 0 ∧ k = 5) ∨ (i = 5 ∧ k = 0) then 1 else 0
      | 1 => if (i = 0 ∧ k = 5) ∨ (i = 5 ∧ k = 0) then -1 else 0
      | 2 => if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 1 else 0
      | 3 =>
          if (i = 0 ∧ k = 3) ∨ (i = 3 ∧ k = 0) then 1
          else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then v_A
          else if (i = 0 ∧ k = 5) ∨ (i = 5 ∧ k = 0) then lam_A
          else if (i = 1 ∧ k = 5) ∨ (i = 5 ∧ k = 1) then s_A
          else 0
      | 4 =>
          if (i = 0 ∧ k = 3) ∨ (i = 3 ∧ k = 0) then 1
          else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then -v_A
          else if (i = 0 ∧ k = 5) ∨ (i = 5 ∧ k = 0) then -lam_A
          else if (i = 1 ∧ k = 5) ∨ (i = 5 ∧ k = 1) then -s_A
          else 0
      | _ => if (i = 0 ∧ k = 4) ∨ (i = 4 ∧ k = 0) then 1 else 0 := by
  have h0 (a : Fin 6) : D_z a (0 : AmbientField) = 0 := map_zero _
  have h1 (a : Fin 6) : D_z a (1 : AmbientField) = 0 := Derivation.map_one_eq_zero _
  fin_cases j <;> fin_cases i <;>
    (dsimp [M_jac, mJac6];
     simp only [map_add, map_sub, map_neg, Derivation.leibniz,
       smul_eq_mul, h0, h1, D_z_s_A, D_z_lam_A, D_z_b_A, D_z_c_A, D_z_d_A, D_z_v_A,
       zero_add, zero_sub]) <;>
    (fin_cases k <;> dsimp <;>
      simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, neg_zero])

lemma D_z_mixed (i j k : Fin 6) : D_z k (M_jac j i) = D_z i (M_jac j k) := by
  rw [D_z_mixed_aux j i k, D_z_mixed_aux j k i]
  fin_cases j <;> simp only [and_comm, or_comm]

lemma D_z_const (i : Fin 6) (c : ℂ) : D_z i (toAmb (C c)) = 0 := by
  rw [D_z_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [D_amb_const, mul_zero]

lemma D_z_succ_eval5 (j : Fin 4) (p : Poly5) :
    D_z (⟨j.val + 1, by omega⟩ : Fin 6) (eval5_amb p) = eval5_amb (pderiv j.castSucc p) := by
  have hc := HoldoutConstruction.derivation_eval₂_chain (D_z ⟨j.val + 1, by omega⟩)
    (toAmb.comp MvPolynomial.C) coord5_A (fun c => D_z_const _ c) p
  change D_z _ (eval5_amb p) = ∑ i : Fin 5, eval5_amb (pderiv i p) * D_z _ (coord5_A i) at hc
  rw [hc, Fin.sum_univ_five]
  have hv0 : D_z (⟨j.val + 1, by omega⟩ : Fin 6) (v_A ^ 2) = 0 := by
    rw [Derivation.leibniz_pow, D_z_v_A]
    have hne : (5 : Fin 6) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  have c0 : coord5_A 0 = lam_A := rfl
  have c1 : coord5_A 1 = b_A := rfl
  have c2 : coord5_A 2 = c_A := rfl
  have c3 : coord5_A 3 = d_A := rfl
  have c4 : coord5_A 4 = v_A ^ 2 := rfl
  rw [c0, c1, c2, c3, c4, hv0, D_z_lam_A, D_z_b_A, D_z_c_A, D_z_d_A]
  fin_cases j <;>
    (dsimp; simp only [mul_one, mul_zero, add_zero, zero_add])

lemma D_z_5_eval5 (p : Poly5) : D_z 5 (eval5_amb p) = 2 * v_A * eval5_amb (pderiv 4 p) := by
  have hc := HoldoutConstruction.derivation_eval₂_chain (D_z 5)
    (toAmb.comp MvPolynomial.C) coord5_A (fun c => D_z_const 5 c) p
  change D_z 5 (eval5_amb p) = ∑ i : Fin 5, eval5_amb (pderiv i p) * D_z 5 (coord5_A i) at hc
  rw [hc, Fin.sum_univ_five]
  have hv5 : D_z 5 (v_A ^ 2) = 2 * v_A := by
    rw [Derivation.leibniz_pow, D_z_v_A]
    simp [nsmul_eq_mul]
  have c0 : coord5_A 0 = lam_A := rfl
  have c1 : coord5_A 1 = b_A := rfl
  have c2 : coord5_A 2 = c_A := rfl
  have c3 : coord5_A 3 = d_A := rfl
  have c4 : coord5_A 4 = v_A ^ 2 := rfl
  rw [c0, c1, c2, c3, c4, hv5, D_z_lam_A, D_z_b_A, D_z_c_A, D_z_d_A]
  dsimp
  simp only [mul_zero, zero_add]
  ring

end AmbientPiola

section ClearingAndAssembly

/-- Common homogeneous degree-3 denominator `B_den = (X0 + X1)^2 (X0 - X1)` clearing
all five quotient coordinates `(λ, b, c, d, u)`. -/
def B_den : Poly6 := X0p1 ^ 2 * X0m1

/-- Homogeneous degree-3 numerators `G_i` satisfying `G_i / B_den = coord5_A i`. -/
def G_num (i : Fin 5) : Poly6 :=
  match i.val with
  | 0 => X0p1 ^ 2 * (X 3 - X 4)
  | 1 => 2 * X 2 * X0p1 * X0m1
  | 2 => (X 3 + X 4) * X0p1 * X0m1
  | 3 => 2 * X 5 * X0p1 * X0m1
  | _ => X0m1 ^ 3

lemma toAmb_B_den_ne : toAmb B_den ≠ 0 := by
  rw [B_den, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero 2 toAmb_X0p1_ne) toAmb_X0m1_ne

lemma toAmb_G_num_div (i : Fin 5) : toAmb (G_num i) / toAmb B_den = coord5_A i := by
  have h1 := toAmb_X0p1_ne; have h2 := toAmb_X0m1_ne
  fin_cases i <;>
    (dsimp [G_num, B_den, coord5_A];
     simp only [lam_A, b_A, c_A, d_A, v_A, map_mul, map_pow, map_ofNat];
     generalize toAmb X0p1 = xp at h1 ⊢; generalize toAmb X0m1 = xm at h2 ⊢;
     field)

private lemma chartEval_X0p1 : chartEval X0p1 = 2 := by
  simp only [X0p1, map_add, chartEval_X, chartMap]
  generalize vU = v; ring

private lemma chartEval_X0m1 : chartEval X0m1 = 2 * vU := by
  simp only [X0m1, map_sub, chartEval_X, chartMap]
  generalize vU = v; ring

private lemma chartEval_B_den : chartEval B_den = 8 * vU := by
  rw [B_den, map_mul, map_pow, chartEval_X0p1, chartEval_X0m1]
  generalize vU = v; ring

private lemma chartEval_G_num (i : Fin 5) :
    chartEval (G_num i) = (8 * vU) * squareU (X i) := by
  fin_cases i
  · simp only [G_num, map_mul, map_pow, map_sub, chartEval_X0p1, chartEval_X, chartMap,
      squareU_X, squareUMap]
    generalize vLam = l; generalize vC = c; generalize vU = v; ring
  · simp only [G_num, map_mul, map_ofNat, chartEval_X0p1, chartEval_X0m1, chartEval_X, chartMap,
      squareU_X, squareUMap]
    generalize vB = b; generalize vU = v; ring
  · simp only [G_num, map_mul, map_add, chartEval_X0p1, chartEval_X0m1, chartEval_X, chartMap,
      squareU_X, squareUMap]
    generalize vLam = l; generalize vC = c; generalize vU = v; ring
  · simp only [G_num, map_mul, map_ofNat, chartEval_X0p1, chartEval_X0m1, chartEval_X, chartMap,
      squareU_X, squareUMap]
    generalize vD = d; generalize vU = v; ring
  · simp only [G_num, map_pow, chartEval_X0m1, squareU_X, squareUMap]
    generalize vU = v; ring

private def iPt5 : Fin 5 → ℂ
  | 4 => Complex.I
  | _ => 0

private def m1Pt5 : Fin 5 → ℂ
  | 4 => -1
  | _ => 0

private lemma not_dvd_8v : ¬ squareU f_diag ∣ 8 * vU := by
  rintro ⟨q, hq⟩
  have hsq : MvPolynomial.eval iPt5 (squareU f_diag) = 0 := by
    have hcomp : (MvPolynomial.eval iPt5).comp squareU = MvPolynomial.eval m1Pt5 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i
        fin_cases i <;>
          simp [squareU_X, squareUMap, vLam, vB, vC, vD, vU, iPt5, m1Pt5, Complex.I_sq]
    have h1 := DFunLike.congr_fun hcomp f_diag
    change MvPolynomial.eval iPt5 (squareU f_diag) = MvPolynomial.eval m1Pt5 f_diag at h1
    rw [h1]
    exact eval_smoothChartPt_f_diag
  have hev := congrArg (MvPolynomial.eval iPt5) hq
  rw [map_mul, map_mul, hsq, zero_mul, map_ofNat, eval_X] at hev
  change (8 : ℂ) * Complex.I = 0 at hev
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero hev

private def pt10I : Fin 6 → ℂ
  | 0 => 1
  | 2 => Complex.I
  | _ => 0

private lemma eval_pt10I_F : MvPolynomial.eval pt10I HodgeSubmission.F = 0 := by
  have hi6 : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]; norm_num
  have h0 : pt10I 0 = 1 := rfl; have h1 : pt10I 1 = 0 := rfl
  have h2 : pt10I 2 = Complex.I := rfl; have h3 : pt10I 3 = 0 := rfl
  have h4 : pt10I 4 = 0 := rfl; have h5 : pt10I 5 = 0 := rfl
  simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat, eval_X, eval_C,
    h0, h1, h2, h3, h4, h5, zero_mul, mul_zero,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 6 ≠ 0), one_pow, hi6]
  norm_num

private lemma F_not_dvd_X0p1 : ¬ HodgeSubmission.F ∣ X0p1 := by
  rintro ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval pt10I) hq
  rw [map_mul, eval_pt10I_F, zero_mul] at hev
  simp [X0p1, pt10I] at hev

private lemma F_not_dvd_X0m1 : ¬ HodgeSubmission.F ∣ X0m1 := by
  rintro ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval pt10I) hq
  rw [map_mul, eval_pt10I_F, zero_mul] at hev
  simp [X0m1, pt10I] at hev

private lemma F_not_dvd_cleared (p : Poly5) (L : ℕ) (hp : p.totalDegree ≤ L)
    (hnd : ¬ f_diag ∣ p) :
    ¬ HodgeSubmission.F ∣ CommonDenominatorSubstitution.cleared p B_den G_num L := by
  apply CommonDenominatorSubstitution.not_dvd_cleared p B_den G_num L hp
    chartEval (8 * vU) (fun i => squareU (X i)) chartEval_B_den chartEval_G_num
    HodgeSubmission.F (squareU f_diag) squareU_f_diag_prime
    (by rw [chartEval_F]) not_dvd_8v
  have hev : MvPolynomial.eval₂ (chartEval.comp MvPolynomial.C) (fun i => squareU (X i)) p =
      squareU p := by
    have hcomp : MvPolynomial.eval₂Hom (chartEval.comp MvPolynomial.C) (fun i => squareU (X i)) =
        squareU := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    exact DFunLike.congr_fun hcomp p
  rw [hev]
  exact not_dvd_squareU_of_not_dvd hnd

private lemma toAmb_cleared_eq (p : Poly5) (L : ℕ) (hp : p.totalDegree ≤ L) :
    toAmb (CommonDenominatorSubstitution.cleared p B_den G_num L) =
      (toAmb B_den) ^ L * eval5_amb p := by
  rw [CommonDenominatorSubstitution.map_cleared_fraction p B_den G_num L hp toAmb toAmb_B_den_ne]
  congr 1
  have hcomp : MvPolynomial.eval₂Hom (toAmb.comp MvPolynomial.C)
      (fun i => toAmb (G_num i) / toAmb B_den) = eval5_amb := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [eval5_amb]
    · intro i; simp [eval5_amb, toAmb_G_num_div]
  exact DFunLike.congr_fun hcomp p

/-- Complete reflection-chart descent theorem: any 4-variable relative primitive
`(D, C, Q)` solving `IsRelativePrimitive P_diag D C Q` yields a verified complex
certificate `HasCertificate HodgeSubmission.F 1 B2`. -/
theorem certificate_of_relative_primitive {D : Poly5} {C : Fin 4 → Poly5} {Q : Poly5}
    (hrel : IsRelativePrimitive P_diag D C Q) :
    HasCertificate HodgeSubmission.F 1 B2 := by
  obtain ⟨hD_nd, hrel_eq⟩ := hrel
  let Dq : Poly5 := qDen D
  let M : Fin 5 → Poly5 := qVec P_diag D C
  have hE1 : HodgeTestbed.directional f_diag M = P_diag * Dq := quotient_E1 P_diag D C
  have hE2 : HodgeTestbed.divergenceNumerator Dq M = f_diag * Q := by
    rw [quotient_E2 P_diag D C, hrel_eq]
  have hDq_nd : ¬ f_diag ∣ Dq := quotient_legal hD_nd
  let LQ : ℕ := Q.totalDegree
  let LM : ℕ := Finset.univ.sup (fun i : Fin 5 => (M i).totalDegree)
  let L : ℕ := max (max Dq.totalDegree LM) (LQ + 2)
  have hLDq : Dq.totalDegree ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hLM (i : Fin 5) : (M i).totalDegree ≤ L :=
    le_trans (Finset.le_sup (f := fun j : Fin 5 => (M j).totalDegree) (Finset.mem_univ i))
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hLQ : Q.totalDegree ≤ LQ := le_refl _
  have hL_ge : LQ + 2 ≤ L := le_max_right _ _
  let Dc : Poly6 := CommonDenominatorSubstitution.cleared Dq B_den G_num L
  let Mc : Fin 5 → Poly6 := fun i => CommonDenominatorSubstitution.cleared (M i) B_den G_num L
  let Qc : Poly6 := CommonDenominatorSubstitution.cleared Q B_den G_num LQ
  let D6 : Poly6 := 4 * X0p1 * X0m1 ^ 2 * Dc
  let N6 : Fin 6 → Poly6 := fun j => match j.val with
    | 0 => X0p1 ^ 3 * X0m1 * Mc 4
    | 1 => -(X0p1 ^ 3 * X0m1 * Mc 4)
    | 2 => 2 * X0p1 ^ 2 * X0m1 ^ 2 * Mc 1
    | 3 => X0p1 ^ 3 * (X 3 - X 4) * Mc 4 + 2 * X0p1 * X0m1 ^ 3 * Mc 0 +
        2 * X0p1 ^ 2 * X0m1 ^ 2 * Mc 2
    | 4 => -(X0p1 ^ 3 * (X 3 - X 4) * Mc 4) - 2 * X0p1 * X0m1 ^ 3 * Mc 0 +
        2 * X0p1 ^ 2 * X0m1 ^ 2 * Mc 2
    | _ => 2 * X0p1 ^ 2 * X0m1 ^ 2 * Mc 3
  let Q6 : Poly6 :=
    1024 * X0p1 ^ (4 * L - 2 * LQ - 4) * X0m1 ^ (2 * L - LQ + 4) * Qc
  have hF_nd_D6 : ¬ HodgeSubmission.F ∣ D6 := by
    intro hd
    have h4 : ¬ HodgeSubmission.F ∣ (4 : Poly6) := by
      intro h4d
      have hu : IsUnit (4 : Poly6) := by
        rw [show (4 : Poly6) = MvPolynomial.C (4 : ℂ) from (map_ofNat MvPolynomial.C 4).symm]
        exact (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℂ) ≠ 0)).map MvPolynomial.C
      exact F_prime.not_isUnit (isUnit_of_dvd_unit h4d hu)
    rcases F_prime.dvd_or_dvd hd with h1 | hDc
    · rcases F_prime.dvd_or_dvd h1 with h2 | hXm2
      · rcases F_prime.dvd_or_dvd h2 with h4d | hXp
        · exact h4 h4d
        · exact F_not_dvd_X0p1 hXp
      · exact F_not_dvd_X0m1 (F_prime.dvd_of_dvd_pow hXm2)
    · exact F_not_dvd_cleared Dq L hLDq hDq_nd hDc
  have hD6_legal : IsRelPrime HodgeSubmission.F D6 :=
    F_prime.irreducible.isRelPrime_iff_not_dvd.mpr hF_nd_D6
  have hD6_ne : toAmb D6 ≠ 0 := by
    intro hz
    have h0 : D6 = 0 := IsFractionRing.injective Poly6 AmbientField (by simpa [toAmb] using hz)
    exact hF_nd_D6 (h0 ▸ dvd_zero _)
  have hDc_eval : toAmb Dc = (toAmb B_den) ^ L * eval5_amb Dq := toAmb_cleared_eq Dq L hLDq
  have hMc_eval (i : Fin 5) : toAmb (Mc i) = (toAmb B_den) ^ L * eval5_amb (M i) :=
    toAmb_cleared_eq (M i) L (hLM i)
  have hQc_eval : toAmb Qc = (toAmb B_den) ^ LQ * eval5_amb Q := toAmb_cleared_eq Q LQ hLQ
  have hDq_amb_ne : eval5_amb Dq ≠ 0 := by
    intro hz
    apply hD6_ne
    simp only [D6, map_mul, map_pow, hDc_eval, hz, mul_zero]
  let w : Fin 6 → AmbientField := fun i => match i.val with
    | 0 => 0
    | 1 => 4 * s_A ^ 5 * v_A * (eval5_amb (M 0) / eval5_amb Dq)
    | 2 => 4 * s_A ^ 5 * v_A * (eval5_amb (M 1) / eval5_amb Dq)
    | 3 => 4 * s_A ^ 5 * v_A * (eval5_amb (M 2) / eval5_amb Dq)
    | 4 => 4 * s_A ^ 5 * v_A * (eval5_amb (M 3) / eval5_amb Dq)
    | _ => 2 * s_A ^ 5 * (eval5_amb (M 4) / eval5_amb Dq)
  let W : Fin 6 → AmbientField := fun j => ∑ i : Fin 6, (w i / M_jac.det) * M_jac j i
  have hW_eq (j : Fin 6) : W j = toAmb (N6 j) / toAmb D6 := by
    have h1 := toAmb_X0p1_ne; have h2 := toAmb_X0m1_ne
    have hBL := pow_ne_zero L toAmb_B_den_ne
    fin_cases j <;>
      (dsimp only [W];
       rw [Fin.sum_univ_six, M_jac_det];
       dsimp [N6, D6, w, M_jac, mJac6];
       simp only [map_add, map_sub, map_neg, map_mul,
         map_pow, map_ofNat, hDc_eval, hMc_eval, s_A, lam_A, b_A, c_A, d_A, v_A,
         zero_div, zero_mul, mul_zero, add_zero, zero_add];
       generalize toAmb X0p1 = xp at h1 ⊢; generalize toAmb X0m1 = xm at h2 ⊢;
       generalize (toAmb B_den) ^ L = bl at hBL ⊢; generalize eval5_amb Dq = edq at hDq_amb_ne ⊢;
       generalize eval5_amb (M 0) = m0; generalize eval5_amb (M 1) = m1;
       generalize eval5_amb (M 2) = m2; generalize eval5_amb (M 3) = m3;
       generalize eval5_amb (M 4) = m4; generalize toAmb (X 3) = y0; generalize toAmb (X 4) = y1;
       field)
  have hdir_W : ∑ j : Fin 6, W j * D_amb j (toAmb HodgeSubmission.F) = toAmb B2 := by
    have hcol : ∑ j : Fin 6, W j * D_amb j (toAmb HodgeSubmission.F) =
        ∑ i : Fin 6, (w i / M_jac.det) * D_z i (toAmb HodgeSubmission.F) := by
      simp_rw [W, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← HoldoutConstruction.column_directional D_z D_amb M_jac N_jac
        N_jac_mul_M_jac D_amb_eq_sum_D_z i (toAmb HodgeSubmission.F)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hcol, Fin.sum_univ_six, M_jac_det, toAmb_F, toAmb_B2]
    have hs6 (i : Fin 6) (hi : i ≠ 0) :
        D_z i (s_A ^ 6 * eval5_amb f_diag) = s_A ^ 6 * D_z i (eval5_amb f_diag) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      have hsi : D_z i s_A = 0 := by simpa [hi.symm] using D_z_s_A i
      rw [hsi]; simp
    rw [hs6 1 (by decide), hs6 2 (by decide), hs6 3 (by decide), hs6 4 (by decide),
      hs6 5 (by decide)]
    have h1 := D_z_succ_eval5 0 f_diag
    have h2 := D_z_succ_eval5 1 f_diag
    have h3 := D_z_succ_eval5 2 f_diag
    have h4 := D_z_succ_eval5 3 f_diag
    have h5 := D_z_5_eval5 f_diag
    change D_z 1 (eval5_amb f_diag) = eval5_amb (pderiv 0 f_diag) at h1
    change D_z 2 (eval5_amb f_diag) = eval5_amb (pderiv 1 f_diag) at h2
    change D_z 3 (eval5_amb f_diag) = eval5_amb (pderiv 2 f_diag) at h3
    change D_z 4 (eval5_amb f_diag) = eval5_amb (pderiv 3 f_diag) at h4
    rw [h1, h2, h3, h4, h5]
    have hE1_amb := congrArg eval5_amb hE1
    simp only [HodgeTestbed.directional, Fin.sum_univ_five, map_add, map_mul] at hE1_amb
    have hs := s_A_ne; have hv := v_A_ne
    dsimp [w]
    simp only [zero_div, zero_mul, zero_add]
    generalize s_A = s at hs ⊢; generalize v_A = v at hv ⊢
    generalize eval5_amb Dq = edq at hDq_amb_ne hE1_amb ⊢
    generalize eval5_amb P_diag = eP at hE1_amb ⊢
    generalize eval5_amb (M 0) = m0 at hE1_amb ⊢; generalize eval5_amb (M 1) = m1 at hE1_amb ⊢
    generalize eval5_amb (M 2) = m2 at hE1_amb ⊢; generalize eval5_amb (M 3) = m3 at hE1_amb ⊢
    generalize eval5_amb (M 4) = m4 at hE1_amb ⊢
    generalize eval5_amb (pderiv 0 f_diag) = f0 at hE1_amb ⊢
    generalize eval5_amb (pderiv 1 f_diag) = f1 at hE1_amb ⊢
    generalize eval5_amb (pderiv 2 f_diag) = f2 at hE1_amb ⊢
    generalize eval5_amb (pderiv 3 f_diag) = f3 at hE1_amb ⊢
    generalize eval5_amb (pderiv 4 f_diag) = f4 at hE1_amb ⊢
    field_simp [hs, hv, hDq_amb_ne]
    linear_combination 4 * hE1_amb
  have hnormal : HodgeTestbed.directional HodgeSubmission.F N6 = B2 * D6 := by
    apply IsFractionRing.injective Poly6 AmbientField
    change toAmb (HodgeTestbed.directional HodgeSubmission.F N6) = toAmb (B2 * D6)
    have h1 : toAmb (HodgeTestbed.directional HodgeSubmission.F N6) =
        toAmb D6 * ∑ j : Fin 6, W j * D_amb j (toAmb HodgeSubmission.F) := by
      simp only [HodgeTestbed.directional, map_sum, map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hW_eq j, D_amb_toAmb]
      field_simp [hD6_ne]
    rw [h1, hdir_W, map_mul toAmb B2 D6, mul_comm]
  have hdiv_W : HoldoutConstruction.fieldDivergence D_amb W =
      eval5_amb (f_diag * Q) / (eval5_amb Dq) ^ 2 := by
    have hpiola := HoldoutConstruction.piola_divergence D_z D_amb M_jac N_jac
      M_jac_mul_N_jac N_jac_mul_M_jac M_jac_det_ne D_amb_eq_sum_D_z D_z_mixed w
    change HoldoutConstruction.fieldDivergence D_amb W =
      HoldoutConstruction.fieldDivergence D_z w / M_jac.det at hpiola
    rw [hpiola, HoldoutConstruction.fieldDivergence, Fin.sum_univ_six, M_jac_det]
    have hconst4 (i : Fin 6) : D_z i (4 : AmbientField) = 0 := by
      rw [show (4 : AmbientField) = 1 + 1 + 1 + 1 by norm_num]
      simp only [map_add, Derivation.map_one_eq_zero, add_zero]
    have hconst2 (i : Fin 6) : D_z i (2 : AmbientField) = 0 := by
      rw [show (2 : AmbientField) = 1 + 1 by norm_num]
      simp only [map_add, Derivation.map_one_eq_zero, add_zero]
    have hdz_j (j : Fin 4) :
        D_z (⟨j.val + 1, by omega⟩ : Fin 6) (4 * s_A ^ 5 * v_A * (eval5_amb (M j.castSucc) / eval5_amb Dq)) =
          4 * s_A ^ 5 * v_A *
            (eval5_amb (pderiv j.castSucc (M j.castSucc)) * eval5_amb Dq -
              eval5_amb (M j.castSucc) * eval5_amb (pderiv j.castSucc Dq)) / (eval5_amb Dq) ^ 2 := by
      have hsi : D_z (⟨j.val + 1, by omega⟩ : Fin 6) s_A = 0 := by
        have hne : (0 : Fin 6) ≠ ⟨j.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simpa [hne] using D_z_s_A ⟨j.val + 1, by omega⟩
      have hvi : D_z (⟨j.val + 1, by omega⟩ : Fin 6) v_A = 0 := by
        have hne : (5 : Fin 6) ≠ ⟨j.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simpa [hne] using D_z_v_A ⟨j.val + 1, by omega⟩
      have hpre : D_z (⟨j.val + 1, by omega⟩ : Fin 6) (4 * s_A ^ 5 * v_A) = 0 := by
        rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hconst4, hsi, hvi]
        simp
      rw [Derivation.leibniz, hpre, Derivation.leibniz_div, D_z_succ_eval5, D_z_succ_eval5]
      simp only [smul_eq_mul, mul_zero]
      field_simp [hDq_amb_ne]; ring
    have hdz_5 :
        D_z 5 (2 * s_A ^ 5 * (eval5_amb (M 4) / eval5_amb Dq)) =
          4 * s_A ^ 5 * v_A *
            (eval5_amb (pderiv 4 (M 4)) * eval5_amb Dq -
              eval5_amb (M 4) * eval5_amb (pderiv 4 Dq)) / (eval5_amb Dq) ^ 2 := by
      have hs5 : D_z 5 s_A = 0 := by simpa using D_z_s_A 5
      have hpre : D_z 5 (2 * s_A ^ 5) = 0 := by
        rw [Derivation.leibniz, Derivation.leibniz_pow, hconst2, hs5]; simp
      rw [Derivation.leibniz, hpre, Derivation.leibniz_div, D_z_5_eval5, D_z_5_eval5]
      simp only [smul_eq_mul, mul_zero]
      field_simp [hDq_amb_ne]; ring
    have h0' : D_z 0 (w 0) = 0 := map_zero _
    have h1' := hdz_j 0; have h2' := hdz_j 1; have h3' := hdz_j 2; have h4' := hdz_j 3
    change D_z 1 (w 1) = 4 * s_A ^ 5 * v_A *
      (eval5_amb (pderiv 0 (M 0)) * eval5_amb Dq -
        eval5_amb (M 0) * eval5_amb (pderiv 0 Dq)) / (eval5_amb Dq) ^ 2 at h1'
    change D_z 2 (w 2) = 4 * s_A ^ 5 * v_A *
      (eval5_amb (pderiv 1 (M 1)) * eval5_amb Dq -
        eval5_amb (M 1) * eval5_amb (pderiv 1 Dq)) / (eval5_amb Dq) ^ 2 at h2'
    change D_z 3 (w 3) = 4 * s_A ^ 5 * v_A *
      (eval5_amb (pderiv 2 (M 2)) * eval5_amb Dq -
        eval5_amb (M 2) * eval5_amb (pderiv 2 Dq)) / (eval5_amb Dq) ^ 2 at h3'
    change D_z 4 (w 4) = 4 * s_A ^ 5 * v_A *
      (eval5_amb (pderiv 3 (M 3)) * eval5_amb Dq -
        eval5_amb (M 3) * eval5_amb (pderiv 3 Dq)) / (eval5_amb Dq) ^ 2 at h4'
    change D_z 5 (w 5) = _ at hdz_5
    rw [h0', h1', h2', h3', h4', hdz_5, map_mul]
    have hE2_amb := congrArg eval5_amb hE2
    simp only [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence,
      HodgeTestbed.directional, Fin.sum_univ_five, map_sub, map_add, map_mul] at hE2_amb
    have hs := s_A_ne; have hv := v_A_ne
    generalize s_A = s at hs ⊢; generalize v_A = v at hv ⊢
    generalize eval5_amb Dq = edq at hDq_amb_ne hE2_amb ⊢
    generalize eval5_amb f_diag = ef at hE2_amb ⊢; generalize eval5_amb Q = eQ at hE2_amb ⊢
    generalize eval5_amb (M 0) = m0 at hE2_amb ⊢; generalize eval5_amb (M 1) = m1 at hE2_amb ⊢
    generalize eval5_amb (M 2) = m2 at hE2_amb ⊢; generalize eval5_amb (M 3) = m3 at hE2_amb ⊢
    generalize eval5_amb (M 4) = m4 at hE2_amb ⊢
    generalize eval5_amb (pderiv 0 (M 0)) = dm0 at hE2_amb ⊢
    generalize eval5_amb (pderiv 1 (M 1)) = dm1 at hE2_amb ⊢
    generalize eval5_amb (pderiv 2 (M 2)) = dm2 at hE2_amb ⊢
    generalize eval5_amb (pderiv 3 (M 3)) = dm3 at hE2_amb ⊢
    generalize eval5_amb (pderiv 4 (M 4)) = dm4 at hE2_amb ⊢
    generalize eval5_amb (pderiv 0 Dq) = dd0 at hE2_amb ⊢
    generalize eval5_amb (pderiv 1 Dq) = dd1 at hE2_amb ⊢
    generalize eval5_amb (pderiv 2 Dq) = dd2 at hE2_amb ⊢
    generalize eval5_amb (pderiv 3 Dq) = dd3 at hE2_amb ⊢
    generalize eval5_amb (pderiv 4 Dq) = dd4 at hE2_amb ⊢
    field_simp [hs, hv, hDq_amb_ne]
    linear_combination 4 * s ^ 5 * v * hE2_amb
  have hdiv_poly : HodgeTestbed.divergenceNumerator D6 N6 = HodgeSubmission.F * Q6 := by
    apply IsFractionRing.injective Poly6 AmbientField
    change toAmb (HodgeTestbed.divergenceNumerator D6 N6) = toAmb (HodgeSubmission.F * Q6)
    have hquot : HoldoutConstruction.fieldDivergence D_amb W =
        toAmb (HodgeTestbed.divergenceNumerator D6 N6) / (toAmb D6) ^ 2 := by
      unfold HoldoutConstruction.fieldDivergence
      simp_rw [hW_eq, Derivation.leibniz_div, D_amb_toAmb, smul_eq_mul]
      simp only [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence,
        HodgeTestbed.directional, map_sub, map_mul, map_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hD6_ne]
    have heq : toAmb (HodgeTestbed.divergenceNumerator D6 N6) =
        (toAmb D6) ^ 2 * (eval5_amb (f_diag * Q) / (eval5_amb Dq) ^ 2) := by
      rw [← hdiv_W, hquot]
      field_simp [hD6_ne]
    rw [heq, map_mul toAmb HodgeSubmission.F Q6, map_mul eval5_amb f_diag Q, toAmb_F]
    simp only [D6, Q6, map_mul, map_pow, map_ofNat, hDc_eval, hQc_eval, B_den, s_A]
    have h1 := toAmb_X0p1_ne; have h2 := toAmb_X0m1_ne
    have hpow_p : toAmb X0p1 ^ (4 * L - 2 * LQ - 4) * toAmb X0p1 ^ (2 * LQ + 4) =
        toAmb X0p1 ^ (4 * L) := by
      rw [← pow_add]; congr 1; omega
    have hpow_m : toAmb X0m1 ^ (2 * L - LQ + 4) * toAmb X0m1 ^ LQ =
        toAmb X0m1 ^ (2 * L + 4) := by
      rw [← pow_add]; congr 1; omega
    have hgoal_p : ((toAmb X0p1 ^ 2 * toAmb X0m1) ^ L) ^ 2 =
        toAmb X0p1 ^ (4 * L) * toAmb X0m1 ^ (2 * L) := by
      rw [← pow_mul, mul_pow, ← pow_mul, show 2 * (L * 2) = 4 * L by omega,
        show L * 2 = 2 * L by omega]
    have hgoal_q : (toAmb X0p1 ^ 2 * toAmb X0m1) ^ LQ =
        toAmb X0p1 ^ (2 * LQ) * toAmb X0m1 ^ LQ := by
      rw [mul_pow, ← pow_mul]
    rw [hgoal_q]
    field_simp [h1, h2, hDq_amb_ne]
    have hp2 : toAmb X0p1 ^ 4 * toAmb X0p1 ^ (4 * L - 2 * LQ - 4) * toAmb X0p1 ^ (2 * LQ) =
        toAmb X0p1 ^ (4 * L) := by
      calc
        toAmb X0p1 ^ 4 * toAmb X0p1 ^ (4 * L - 2 * LQ - 4) * toAmb X0p1 ^ (2 * LQ)
            = toAmb X0p1 ^ (4 * L - 2 * LQ - 4) * toAmb X0p1 ^ (2 * LQ + 4) := by
              rw [show 2 * LQ + 4 = 4 + 2 * LQ by omega, pow_add]; ring
        _ = toAmb X0p1 ^ (4 * L) := hpow_p
    have hm1 : toAmb X0m1 ^ 4 * toAmb X0m1 ^ (2 * L) = toAmb X0m1 ^ (2 * L + 4) := by
      rw [← pow_add, add_comm 4 (2 * L)]
    rw [hgoal_p]
    generalize eval5_amb f_diag = ef; generalize eval5_amb Q = eQ
    calc
      4 ^ 2 * toAmb X0m1 ^ 4 * (toAmb X0p1 ^ (4 * L) * toAmb X0m1 ^ (2 * L)) * ef * eQ * 2 ^ 6
          = 1024 * toAmb X0p1 ^ (4 * L) * (toAmb X0m1 ^ 4 * toAmb X0m1 ^ (2 * L)) * ef * eQ := by
            ring
      _ = 1024 * (toAmb X0p1 ^ 4 * toAmb X0p1 ^ (4 * L - 2 * LQ - 4) * toAmb X0p1 ^ (2 * LQ)) *
            (toAmb X0m1 ^ (2 * L - LQ + 4) * toAmb X0m1 ^ LQ) * ef * eQ := by
            rw [hp2, hm1, hpow_m]
      _ = toAmb X0p1 ^ 4 * ef * eQ * 1024 * toAmb X0p1 ^ (4 * L - 2 * LQ - 4) *
            toAmb X0m1 ^ (2 * L - LQ + 4) * toAmb X0p1 ^ (2 * LQ) * toAmb X0m1 ^ LQ := by
            ring
  exact HoldoutConstruction.hasCertificate_of_normalized
    HodgeSubmission.F B2 D6 N6 Q6
    F_isHomogeneous B2_isHomogeneous F_prime hD6_legal hnormal hdiv_poly 0 F_not_dvd_pderiv_zero

end ClearingAndAssembly

end DiagonalPermutation.ReflectionDescent
