import HodgeTarget
import Proposal.Symmetry
import HodgeComputer.Verify
import HodgeComputer.CoordinateChanges
import HodgeComputer.Constructions.HoldoutCover.HypersurfaceDomain
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# `σ01`-eigen-coordinate change and reflection-quotient cubic chart

This module proves (with zero `sorry`):

1. **Exact invertible linear `σ01`-eigen-coordinate change** `(U0, U1, U2, V0, V1, V2)`
   with `U0 = X0 + X1`, `U1 = X0 - X1`, `U2 = X2`, `V0 = Y0 + Y1`, `V1 = Y0 - Y1`,
   `V2 = Y2`:
   - `toEigen` / `fromEigen` form mutually inverse ring automorphisms of `Poly6`.
   - `toEigen` intertwines the transposition `σ01` with the paired sign involution
     `σ_eig : (U1, V1) ↦ (-U1, -V1)`, so `F_eig` and `B2_eig` are even in `(U1, V1)`
     jointly while `A_eig` is odd in `(U1, V1)` jointly.
   - `hasCertificate_of_eigen`: linear coordinate-change transport of `HasCertificate`.
2. **Reflection-quotient cubic chart `(λ, b, c, d, u)`** (`benediamond` C1,
   `kmehltretter82` C3):
   - Along `(X0, X1, X2, Y0, Y1, Y2) = (1 + v, 1 - v, b, c + λ v, c - λ v, d)` with
     `u = v^2`, `HodgeSubmission.F` pulls back to the weighted cubic
     `f_diag(λ, b, c, d, u) = ell * u^3 + B_coeff * u^2 + C_coeff * u + D_coeff`
     with `ell(λ) = 2 + (10/7) λ^2 + 2 λ^6`, and `B2` pulls back to
     `P_diag(λ, b, c, d, u) = p3 * u^3 + p2 * u^2 + p1 * u + p0`.
   - Monic Eisenstein irreducibility / primality of both `f_diag` and `squareU f_diag`,
     nondivisibility `¬ f_diag ∣ ∂_u f_diag` and `¬ f_diag ∣ 6 * ell^2` at the smooth
     chart point `(0, 0, 0, 0, -1)`, and divisibility descent along `squareU`.
-/

set_option autoImplicit false

noncomputable section

namespace DiagonalPermutation.EigenChart

open MvPolynomial HodgeComputer DiagonalPermutation.Symmetry
open scoped BigOperators

abbrev Poly5 := MvPolynomial (Fin 5) ℂ

section LinearEigenChange

private def toEigenMap : Fin 6 → Poly6
  | 0 => C (1 / 2 : ℂ) * (X 0 + X 1)
  | 1 => C (1 / 2 : ℂ) * (X 0 - X 1)
  | 2 => X 2
  | 3 => C (1 / 2 : ℂ) * (X 3 + X 4)
  | 4 => C (1 / 2 : ℂ) * (X 3 - X 4)
  | 5 => X 5

private def fromEigenMap : Fin 6 → Poly6
  | 0 => X 0 + X 1
  | 1 => X 0 - X 1
  | 2 => X 2
  | 3 => X 3 + X 4
  | 4 => X 3 - X 4
  | 5 => X 5

/-- Linear change from original coordinates `(X0, X1, X2, Y0, Y1, Y2)` to
`σ01`-eigen-coordinates `(U0, U1, U2, V0, V1, V2)` via `X0 = (U0+U1)/2`, etc. -/
def toEigen : Poly6 →+* Poly6 := MvPolynomial.eval₂Hom MvPolynomial.C toEigenMap

/-- Inverse linear change from `(U0, U1, U2, V0, V1, V2)` to `(X0, X1, X2, Y0, Y1, Y2)`
via `U0 = X0 + X1`, `U1 = X0 - X1`, etc. -/
def fromEigen : Poly6 →+* Poly6 := MvPolynomial.eval₂Hom MvPolynomial.C fromEigenMap

@[simp] lemma toEigen_C (c : ℂ) : toEigen (C c) = C c := by simp [toEigen]
@[simp] lemma fromEigen_C (c : ℂ) : fromEigen (C c) = C c := by simp [fromEigen]
@[simp] lemma toEigen_X (i : Fin 6) : toEigen (X i) = toEigenMap i := by simp [toEigen]
@[simp] lemma fromEigen_X (i : Fin 6) : fromEigen (X i) = fromEigenMap i := by simp [fromEigen]

private lemma half_mul_two : C (σ := Fin 6) (1 / 2 : ℂ) * (2 : Poly6) = 1 := by
  rw [show (2 : Poly6) = C (2 : ℂ) from (map_ofNat C 2).symm, ← map_mul]
  norm_num

private lemma half_add_sub {a b : Poly6} :
    C (1 / 2 : ℂ) * ((a + b) + (a - b)) = a := by
  have h := half_mul_two
  generalize (C (σ := Fin 6) (1 / 2 : ℂ)) = h2 at h ⊢
  linear_combination a * h

private lemma half_sub_sub {a b : Poly6} :
    C (1 / 2 : ℂ) * ((a + b) - (a - b)) = b := by
  have h := half_mul_two
  generalize (C (σ := Fin 6) (1 / 2 : ℂ)) = h2 at h ⊢
  linear_combination b * h

private lemma add_half_pair {a b : Poly6} :
    C (1 / 2 : ℂ) * (a + b) + C (1 / 2 : ℂ) * (a - b) = a := by
  have h := half_mul_two
  generalize (C (σ := Fin 6) (1 / 2 : ℂ)) = h2 at h ⊢
  linear_combination a * h

private lemma sub_half_pair {a b : Poly6} :
    C (1 / 2 : ℂ) * (a + b) - C (1 / 2 : ℂ) * (a - b) = b := by
  have h := half_mul_two
  generalize (C (σ := Fin 6) (1 / 2 : ℂ)) = h2 at h ⊢
  linear_combination b * h

theorem fromEigen_comp_toEigen : fromEigen.comp toEigen = RingHom.id Poly6 := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply, toEigen_X]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, toEigenMap, map_mul, map_add,
        fromEigen_C, fromEigen_X, fromEigenMap]
      exact half_add_sub
    · simp only [Fin.mk_one, Fin.isValue, toEigenMap, map_mul, map_sub,
        fromEigen_C, fromEigen_X, fromEigenMap]
      exact half_sub_sub
    · simp only [Fin.reduceFinMk, Fin.isValue, toEigenMap, fromEigen_X, fromEigenMap]
    · simp only [Fin.reduceFinMk, Fin.isValue, toEigenMap, map_mul, map_add,
        fromEigen_C, fromEigen_X, fromEigenMap]
      exact half_add_sub
    · simp only [Fin.reduceFinMk, Fin.isValue, toEigenMap, map_mul, map_sub,
        fromEigen_C, fromEigen_X, fromEigenMap]
      exact half_sub_sub
    · simp only [Fin.reduceFinMk, Fin.isValue, toEigenMap, fromEigen_X, fromEigenMap]

theorem toEigen_comp_fromEigen : toEigen.comp fromEigen = RingHom.id Poly6 := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply, fromEigen_X]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, fromEigenMap, map_add, toEigen_X, toEigenMap]
      exact add_half_pair
    · simp only [Fin.mk_one, Fin.isValue, fromEigenMap, map_sub, toEigen_X, toEigenMap]
      exact sub_half_pair
    · simp only [Fin.reduceFinMk, Fin.isValue, fromEigenMap, toEigen_X, toEigenMap]
    · simp only [Fin.reduceFinMk, Fin.isValue, fromEigenMap, map_add, toEigen_X, toEigenMap]
      exact add_half_pair
    · simp only [Fin.reduceFinMk, Fin.isValue, fromEigenMap, map_sub, toEigen_X, toEigenMap]
      exact sub_half_pair
    · simp only [Fin.reduceFinMk, Fin.isValue, fromEigenMap, toEigen_X, toEigenMap]

@[simp] theorem fromEigen_toEigen (p : Poly6) : fromEigen (toEigen p) = p :=
  DFunLike.congr_fun fromEigen_comp_toEigen p

@[simp] theorem toEigen_fromEigen (p : Poly6) : toEigen (fromEigen p) = p :=
  DFunLike.congr_fun toEigen_comp_fromEigen p

/-- Paired sign involution `(U0, U1, U2, V0, V1, V2) ↦ (U0, -U1, U2, V0, -V1, V2)`
representing `σ01` in eigen-coordinates. -/
def σ_eig : Fin 6 → ℂ
  | 1 => -1
  | 4 => -1
  | _ => 1

theorem σ_eig_sq : ∀ i : Fin 6, σ_eig i * σ_eig i = 1 := by
  intro i
  fin_cases i <;> simp [σ_eig]

private lemma σ_eig_0 : σ_eig 0 = 1 := rfl
private lemma σ_eig_1 : σ_eig 1 = -1 := rfl
private lemma σ_eig_2 : σ_eig 2 = 1 := rfl
private lemma σ_eig_3 : σ_eig 3 = 1 := rfl
private lemma σ_eig_4 : σ_eig 4 = -1 := rfl
private lemma σ_eig_5 : σ_eig 5 = 1 := rfl

private lemma toEigenMap_0 : toEigenMap 0 = C (1 / 2 : ℂ) * (X 0 + X 1) := rfl
private lemma toEigenMap_1 : toEigenMap 1 = C (1 / 2 : ℂ) * (X 0 - X 1) := rfl
private lemma toEigenMap_2 : toEigenMap 2 = X 2 := rfl
private lemma toEigenMap_3 : toEigenMap 3 = C (1 / 2 : ℂ) * (X 3 + X 4) := rfl
private lemma toEigenMap_4 : toEigenMap 4 = C (1 / 2 : ℂ) * (X 3 - X 4) := rfl
private lemma toEigenMap_5 : toEigenMap 5 = X 5 := rfl

theorem toEigen_rename_σ01 (p : Poly6) :
    toEigen (rename σ01 p) = signChange σ_eig (toEigen p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, toEigen_C, signChange_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    apply congrArg (HMul.hMul _)
    rw [rename_X, toEigen_X, toEigen_X]
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, σ01_0, toEigenMap_1, toEigenMap_0,
        map_mul, map_add, signChange_C, signChange_X, signChange_X, σ_eig_0, σ_eig_1,
        map_one, map_neg, map_one, one_mul, neg_one_mul, sub_eq_add_neg]
    · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, σ01_1, toEigenMap_0, toEigenMap_1,
        map_mul, map_sub, signChange_C, signChange_X, signChange_X, σ_eig_0, σ_eig_1,
        map_one, map_neg, map_one, one_mul, neg_one_mul, sub_neg_eq_add]
    · rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, σ01_2, toEigenMap_2,
        signChange_X, σ_eig_2, map_one, one_mul]
    · rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, σ01_3, toEigenMap_4, toEigenMap_3,
        map_mul, map_add, signChange_C, signChange_X, signChange_X, σ_eig_3, σ_eig_4,
        map_one, map_neg, map_one, one_mul, neg_one_mul, sub_eq_add_neg]
    · rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, σ01_4, toEigenMap_3, toEigenMap_4,
        map_mul, map_sub, signChange_C, signChange_X, signChange_X, σ_eig_3, σ_eig_4,
        map_one, map_neg, map_one, one_mul, neg_one_mul, sub_neg_eq_add]
    · rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, σ01_5, toEigenMap_5,
        signChange_X, σ_eig_5, map_one, one_mul]

/-- Sextic, odd target, and `(01)`-even target in `σ01`-eigen-coordinates. -/
def F_eig : Poly6 := toEigen HodgeSubmission.F
def A_eig : Poly6 := toEigen HodgeSubmission.A
def B2_eig : Poly6 := toEigen B2

theorem signChange_σ_eig_F : signChange σ_eig F_eig = F_eig := by
  rw [F_eig, ← toEigen_rename_σ01, rename_σ01_F]

theorem signChange_σ_eig_A : signChange σ_eig A_eig = -A_eig := by
  rw [A_eig, ← toEigen_rename_σ01, rename_σ01_A, map_neg]

theorem signChange_σ_eig_B2 : signChange σ_eig B2_eig = B2_eig := by
  rw [B2_eig, ← toEigen_rename_σ01, rename_σ01_B2]

/-- Pullback of a vector field from `(U0, U1, U2, V0, V1, V2)` to `(X0, X1, X2, Y0, Y1, Y2)`. -/
def pullEigenField (N : Fin 6 → Poly6) : Fin 6 → Poly6
  | 0 => C (1 / 2 : ℂ) * fromEigen (N 0 + N 1)
  | 1 => C (1 / 2 : ℂ) * fromEigen (N 0 - N 1)
  | 2 => fromEigen (N 2)
  | 3 => C (1 / 2 : ℂ) * fromEigen (N 3 + N 4)
  | 4 => C (1 / 2 : ℂ) * fromEigen (N 3 - N 4)
  | 5 => fromEigen (N 5)

private def eigenDeriv : Fin 6 → Derivation ℂ Poly6 Poly6
  | 0 => pderiv 0 + pderiv 1
  | 1 => pderiv 0 - pderiv 1
  | 2 => pderiv 2
  | 3 => pderiv 3 + pderiv 4
  | 4 => pderiv 3 - pderiv 4
  | 5 => pderiv 5

private lemma eigenDeriv_0 (p : Poly6) : eigenDeriv 0 p = pderiv 0 p + pderiv 1 p := rfl
private lemma eigenDeriv_1 (p : Poly6) : eigenDeriv 1 p = pderiv 0 p - pderiv 1 p := rfl
private lemma eigenDeriv_2 (p : Poly6) : eigenDeriv 2 p = pderiv 2 p := rfl
private lemma eigenDeriv_3 (p : Poly6) : eigenDeriv 3 p = pderiv 3 p + pderiv 4 p := rfl
private lemma eigenDeriv_4 (p : Poly6) : eigenDeriv 4 p = pderiv 3 p - pderiv 4 p := rfl
private lemma eigenDeriv_5 (p : Poly6) : eigenDeriv 5 p = pderiv 5 p := rfl

private lemma fin6_forall {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (i : Fin 6) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma pderiv_fromEigenMap (i j : Fin 6) :
    pderiv i (fromEigenMap j) = fromEigen (eigenDeriv i (X j)) := by
  revert j
  apply fin6_forall (i := i) <;>
    (apply fin6_forall <;>
      simp only [fromEigenMap, eigenDeriv_0, eigenDeriv_1, eigenDeriv_2,
        eigenDeriv_3, eigenDeriv_4, eigenDeriv_5, map_add, map_sub,
        pderiv_X, Pi.single_apply, Fin.reduceEq, ite_true, ite_false,
        map_zero, map_one, add_zero, zero_add, sub_zero, zero_sub, map_neg])

private lemma pderiv_fromEigen (i : Fin 6) (p : Poly6) :
    pderiv i (fromEigen p) = fromEigen (eigenDeriv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, fromEigen_X, pderiv_fromEigenMap,
      Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, fromEigen_X]

theorem directional_fromEigen (p : Poly6) (N : Fin 6 → Poly6) :
    HodgeTestbed.directional (fromEigen p) (pullEigenField N) =
      fromEigen (HodgeTestbed.directional p N) := by
  simp only [HodgeTestbed.directional, Fin.sum_univ_six, pullEigenField, pderiv_fromEigen,
    eigenDeriv_0, eigenDeriv_1, eigenDeriv_2, eigenDeriv_3, eigenDeriv_4, eigenDeriv_5,
    map_add, map_sub, map_mul]
  have h := half_mul_two
  generalize (C (σ := Fin 6) (1 / 2 : ℂ)) = h2 at h ⊢
  generalize fromEigen (pderiv 0 p) = d0; generalize fromEigen (pderiv 1 p) = d1
  generalize fromEigen (pderiv 2 p) = d2; generalize fromEigen (pderiv 3 p) = d3
  generalize fromEigen (pderiv 4 p) = d4; generalize fromEigen (pderiv 5 p) = d5
  generalize fromEigen (N 0) = n0; generalize fromEigen (N 1) = n1
  generalize fromEigen (N 2) = n2; generalize fromEigen (N 3) = n3
  generalize fromEigen (N 4) = n4; generalize fromEigen (N 5) = n5
  linear_combination (d0 * n0 + d1 * n1 + d3 * n3 + d4 * n4) * h

theorem divergence_pullEigenField (N : Fin 6 → Poly6) :
    HodgeTestbed.divergence (pullEigenField N) =
      fromEigen (HodgeTestbed.divergence N) := by
  simp only [HodgeTestbed.divergence, Fin.sum_univ_six, pullEigenField,
    pderiv_C_mul, pderiv_fromEigen, eigenDeriv_0, eigenDeriv_1, eigenDeriv_2,
    eigenDeriv_3, eigenDeriv_4, eigenDeriv_5, map_add, map_sub]
  have h := half_mul_two
  generalize (C (σ := Fin 6) (1 / 2 : ℂ)) = h2 at h ⊢
  generalize fromEigen (pderiv 0 (N 0)) = a00; generalize fromEigen (pderiv 0 (N 1)) = a01
  generalize fromEigen (pderiv 1 (N 0)) = a10; generalize fromEigen (pderiv 1 (N 1)) = a11
  generalize fromEigen (pderiv 2 (N 2)) = a22
  generalize fromEigen (pderiv 3 (N 3)) = a33; generalize fromEigen (pderiv 3 (N 4)) = a34
  generalize fromEigen (pderiv 4 (N 3)) = a43; generalize fromEigen (pderiv 4 (N 4)) = a44
  generalize fromEigen (pderiv 5 (N 5)) = a55
  linear_combination (a00 + a11 + a33 + a44) * h

theorem divergenceNumerator_fromEigen (D : Poly6) (N : Fin 6 → Poly6) :
    HodgeTestbed.divergenceNumerator (fromEigen D) (pullEigenField N) =
      fromEigen (HodgeTestbed.divergenceNumerator D N) := by
  simp only [HodgeTestbed.divergenceNumerator, divergence_pullEigenField,
    directional_fromEigen, map_sub, map_mul]

private lemma fromEigenMap_isHomogeneous (i : Fin 6) : (fromEigenMap i).IsHomogeneous 1 := by
  fin_cases i
  · exact (isHomogeneous_X ℂ (0 : Fin 6)).add (isHomogeneous_X ℂ (1 : Fin 6))
  · exact (isHomogeneous_X ℂ (0 : Fin 6)).sub (isHomogeneous_X ℂ (1 : Fin 6))
  · exact isHomogeneous_X ℂ (2 : Fin 6)
  · exact (isHomogeneous_X ℂ (3 : Fin 6)).add (isHomogeneous_X ℂ (4 : Fin 6))
  · exact (isHomogeneous_X ℂ (3 : Fin 6)).sub (isHomogeneous_X ℂ (4 : Fin 6))
  · exact isHomogeneous_X ℂ (5 : Fin 6)

theorem fromEigen_isHomogeneous {p : Poly6} {d : ℕ} (h : p.IsHomogeneous d) :
    (fromEigen p).IsHomogeneous d := by
  simpa only [fromEigen, coe_eval₂Hom, one_mul] using
    h.eval₂ C fromEigenMap (fun c => isHomogeneous_C (Fin 6) c) fromEigenMap_isHomogeneous

theorem fromEigen_homogeneous {p : Poly6} {k : ℤ} (h : Homogeneous p k) :
    Homogeneous (fromEigen p) k := by
  by_cases hk : 0 ≤ k
  · simpa only [Int.toNat_of_nonneg hk] using
      Homogeneous.of_isHomogeneous (fromEigen_isHomogeneous (h.isHomogeneous hk))
  · rw [h.eq_zero_of_neg (by omega), map_zero]
    exact homogeneous_zero _

theorem fromEigen_ne_zero {p : Poly6} (hp : p ≠ 0) : fromEigen p ≠ 0 := by
  intro hz
  have h := congrArg toEigen hz
  rw [toEigen_fromEigen, map_zero] at h
  exact hp h

/-- Linear coordinate-change transport of certificates from `σ01`-eigen-coordinates back
to the original `(X0, X1, X2, Y0, Y1, Y2)` coordinates. -/
theorem Verify.fromEigen_transport {F P D Q : Poly6} {d q : ℕ} {N : Fin 6 → Poly6}
    (h : Verify F P d q D N Q) :
    Verify (fromEigen F) (fromEigen P) d q (fromEigen D)
      (pullEigenField N) (fromEigen Q) where
  hypersurface_ne_zero := fromEigen_ne_zero h.hypersurface_ne_zero
  hypersurface_homogeneous := fromEigen_isHomogeneous h.hypersurface_homogeneous
  source_homogeneous := fromEigen_homogeneous h.source_homogeneous
  denominator_ne_zero := fromEigen_ne_zero h.denominator_ne_zero
  denominator_homogeneous := by
    rw [(fromEigen_isHomogeneous h.denominator_homogeneous).totalDegree
      (fromEigen_ne_zero h.denominator_ne_zero)]
    exact fromEigen_isHomogeneous h.denominator_homogeneous
  numerator_homogeneous := by
    intro i
    rw [(fromEigen_isHomogeneous h.denominator_homogeneous).totalDegree
      (fromEigen_ne_zero h.denominator_ne_zero)]
    fin_cases i
    · simp only [Fin.isValue, pullEigenField]
      exact (fromEigen_homogeneous
        ((h.numerator_homogeneous 0).add (h.numerator_homogeneous 1))).C_mul (1 / 2)
    · simp only [Fin.isValue, pullEigenField]
      have hneg := (h.numerator_homogeneous 1).C_mul (-1)
      simp only [map_neg, map_one, neg_one_mul] at hneg
      have hsub := (h.numerator_homogeneous 0).add hneg
      rw [← sub_eq_add_neg] at hsub
      exact (fromEigen_homogeneous hsub).C_mul (1 / 2)
    · simp only [Fin.isValue, pullEigenField]
      exact fromEigen_homogeneous (h.numerator_homogeneous 2)
    · simp only [Fin.isValue, pullEigenField]
      exact (fromEigen_homogeneous
        ((h.numerator_homogeneous 3).add (h.numerator_homogeneous 4))).C_mul (1 / 2)
    · simp only [Fin.isValue, pullEigenField]
      have hneg := (h.numerator_homogeneous 4).C_mul (-1)
      simp only [map_neg, map_one, neg_one_mul] at hneg
      have hsub := (h.numerator_homogeneous 3).add hneg
      rw [← sub_eq_add_neg] at hsub
      exact (fromEigen_homogeneous hsub).C_mul (1 / 2)
    · simp only [Fin.isValue, pullEigenField]
      exact fromEigen_homogeneous (h.numerator_homogeneous 5)
  denominator_legal := by
    apply relPrime_of_retract toEigen fromEigen fromEigen_comp_toEigen
    simpa only [toEigen_fromEigen] using h.denominator_legal
  identity := by
    have hi := congrArg fromEigen h.identity
    simp only [defect, map_add, map_sub, map_mul, map_pow, map_natCast] at hi
    rw [defect, directional_fromEigen, divergenceNumerator_fromEigen]
    exact hi

theorem hasCertificate_of_eigen {P : Poly6} {q : ℕ}
    (h : HasCertificate F_eig q (toEigen P)) :
    HasCertificate HodgeSubmission.F q P := by
  obtain ⟨D, N, Q, hV⟩ := h
  have hV' := Verify.fromEigen_transport hV
  rw [F_eig, fromEigen_toEigen, fromEigen_toEigen] at hV'
  exact hV'.hasCertificate

theorem hasCertificate_A_of_eigen (h : HasCertificate F_eig 1 A_eig) :
    HasCertificate HodgeSubmission.F 1 HodgeSubmission.A :=
  hasCertificate_of_eigen h

theorem hasCertificate_B2_of_eigen (h : HasCertificate F_eig 1 B2_eig) :
    HasCertificate HodgeSubmission.F 1 B2 :=
  hasCertificate_of_eigen h

end LinearEigenChange

section ReflectionCubicChart

/-- Five-variable quotient coordinates `(λ, b, c, d, u)` on `Poly5 = MvPolynomial (Fin 5) ℂ`. -/
abbrev vLam : Poly5 := X 0
abbrev vB : Poly5 := X 1
abbrev vC : Poly5 := X 2
abbrev vD : Poly5 := X 3
abbrev vU : Poly5 := X 4

private abbrev k7 : Poly5 := C (1 / 7 : ℂ)
private abbrev k11 : Poly5 := C (1 / 11 : ℂ)
private abbrev k13 : Poly5 := C (1 / 13 : ℂ)

/-- Leading `u^3`-coefficient `ℓ(λ) = 2 + (10/7) λ^2 + 2 λ^6` of the `(01)`-reflection cubic. -/
def ell : Poly5 :=
  2 + 10 * vLam ^ 2 * k7 + 2 * vLam ^ 6

/-- `u^2`-coefficient `B(λ, b, c, d)` of `f_diag`. -/
def B_coeff : Poly5 :=
  30 - 10 * vB ^ 2 * vLam ^ 4 * k13 - 20 * vB * vC * vLam * k11 +
    10 * vB * vD * vLam * k7 + 30 * vB * vLam ^ 2 * k11 +
    30 * vC ^ 2 * vLam ^ 4 - 10 * vC ^ 2 * k7 +
    30 * vC * vD * vLam ^ 2 * k13 - 10 * vD ^ 2 * k11 -
    20 * vD * vLam ^ 3 * k13

/-- `u`-coefficient `C(λ, b, c, d)` of `f_diag`. -/
def C_coeff : Poly5 :=
  30 - 20 * vB ^ 3 * vC * vLam * k11 + 10 * vB ^ 3 * vD * vLam * k7 +
    10 * vB ^ 3 * vLam ^ 2 * k11 + 30 * vB * vC ^ 2 * k11 +
    30 * vB * vC * vD * k7 - 60 * vB * vC * vLam * k11 +
    30 * vB * vD * vLam * k7 + 10 * vB * vLam ^ 2 * k11 +
    30 * vC ^ 4 * vLam ^ 2 + 10 * vC ^ 3 * vD * k13 -
    60 * vC ^ 2 * vD * vLam * k13 + 10 * vC * vD ^ 3 * k13 +
    30 * vC * vD * vLam ^ 2 * k13 - 20 * vD ^ 3 * vLam * k13 -
    10 * vLam ^ 2 * k7

/-- Constant `u^0`-coefficient `D(λ, b, c, d)` of `f_diag`. -/
def D_coeff : Poly5 :=
  2 + vB ^ 6 + 10 * vB ^ 3 * vC ^ 2 * k11 + 10 * vB ^ 3 * vC * vD * k7 +
    10 * vB ^ 2 * vC ^ 4 * k13 + 10 * vB * vC ^ 2 * k11 +
    10 * vB * vC * vD * k7 + 2 * vC ^ 6 + 10 * vC ^ 3 * vD * k13 +
    10 * vC ^ 2 * k7 + 10 * vC * vD ^ 3 * k13 + vD ^ 6 + 10 * vD ^ 2 * k11

/-- The `(01)`-reflection quotient cubic `f_diag(λ, b, c, d, u)`. -/
def f_diag : Poly5 :=
  ell * vU ^ 3 + B_coeff * vU ^ 2 + C_coeff * vU + D_coeff

/-- Cubic coefficients of the descended `(01)`-even target `P_diag(λ, b, c, d, u)`. -/
def p3 : Poly5 := 2 * vLam ^ 3
def p2 : Poly5 := 6 * vC ^ 2 * vLam + 18 * vC * vLam ^ 2 + 6 * vLam ^ 3
def p1 : Poly5 := 6 * vC ^ 3 + 18 * vC ^ 2 * vLam + 6 * vC * vLam ^ 2
def p0 : Poly5 := 2 * vC ^ 3 - 2 * vB ^ 3 * vD ^ 3

/-- The descended `(01)`-even target `P_diag(λ, b, c, d, u)`. -/
def P_diag : Poly5 :=
  p3 * vU ^ 3 + p2 * vU ^ 2 + p1 * vU + p0

private lemma pderiv_4_vLam : pderiv 4 vLam = 0 := pderiv_X_of_ne (by decide)
private lemma pderiv_4_vB : pderiv 4 vB = 0 := pderiv_X_of_ne (by decide)
private lemma pderiv_4_vC : pderiv 4 vC = 0 := pderiv_X_of_ne (by decide)
private lemma pderiv_4_vD : pderiv 4 vD = 0 := pderiv_X_of_ne (by decide)
private lemma pderiv_4_vU : pderiv 4 vU = 1 := pderiv_X_self 4
private lemma pderiv_4_2 : pderiv 4 (2 : Poly5) = 0 := by
  rw [show (2 : Poly5) = C (2 : ℂ) from (map_ofNat C 2).symm, pderiv_C]
private lemma pderiv_4_3 : pderiv 4 (3 : Poly5) = 0 := by
  rw [show (3 : Poly5) = C (3 : ℂ) from (map_ofNat C 3).symm, pderiv_C]
private lemma pderiv_4_6 : pderiv 4 (6 : Poly5) = 0 := by
  rw [show (6 : Poly5) = C (6 : ℂ) from (map_ofNat C 6).symm, pderiv_C]
private lemma pderiv_4_10 : pderiv 4 (10 : Poly5) = 0 := by
  rw [show (10 : Poly5) = C (10 : ℂ) from (map_ofNat C 10).symm, pderiv_C]
private lemma pderiv_4_18 : pderiv 4 (18 : Poly5) = 0 := by
  rw [show (18 : Poly5) = C (18 : ℂ) from (map_ofNat C 18).symm, pderiv_C]
private lemma pderiv_4_20 : pderiv 4 (20 : Poly5) = 0 := by
  rw [show (20 : Poly5) = C (20 : ℂ) from (map_ofNat C 20).symm, pderiv_C]
private lemma pderiv_4_30 : pderiv 4 (30 : Poly5) = 0 := by
  rw [show (30 : Poly5) = C (30 : ℂ) from (map_ofNat C 30).symm, pderiv_C]
private lemma pderiv_4_60 : pderiv 4 (60 : Poly5) = 0 := by
  rw [show (60 : Poly5) = C (60 : ℂ) from (map_ofNat C 60).symm, pderiv_C]

theorem pderiv_4_ell : pderiv 4 ell = 0 := by
  simp only [ell, k7, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C,
    pderiv_4_2, pderiv_4_10, pderiv_4_vLam, smul_eq_mul, nsmul_eq_mul, mul_zero,
    add_zero]

theorem pderiv_4_B_coeff : pderiv 4 B_coeff = 0 := by
  simp only [B_coeff, k7, k11, k13, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_C, pderiv_4_10, pderiv_4_20, pderiv_4_30, pderiv_4_vLam, pderiv_4_vB, pderiv_4_vC,
    pderiv_4_vD, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, sub_zero]

theorem pderiv_4_C_coeff : pderiv 4 C_coeff = 0 := by
  simp only [C_coeff, k7, k11, k13, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_C, pderiv_4_10, pderiv_4_20, pderiv_4_30, pderiv_4_60, pderiv_4_vLam, pderiv_4_vB,
    pderiv_4_vC, pderiv_4_vD, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, sub_zero]

theorem pderiv_4_D_coeff : pderiv 4 D_coeff = 0 := by
  simp only [D_coeff, k7, k11, k13, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_C, pderiv_4_2, pderiv_4_10, pderiv_4_vB, pderiv_4_vC, pderiv_4_vD,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]

theorem pderiv_4_p3 : pderiv 4 p3 = 0 := by
  simp only [p3, Derivation.leibniz, Derivation.leibniz_pow, pderiv_4_2, pderiv_4_vLam,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]

theorem pderiv_4_p2 : pderiv 4 p2 = 0 := by
  simp only [p2, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_4_6, pderiv_4_18,
    pderiv_4_vLam, pderiv_4_vC, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]

theorem pderiv_4_p1 : pderiv 4 p1 = 0 := by
  simp only [p1, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_4_6, pderiv_4_18,
    pderiv_4_vLam, pderiv_4_vC, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]

theorem pderiv_4_p0 : pderiv 4 p0 = 0 := by
  simp only [p0, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_4_2,
    pderiv_4_vB, pderiv_4_vC, pderiv_4_vD, smul_eq_mul, nsmul_eq_mul, mul_zero,
    add_zero, sub_zero]

theorem pderiv_4_f_diag :
    pderiv 4 f_diag = 3 * ell * vU ^ 2 + 2 * B_coeff * vU + C_coeff := by
  simp only [f_diag, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_4_ell, pderiv_4_B_coeff, pderiv_4_C_coeff, pderiv_4_D_coeff, pderiv_4_vU,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one]
  generalize ell = a; generalize B_coeff = b; generalize C_coeff = c; generalize vU = u
  ring

theorem pderiv_4_pderiv_4_f_diag :
    pderiv 4 (pderiv 4 f_diag) = 6 * ell * vU + 2 * B_coeff := by
  rw [pderiv_4_f_diag]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_4_2, pderiv_4_3,
    pderiv_4_ell, pderiv_4_B_coeff, pderiv_4_C_coeff, pderiv_4_vU,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one]
  generalize ell = a; generalize B_coeff = b; generalize vU = u
  ring

theorem pderiv_4_P_diag :
    pderiv 4 P_diag = 3 * p3 * vU ^ 2 + 2 * p2 * vU + p1 := by
  simp only [P_diag, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_4_p3, pderiv_4_p2, pderiv_4_p1, pderiv_4_p0, pderiv_4_vU,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one]
  generalize p3 = a; generalize p2 = b; generalize p1 = c; generalize vU = u
  ring

def chartMap : Fin 6 → Poly5
  | 0 => 1 + vU
  | 1 => 1 - vU
  | 2 => vB
  | 3 => vC + vLam * vU
  | 4 => vC - vLam * vU
  | 5 => vD

def squareUMap : Fin 5 → Poly5
  | 0 => vLam
  | 1 => vB
  | 2 => vC
  | 3 => vD
  | 4 => vU ^ 2

/-- Affine chart pullback `(X0, X1, X2, Y0, Y1, Y2) ↦ (1 + v, 1 - v, b, c + λ v, c - λ v, d)`
with `v = X 4 : Poly5`. -/
def chartEval : Poly6 →+* Poly5 := MvPolynomial.eval₂Hom MvPolynomial.C chartMap

/-- Reflection double-cover map `(λ, b, c, d, u) ↦ (λ, b, c, d, v^2)`. -/
def squareU : Poly5 →+* Poly5 := MvPolynomial.eval₂Hom MvPolynomial.C squareUMap

@[simp] lemma chartEval_C (c : ℂ) : chartEval (C c) = C c := by simp [chartEval]
@[simp] lemma chartEval_X (i : Fin 6) : chartEval (X i) = chartMap i := by simp [chartEval]
@[simp] lemma squareU_C (c : ℂ) : squareU (C c) = C c := by simp [squareU]
@[simp] lemma squareU_X (i : Fin 5) : squareU (X i) = squareUMap i := by simp [squareU]

theorem chartEval_F : chartEval HodgeSubmission.F = squareU f_diag := by
  simp only [HodgeSubmission.F, f_diag, ell, B_coeff, C_coeff, D_coeff, k7, k11, k13,
    map_add, map_sub, map_mul, map_pow, map_ofNat, chartEval_X, chartEval_C, chartMap,
    squareU_X, squareU_C, squareUMap]
  generalize vLam = l; generalize vB = b; generalize vC = c; generalize vD = d; generalize vU = v
  generalize (C (σ := Fin 5) (1 / 7 : ℂ)) = c7
  generalize (C (σ := Fin 5) (1 / 11 : ℂ)) = c11
  generalize (C (σ := Fin 5) (1 / 13 : ℂ)) = c13
  ring

theorem chartEval_B2 : chartEval B2 = squareU P_diag := by
  simp only [B2, P_diag, p3, p2, p1, p0, map_add, map_sub, map_mul, map_pow, map_ofNat,
    chartEval_X, chartMap, squareU_X, squareUMap]
  generalize vLam = l; generalize vB = b; generalize vC = c; generalize vD = d; generalize vU = v
  ring

end ReflectionCubicChart

section QuotientIrreducibility

private def swap01_5 : Equiv.Perm (Fin 5) := Equiv.swap 0 1

private lemma swap01_5_0 : swap01_5 0 = 1 := by decide
private lemma swap01_5_1 : swap01_5 1 = 0 := by decide
private lemma swap01_5_2 : swap01_5 2 = 2 := by decide
private lemma swap01_5_3 : swap01_5 3 = 3 := by decide
private lemma swap01_5_4 : swap01_5 4 = 4 := by decide

private lemma finSucc4_0 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (0 : Fin 5) = Polynomial.X :=
  Fin.cases_zero
private lemma finSucc4_1 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (1 : Fin 5) = Polynomial.C (X 0) :=
  Fin.cases_succ (0 : Fin 4)
private lemma finSucc4_2 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (2 : Fin 5) = Polynomial.C (X 1) :=
  Fin.cases_succ (1 : Fin 4)
private lemma finSucc4_3 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (3 : Fin 5) = Polynomial.C (X 2) :=
  Fin.cases_succ (2 : Fin 4)
private lemma finSucc4_4 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (4 : Fin 5) = Polynomial.C (X 3) :=
  Fin.cases_succ (3 : Fin 4)

private def toUnivB : Poly5 ≃+* Polynomial (MvPolynomial (Fin 4) ℂ) :=
  (MvPolynomial.renameEquiv ℂ swap01_5).toRingEquiv.trans (MvPolynomial.finSuccEquiv ℂ 4).toRingEquiv

private def f_diag_univ_explicit : Polynomial (MvPolynomial (Fin 4) ℂ) :=
  let wL : MvPolynomial (Fin 4) ℂ := X 0
  let wC : MvPolynomial (Fin 4) ℂ := X 1
  let wD : MvPolynomial (Fin 4) ℂ := X 2
  let wU : MvPolynomial (Fin 4) ℂ := X 3
  let r7 : MvPolynomial (Fin 4) ℂ := C (1 / 7 : ℂ)
  let r11 : MvPolynomial (Fin 4) ℂ := C (1 / 11 : ℂ)
  let r13 : MvPolynomial (Fin 4) ℂ := C (1 / 13 : ℂ)
  let q3 : MvPolynomial (Fin 4) ℂ :=
    (-20 * wC * wL * r11 + 10 * wD * wL * r7 + 10 * wL ^ 2 * r11) * wU +
      10 * wC ^ 2 * r11 + 10 * wC * wD * r7
  let q2 : MvPolynomial (Fin 4) ℂ :=
    -10 * wL ^ 4 * r13 * wU ^ 2 + 10 * wC ^ 4 * r13
  let q1 : MvPolynomial (Fin 4) ℂ :=
    (-20 * wC * wL * r11 + 10 * wD * wL * r7 + 30 * wL ^ 2 * r11) * wU ^ 2 +
      (30 * wC ^ 2 * r11 + 30 * wC * wD * r7 - 60 * wC * wL * r11 +
        30 * wD * wL * r7 + 10 * wL ^ 2 * r11) * wU +
      10 * wC ^ 2 * r11 + 10 * wC * wD * r7
  let q0 : MvPolynomial (Fin 4) ℂ :=
    (2 + 10 * wL ^ 2 * r7 + 2 * wL ^ 6) * wU ^ 3 +
      (30 + 30 * wC ^ 2 * wL ^ 4 - 10 * wC ^ 2 * r7 +
        30 * wC * wD * wL ^ 2 * r13 - 10 * wD ^ 2 * r11 - 20 * wD * wL ^ 3 * r13) * wU ^ 2 +
      (30 + 30 * wC ^ 4 * wL ^ 2 + 10 * wC ^ 3 * wD * r13 -
        60 * wC ^ 2 * wD * wL * r13 + 10 * wC * wD ^ 3 * r13 +
        30 * wC * wD * wL ^ 2 * r13 - 20 * wD ^ 3 * wL * r13 - 10 * wL ^ 2 * r7) * wU +
      (2 + 2 * wC ^ 6 + 10 * wC ^ 3 * wD * r13 + 10 * wC ^ 2 * r7 +
        10 * wC * wD ^ 3 * r13 + wD ^ 6 + 10 * wD ^ 2 * r11)
  Polynomial.X ^ 6 + (Polynomial.C q3 * Polynomial.X ^ 3 +
    Polynomial.C q2 * Polynomial.X ^ 2 + Polynomial.C q1 * Polynomial.X + Polynomial.C q0)

private lemma toUnivB_f_diag : toUnivB f_diag = f_diag_univ_explicit := by
  simp only [toUnivB, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    renameEquiv_apply, f_diag, ell, B_coeff, C_coeff, D_coeff,
    k7, k11, k13, f_diag_univ_explicit, MvPolynomial.finSuccEquiv_apply,
    map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, rename_X, rename_C,
    swap01_5_0, swap01_5_1, swap01_5_2, swap01_5_3, swap01_5_4,
    eval₂Hom_X', eval₂Hom_C, finSucc4_0, finSucc4_1, finSucc4_2, finSucc4_3, finSucc4_4]
  generalize (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℂ)) = t
  generalize (Polynomial.C (X (R := ℂ) (0 : Fin 4))) = wl
  generalize (Polynomial.C (X (R := ℂ) (1 : Fin 4))) = wc
  generalize (Polynomial.C (X (R := ℂ) (2 : Fin 4))) = wd
  generalize (Polynomial.C (X (R := ℂ) (3 : Fin 4))) = wu
  generalize (Polynomial.C (C (σ := Fin 4) (1 / 7 : ℂ))) = r7
  generalize (Polynomial.C (C (σ := Fin 4) (1 / 11 : ℂ))) = r11
  generalize (Polynomial.C (C (σ := Fin 4) (1 / 13 : ℂ))) = r13
  ring

private lemma f_diag_univ_monic : (toUnivB f_diag).Monic := by
  rw [toUnivB_f_diag]
  unfold f_diag_univ_explicit
  dsimp only
  apply Polynomial.monic_X_pow_add
  apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      apply max_lt
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 3 _) (by decide)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 _) (by decide)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

private def uShiftVals : Fin 4 → Polynomial ℂ
  | 3 => Polynomial.X - 1
  | _ => 0

private lemma uShiftVals_0 : uShiftVals 0 = 0 := rfl
private lemma uShiftVals_1 : uShiftVals 1 = 0 := rfl
private lemma uShiftVals_2 : uShiftVals 2 = 0 := rfl
private lemma uShiftVals_3 : uShiftVals 3 = Polynomial.X - 1 := rfl

private def uShiftSpec : MvPolynomial (Fin 4) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C uShiftVals

private lemma uShiftSpec_0 : uShiftSpec (X 0) = 0 := by simp [uShiftSpec, uShiftVals_0]
private lemma uShiftSpec_1 : uShiftSpec (X 1) = 0 := by simp [uShiftSpec, uShiftVals_1]
private lemma uShiftSpec_2 : uShiftSpec (X 2) = 0 := by simp [uShiftSpec, uShiftVals_2]
private lemma uShiftSpec_3 : uShiftSpec (X 3) = Polynomial.X - 1 := by
  simp [uShiftSpec, uShiftVals_3]

private lemma f_diag_map_uShift :
    (toUnivB f_diag).map uShiftSpec =
      (Polynomial.X : Polynomial (Polynomial ℂ)) ^ 6 +
        Polynomial.C (2 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 - 24 * Polynomial.X) := by
  rw [toUnivB_f_diag]
  unfold f_diag_univ_explicit
  dsimp only
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_add, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
  have hq3 : uShiftSpec
      ((-20 * X 1 * X 0 * C (1 / 11 : ℂ) + 10 * X 2 * X 0 * C (1 / 7 : ℂ) +
        10 * X 0 ^ 2 * C (1 / 11 : ℂ)) * X 3 +
        10 * X 1 ^ 2 * C (1 / 11 : ℂ) + 10 * X 1 * X 2 * C (1 / 7 : ℂ)) = 0 := by
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, uShiftSpec_0, uShiftSpec_1,
      uShiftSpec_2, uShiftSpec_3, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hq2 : uShiftSpec
      (-10 * X 0 ^ 4 * C (1 / 13 : ℂ) * X 3 ^ 2 + 10 * X 1 ^ 4 * C (1 / 13 : ℂ)) = 0 := by
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, uShiftSpec_0, uShiftSpec_1,
      uShiftSpec_3, zero_mul, mul_zero, zero_pow (by decide : 4 ≠ 0), add_zero]
  have hq1 : uShiftSpec
      ((-20 * X 1 * X 0 * C (1 / 11 : ℂ) + 10 * X 2 * X 0 * C (1 / 7 : ℂ) +
        30 * X 0 ^ 2 * C (1 / 11 : ℂ)) * X 3 ^ 2 +
        (30 * X 1 ^ 2 * C (1 / 11 : ℂ) + 30 * X 1 * X 2 * C (1 / 7 : ℂ) -
          60 * X 1 * X 0 * C (1 / 11 : ℂ) + 30 * X 2 * X 0 * C (1 / 7 : ℂ) +
          10 * X 0 ^ 2 * C (1 / 11 : ℂ)) * X 3 +
        10 * X 1 ^ 2 * C (1 / 11 : ℂ) + 10 * X 1 * X 2 * C (1 / 7 : ℂ)) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, uShiftSpec_0, uShiftSpec_1,
      uShiftSpec_2, uShiftSpec_3, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, sub_zero]
  have hq0 : uShiftSpec
      ((2 + 10 * X 0 ^ 2 * C (1 / 7 : ℂ) + 2 * X 0 ^ 6) * X 3 ^ 3 +
        (30 + 30 * X 1 ^ 2 * X 0 ^ 4 - 10 * X 1 ^ 2 * C (1 / 7 : ℂ) +
          30 * X 1 * X 2 * X 0 ^ 2 * C (1 / 13 : ℂ) - 10 * X 2 ^ 2 * C (1 / 11 : ℂ) -
          20 * X 2 * X 0 ^ 3 * C (1 / 13 : ℂ)) * X 3 ^ 2 +
        (30 + 30 * X 1 ^ 4 * X 0 ^ 2 + 10 * X 1 ^ 3 * X 2 * C (1 / 13 : ℂ) -
          60 * X 1 ^ 2 * X 2 * X 0 * C (1 / 13 : ℂ) + 10 * X 1 * X 2 ^ 3 * C (1 / 13 : ℂ) +
          30 * X 1 * X 2 * X 0 ^ 2 * C (1 / 13 : ℂ) - 20 * X 2 ^ 3 * X 0 * C (1 / 13 : ℂ) -
          10 * X 0 ^ 2 * C (1 / 7 : ℂ)) * X 3 +
        (2 + 2 * X 1 ^ 6 + 10 * X 1 ^ 3 * X 2 * C (1 / 13 : ℂ) +
          10 * X 1 ^ 2 * C (1 / 7 : ℂ) + 10 * X 1 * X 2 ^ 3 * C (1 / 13 : ℂ) +
          X 2 ^ 6 + 10 * X 2 ^ 2 * C (1 / 11 : ℂ))) =
      2 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 - 24 * Polynomial.X := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, uShiftSpec_0, uShiftSpec_1,
      uShiftSpec_2, uShiftSpec_3, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 6 ≠ 0),
      add_zero, sub_zero]
    generalize (Polynomial.X : Polynomial ℂ) = t
    ring
  rw [hq3, hq2, hq1, hq0, Polynomial.C_0, zero_mul, zero_mul, zero_mul, zero_add, zero_add,
    zero_add]

/-- `f_diag` is irreducible in `ℂ[λ, b, c, d, u]`. -/
theorem f_diag_irreducible : Irreducible f_diag := by
  apply (MulEquiv.irreducible_iff toUnivB.toMulEquiv).mp
  change Irreducible (toUnivB f_diag)
  apply f_diag_univ_monic.irreducible_of_irreducible_map uShiftSpec
  rw [f_diag_map_uShift]
  exact HoldoutConstruction.irreducible_power_add_constant
    (2 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 - 24 * Polynomial.X : Polynomial ℂ)
    (by simp)
    (by
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      norm_num)
    6 (by decide)

theorem f_diag_prime : Prime f_diag := f_diag_irreducible.prime

private def sq4Map : Fin 4 → MvPolynomial (Fin 4) ℂ
  | 3 => X 3 ^ 2
  | i => X i

private def sq4 : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C sq4Map

private lemma sq4_0 : sq4 (X 0) = X 0 := by simp [sq4, sq4Map]
private lemma sq4_1 : sq4 (X 1) = X 1 := by simp [sq4, sq4Map]
private lemma sq4_2 : sq4 (X 2) = X 2 := by simp [sq4, sq4Map]
private lemma sq4_3 : sq4 (X 3) = X 3 ^ 2 := by simp [sq4, sq4Map]

private lemma fin5_forall {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma toUnivB_squareU (p : Poly5) :
    toUnivB (squareU p) = (toUnivB p).map sq4 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [squareU_C, toUnivB, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      renameEquiv_apply, rename_C, MvPolynomial.finSuccEquiv_apply, eval₂Hom_C,
      RingHom.comp_apply, Polynomial.map_C, sq4]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp]
    apply congrArg (HMul.hMul _)
    rw [squareU_X]
    revert i
    apply fin5_forall
    · simp only [squareUMap, toUnivB, RingEquiv.trans_apply,
        AlgEquiv.coe_toRingEquiv, renameEquiv_apply, rename_X, swap01_5_0,
        MvPolynomial.finSuccEquiv_apply, eval₂Hom_X', finSucc4_1, Polynomial.map_C, sq4_0]
    · simp only [squareUMap, toUnivB, RingEquiv.trans_apply,
        AlgEquiv.coe_toRingEquiv, renameEquiv_apply, rename_X, swap01_5_1,
        MvPolynomial.finSuccEquiv_apply, eval₂Hom_X', finSucc4_0, Polynomial.map_X]
    · simp only [squareUMap, toUnivB, RingEquiv.trans_apply,
        AlgEquiv.coe_toRingEquiv, renameEquiv_apply, rename_X, swap01_5_2,
        MvPolynomial.finSuccEquiv_apply, eval₂Hom_X', finSucc4_2, Polynomial.map_C, sq4_1]
    · simp only [squareUMap, toUnivB, RingEquiv.trans_apply,
        AlgEquiv.coe_toRingEquiv, renameEquiv_apply, rename_X, swap01_5_3,
        MvPolynomial.finSuccEquiv_apply, eval₂Hom_X', finSucc4_3, Polynomial.map_C, sq4_2]
    · simp only [squareUMap, map_pow, toUnivB, RingEquiv.trans_apply,
        AlgEquiv.coe_toRingEquiv, renameEquiv_apply, rename_X, swap01_5_4,
        MvPolynomial.finSuccEquiv_apply, eval₂Hom_X', finSucc4_4, Polynomial.map_C, sq4_3]

private def vShiftVals : Fin 4 → Polynomial ℂ
  | 3 => Polynomial.X + Polynomial.C Complex.I
  | _ => 0

private lemma vShiftVals_0 : vShiftVals 0 = 0 := rfl
private lemma vShiftVals_1 : vShiftVals 1 = 0 := rfl
private lemma vShiftVals_2 : vShiftVals 2 = 0 := rfl
private lemma vShiftVals_3 : vShiftVals 3 = Polynomial.X + Polynomial.C Complex.I := rfl

private def vShiftSpec : MvPolynomial (Fin 4) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C vShiftVals

private lemma vShift_sq4_0 : (vShiftSpec.comp sq4) (X 0) = 0 := by
  simp [sq4_0, vShiftSpec, vShiftVals_0]
private lemma vShift_sq4_1 : (vShiftSpec.comp sq4) (X 1) = 0 := by
  simp [sq4_1, vShiftSpec, vShiftVals_1]
private lemma vShift_sq4_2 : (vShiftSpec.comp sq4) (X 2) = 0 := by
  simp [sq4_2, vShiftSpec, vShiftVals_2]
private lemma vShift_sq4_3 :
    (vShiftSpec.comp sq4) (X 3) = (Polynomial.X + Polynomial.C Complex.I) ^ 2 := by
  simp [sq4_3, vShiftSpec, vShiftVals_3]

private lemma squareU_f_diag_map_vShift :
    (toUnivB (squareU f_diag)).map vShiftSpec =
      (Polynomial.X : Polynomial (Polynomial ℂ)) ^ 6 +
        Polynomial.C (2 * ((Polynomial.X + Polynomial.C Complex.I) ^ 2 + 1) *
          ((Polynomial.X + Polynomial.C Complex.I) ^ 4 +
            14 * (Polynomial.X + Polynomial.C Complex.I) ^ 2 + 1)) := by
  rw [toUnivB_squareU, Polynomial.map_map, toUnivB_f_diag]
  unfold f_diag_univ_explicit
  dsimp only
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_add, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
  have hq3 : (vShiftSpec.comp sq4)
      ((-20 * X 1 * X 0 * C (1 / 11 : ℂ) + 10 * X 2 * X 0 * C (1 / 7 : ℂ) +
        10 * X 0 ^ 2 * C (1 / 11 : ℂ)) * X 3 +
        10 * X 1 ^ 2 * C (1 / 11 : ℂ) + 10 * X 1 * X 2 * C (1 / 7 : ℂ)) = 0 := by
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, vShift_sq4_0, vShift_sq4_1,
      vShift_sq4_2, vShift_sq4_3, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hq2 : (vShiftSpec.comp sq4)
      (-10 * X 0 ^ 4 * C (1 / 13 : ℂ) * X 3 ^ 2 + 10 * X 1 ^ 4 * C (1 / 13 : ℂ)) = 0 := by
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, vShift_sq4_0, vShift_sq4_1,
      vShift_sq4_3, zero_mul, mul_zero, zero_pow (by decide : 4 ≠ 0), add_zero]
  have hq1 : (vShiftSpec.comp sq4)
      ((-20 * X 1 * X 0 * C (1 / 11 : ℂ) + 10 * X 2 * X 0 * C (1 / 7 : ℂ) +
        30 * X 0 ^ 2 * C (1 / 11 : ℂ)) * X 3 ^ 2 +
        (30 * X 1 ^ 2 * C (1 / 11 : ℂ) + 30 * X 1 * X 2 * C (1 / 7 : ℂ) -
          60 * X 1 * X 0 * C (1 / 11 : ℂ) + 30 * X 2 * X 0 * C (1 / 7 : ℂ) +
          10 * X 0 ^ 2 * C (1 / 11 : ℂ)) * X 3 +
        10 * X 1 ^ 2 * C (1 / 11 : ℂ) + 10 * X 1 * X 2 * C (1 / 7 : ℂ)) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, vShift_sq4_0, vShift_sq4_1,
      vShift_sq4_2, vShift_sq4_3, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, sub_zero]
  have hq0 : (vShiftSpec.comp sq4)
      ((2 + 10 * X 0 ^ 2 * C (1 / 7 : ℂ) + 2 * X 0 ^ 6) * X 3 ^ 3 +
        (30 + 30 * X 1 ^ 2 * X 0 ^ 4 - 10 * X 1 ^ 2 * C (1 / 7 : ℂ) +
          30 * X 1 * X 2 * X 0 ^ 2 * C (1 / 13 : ℂ) - 10 * X 2 ^ 2 * C (1 / 11 : ℂ) -
          20 * X 2 * X 0 ^ 3 * C (1 / 13 : ℂ)) * X 3 ^ 2 +
        (30 + 30 * X 1 ^ 4 * X 0 ^ 2 + 10 * X 1 ^ 3 * X 2 * C (1 / 13 : ℂ) -
          60 * X 1 ^ 2 * X 2 * X 0 * C (1 / 13 : ℂ) + 10 * X 1 * X 2 ^ 3 * C (1 / 13 : ℂ) +
          30 * X 1 * X 2 * X 0 ^ 2 * C (1 / 13 : ℂ) - 20 * X 2 ^ 3 * X 0 * C (1 / 13 : ℂ) -
          10 * X 0 ^ 2 * C (1 / 7 : ℂ)) * X 3 +
        (2 + 2 * X 1 ^ 6 + 10 * X 1 ^ 3 * X 2 * C (1 / 13 : ℂ) +
          10 * X 1 ^ 2 * C (1 / 7 : ℂ) + 10 * X 1 * X 2 ^ 3 * C (1 / 13 : ℂ) +
          X 2 ^ 6 + 10 * X 2 ^ 2 * C (1 / 11 : ℂ))) =
      2 * ((Polynomial.X + Polynomial.C Complex.I) ^ 2 + 1) *
        ((Polynomial.X + Polynomial.C Complex.I) ^ 4 +
          14 * (Polynomial.X + Polynomial.C Complex.I) ^ 2 + 1) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, vShift_sq4_0, vShift_sq4_1,
      vShift_sq4_2, vShift_sq4_3, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 6 ≠ 0),
      add_zero, sub_zero]
    generalize (Polynomial.X + Polynomial.C Complex.I : Polynomial ℂ) = t
    ring
  rw [hq3, hq2, hq1, hq0, Polynomial.C_0, zero_mul, zero_mul, zero_mul, zero_add, zero_add,
    zero_add]

/-- `squareU f_diag = f_diag(λ, b, c, d, v^2)` is irreducible in `ℂ[λ, b, c, d, v]`. -/
theorem squareU_f_diag_irreducible : Irreducible (squareU f_diag) := by
  apply (MulEquiv.irreducible_iff toUnivB.toMulEquiv).mp
  change Irreducible (toUnivB (squareU f_diag))
  have hmon : (toUnivB (squareU f_diag)).Monic := by
    rw [toUnivB_squareU]
    exact f_diag_univ_monic.map sq4
  apply hmon.irreducible_of_irreducible_map vShiftSpec
  rw [squareU_f_diag_map_vShift]
  set a : Polynomial ℂ := (Polynomial.X + Polynomial.C Complex.I) ^ 2 + 1
  set b : Polynomial ℂ :=
    (Polynomial.X + Polynomial.C Complex.I) ^ 4 +
      14 * (Polynomial.X + Polynomial.C Complex.I) ^ 2 + 1
  have ha : a = Polynomial.X * (Polynomial.X + Polynomial.C (2 * Complex.I)) := by
    have hi2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
      rw [← Polynomial.C_pow, Complex.I_sq, Polynomial.C_neg, Polynomial.C_1]
    dsimp only [a]
    rw [Polynomial.C_mul, Polynomial.C_ofNat]
    generalize (Polynomial.X : Polynomial ℂ) = t
    generalize (Polynomial.C Complex.I : Polynomial ℂ) = ci at hi2 ⊢
    linear_combination hi2
  have hg_fac : (2 * a * b : Polynomial ℂ) =
      Polynomial.X * (2 * (Polynomial.X + Polynomial.C (2 * Complex.I)) * b) := by
    rw [ha]
    generalize (Polynomial.X : Polynomial ℂ) = t
    generalize (Polynomial.C (2 * Complex.I) : Polynomial ℂ) = c2i
    generalize b = bb
    ring
  apply HoldoutConstruction.irreducible_power_add_constant (2 * a * b) _ _ 6 (by decide)
  · rw [hg_fac, Polynomial.coeff_X_mul_zero]
  · rw [hg_fac, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    have hi4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num
    simp only [b, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
      zero_add, Complex.I_sq, hi4]
    norm_num [Complex.I_ne_zero]

theorem squareU_f_diag_prime : Prime (squareU f_diag) := squareU_f_diag_irreducible.prime

private def smoothChartPt : Fin 5 → ℂ
  | 4 => -1
  | _ => 0

private lemma smoothChartPt_0 : smoothChartPt 0 = 0 := rfl
private lemma smoothChartPt_1 : smoothChartPt 1 = 0 := rfl
private lemma smoothChartPt_2 : smoothChartPt 2 = 0 := rfl
private lemma smoothChartPt_3 : smoothChartPt 3 = 0 := rfl
private lemma smoothChartPt_4 : smoothChartPt 4 = -1 := rfl

theorem eval_smoothChartPt_f_diag :
    MvPolynomial.eval smoothChartPt f_diag = 0 := by
  simp only [f_diag, ell, B_coeff, C_coeff, D_coeff, k7, k11, k13,
    map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
    smoothChartPt_0, smoothChartPt_1, smoothChartPt_2, smoothChartPt_3, smoothChartPt_4]
  norm_num

theorem eval_smoothChartPt_fu :
    MvPolynomial.eval smoothChartPt (pderiv 4 f_diag) = -24 := by
  rw [pderiv_4_f_diag]
  simp only [ell, B_coeff, C_coeff, k7, k11, k13,
    map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
    smoothChartPt_0, smoothChartPt_1, smoothChartPt_2, smoothChartPt_3, smoothChartPt_4]
  norm_num

theorem eval_smoothChartPt_ell :
    MvPolynomial.eval smoothChartPt ell = 2 := by
  simp only [ell, k7, map_add, map_mul, map_pow, map_ofNat, eval_X, eval_C, smoothChartPt_0]
  norm_num

theorem f_diag_not_dvd_fu : ¬ f_diag ∣ pderiv 4 f_diag := by
  rintro ⟨q, hq⟩
  have h := congrArg (MvPolynomial.eval smoothChartPt) hq
  rw [map_mul, eval_smoothChartPt_f_diag, zero_mul, eval_smoothChartPt_fu] at h
  norm_num at h

theorem f_diag_not_dvd_six_ell_sq : ¬ f_diag ∣ 6 * ell ^ 2 := by
  rintro ⟨q, hq⟩
  have h := congrArg (MvPolynomial.eval smoothChartPt) hq
  rw [map_mul, map_mul, eval_smoothChartPt_f_diag, zero_mul, map_ofNat, map_pow,
    eval_smoothChartPt_ell] at h
  norm_num at h

/-- Operator extracting the even-in-`v` part and halving the `v`-exponent:
`halfV (squareU p * g) = p * halfV g`. -/
private def halfV (p : Poly5) : Poly5 :=
  ∑ m ∈ p.support, if m 4 % 2 = 0 then monomial (m.update 4 (m 4 / 2)) (p.coeff m) else 0

private lemma halfV_add (p q : Poly5) : halfV (p + q) = halfV p + halfV q := by
  classical
  let s : Finset (Fin 5 →₀ ℕ) := p.support ∪ q.support
  have hsub (r : Poly5) (hr : r.support ⊆ s) :
      halfV r = ∑ m ∈ s, if m 4 % 2 = 0 then monomial (m.update 4 (m 4 / 2)) (r.coeff m) else 0 := by
    unfold halfV
    refine Finset.sum_subset hr ?_
    intro m _ hm
    have hc : r.coeff m = 0 := notMem_support_iff.mp hm
    simp [hc]
  rw [hsub (p + q) support_add, hsub p Finset.subset_union_left, hsub q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp [map_add]

private lemma halfV_monomial (m : Fin 5 →₀ ℕ) (a : ℂ) :
    halfV (monomial m a) =
      if m 4 % 2 = 0 then monomial (m.update 4 (m 4 / 2)) a else 0 := by
  classical
  unfold halfV
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_monomial, ite_eq_right ha, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

private lemma squareU_monomial (m : Fin 5 →₀ ℕ) (a : ℂ) :
    squareU (monomial m a) = monomial (m.update 4 (2 * m 4)) a := by
  rw [squareU, eval₂Hom_monomial]
  have hprod : (m.prod fun i e => squareUMap i ^ e) =
      monomial (m.update 4 (2 * m 4)) 1 := by
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_five]
    simp only [squareUMap]
    rw [← pow_mul]
    simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    apply congrArg (fun d => monomial d (1 : ℂ))
    ext i
    fin_cases i <;> simp [Finsupp.update]
  rw [hprod, C_mul_monomial, mul_one]

private lemma halfV_squareU_mul (p g : Poly5) :
    halfV (squareU p * g) = p * halfV g := by
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    induction g using MvPolynomial.induction_on' with
    | monomial b s =>
      rw [squareU_monomial, monomial_mul_monomial, halfV_monomial, halfV_monomial]
      have h4 : (a.update 4 (2 * a 4) + b) 4 = 2 * a 4 + b 4 := by simp
      have hmod : (2 * a 4 + b 4) % 2 = b 4 % 2 := by omega
      rw [h4, hmod]
      split_ifs with hb
      · rw [monomial_mul_monomial]
        apply congrArg (fun d => monomial d (r * s))
        ext i
        by_cases hi : i = (4 : Fin 5)
        · subst hi; simp; omega
        · simp [hi]
      · simp
    | add g1 g2 hg1 hg2 =>
      rw [mul_add, halfV_add, hg1, hg2, halfV_add, mul_add]
  | add p1 p2 hp1 hp2 =>
    rw [map_add, add_mul, halfV_add, hp1, hp2, add_mul]

private lemma halfV_squareU (p : Poly5) : halfV (squareU p) = p := by
  have h := halfV_squareU_mul p 1
  have h1 : halfV 1 = 1 := by
    rw [show (1 : Poly5) = monomial 0 1 from rfl, halfV_monomial]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    have h0 : (0 : Fin 5 →₀ ℕ).update 4 0 = 0 := by ext i; by_cases hi : i = 4 <;> simp [hi]
    rw [h0]
  simpa only [mul_one, h1] using h

/-- Divisibility descends cleanly along `squareU : u ↦ v^2`. -/
theorem dvd_of_squareU_dvd {p q : Poly5} (h : squareU p ∣ squareU q) : p ∣ q := by
  obtain ⟨g, hg⟩ := h
  refine ⟨halfV g, ?_⟩
  rw [← halfV_squareU_mul, ← hg, halfV_squareU]

theorem not_dvd_squareU_of_not_dvd {p q : Poly5} (h : ¬ p ∣ q) :
    ¬ squareU p ∣ squareU q :=
  fun hd => h (dvd_of_squareU_dvd hd)

end QuotientIrreducibility

end DiagonalPermutation.EigenChart
