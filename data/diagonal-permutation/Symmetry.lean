import HodgeTarget
import HodgeComputer.Verify
import HodgeComputer.CertificateOperations
import HodgeComputer.CoordinateChanges
import HodgeComputer.Constructions.HoldoutCover.HypersurfaceDomain
import HodgeComputer.Constructions.HoldoutCover.HomogeneousCertificate
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Target properties, `S_3 × ⟨τ⟩` symmetry, and transposition reductions

This module establishes the foundational algebraic properties of the protected target
`(HodgeSubmission.F, HodgeSubmission.q, HodgeSubmission.A)` for `diagonal-permutation`,
all with zero `sorry`:

1. Exact homogeneity (`deg F = deg A = 6`), nonvanishing (`F ≠ 0`, `¬ F ∣ ∂₀ F`),
   and irreducibility / primality of `HodgeSubmission.F` via Eisenstein specialization.
2. Scalar scaling and linear combination operations on `HodgeComputer.HasCertificate`.
3. Complete invariance of `HodgeSubmission.F` under the simultaneous permutation group
   `S_3 = ⟨σ01, ρ⟩` and the global `Y`-sign involution `τ`, together with the character
   action on `HodgeSubmission.A` and on the `(01)`-even standard-sector generator
   `B2 = X0^3 Y0^3 + X1^3 Y1^3 - 2 X2^3 Y2^3`.
4. Two exact transposition reductions:
   - General `σ01`-antisymmetrization: any seed `B` with `B - rename σ01 B = c * A` (`c ≠ 0`)
     (in particular `X0^3 Y0^3`) yields `HasCertificate F 1 A`.
   - Exact equivalence `HasCertificate F 1 A ↔ HasCertificate F 1 B2` (`benediamond` C1,
     `kmehltretter82` C3), plus `S_3`-orbit closure on the standard representation.
-/

set_option autoImplicit false

noncomputable section

namespace DiagonalPermutation.Symmetry

open MvPolynomial HodgeComputer
open scoped BigOperators

abbrev Poly6 := MvPolynomial (Fin 6) ℂ

theorem q_eq_one : HodgeSubmission.q = 1 := rfl

section Scaling

theorem Verify.smul_source {n d q : ℕ} {F A D Q : AmbientPoly n}
    {N : Fin (n + 1) → AmbientPoly n} (c : ℂ)
    (h : Verify F A d q D N Q) :
    Verify F (C c * A) d q D (fun i => C c * N i) (C c * Q) where
  hypersurface_ne_zero := h.hypersurface_ne_zero
  hypersurface_homogeneous := h.hypersurface_homogeneous
  source_homogeneous := h.source_homogeneous.C_mul c
  denominator_ne_zero := h.denominator_ne_zero
  denominator_homogeneous := h.denominator_homogeneous
  numerator_homogeneous := fun i => (h.numerator_homogeneous i).C_mul c
  denominator_legal := h.denominator_legal
  identity := by
    have hdir : HodgeTestbed.directional F (fun i => C c * N i) =
        C c * HodgeTestbed.directional F N :=
      HodgeTestbed.directional_mul F (C c) N
    have hdirC : HodgeTestbed.directional (C c) N = 0 := by
      simp [HodgeTestbed.directional]
    have hdiv : HodgeTestbed.divergenceNumerator D (fun i => C c * N i) =
        C c * HodgeTestbed.divergenceNumerator D N := by
      rw [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergenceNumerator,
        HodgeTestbed.divergence_mul, HodgeTestbed.directional_mul, hdirC, zero_add]
      ring
    have hid := congrArg (fun p => C c * p) h.identity
    simp only [defect, hdir, hdiv] at hid ⊢
    linear_combination hid

theorem HasCertificate.smul {n q : ℕ} {F A : AmbientPoly n} (c : ℂ)
    (h : HasCertificate F q A) : HasCertificate F q (C c * A) := by
  obtain ⟨D, N, Q, hV⟩ := h
  exact ⟨D, fun i => C c * N i, C c * Q, Verify.smul_source c hV⟩

theorem HasCertificate.neg {n q : ℕ} {F A : AmbientPoly n}
    (h : HasCertificate F q A) : HasCertificate F q (-A) := by
  have h1 := HasCertificate.smul (-1 : ℂ) h
  simpa only [map_neg, map_one, neg_one_mul] using h1

theorem HasCertificate.sub {n q : ℕ} {F A B : AmbientPoly n}
    (hA : HasCertificate F q A) (hB : HasCertificate F q B) :
    HasCertificate F q (A - B) := by
  simpa only [sub_eq_add_neg] using hA.add (HasCertificate.neg hB)

end Scaling

section TargetProperties

private lemma isHom_term_6_pow (i : Fin 6) :
    ((X (R := ℂ) i) ^ 6).IsHomogeneous 6 :=
  isHomogeneous_X_pow i 6

private lemma isHom_term_5 (i j k l : Fin 6) (c : ℂ) :
    ((5 * X (R := ℂ) i ^ 3 * X j * X k * X l) * C c).IsHomogeneous 6 := by
  have h5 : ((5 : Poly6) * X i ^ 3).IsHomogeneous 3 := by
    simpa [map_ofNat] using (isHomogeneous_C (Fin 6) (5 : ℂ)).mul (isHomogeneous_X_pow i 3)
  have h4 : (5 * X i ^ 3 * X j).IsHomogeneous 4 := h5.mul (isHomogeneous_X ℂ j)
  have h5' : (5 * X i ^ 3 * X j * X k).IsHomogeneous 5 := h4.mul (isHomogeneous_X ℂ k)
  have h6 : (5 * X i ^ 3 * X j * X k * X l).IsHomogeneous 6 := h5'.mul (isHomogeneous_X ℂ l)
  simpa using h6.mul (isHomogeneous_C (Fin 6) c)

private lemma isHom_term_5_sq (i j k : Fin 6) (c : ℂ) :
    ((5 * X (R := ℂ) i ^ 3 * X j * X k ^ 2) * C c).IsHomogeneous 6 := by
  have h5 : ((5 : Poly6) * X i ^ 3).IsHomogeneous 3 := by
    simpa [map_ofNat] using (isHomogeneous_C (Fin 6) (5 : ℂ)).mul (isHomogeneous_X_pow i 3)
  have h4 : (5 * X i ^ 3 * X j).IsHomogeneous 4 := h5.mul (isHomogeneous_X ℂ j)
  have h6 : (5 * X i ^ 3 * X j * X k ^ 2).IsHomogeneous 6 := h4.mul (isHomogeneous_X_pow k 2)
  simpa using h6.mul (isHomogeneous_C (Fin 6) c)

private lemma isHom_term_5_rev (i j k : Fin 6) (c : ℂ) :
    ((5 * X (R := ℂ) i * X j ^ 3 * X k ^ 2) * C c).IsHomogeneous 6 := by
  have h1 : ((5 : Poly6) * X i).IsHomogeneous 1 := by
    simpa [map_ofNat] using (isHomogeneous_C (Fin 6) (5 : ℂ)).mul (isHomogeneous_X ℂ i)
  have h4 : (5 * X i * X j ^ 3).IsHomogeneous 4 := h1.mul (isHomogeneous_X_pow j 3)
  have h6 : (5 * X i * X j ^ 3 * X k ^ 2).IsHomogeneous 6 := h4.mul (isHomogeneous_X_pow k 2)
  simpa using h6.mul (isHomogeneous_C (Fin 6) c)

private lemma isHom_term_5_rev4 (i j k l : Fin 6) (c : ℂ) :
    ((5 * X (R := ℂ) i * X j ^ 3 * X k * X l) * C c).IsHomogeneous 6 := by
  have h1 : ((5 : Poly6) * X i).IsHomogeneous 1 := by
    simpa [map_ofNat] using (isHomogeneous_C (Fin 6) (5 : ℂ)).mul (isHomogeneous_X ℂ i)
  have h4 : (5 * X i * X j ^ 3).IsHomogeneous 4 := h1.mul (isHomogeneous_X_pow j 3)
  have h5 : (5 * X i * X j ^ 3 * X k).IsHomogeneous 5 := h4.mul (isHomogeneous_X ℂ k)
  have h6 : (5 * X i * X j ^ 3 * X k * X l).IsHomogeneous 6 := h5.mul (isHomogeneous_X ℂ l)
  simpa using h6.mul (isHomogeneous_C (Fin 6) c)

private lemma isHom_term_5_231 (i j k : Fin 6) (c : ℂ) :
    ((5 * X (R := ℂ) i ^ 2 * X j ^ 3 * X k) * C c).IsHomogeneous 6 := by
  have h2 : ((5 : Poly6) * X i ^ 2).IsHomogeneous 2 := by
    simpa [map_ofNat] using (isHomogeneous_C (Fin 6) (5 : ℂ)).mul (isHomogeneous_X_pow i 2)
  have h5 : (5 * X i ^ 2 * X j ^ 3).IsHomogeneous 5 := h2.mul (isHomogeneous_X_pow j 3)
  have h6 : (5 * X i ^ 2 * X j ^ 3 * X k).IsHomogeneous 6 := h5.mul (isHomogeneous_X ℂ k)
  simpa using h6.mul (isHomogeneous_C (Fin 6) c)

private lemma isHom_term_5_213 (i j k : Fin 6) (c : ℂ) :
    ((5 * X (R := ℂ) i ^ 2 * X j * X k ^ 3) * C c).IsHomogeneous 6 := by
  have h2 : ((5 : Poly6) * X i ^ 2).IsHomogeneous 2 := by
    simpa [map_ofNat] using (isHomogeneous_C (Fin 6) (5 : ℂ)).mul (isHomogeneous_X_pow i 2)
  have h3 : (5 * X i ^ 2 * X j).IsHomogeneous 3 := h2.mul (isHomogeneous_X ℂ j)
  have h6 : (5 * X i ^ 2 * X j * X k ^ 3).IsHomogeneous 6 := h3.mul (isHomogeneous_X_pow k 3)
  simpa using h6.mul (isHomogeneous_C (Fin 6) c)

theorem F_isHomogeneous : HodgeSubmission.F.IsHomogeneous 6 := by
  unfold HodgeSubmission.F
  repeat apply IsHomogeneous.add
  · exact isHom_term_6_pow 0
  · exact isHom_term_5 0 1 3 4 (1 / 7)
  · exact isHom_term_5_sq 0 1 5 (1 / 11)
  · exact isHom_term_5 0 2 3 5 (1 / 7)
  · exact isHom_term_5_sq 0 2 4 (1 / 11)
  · exact isHom_term_5_231 0 4 5 (1 / 13)
  · exact isHom_term_5_213 0 4 5 (1 / 13)
  · exact isHom_term_5_rev4 0 1 3 4 (1 / 7)
  · exact isHom_term_5_rev 0 1 5 (1 / 11)
  · exact isHom_term_5_rev4 0 2 3 5 (1 / 7)
  · exact isHom_term_5_rev 0 2 4 (1 / 11)
  · exact isHom_term_6_pow 1
  · exact isHom_term_5_sq 1 2 3 (1 / 11)
  · exact isHom_term_5 1 2 4 5 (1 / 7)
  · exact isHom_term_5_231 1 3 5 (1 / 13)
  · exact isHom_term_5_213 1 3 5 (1 / 13)
  · exact isHom_term_5_rev 1 2 3 (1 / 11)
  · exact isHom_term_5_rev4 1 2 4 5 (1 / 7)
  · exact isHom_term_6_pow 2
  · exact isHom_term_5_231 2 3 4 (1 / 13)
  · exact isHom_term_5_213 2 3 4 (1 / 13)
  · exact isHom_term_6_pow 3
  · exact isHom_term_6_pow 4
  · exact isHom_term_6_pow 5

private def e0Pt : Fin 6 → ℂ
  | 0 => 1
  | _ => 0

private lemma e0Pt_0 : e0Pt 0 = 1 := rfl
private lemma e0Pt_1 : e0Pt 1 = 0 := rfl
private lemma e0Pt_2 : e0Pt 2 = 0 := rfl
private lemma e0Pt_3 : e0Pt 3 = 0 := rfl
private lemma e0Pt_4 : e0Pt 4 = 0 := rfl
private lemma e0Pt_5 : e0Pt 5 = 0 := rfl

theorem F_ne_zero : HodgeSubmission.F ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval e0Pt) h
  simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat, map_zero,
    eval_X, eval_C, e0Pt_0, e0Pt_1, e0Pt_2, e0Pt_3, e0Pt_4, e0Pt_5] at hev
  norm_num at hev

theorem F_totalDegree : HodgeSubmission.F.totalDegree = 6 :=
  F_isHomogeneous.totalDegree F_ne_zero

theorem A_isHomogeneous : HodgeSubmission.A.IsHomogeneous 6 := by
  unfold HodgeSubmission.A
  exact ((isHomogeneous_X_pow (0 : Fin 6) 3).mul (isHomogeneous_X_pow 3 3)).sub
    ((isHomogeneous_X_pow (1 : Fin 6) 3).mul (isHomogeneous_X_pow 4 3))

theorem A_homogeneous : Homogeneous HodgeSubmission.A 6 :=
  Homogeneous.of_isHomogeneous A_isHomogeneous

/-- Monic univariate view of `HodgeSubmission.F` in `X 0` over `MvPolynomial (Fin 5) ℂ`. -/
def F_univ : Polynomial (MvPolynomial (Fin 5) ℂ) :=
  MvPolynomial.finSuccEquiv ℂ 5 HodgeSubmission.F

private def F_univ_explicit : Polynomial (MvPolynomial (Fin 5) ℂ) :=
  let v0 : MvPolynomial (Fin 5) ℂ := X 0
  let v1 : MvPolynomial (Fin 5) ℂ := X 1
  let v2 : MvPolynomial (Fin 5) ℂ := X 2
  let v3 : MvPolynomial (Fin 5) ℂ := X 3
  let v4 : MvPolynomial (Fin 5) ℂ := X 4
  let c7 : MvPolynomial (Fin 5) ℂ := C (1 / 7 : ℂ)
  let c11 : MvPolynomial (Fin 5) ℂ := C (1 / 11 : ℂ)
  let c13 : MvPolynomial (Fin 5) ℂ := C (1 / 13 : ℂ)
  let p3 : MvPolynomial (Fin 5) ℂ :=
    5 * v0 * v2 * v3 * c7 + 5 * v0 * v4 ^ 2 * c11 +
      5 * v1 * v2 * v4 * c7 + 5 * v1 * v3 ^ 2 * c11
  let p2 : MvPolynomial (Fin 5) ℂ :=
    5 * v3 ^ 3 * v4 * c13 + 5 * v3 * v4 ^ 3 * c13
  let p1 : MvPolynomial (Fin 5) ℂ :=
    5 * v0 ^ 3 * v2 * v3 * c7 + 5 * v0 ^ 3 * v4 ^ 2 * c11 +
      5 * v1 ^ 3 * v2 * v4 * c7 + 5 * v1 ^ 3 * v3 ^ 2 * c11
  let p0 : MvPolynomial (Fin 5) ℂ :=
    v0 ^ 6 + 5 * v0 ^ 3 * v1 * v2 ^ 2 * c11 +
      5 * v0 ^ 3 * v1 * v3 * v4 * c7 +
      5 * v0 ^ 2 * v2 ^ 3 * v4 * c13 +
      5 * v0 ^ 2 * v2 * v4 ^ 3 * c13 +
      5 * v0 * v1 ^ 3 * v2 ^ 2 * c11 +
      5 * v0 * v1 ^ 3 * v3 * v4 * c7 +
      v1 ^ 6 + 5 * v1 ^ 2 * v2 ^ 3 * v3 * c13 +
      5 * v1 ^ 2 * v2 * v3 ^ 3 * c13 +
      v2 ^ 6 + v3 ^ 6 + v4 ^ 6
  Polynomial.X ^ 6 + (Polynomial.C p3 * Polynomial.X ^ 3 +
    Polynomial.C p2 * Polynomial.X ^ 2 + Polynomial.C p1 * Polynomial.X + Polynomial.C p0)

private lemma finSucc5_0 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (0 : Fin 6) = Polynomial.X :=
  Fin.cases_zero
private lemma finSucc5_1 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (1 : Fin 6) = Polynomial.C (X 0) :=
  Fin.cases_succ (0 : Fin 5)
private lemma finSucc5_2 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (2 : Fin 6) = Polynomial.C (X 1) :=
  Fin.cases_succ (1 : Fin 5)
private lemma finSucc5_3 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (3 : Fin 6) = Polynomial.C (X 2) :=
  Fin.cases_succ (2 : Fin 5)
private lemma finSucc5_4 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (4 : Fin 6) = Polynomial.C (X 3) :=
  Fin.cases_succ (3 : Fin 5)
private lemma finSucc5_5 :
    Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j)) (5 : Fin 6) = Polynomial.C (X 4) :=
  Fin.cases_succ (4 : Fin 5)

private lemma F_univ_eq_explicit : F_univ = F_univ_explicit := by
  simp only [F_univ, F_univ_explicit, HodgeSubmission.F, MvPolynomial.finSuccEquiv_apply,
    map_add, map_mul, map_pow, map_ofNat, eval₂Hom_X', eval₂Hom_C,
    finSucc5_0, finSucc5_1, finSucc5_2, finSucc5_3, finSucc5_4, finSucc5_5]
  generalize (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ)) = t
  generalize (Polynomial.C (X (R := ℂ) (0 : Fin 5))) = a0
  generalize (Polynomial.C (X (R := ℂ) (1 : Fin 5))) = a1
  generalize (Polynomial.C (X (R := ℂ) (2 : Fin 5))) = a2
  generalize (Polynomial.C (X (R := ℂ) (3 : Fin 5))) = a3
  generalize (Polynomial.C (X (R := ℂ) (4 : Fin 5))) = a4
  generalize (Polynomial.C (C (σ := Fin 5) (1 / 7 : ℂ))) = c7
  generalize (Polynomial.C (C (σ := Fin 5) (1 / 11 : ℂ))) = c11
  generalize (Polynomial.C (C (σ := Fin 5) (1 / 13 : ℂ))) = c13
  ring

theorem F_univ_monic : F_univ.Monic := by
  rw [F_univ_eq_explicit]
  unfold F_univ_explicit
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

private def eisensteinVals : Fin 5 → Polynomial ℂ
  | 0 => Polynomial.X + 1
  | 1 => Polynomial.C Complex.I
  | _ => 0

private lemma eisensteinVals_0 : eisensteinVals 0 = Polynomial.X + 1 := rfl
private lemma eisensteinVals_1 : eisensteinVals 1 = Polynomial.C Complex.I := rfl
private lemma eisensteinVals_2 : eisensteinVals 2 = 0 := rfl
private lemma eisensteinVals_3 : eisensteinVals 3 = 0 := rfl
private lemma eisensteinVals_4 : eisensteinVals 4 = 0 := rfl

/-- Specialization `(X1, X2, Y0, Y1, Y2) ↦ (T + 1, I, 0, 0, 0)` yielding the Eisenstein
section `X^6 + ((T + 1)^6 - 1)` in `ℂ[T][X]`. -/
private def F_eisensteinSpec : MvPolynomial (Fin 5) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C eisensteinVals

private lemma F_univ_map_eisensteinSpec :
    F_univ.map F_eisensteinSpec =
      (Polynomial.X : Polynomial (Polynomial ℂ)) ^ 6 +
        Polynomial.C ((Polynomial.X + 1) ^ 6 - 1) := by
  have hi6 : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [F_univ_eq_explicit]
  unfold F_univ_explicit
  dsimp only
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, F_eisensteinSpec, map_add, map_mul, map_pow, map_ofNat,
    eval₂Hom_X', eval₂Hom_C, eisensteinVals_0, eisensteinVals_1, eisensteinVals_2,
    eisensteinVals_3, eisensteinVals_4, mul_zero, zero_mul,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 6 ≠ 0), add_zero, zero_add, Polynomial.C_0]
  have hci : (Polynomial.C Complex.I : Polynomial ℂ) ^ 6 = -1 := by
    rw [← Polynomial.C_pow, hi6, Polynomial.C_neg, Polynomial.C_1]
  rw [← Polynomial.C_add, ← Polynomial.C_pow, ← Polynomial.C_pow, hci, ← Polynomial.C_add,
    sub_eq_add_neg]

/-- `HodgeSubmission.F` is irreducible in `ℂ[X0, X1, X2, Y0, Y1, Y2]`. -/
theorem F_irreducible : Irreducible HodgeSubmission.F := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 5)).mp
  change Irreducible F_univ
  apply F_univ_monic.irreducible_of_irreducible_map F_eisensteinSpec
  rw [F_univ_map_eisensteinSpec]
  exact HoldoutConstruction.irreducible_power_add_constant
    ((Polynomial.X + 1) ^ 6 - 1 : Polynomial ℂ)
    (by simp [Polynomial.coeff_X_add_one_pow])
    (by norm_num [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_one])
    6 (by decide)

theorem F_prime : Prime HodgeSubmission.F := F_irreducible.prime

private def smoothPt : Fin 6 → ℂ
  | 0 => 1
  | 2 => Complex.I
  | _ => 0

private lemma smoothPt_0 : smoothPt 0 = 1 := rfl
private lemma smoothPt_1 : smoothPt 1 = 0 := rfl
private lemma smoothPt_2 : smoothPt 2 = Complex.I := rfl
private lemma smoothPt_3 : smoothPt 3 = 0 := rfl
private lemma smoothPt_4 : smoothPt 4 = 0 := rfl
private lemma smoothPt_5 : smoothPt 5 = 0 := rfl

theorem F_not_dvd_pderiv_zero : ¬ HodgeSubmission.F ∣ pderiv 0 HodgeSubmission.F := by
  rintro ⟨q, hq⟩
  have hi6 : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hF0 : MvPolynomial.eval smoothPt HodgeSubmission.F = 0 := by
    simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat,
      eval_X, eval_C, smoothPt_0, smoothPt_1, smoothPt_2, smoothPt_3, smoothPt_4, smoothPt_5,
      zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 6 ≠ 0), one_pow, hi6]
    norm_num
  have hne1 : (1 : Fin 6) ≠ 0 := by decide
  have hne2 : (2 : Fin 6) ≠ 0 := by decide
  have hne3 : (3 : Fin 6) ≠ 0 := by decide
  have hne4 : (4 : Fin 6) ≠ 0 := by decide
  have hne5 : (5 : Fin 6) ≠ 0 := by decide
  have hd0 : MvPolynomial.eval smoothPt (pderiv 0 HodgeSubmission.F) = 6 := by
    simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat,
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      pderiv_C, pderiv_X_self, pderiv_X_of_ne hne1, pderiv_X_of_ne hne2,
      pderiv_X_of_ne hne3, pderiv_X_of_ne hne4, pderiv_X_of_ne hne5,
      eval_X, eval_C, smoothPt_0, smoothPt_1, smoothPt_2, smoothPt_3, smoothPt_4, smoothPt_5,
      map_zero, zero_mul, mul_zero, one_mul, mul_one,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), one_pow]
    norm_num
  have hev := congrArg (MvPolynomial.eval smoothPt) hq
  rw [map_mul, hF0, zero_mul, hd0] at hev
  norm_num at hev

end TargetProperties

section GroupAction

/-- Simultaneous transposition `(X0, Y0) ↔ (X1, Y1)`. -/
def σ01 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 0, 2, 4, 3, 5] (by decide)

/-- Simultaneous transposition `(X0, Y0) ↔ (X2, Y2)`. -/
def σ02 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 1, 0, 5, 4, 3] (by decide)

/-- Simultaneous transposition `(X1, Y1) ↔ (X2, Y2)`. -/
def σ12 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 2, 1, 3, 5, 4] (by decide)

/-- Simultaneous 3-cycle `(X0, Y0) → (X1, Y1) → (X2, Y2) → (X0, Y0)`. -/
def ρ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 2, 0, 4, 5, 3] (by decide)

/-- Global `Y`-sign involution `τ : (X, Y) ↦ (X, -Y)`. -/
def τ : Fin 6 → ℂ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ => -1

theorem τ_sq : ∀ i : Fin 6, τ i * τ i = 1 := by
  intro i
  fin_cases i <;> simp [τ]

@[simp] lemma τ_0 : τ 0 = 1 := rfl
@[simp] lemma τ_1 : τ 1 = 1 := rfl
@[simp] lemma τ_2 : τ 2 = 1 := rfl
@[simp] lemma τ_3 : τ 3 = -1 := rfl
@[simp] lemma τ_4 : τ 4 = -1 := rfl
@[simp] lemma τ_5 : τ 5 = -1 := rfl

@[simp] lemma σ01_0 : σ01 0 = 1 := rfl
@[simp] lemma σ01_1 : σ01 1 = 0 := rfl
@[simp] lemma σ01_2 : σ01 2 = 2 := rfl
@[simp] lemma σ01_3 : σ01 3 = 4 := rfl
@[simp] lemma σ01_4 : σ01 4 = 3 := rfl
@[simp] lemma σ01_5 : σ01 5 = 5 := rfl

@[simp] lemma σ02_0 : σ02 0 = 2 := rfl
@[simp] lemma σ02_1 : σ02 1 = 1 := rfl
@[simp] lemma σ02_2 : σ02 2 = 0 := rfl
@[simp] lemma σ02_3 : σ02 3 = 5 := rfl
@[simp] lemma σ02_4 : σ02 4 = 4 := rfl
@[simp] lemma σ02_5 : σ02 5 = 3 := rfl

@[simp] lemma σ12_0 : σ12 0 = 0 := rfl
@[simp] lemma σ12_1 : σ12 1 = 2 := rfl
@[simp] lemma σ12_2 : σ12 2 = 1 := rfl
@[simp] lemma σ12_3 : σ12 3 = 3 := rfl
@[simp] lemma σ12_4 : σ12 4 = 5 := rfl
@[simp] lemma σ12_5 : σ12 5 = 4 := rfl

@[simp] lemma ρ_0 : ρ 0 = 1 := rfl
@[simp] lemma ρ_1 : ρ 1 = 2 := rfl
@[simp] lemma ρ_2 : ρ 2 = 0 := rfl
@[simp] lemma ρ_3 : ρ 3 = 4 := rfl
@[simp] lemma ρ_4 : ρ 4 = 5 := rfl
@[simp] lemma ρ_5 : ρ 5 = 3 := rfl

theorem rename_σ01_F : rename σ01 HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat, rename_X, rename_C,
    σ01_0, σ01_1, σ01_2, σ01_3, σ01_4, σ01_5]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  generalize (C (σ := Fin 6) (1 / 7 : ℂ)) = c7
  generalize (C (σ := Fin 6) (1 / 11 : ℂ)) = c11
  generalize (C (σ := Fin 6) (1 / 13 : ℂ)) = c13
  ring

theorem rename_σ02_F : rename σ02 HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat, rename_X, rename_C,
    σ02_0, σ02_1, σ02_2, σ02_3, σ02_4, σ02_5]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  generalize (C (σ := Fin 6) (1 / 7 : ℂ)) = c7
  generalize (C (σ := Fin 6) (1 / 11 : ℂ)) = c11
  generalize (C (σ := Fin 6) (1 / 13 : ℂ)) = c13
  ring

theorem rename_σ12_F : rename σ12 HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat, rename_X, rename_C,
    σ12_0, σ12_1, σ12_2, σ12_3, σ12_4, σ12_5]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  generalize (C (σ := Fin 6) (1 / 7 : ℂ)) = c7
  generalize (C (σ := Fin 6) (1 / 11 : ℂ)) = c11
  generalize (C (σ := Fin 6) (1 / 13 : ℂ)) = c13
  ring

theorem rename_ρ_F : rename ρ HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat, rename_X, rename_C,
    ρ_0, ρ_1, ρ_2, ρ_3, ρ_4, ρ_5]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  generalize (C (σ := Fin 6) (1 / 7 : ℂ)) = c7
  generalize (C (σ := Fin 6) (1 / 11 : ℂ)) = c11
  generalize (C (σ := Fin 6) (1 / 13 : ℂ)) = c13
  ring

theorem signChange_τ_F : signChange τ HodgeSubmission.F = HodgeSubmission.F := by
  simp only [HodgeSubmission.F, map_add, map_mul, map_pow, map_ofNat, signChange_X, signChange_C,
    τ_0, τ_1, τ_2, τ_3, τ_4, τ_5, map_one, map_neg, one_mul]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  generalize (C (σ := Fin 6) (1 / 7 : ℂ)) = c7
  generalize (C (σ := Fin 6) (1 / 11 : ℂ)) = c11
  generalize (C (σ := Fin 6) (1 / 13 : ℂ)) = c13
  ring

theorem rename_σ01_A : rename σ01 HodgeSubmission.A = -HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_sub, map_mul, map_pow, rename_X,
    σ01_0, σ01_1, σ01_3, σ01_4]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  ring

theorem signChange_τ_A : signChange τ HodgeSubmission.A = -HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_sub, map_mul, map_pow, signChange_X,
    τ_0, τ_1, τ_3, τ_4, map_one, map_neg, one_mul]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  ring

/-- The `(01)`-even generator of the two-dimensional standard representation of `S_3`:
`B2 = X0^3 Y0^3 + X1^3 Y1^3 - 2 X2^3 Y2^3`. -/
def B2 : Poly6 :=
  X 0 ^ 3 * X 3 ^ 3 + X 1 ^ 3 * X 4 ^ 3 - 2 * X 2 ^ 3 * X 5 ^ 3

theorem B2_isHomogeneous : B2.IsHomogeneous 6 := by
  unfold B2
  have h0 : (X (R := ℂ) (0 : Fin 6) ^ 3 * X 3 ^ 3).IsHomogeneous 6 :=
    (isHomogeneous_X_pow (R := ℂ) (0 : Fin 6) 3).mul (isHomogeneous_X_pow (R := ℂ) (3 : Fin 6) 3)
  have h1 : (X (R := ℂ) (1 : Fin 6) ^ 3 * X 4 ^ 3).IsHomogeneous 6 :=
    (isHomogeneous_X_pow (R := ℂ) (1 : Fin 6) 3).mul (isHomogeneous_X_pow (R := ℂ) (4 : Fin 6) 3)
  have h2 : ((2 : Poly6) * X (R := ℂ) (2 : Fin 6) ^ 3 * X 5 ^ 3).IsHomogeneous 6 := by
    have h23 : ((2 : Poly6) * X (R := ℂ) (2 : Fin 6) ^ 3).IsHomogeneous 3 := by
      rw [show (2 : Poly6) = C (2 : ℂ) from (map_ofNat C 2).symm]
      simpa only [zero_add] using
        (isHomogeneous_C (Fin 6) (2 : ℂ)).mul (isHomogeneous_X_pow (R := ℂ) (2 : Fin 6) 3)
    exact h23.mul (isHomogeneous_X_pow (R := ℂ) (5 : Fin 6) 3)
  exact (h0.add h1).sub h2

theorem rename_σ01_B2 : rename σ01 B2 = B2 := by
  simp only [B2, map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X,
    σ01_0, σ01_1, σ01_2, σ01_3, σ01_4, σ01_5]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  ring

theorem signChange_τ_B2 : signChange τ B2 = -B2 := by
  simp only [B2, map_sub, map_add, map_mul, map_pow, map_ofNat, signChange_X,
    τ_0, τ_1, τ_2, τ_3, τ_4, τ_5, map_one, map_neg, one_mul]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  ring

theorem A_eq_B2_diff :
    HodgeSubmission.A = C (1 / 3 : ℂ) * (rename σ12 B2 - rename σ02 B2) := by
  simp only [HodgeSubmission.A, B2, map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X,
    σ12_0, σ12_1, σ12_2, σ12_3, σ12_4, σ12_5, σ02_0, σ02_1, σ02_2, σ02_3, σ02_4, σ02_5]
  have h3 : C (1 / 3 : ℂ) * (3 : Poly6) = 1 := by
    rw [show (3 : Poly6) = C (3 : ℂ) from (map_ofNat C 3).symm, ← map_mul]
    norm_num
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  generalize (C (σ := Fin 6) (1 / 3 : ℂ)) = c3 at h3 ⊢
  linear_combination (x0 ^ 3 * y0 ^ 3 - x1 ^ 3 * y1 ^ 3) * h3.symm

theorem B2_eq_A_diff :
    B2 = rename σ12 HodgeSubmission.A - rename σ02 HodgeSubmission.A := by
  simp only [HodgeSubmission.A, B2, map_sub, map_mul, map_pow, rename_X,
    σ12_0, σ12_1, σ12_3, σ12_4, σ02_0, σ02_1, σ02_3, σ02_4]
  generalize (X (R := ℂ) (0 : Fin 6)) = x0
  generalize (X (R := ℂ) (1 : Fin 6)) = x1
  generalize (X (R := ℂ) (2 : Fin 6)) = x2
  generalize (X (R := ℂ) (3 : Fin 6)) = y0
  generalize (X (R := ℂ) (4 : Fin 6)) = y1
  generalize (X (R := ℂ) (5 : Fin 6)) = y2
  ring

end GroupAction

section TranspositionReductions

/-- General `σ01`-antisymmetrization reduction: any certificate for a seed `B` whose
`σ01`-antisymmetrization is a nonzero scalar multiple of `HodgeSubmission.A` yields a
certificate for `HodgeSubmission.A`. -/
theorem hasCertificate_of_antisymmetrization {B : Poly6} {c : ℂ} (hc : c ≠ 0)
    (hB : B - rename σ01 B = C c * HodgeSubmission.A)
    (hcert : HasCertificate HodgeSubmission.F 1 B) :
    HasCertificate HodgeSubmission.F 1 HodgeSubmission.A := by
  have hren : HasCertificate HodgeSubmission.F 1 (rename σ01 B) := by
    have h := hcert.rename σ01 HodgeSubmission.F B 1
    rwa [rename_σ01_F] at h
  have hdiff : HasCertificate HodgeSubmission.F 1 (C c * HodgeSubmission.A) := by
    rw [← hB]
    exact HasCertificate.sub hcert hren
  have hscaled := HasCertificate.smul c⁻¹ hdiff
  have hinv : C c⁻¹ * (C c * HodgeSubmission.A) = HodgeSubmission.A := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rwa [hinv] at hscaled

/-- Single-monomial seed reduction: supporting `X0^3 Y0^3` alone implies the full
target `HodgeSubmission.A = X0^3 Y0^3 - X1^3 Y1^3`. -/
theorem hasCertificate_of_T0
    (h : HasCertificate HodgeSubmission.F 1 (X 0 ^ 3 * X 3 ^ 3)) :
    HasCertificate HodgeSubmission.F 1 HodgeSubmission.A := by
  apply hasCertificate_of_antisymmetrization (c := 1) one_ne_zero _ h
  simp only [HodgeSubmission.A, map_mul, map_pow, rename_X, σ01_0, σ01_3, map_one, one_mul]

/-- Exact equivalence between the `(01)`-odd target `A = X0^3 Y0^3 - X1^3 Y1^3` and the
`(01)`-even standard-sector generator `B2 = X0^3 Y0^3 + X1^3 Y1^3 - 2 X2^3 Y2^3`
(`benediamond` C1, `kmehltretter82` C3). -/
theorem hasCertificate_A_iff_B2 :
    HasCertificate HodgeSubmission.F 1 HodgeSubmission.A ↔
      HasCertificate HodgeSubmission.F 1 B2 := by
  constructor
  · intro hA
    have h12 : HasCertificate HodgeSubmission.F 1 (rename σ12 HodgeSubmission.A) := by
      have h := hA.rename σ12 HodgeSubmission.F HodgeSubmission.A 1
      rwa [rename_σ12_F] at h
    have h02 : HasCertificate HodgeSubmission.F 1 (rename σ02 HodgeSubmission.A) := by
      have h := hA.rename σ02 HodgeSubmission.F HodgeSubmission.A 1
      rwa [rename_σ02_F] at h
    rw [B2_eq_A_diff]
    exact HasCertificate.sub h12 h02
  · intro hB2
    have h12 : HasCertificate HodgeSubmission.F 1 (rename σ12 B2) := by
      have h := hB2.rename σ12 HodgeSubmission.F B2 1
      rwa [rename_σ12_F] at h
    have h02 : HasCertificate HodgeSubmission.F 1 (rename σ02 B2) := by
      have h := hB2.rename σ02 HodgeSubmission.F B2 1
      rwa [rename_σ02_F] at h
    rw [A_eq_B2_diff]
    exact HasCertificate.smul (1 / 3 : ℂ) (HasCertificate.sub h12 h02)

/-- `S_3`-orbit closure on the standard representation: supporting `T0 - T1` supports
the entire standard-representation basis `{T0 - T1, T1 - T2, T2 - T0}`. -/
theorem standard_orbit_closure
    (hA : HasCertificate HodgeSubmission.F 1 HodgeSubmission.A) :
    HasCertificate HodgeSubmission.F 1 (X 1 ^ 3 * X 4 ^ 3 - X 2 ^ 3 * X 5 ^ 3) ∧
      HasCertificate HodgeSubmission.F 1 (X 2 ^ 3 * X 5 ^ 3 - X 0 ^ 3 * X 3 ^ 3) := by
  have h1 : HasCertificate HodgeSubmission.F 1 (rename ρ HodgeSubmission.A) := by
    have h := hA.rename ρ HodgeSubmission.F HodgeSubmission.A 1
    rwa [rename_ρ_F] at h
  have h2 : HasCertificate HodgeSubmission.F 1 (rename ρ (rename ρ HodgeSubmission.A)) := by
    have h := h1.rename ρ HodgeSubmission.F (rename ρ HodgeSubmission.A) 1
    rwa [rename_ρ_F] at h
  refine ⟨?_, ?_⟩
  · simpa only [HodgeSubmission.A, map_sub, map_mul, map_pow, rename_X,
      ρ_0, ρ_1, ρ_3, ρ_4] using h1
  · simpa only [HodgeSubmission.A, map_sub, map_mul, map_pow, rename_X,
      ρ_0, ρ_1, ρ_2, ρ_3, ρ_4, ρ_5] using h2

end TranspositionReductions

end DiagonalPermutation.Symmetry
