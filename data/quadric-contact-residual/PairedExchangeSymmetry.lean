import HodgeComputer.CoordinateChanges
import Proposal.TargetGeometry

/-!
# The paired-exchange symmetry group `H` and enlarged group `Gamma_192`

This module defines the generators of the order-64 paired-exchange group
`H = ⟨τ, s0, s1, s2, σ0, σ1⟩` of Chapter 3D, §3D.8 and the index-3 enlargement
`Γ_192 = ⟨H, h1⟩`, proves the group relations (involutivity, centrality of
`P = ⟨s0, s1, s2⟩`, `s0 s1 s2 = -I_6`, `σ_i τ σ_i τ = s_i`, and `h1^3 = s1`),
proves exact invariance of `HodgeSubmission.F` and character membership of
`HodgeSubmission.A = X0^3 * Y0^3`, verifies `H`-invariance of `socFermat`,
and establishes `HasCertificate` closure under `H`-symmetries, scalar multiples,
and the exact `[χ·det]` averaging projector `projChiDet`.
-/

set_option autoImplicit false

noncomputable section

namespace QuadricContactResidual

open MvPolynomial HodgeComputer HodgeTestbed
open scoped BigOperators

/-! ### Symmetry generators of `H` and `Gamma_192` -/

/-- Sign vector for `τ : (X, Y) ↦ (X, -Y)`. -/
def tauVec : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]

/-- Sign vector for `s0 : (X0, Y0) ↦ (-X0, -Y0)`. -/
def s0Vec : Fin 6 → ℂ := ![-1, 1, 1, -1, 1, 1]

/-- Sign vector for `s1 : (X1, Y1) ↦ (-X1, -Y1)`. -/
def s1Vec : Fin 6 → ℂ := ![1, -1, 1, 1, -1, 1]

/-- Sign vector for `s2 : (X2, Y2) ↦ (-X2, -Y2)`. -/
def s2Vec : Fin 6 → ℂ := ![1, 1, -1, 1, 1, -1]

/-- Diagonal vector for `h1(ζ) : (X1, Y1) ↦ (ζ X1, ζ^5 Y1)` (for sixth roots `ζ^6 = 1`). -/
def h1Vec (ζ : ℂ) : Fin 6 → ℂ := ![1, ζ, 1, 1, ζ ^ 5, 1]

/-- Coordinate exchange `σ0 : X0 ↔ Y0`. -/
def sigma0Perm : Equiv.Perm (Fin 6) := Equiv.swap 0 3

/-- Coordinate exchange `σ1 : X1 ↔ Y1`. -/
def sigma1Perm : Equiv.Perm (Fin 6) := Equiv.swap 1 4

theorem tauVec_sq (i : Fin 6) : tauVec i * tauVec i = 1 := by
  fin_cases i <;> simp [tauVec]

theorem s0Vec_sq (i : Fin 6) : s0Vec i * s0Vec i = 1 := by
  fin_cases i <;> simp [s0Vec]

theorem s1Vec_sq (i : Fin 6) : s1Vec i * s1Vec i = 1 := by
  fin_cases i <;> simp [s1Vec]

theorem s2Vec_sq (i : Fin 6) : s2Vec i * s2Vec i = 1 := by
  fin_cases i <;> simp [s2Vec]

/-- Ring actions of the generators of `H` and `Γ_192` on `Poly`. -/
def actTau : Poly →+* Poly := signChange tauVec
def actS0 : Poly →+* Poly := signChange s0Vec
def actS1 : Poly →+* Poly := signChange s1Vec
def actS2 : Poly →+* Poly := signChange s2Vec
def actSigma0 : Poly →+* Poly := (MvPolynomial.rename sigma0Perm).toRingHom
def actSigma1 : Poly →+* Poly := (MvPolynomial.rename sigma1Perm).toRingHom
def actH1 (ζ : ℂ) : Poly →+* Poly := signChange (h1Vec ζ)

@[simp] theorem actTau_X0 : actTau X0 = X0 := by simp [actTau, X0, tauVec]
@[simp] theorem actTau_X1 : actTau X1 = X1 := by simp [actTau, X1, tauVec]
@[simp] theorem actTau_X2 : actTau X2 = X2 := by simp [actTau, X2, tauVec]
@[simp] theorem actTau_Y0 : actTau Y0 = -Y0 := by simp [actTau, Y0, tauVec]
@[simp] theorem actTau_Y1 : actTau Y1 = -Y1 := by simp [actTau, Y1, tauVec]
@[simp] theorem actTau_Y2 : actTau Y2 = -Y2 := by simp [actTau, Y2, tauVec]

@[simp] theorem actS0_X0 : actS0 X0 = -X0 := by simp [actS0, X0, s0Vec]
@[simp] theorem actS0_X1 : actS0 X1 = X1 := by simp [actS0, X1, s0Vec]
@[simp] theorem actS0_X2 : actS0 X2 = X2 := by simp [actS0, X2, s0Vec]
@[simp] theorem actS0_Y0 : actS0 Y0 = -Y0 := by simp [actS0, Y0, s0Vec]
@[simp] theorem actS0_Y1 : actS0 Y1 = Y1 := by simp [actS0, Y1, s0Vec]
@[simp] theorem actS0_Y2 : actS0 Y2 = Y2 := by simp [actS0, Y2, s0Vec]

@[simp] theorem actS1_X0 : actS1 X0 = X0 := by simp [actS1, X0, s1Vec]
@[simp] theorem actS1_X1 : actS1 X1 = -X1 := by simp [actS1, X1, s1Vec]
@[simp] theorem actS1_X2 : actS1 X2 = X2 := by simp [actS1, X2, s1Vec]
@[simp] theorem actS1_Y0 : actS1 Y0 = Y0 := by simp [actS1, Y0, s1Vec]
@[simp] theorem actS1_Y1 : actS1 Y1 = -Y1 := by simp [actS1, Y1, s1Vec]
@[simp] theorem actS1_Y2 : actS1 Y2 = Y2 := by simp [actS1, Y2, s1Vec]

@[simp] theorem actS2_X0 : actS2 X0 = X0 := by simp [actS2, X0, s2Vec]
@[simp] theorem actS2_X1 : actS2 X1 = X1 := by simp [actS2, X1, s2Vec]
@[simp] theorem actS2_X2 : actS2 X2 = -X2 := by simp [actS2, X2, s2Vec]
@[simp] theorem actS2_Y0 : actS2 Y0 = Y0 := by simp [actS2, Y0, s2Vec]
@[simp] theorem actS2_Y1 : actS2 Y1 = Y1 := by simp [actS2, Y1, s2Vec]
@[simp] theorem actS2_Y2 : actS2 Y2 = -Y2 := by simp [actS2, Y2, s2Vec]

@[simp] theorem actSigma0_X0 : actSigma0 X0 = Y0 := by simp [actSigma0, sigma0Perm, X0, Y0]
@[simp] theorem actSigma0_X1 : actSigma0 X1 = X1 := by
  simp [actSigma0, sigma0Perm, X1, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem actSigma0_X2 : actSigma0 X2 = X2 := by
  simp [actSigma0, sigma0Perm, X2, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem actSigma0_Y0 : actSigma0 Y0 = X0 := by simp [actSigma0, sigma0Perm, X0, Y0]
@[simp] theorem actSigma0_Y1 : actSigma0 Y1 = Y1 := by
  simp [actSigma0, sigma0Perm, Y1, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem actSigma0_Y2 : actSigma0 Y2 = Y2 := by
  simp [actSigma0, sigma0Perm, Y2, Equiv.swap_apply_of_ne_of_ne]

@[simp] theorem actSigma1_X0 : actSigma1 X0 = X0 := by
  simp [actSigma1, sigma1Perm, X0, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem actSigma1_X1 : actSigma1 X1 = Y1 := by simp [actSigma1, sigma1Perm, X1, Y1]
@[simp] theorem actSigma1_X2 : actSigma1 X2 = X2 := by
  simp [actSigma1, sigma1Perm, X2, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem actSigma1_Y0 : actSigma1 Y0 = Y0 := by
  simp [actSigma1, sigma1Perm, Y0, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem actSigma1_Y1 : actSigma1 Y1 = X1 := by simp [actSigma1, sigma1Perm, X1, Y1]
@[simp] theorem actSigma1_Y2 : actSigma1 Y2 = Y2 := by
  simp [actSigma1, sigma1Perm, Y2, Equiv.swap_apply_of_ne_of_ne]

@[simp] theorem actH1_X0 (ζ : ℂ) : actH1 ζ X0 = X0 := by simp [actH1, X0, h1Vec]
@[simp] theorem actH1_X1 (ζ : ℂ) : actH1 ζ X1 = C ζ * X1 := by simp [actH1, X1, h1Vec]
@[simp] theorem actH1_X2 (ζ : ℂ) : actH1 ζ X2 = X2 := by simp [actH1, X2, h1Vec]
@[simp] theorem actH1_Y0 (ζ : ℂ) : actH1 ζ Y0 = Y0 := by simp [actH1, Y0, h1Vec]
@[simp] theorem actH1_Y1 (ζ : ℂ) : actH1 ζ Y1 = C (ζ ^ 5) * Y1 := by simp [actH1, Y1, h1Vec]
@[simp] theorem actH1_Y2 (ζ : ℂ) : actH1 ζ Y2 = Y2 := by simp [actH1, Y2, h1Vec]

@[simp] theorem actTau_C (c : ℂ) : actTau (C c) = C c := signChange_C tauVec c
@[simp] theorem actS0_C (c : ℂ) : actS0 (C c) = C c := signChange_C s0Vec c
@[simp] theorem actS1_C (c : ℂ) : actS1 (C c) = C c := signChange_C s1Vec c
@[simp] theorem actS2_C (c : ℂ) : actS2 (C c) = C c := signChange_C s2Vec c
@[simp] theorem actSigma0_C (c : ℂ) : actSigma0 (C c) = C c := by
  simp [actSigma0]
@[simp] theorem actSigma1_C (c : ℂ) : actSigma1 (C c) = C c := by
  simp [actSigma1]
@[simp] theorem actH1_C (ζ c : ℂ) : actH1 ζ (C c) = C c := signChange_C (h1Vec ζ) c

/-! ### Exact group relations of `H` and `Gamma_192` -/

private theorem poly_ringHom_ext {f g : Poly →+* Poly}
    (hC : ∀ c : ℂ, f (C c) = g (C c))
    (h0 : f X0 = g X0) (h1 : f X1 = g X1) (h2 : f X2 = g X2)
    (h3 : f Y0 = g Y0) (h4 : f Y1 = g Y1) (h5 : f Y2 = g Y2) : f = g := by
  apply MvPolynomial.ringHom_ext hC
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem actTau_twice (P : Poly) : actTau (actTau P) = P := signChange_twice tauVec tauVec_sq P
theorem actS0_twice (P : Poly) : actS0 (actS0 P) = P := signChange_twice s0Vec s0Vec_sq P
theorem actS1_twice (P : Poly) : actS1 (actS1 P) = P := signChange_twice s1Vec s1Vec_sq P
theorem actS2_twice (P : Poly) : actS2 (actS2 P) = P := signChange_twice s2Vec s2Vec_sq P

theorem actSigma0_twice (P : Poly) : actSigma0 (actSigma0 P) = P := by
  have h : actSigma0.comp actSigma0 = RingHom.id Poly := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actSigma1_twice (P : Poly) : actSigma1 (actSigma1 P) = P := by
  have h : actSigma1.comp actSigma1 = RingHom.id Poly := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS0_actS1_comm (P : Poly) : actS0 (actS1 P) = actS1 (actS0 P) := by
  have h : actS0.comp actS1 = actS1.comp actS0 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS0_actS2_comm (P : Poly) : actS0 (actS2 P) = actS2 (actS0 P) := by
  have h : actS0.comp actS2 = actS2.comp actS0 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS1_actS2_comm (P : Poly) : actS1 (actS2 P) = actS2 (actS1 P) := by
  have h : actS1.comp actS2 = actS2.comp actS1 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS0_actTau_comm (P : Poly) : actS0 (actTau P) = actTau (actS0 P) := by
  have h : actS0.comp actTau = actTau.comp actS0 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS1_actTau_comm (P : Poly) : actS1 (actTau P) = actTau (actS1 P) := by
  have h : actS1.comp actTau = actTau.comp actS1 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS2_actTau_comm (P : Poly) : actS2 (actTau P) = actTau (actS2 P) := by
  have h : actS2.comp actTau = actTau.comp actS2 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS0_actSigma0_comm (P : Poly) : actS0 (actSigma0 P) = actSigma0 (actS0 P) := by
  have h : actS0.comp actSigma0 = actSigma0.comp actS0 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS1_actSigma0_comm (P : Poly) : actS1 (actSigma0 P) = actSigma0 (actS1 P) := by
  have h : actS1.comp actSigma0 = actSigma0.comp actS1 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS2_actSigma0_comm (P : Poly) : actS2 (actSigma0 P) = actSigma0 (actS2 P) := by
  have h : actS2.comp actSigma0 = actSigma0.comp actS2 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS0_actSigma1_comm (P : Poly) : actS0 (actSigma1 P) = actSigma1 (actS0 P) := by
  have h : actS0.comp actSigma1 = actSigma1.comp actS0 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS1_actSigma1_comm (P : Poly) : actS1 (actSigma1 P) = actSigma1 (actS1 P) := by
  have h : actS1.comp actSigma1 = actSigma1.comp actS1 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actS2_actSigma1_comm (P : Poly) : actS2 (actSigma1 P) = actSigma1 (actS2 P) := by
  have h : actS2.comp actSigma1 = actSigma1.comp actS2 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

theorem actSigma0_actSigma1_comm (P : Poly) :
    actSigma0 (actSigma1 P) = actSigma1 (actSigma0 P) := by
  have h : actSigma0.comp actSigma1 = actSigma1.comp actSigma0 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

/-- Central negation relation `s0 s1 s2 = -I_6`. -/
theorem actS0_actS1_actS2_eq_negId (P : Poly) :
    actS0 (actS1 (actS2 P)) = signChange (fun _ => -1) P := by
  have h : actS0.comp (actS1.comp actS2) = signChange (fun _ => -1) := by
    apply poly_ringHom_ext
    · intro c; simp
    · simp only [RingHom.comp_apply, actS2_X0, actS1_X0, actS0_X0]; simp [X0]
    · simp only [RingHom.comp_apply, actS2_X1, actS1_X1, map_neg, actS0_X1]; simp [X1]
    · simp only [RingHom.comp_apply, actS2_X2, map_neg, actS1_X2, actS0_X2]; simp [X2]
    · simp only [RingHom.comp_apply, actS2_Y0, actS1_Y0, actS0_Y0]; simp [Y0]
    · simp only [RingHom.comp_apply, actS2_Y1, actS1_Y1, map_neg, actS0_Y1]; simp [Y1]
    · simp only [RingHom.comp_apply, actS2_Y2, map_neg, actS1_Y2, actS0_Y2]; simp [Y2]
  exact DFunLike.congr_fun h P

/-- The key §3D.8 commutator relation `σ0 τ σ0 τ = s0` (showing `H / P ≅ (ℤ/2)^3`). -/
theorem actSigma0_actTau_commutator (P : Poly) :
    actSigma0 (actTau (actSigma0 (actTau P))) = actS0 P := by
  have h : actSigma0.comp (actTau.comp (actSigma0.comp actTau)) = actS0 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

/-- The key §3D.8 commutator relation `σ1 τ σ1 τ = s1`. -/
theorem actSigma1_actTau_commutator (P : Poly) :
    actSigma1 (actTau (actSigma1 (actTau P))) = actS1 P := by
  have h : actSigma1.comp (actTau.comp (actSigma1.comp actTau)) = actS1 := by
    apply poly_ringHom_ext <;> simp
  exact DFunLike.congr_fun h P

/-- Index-3 relation of `Γ_192`: for any `ζ` with `ζ^3 = -1`, `h1(ζ)^3 = s1`. -/
theorem actH1_cube_eq_actS1 (ζ : ℂ) (hζ : ζ ^ 3 = -1) (P : Poly) :
    actH1 ζ (actH1 ζ (actH1 ζ P)) = actS1 P := by
  have h15 : ζ ^ 15 = -1 := by
    calc
      ζ ^ 15 = (ζ ^ 3) ^ 5 := by ring
      _ = (-1) ^ 5 := by rw [hζ]
      _ = -1 := by norm_num
  have h : (actH1 ζ).comp ((actH1 ζ).comp (actH1 ζ)) = actS1 := by
    apply poly_ringHom_ext
    · intro c; simp
    · simp
    · simp only [RingHom.comp_apply, actH1_X1, map_mul, actH1_C, actS1_X1]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        show ζ * ζ * ζ = ζ ^ 3 by ring, hζ]
      simp
    · simp
    · simp
    · simp only [RingHom.comp_apply, actH1_Y1, map_mul, actH1_C, actS1_Y1]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        show ζ ^ 5 * ζ ^ 5 * ζ ^ 5 = ζ ^ 15 by ring, h15]
      simp
    · simp
  exact DFunLike.congr_fun h P

/-! ### Character eigenspaces for `H` and `Gamma_192` -/

/-- Joint eigenspace predicate for the six generators `(τ, s0, s1, s2, σ0, σ1)` of `H`. -/
structure IsHEigen (epsTau epsS0 epsS1 epsS2 epsSig0 epsSig1 : ℂ) (P : Poly) : Prop where
  tau : actTau P = C epsTau * P
  s0 : actS0 P = C epsS0 * P
  s1 : actS1 P = C epsS1 * P
  s2 : actS2 P = C epsS2 * P
  sigma0 : actSigma0 P = C epsSig0 * P
  sigma1 : actSigma1 P = C epsSig1 * P

/-- `H`-invariant polynomials `S^H`. -/
abbrev IsHInvariant (P : Poly) : Prop := IsHEigen 1 1 1 1 1 1 P

/-- Determinant character `S^{[det]}`: numerators of `H^4(X)^H_prim`. -/
abbrev IsDetEigen (P : Poly) : Prop := IsHEigen (-1) 1 1 1 (-1) (-1) P

/-- Target character `S^{[χ·det]}`: numerators of `H^4(X)[χ]` (contains `A = X0^3 Y0^3`). -/
abbrev IsChiDetEigen (P : Poly) : Prop := IsHEigen (-1) 1 1 1 1 1 P

/-- Residual character `S^{[χ]}`: `+1` on `τ, s0, s1, s2` and `-1` on `σ0, σ1`. -/
abbrev IsChiEigen (P : Poly) : Prop := IsHEigen 1 1 1 1 (-1) (-1) P

/-- `Γ_192`-invariant polynomials: `H`-invariant and fixed by `h1(ζ)` for every `ζ^6 = 1`. -/
def IsGamma192Invariant (P : Poly) : Prop :=
  IsHInvariant P ∧ ∀ ζ : ℂ, ζ ^ 6 = 1 → actH1 ζ P = P

theorem IsHEigen.add {t a b c u v : ℂ} {P Q : Poly}
    (hP : IsHEigen t a b c u v P) (hQ : IsHEigen t a b c u v Q) :
    IsHEigen t a b c u v (P + Q) where
  tau := by rw [map_add, hP.tau, hQ.tau, mul_add]
  s0 := by rw [map_add, hP.s0, hQ.s0, mul_add]
  s1 := by rw [map_add, hP.s1, hQ.s1, mul_add]
  s2 := by rw [map_add, hP.s2, hQ.s2, mul_add]
  sigma0 := by rw [map_add, hP.sigma0, hQ.sigma0, mul_add]
  sigma1 := by rw [map_add, hP.sigma1, hQ.sigma1, mul_add]

theorem IsHEigen.sub {t a b c u v : ℂ} {P Q : Poly}
    (hP : IsHEigen t a b c u v P) (hQ : IsHEigen t a b c u v Q) :
    IsHEigen t a b c u v (P - Q) where
  tau := by rw [map_sub, hP.tau, hQ.tau, mul_sub]
  s0 := by rw [map_sub, hP.s0, hQ.s0, mul_sub]
  s1 := by rw [map_sub, hP.s1, hQ.s1, mul_sub]
  s2 := by rw [map_sub, hP.s2, hQ.s2, mul_sub]
  sigma0 := by rw [map_sub, hP.sigma0, hQ.sigma0, mul_sub]
  sigma1 := by rw [map_sub, hP.sigma1, hQ.sigma1, mul_sub]

theorem IsHEigen.neg {t a b c u v : ℂ} {P : Poly} (hP : IsHEigen t a b c u v P) :
    IsHEigen t a b c u v (-P) where
  tau := by rw [map_neg, hP.tau, mul_neg]
  s0 := by rw [map_neg, hP.s0, mul_neg]
  s1 := by rw [map_neg, hP.s1, mul_neg]
  s2 := by rw [map_neg, hP.s2, mul_neg]
  sigma0 := by rw [map_neg, hP.sigma0, mul_neg]
  sigma1 := by rw [map_neg, hP.sigma1, mul_neg]

theorem IsHEigen.C_mul {t a b c u v : ℂ} {P : Poly} (k : ℂ) (hP : IsHEigen t a b c u v P) :
    IsHEigen t a b c u v (C k * P) where
  tau := by rw [map_mul, actTau_C, hP.tau]; ring
  s0 := by rw [map_mul, actS0_C, hP.s0]; ring
  s1 := by rw [map_mul, actS1_C, hP.s1]; ring
  s2 := by rw [map_mul, actS2_C, hP.s2]; ring
  sigma0 := by rw [map_mul, actSigma0_C, hP.sigma0]; ring
  sigma1 := by rw [map_mul, actSigma1_C, hP.sigma1]; ring

theorem IsHEigen.mul {t1 a1 b1 c1 u1 v1 t2 a2 b2 c2 u2 v2 : ℂ} {P Q : Poly}
    (hP : IsHEigen t1 a1 b1 c1 u1 v1 P) (hQ : IsHEigen t2 a2 b2 c2 u2 v2 Q) :
    IsHEigen (t1 * t2) (a1 * a2) (b1 * b2) (c1 * c2) (u1 * u2) (v1 * v2) (P * Q) where
  tau := by rw [map_mul, hP.tau, hQ.tau, map_mul]; ring
  s0 := by rw [map_mul, hP.s0, hQ.s0, map_mul]; ring
  s1 := by rw [map_mul, hP.s1, hQ.s1, map_mul]; ring
  s2 := by rw [map_mul, hP.s2, hQ.s2, map_mul]; ring
  sigma0 := by rw [map_mul, hP.sigma0, hQ.sigma0, map_mul]; ring
  sigma1 := by rw [map_mul, hP.sigma1, hQ.sigma1, map_mul]; ring

theorem IsHInvariant.actTau_eq {P : Poly} (h : IsHInvariant P) : actTau P = P := by
  simpa using h.tau

theorem IsHInvariant.actS0_eq {P : Poly} (h : IsHInvariant P) : actS0 P = P := by
  simpa using h.s0

theorem IsHInvariant.actS1_eq {P : Poly} (h : IsHInvariant P) : actS1 P = P := by
  simpa using h.s1

theorem IsHInvariant.actS2_eq {P : Poly} (h : IsHInvariant P) : actS2 P = P := by
  simpa using h.s2

theorem IsHInvariant.actSigma0_eq {P : Poly} (h : IsHInvariant P) : actSigma0 P = P := by
  simpa using h.sigma0

theorem IsHInvariant.actSigma1_eq {P : Poly} (h : IsHInvariant P) : actSigma1 P = P := by
  simpa using h.sigma1

theorem IsHInvariant.mul_inv {P Q : Poly} (hP : IsHInvariant P) (hQ : IsHInvariant Q) :
    IsHInvariant (P * Q) := by
  simpa using hP.mul hQ

theorem IsHInvariant.pow_inv {P : Poly} (hP : IsHInvariant P) (k : ℕ) :
    IsHInvariant (P ^ k) := by
  induction k with
  | zero =>
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
      rw [pow_succ]
      exact ih.mul_inv hP

/-! ### Exact invariance of `F_fermat`, `targetF`, `HodgeSubmission.F`, `targetA`, and `D8_star` -/

theorem u0_isHInvariant : IsHInvariant u0 := by
  refine ⟨by simp [u0], by simp [u0], by simp [u0], by simp [u0], ?_, by simp [u0]⟩
  simp [u0]; ring

theorem u1_isHInvariant : IsHInvariant u1 := by
  refine ⟨by simp [u1], by simp [u1], by simp [u1], by simp [u1], by simp [u1], ?_⟩
  simp [u1]; ring

theorem u2_isHInvariant : IsHInvariant u2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [u2]

theorem v2_isHInvariant : IsHInvariant v2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [v2]

theorem p0_isChiDetEigen : IsChiDetEigen p0 := by
  refine ⟨by simp [p0], by simp [p0], by simp [p0], by simp [p0], ?_, by simp [p0]⟩
  simp [p0]; ring

theorem p1_isChiDetEigen : IsChiDetEigen p1 := by
  refine ⟨by simp [p1], by simp [p1], by simp [p1], by simp [p1], by simp [p1], ?_⟩
  simp [p1]; ring

theorem t2_isChiDetEigen : IsChiDetEigen t2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [t2]

theorem p0_sq_isHInvariant : IsHInvariant (p0 ^ 2) := by
  rw [sq]
  simpa using p0_isChiDetEigen.mul p0_isChiDetEigen

theorem p1_sq_isHInvariant : IsHInvariant (p1 ^ 2) := by
  rw [sq]
  simpa using p1_isChiDetEigen.mul p1_isChiDetEigen

theorem t2_sq_isHInvariant : IsHInvariant (t2 ^ 2) := by
  rw [sq]
  simpa using t2_isChiDetEigen.mul t2_isChiDetEigen

theorem p0_mul_p1_isHInvariant : IsHInvariant (p0 * p1) := by
  simpa using p0_isChiDetEigen.mul p1_isChiDetEigen

theorem p1_mul_t2_isHInvariant : IsHInvariant (p1 * t2) := by
  simpa using p1_isChiDetEigen.mul t2_isChiDetEigen

theorem F_fermat_isHInvariant : IsHInvariant F_fermat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [F_fermat] <;> ring

theorem Q_cross_isHInvariant : IsHInvariant Q_cross := by
  have hQ : Q_cross = u0 * (p0 ^ 2 + p1 ^ 2 + p1 * t2 + t2 ^ 2) := by
    simp only [Q_cross, u0, p0, p1, t2]
    ring
  rw [hQ]
  exact u0_isHInvariant.mul_inv
    (((p0_sq_isHInvariant.add p1_sq_isHInvariant).add p1_mul_t2_isHInvariant).add
      t2_sq_isHInvariant)

theorem Q_mix_isHInvariant : IsHInvariant Q_mix := by
  have hQ : Q_mix = (p0 * p1) * (u2 + C 2 * v2) := by
    simp only [Q_mix, p0, p1, u2, v2]
    ring
  rw [hQ]
  exact p0_mul_p1_isHInvariant.mul_inv (u2_isHInvariant.add (v2_isHInvariant.C_mul 2))

theorem targetF_isHInvariant : IsHInvariant targetF := by
  unfold targetF
  exact (F_fermat_isHInvariant.add (Q_cross_isHInvariant.C_mul 5)).add
    (Q_mix_isHInvariant.C_mul (5 / 7 : ℂ))

theorem HodgeSubmission_F_isHInvariant : IsHInvariant HodgeSubmission.F := by
  rw [← targetF_eq]
  exact targetF_isHInvariant

theorem actH1_p1 (ζ : ℂ) (hζ : ζ ^ 6 = 1) : actH1 ζ p1 = p1 := by
  simp only [p1, map_mul, actH1_X1, actH1_Y1]
  have hpow : C ζ * C (ζ ^ 5) = (1 : Poly) := by
    rw [← map_mul, show ζ * ζ ^ 5 = ζ ^ 6 by ring, hζ, map_one]
  calc
    C ζ * X1 * (C (ζ ^ 5) * Y1) = (C ζ * C (ζ ^ 5)) * (X1 * Y1) := by ring
    _ = X1 * Y1 := by rw [hpow, one_mul]

theorem actH1_w1 (ζ : ℂ) (hζ : ζ ^ 6 = 1) : actH1 ζ w1 = w1 := by
  have hC1 : (C ζ : Poly) ^ 6 = 1 := by rw [← map_pow, hζ, map_one]
  have hC2 : ((C ζ : Poly) ^ 5) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hC1, one_pow]
  simp only [w1, map_add, map_pow, actH1_X1, actH1_Y1, mul_pow, hC1, hC2, one_mul]

theorem F_fermat_isGamma192Invariant : IsGamma192Invariant F_fermat := by
  refine ⟨F_fermat_isHInvariant, fun ζ hζ => ?_⟩
  have hC1 : (C ζ : Poly) ^ 6 = 1 := by rw [← map_pow, hζ, map_one]
  have hC2 : ((C ζ : Poly) ^ 5) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hC1, one_pow]
  simp only [F_fermat, map_add, map_pow, actH1_X0, actH1_X1, actH1_X2,
    actH1_Y0, actH1_Y1, actH1_Y2, mul_pow, hC1, hC2, one_mul]

theorem targetF_isGamma192Invariant : IsGamma192Invariant targetF := by
  refine ⟨targetF_isHInvariant, fun ζ hζ => ?_⟩
  rw [targetF_gamma192_linear]
  simp only [map_add, map_mul, map_pow, actH1_w1 ζ hζ, actH1_p1 ζ hζ, actH1_C]
  have hu0 : actH1 ζ u0 = u0 := by simp [u0]
  have hp0 : actH1 ζ p0 = p0 := by simp [p0]
  have hu2 : actH1 ζ u2 = u2 := by simp [u2]
  have hv2 : actH1 ζ v2 = v2 := by simp [v2]
  have ht2 : actH1 ζ t2 = t2 := by simp [t2]
  rw [hu0, hp0, hu2, hv2, ht2]

theorem HodgeSubmission_F_isGamma192Invariant : IsGamma192Invariant HodgeSubmission.F := by
  rw [← targetF_eq]
  exact targetF_isGamma192Invariant

/-- `targetA = X0^3 * Y0^3` lies in `S_6^{[χ·det]}`: odd under `τ`, even under `s0, s1, s2, σ0, σ1`. -/
theorem targetA_isChiDetEigen : IsChiDetEigen targetA := by
  have hA : targetA = p0 ^ 2 * p0 := by
    simp only [targetA, p0]
    ring
  rw [hA]
  simpa using p0_sq_isHInvariant.mul p0_isChiDetEigen

theorem HodgeSubmission_A_isChiDetEigen : IsChiDetEigen HodgeSubmission.A := by
  rw [← targetA_eq]
  exact targetA_isChiDetEigen

/-- `targetA` is also fixed by `h1`, placing its residue in the `(22, 51, 22)` subsector of `Γ_192`. -/
theorem targetA_actH1 (ζ : ℂ) : actH1 ζ targetA = targetA := by
  simp [targetA]

theorem G_S_isHInvariant : IsHInvariant G_S := by
  unfold G_S
  exact ((u0_isHInvariant.pow_inv 2).C_mul 3 |>.add (p0_sq_isHInvariant.C_mul 2)).add
    (((p1_sq_isHInvariant.add p1_mul_t2_isHInvariant).add t2_sq_isHInvariant).C_mul 5)

theorem G_P_isChiDetEigen : IsChiDetEigen G_P := by
  unfold G_P
  have h1 : IsChiDetEigen (C 4 * u0 * p0) := by
    rw [mul_assoc]
    simpa using (u0_isHInvariant.mul p0_isChiDetEigen).C_mul 4
  have h2 : IsChiDetEigen (C (5 / 7 : ℂ) * p1 * (u2 + C 2 * v2)) := by
    rw [mul_assoc]
    simpa using (p1_isChiDetEigen.mul (u2_isHInvariant.add (v2_isHInvariant.C_mul 2))).C_mul
      (5 / 7 : ℂ)
  exact h1.add h2

theorem D8_star_isHInvariant : IsHInvariant D8_star := by
  unfold D8_star
  have h1 : IsHInvariant (C 4 * G_S ^ 2) := (G_S_isHInvariant.pow_inv 2).C_mul 4
  have h2 : IsHInvariant (G_P ^ 2) := by
    rw [sq]
    simpa using G_P_isChiDetEigen.mul G_P_isChiDetEigen
  exact h1.sub h2

/-! ### `H`-invariance of the Fermat socle functional `socFermat` -/

theorem socFermat_signChange (s : Fin 6 → ℂ) (hs : ∀ i, s i * s i = 1) (P : Poly) :
    socFermat (signChange s P) = socFermat P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
      have hsm : signChange s (monomial d a) =
          monomial d (a * ∏ i : Fin 6, s i ^ d i) := by
        rw [monomial_eq, map_mul, signChange_C, Finsupp.prod_of_support_subset _
          (Finset.subset_univ d.support) _ (fun _ _ => pow_zero _), map_prod]
        simp_rw [map_pow, signChange_X, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
        rw [← mul_assoc, ← map_mul, monomial_eq, Finsupp.prod_of_support_subset _
          (Finset.subset_univ d.support) _ (fun _ _ => pow_zero _)]
      change (signChange s (monomial d a)).coeff fermatSocleMonom =
        (monomial d a).coeff fermatSocleMonom
      rw [hsm, coeff_monomial, coeff_monomial]
      split_ifs with hdm
      · subst hdm
        have hprod : (∏ i : Fin 6, s i ^ fermatSocleMonom i) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          rw [fermatSocleMonom_apply]
          calc
            s i ^ 4 = (s i * s i) * (s i * s i) := by ring
            _ = 1 * 1 := by rw [hs i]
            _ = 1 := one_mul 1
        rw [hprod, mul_one]
      · rfl
  | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]

theorem socFermat_rename (e : Equiv.Perm (Fin 6)) (P : Poly) :
    socFermat (MvPolynomial.rename e P) = socFermat P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
      change (MvPolynomial.rename e (monomial d a)).coeff fermatSocleMonom =
        (monomial d a).coeff fermatSocleMonom
      rw [rename_monomial, coeff_monomial, coeff_monomial]
      have hiff : Finsupp.mapDomain e d = fermatSocleMonom ↔ d = fermatSocleMonom := by
        constructor
        · intro h
          ext i
          have hi := congrArg (fun f : Fin 6 →₀ ℕ => f (e i)) h
          rw [Finsupp.mapDomain_equiv_apply, e.symm_apply_apply] at hi
          simpa [fermatSocleMonom_apply] using hi
        · intro h
          subst h
          ext i
          rw [Finsupp.mapDomain_equiv_apply]
          simp [fermatSocleMonom_apply]
      simp only [hiff]
  | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]

theorem socFermat_actTau (P : Poly) : socFermat (actTau P) = socFermat P :=
  socFermat_signChange tauVec tauVec_sq P

theorem socFermat_actS0 (P : Poly) : socFermat (actS0 P) = socFermat P :=
  socFermat_signChange s0Vec s0Vec_sq P

theorem socFermat_actS1 (P : Poly) : socFermat (actS1 P) = socFermat P :=
  socFermat_signChange s1Vec s1Vec_sq P

theorem socFermat_actS2 (P : Poly) : socFermat (actS2 P) = socFermat P :=
  socFermat_signChange s2Vec s2Vec_sq P

theorem socFermat_actSigma0 (P : Poly) : socFermat (actSigma0 P) = socFermat P :=
  socFermat_rename sigma0Perm P

theorem socFermat_actSigma1 (P : Poly) : socFermat (actSigma1 P) = socFermat P :=
  socFermat_rename sigma1Perm P

/-! ### Certificate closure under `H`-symmetries, scalar multiplication, and `[χ·det]` projection -/

theorem hasCertificate_signChange {n : ℕ} (s : Fin (n + 1) → ℂ) (hs : ∀ i, s i * s i = 1)
    {F A : AmbientPoly n} {q : ℕ} (h : HasCertificate F q A) :
    HasCertificate (HodgeComputer.signChange s F) q (HodgeComputer.signChange s A) := by
  obtain ⟨D, N, Q, hv⟩ := h
  exact (hv.sign_change s hs).hasCertificate

theorem verify_C_mul {n : ℕ} {F A D Q : AmbientPoly n} {d q : ℕ}
    {N : Fin (n + 1) → AmbientPoly n} (c : ℂ) (h : Verify F A d q D N Q) :
    Verify F (C c * A) d q D (fun i => C c * N i) (C c * Q) where
  hypersurface_ne_zero := h.hypersurface_ne_zero
  hypersurface_homogeneous := h.hypersurface_homogeneous
  source_homogeneous := h.source_homogeneous.C_mul c
  denominator_ne_zero := h.denominator_ne_zero
  denominator_homogeneous := h.denominator_homogeneous
  numerator_homogeneous := fun i => (h.numerator_homogeneous i).C_mul c
  denominator_legal := h.denominator_legal
  identity := by
    have hdir : directional F (fun i => C c * N i) = C c * directional F N :=
      directional_mul F (C c) N
    have hdiv : divergence (fun i => C c * N i) = C c * divergence N := by
      simp only [divergence, pderiv_C_mul, Finset.mul_sum]
    have hdivN : divergenceNumerator D (fun i => C c * N i) = C c * divergenceNumerator D N := by
      simp only [divergenceNumerator, hdiv, directional_mul]
      ring
    have hdef : defect F (C c * A) D q (fun i => C c * N i) = C c * defect F A D q N := by
      simp only [defect, hdir, hdivN]
      ring
    rw [hdef, h.identity]
    ring

theorem hasCertificate_C_mul {n : ℕ} {F A : AmbientPoly n} {q : ℕ}
    (c : ℂ) (h : HasCertificate F q A) : HasCertificate F q (C c * A) := by
  obtain ⟨D, N, Q, hv⟩ := h
  exact (verify_C_mul c hv).hasCertificate

theorem hasCertificate_neg {n : ℕ} {F A : AmbientPoly n} {q : ℕ}
    (h : HasCertificate F q A) : HasCertificate F q (-A) := by
  have hneg : -A = C (-1 : ℂ) * A := by simp
  rw [hneg]
  exact hasCertificate_C_mul (-1) h

theorem hasCertificate_sub {n : ℕ} {F A B : AmbientPoly n} {q : ℕ}
    (hA : HasCertificate F q A) (hB : HasCertificate F q B) : HasCertificate F q (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add (hasCertificate_neg hB)

theorem hasCertificate_of_signChange_invariant {n : ℕ} (s : Fin (n + 1) → ℂ)
    (hs : ∀ i, s i * s i = 1) {F A : AmbientPoly n} {q : ℕ}
    (hF : HodgeComputer.signChange s F = F) (h : HasCertificate F q A) :
    HasCertificate F q (HodgeComputer.signChange s A) := by
  have h' := hasCertificate_signChange s hs h
  rwa [hF] at h'

theorem hasCertificate_of_rename_invariant {n : ℕ} (e : Equiv.Perm (Fin (n + 1)))
    {F A : AmbientPoly n} {q : ℕ} (hF : MvPolynomial.rename e F = F)
    (h : HasCertificate F q A) : HasCertificate F q (MvPolynomial.rename e A) := by
  have h' := HasCertificate.rename e F A q h
  rwa [hF] at h'

/-- Two-term averaging operators along the six generators of `H`. -/
def avgS0 (P : Poly) : Poly := C (1 / 2 : ℂ) * (P + actS0 P)
def avgS1 (P : Poly) : Poly := C (1 / 2 : ℂ) * (P + actS1 P)
def avgS2 (P : Poly) : Poly := C (1 / 2 : ℂ) * (P + actS2 P)
def avgNegTau (P : Poly) : Poly := C (1 / 2 : ℂ) * (P - actTau P)
def avgSigma0 (P : Poly) : Poly := C (1 / 2 : ℂ) * (P + actSigma0 P)
def avgSigma1 (P : Poly) : Poly := C (1 / 2 : ℂ) * (P + actSigma1 P)

/-- Exact group projector `e_{χ·det} = (1 / |H|) ∑_{g ∈ H} (χ·det)(g) g` onto `S^{[χ·det]}`,
factored by first projecting onto `P`-invariants (where `τ, σ0, σ1` commute). -/
def projChiDet (P : Poly) : Poly :=
  avgSigma1 (avgSigma0 (avgNegTau (avgS2 (avgS1 (avgS0 P)))))

theorem projChiDet_isChiDetEigen (P : Poly) : IsChiDetEigen (projChiDet P) := by
  set P1 : Poly := avgS0 P
  have hP1_s0 : actS0 P1 = P1 := by
    simp only [P1, avgS0, map_mul, map_add, actS0_C, actS0_twice]; ring
  set P2 : Poly := avgS1 P1
  have hP2_s0 : actS0 P2 = P2 := by
    simp only [P2, avgS1, map_mul, map_add, actS0_C, actS0_actS1_comm, hP1_s0]
  have hP2_s1 : actS1 P2 = P2 := by
    simp only [P2, avgS1, map_mul, map_add, actS1_C, actS1_twice]; ring
  set P3 : Poly := avgS2 P2
  have hP3_s0 : actS0 P3 = P3 := by
    simp only [P3, avgS2, map_mul, map_add, actS0_C, actS0_actS2_comm, hP2_s0]
  have hP3_s1 : actS1 P3 = P3 := by
    simp only [P3, avgS2, map_mul, map_add, actS1_C, actS1_actS2_comm, hP2_s1]
  have hP3_s2 : actS2 P3 = P3 := by
    simp only [P3, avgS2, map_mul, map_add, actS2_C, actS2_twice]; ring
  set P4 : Poly := avgNegTau P3
  have hP4_s0 : actS0 P4 = P4 := by
    simp only [P4, avgNegTau, map_mul, map_sub, actS0_C, actS0_actTau_comm, hP3_s0]
  have hP4_s1 : actS1 P4 = P4 := by
    simp only [P4, avgNegTau, map_mul, map_sub, actS1_C, actS1_actTau_comm, hP3_s1]
  have hP4_s2 : actS2 P4 = P4 := by
    simp only [P4, avgNegTau, map_mul, map_sub, actS2_C, actS2_actTau_comm, hP3_s2]
  have hP4_tau : actTau P4 = -P4 := by
    simp only [P4, avgNegTau, map_mul, map_sub, actTau_C, actTau_twice]; ring
  set P5 : Poly := avgSigma0 P4
  have hP5_s0 : actS0 P5 = P5 := by
    simp only [P5, avgSigma0, map_mul, map_add, actS0_C, actS0_actSigma0_comm, hP4_s0]
  have hP5_s1 : actS1 P5 = P5 := by
    simp only [P5, avgSigma0, map_mul, map_add, actS1_C, actS1_actSigma0_comm, hP4_s1]
  have hP5_s2 : actS2 P5 = P5 := by
    simp only [P5, avgSigma0, map_mul, map_add, actS2_C, actS2_actSigma0_comm, hP4_s2]
  have hP5_tau : actTau P5 = -P5 := by
    have hcomm : actTau (actSigma0 P4) = -actSigma0 P4 := by
      have h1 := actSigma0_actTau_commutator P4
      rw [hP4_s0, hP4_tau, map_neg] at h1
      have h2 := congrArg actSigma0 h1
      rw [actSigma0_twice, map_neg] at h2
      exact neg_eq_iff_eq_neg.mp h2
    simp only [P5, avgSigma0, map_mul, map_add, actTau_C, hP4_tau, hcomm]; ring
  have hP5_sig0 : actSigma0 P5 = P5 := by
    simp only [P5, avgSigma0, map_mul, map_add, actSigma0_C, actSigma0_twice]; ring
  set P6 : Poly := avgSigma1 P5
  have hP6_s0 : actS0 P6 = P6 := by
    simp only [P6, avgSigma1, map_mul, map_add, actS0_C, actS0_actSigma1_comm, hP5_s0]
  have hP6_s1 : actS1 P6 = P6 := by
    simp only [P6, avgSigma1, map_mul, map_add, actS1_C, actS1_actSigma1_comm, hP5_s1]
  have hP6_s2 : actS2 P6 = P6 := by
    simp only [P6, avgSigma1, map_mul, map_add, actS2_C, actS2_actSigma1_comm, hP5_s2]
  have hP6_tau : actTau P6 = -P6 := by
    have hcomm : actTau (actSigma1 P5) = -actSigma1 P5 := by
      have h1 := actSigma1_actTau_commutator P5
      rw [hP5_s1, hP5_tau, map_neg] at h1
      have h2 := congrArg actSigma1 h1
      rw [actSigma1_twice, map_neg] at h2
      exact neg_eq_iff_eq_neg.mp h2
    simp only [P6, avgSigma1, map_mul, map_add, actTau_C, hP5_tau, hcomm]; ring
  have hP6_sig0 : actSigma0 P6 = P6 := by
    simp only [P6, avgSigma1, map_mul, map_add, actSigma0_C, actSigma0_actSigma1_comm, hP5_sig0]
  have hP6_sig1 : actSigma1 P6 = P6 := by
    simp only [P6, avgSigma1, map_mul, map_add, actSigma1_C, actSigma1_twice]; ring
  change IsChiDetEigen P6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hP6_tau
  · simpa using hP6_s0
  · simpa using hP6_s1
  · simpa using hP6_s2
  · simpa using hP6_sig0
  · simpa using hP6_sig1

theorem projChiDet_eq_self {P : Poly} (hP : IsChiDetEigen P) : projChiDet P = P := by
  have hhalf : C (1 / 2 : ℂ) * (P + P) = P := by
    have h2 : C (1 / 2 : ℂ) * C (2 : ℂ) = (1 : Poly) := by
      rw [← map_mul]; norm_num
    calc
      C (1 / 2 : ℂ) * (P + P) = (C (1 / 2 : ℂ) * C (2 : ℂ)) * P := by
        simp only [map_ofNat]; ring
      _ = P := by rw [h2, one_mul]
  have hs0 : avgS0 P = P := by simp only [avgS0, hP.s0, map_one, one_mul, hhalf]
  have hs1 : avgS1 P = P := by simp only [avgS1, hP.s1, map_one, one_mul, hhalf]
  have hs2 : avgS2 P = P := by simp only [avgS2, hP.s2, map_one, one_mul, hhalf]
  have htau : avgNegTau P = P := by
    simp only [avgNegTau, hP.tau, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, hhalf]
  have hsig0 : avgSigma0 P = P := by simp only [avgSigma0, hP.sigma0, map_one, one_mul, hhalf]
  have hsig1 : avgSigma1 P = P := by simp only [avgSigma1, hP.sigma1, map_one, one_mul, hhalf]
  simp only [projChiDet, hs0, hs1, hs2, htau, hsig0, hsig1]

theorem hasCertificate_projChiDet {F A : Poly} {q : ℕ}
    (hF : IsHInvariant F) (hA : HasCertificate F q A) :
    HasCertificate F q (projChiDet A) := by
  have h1 : HasCertificate F q (avgS0 A) :=
    hasCertificate_C_mul (1 / 2)
      (hA.add (hasCertificate_of_signChange_invariant s0Vec s0Vec_sq hF.actS0_eq hA))
  have h2 : HasCertificate F q (avgS1 (avgS0 A)) :=
    hasCertificate_C_mul (1 / 2)
      (h1.add (hasCertificate_of_signChange_invariant s1Vec s1Vec_sq hF.actS1_eq h1))
  have h3 : HasCertificate F q (avgS2 (avgS1 (avgS0 A))) :=
    hasCertificate_C_mul (1 / 2)
      (h2.add (hasCertificate_of_signChange_invariant s2Vec s2Vec_sq hF.actS2_eq h2))
  have h4 : HasCertificate F q (avgNegTau (avgS2 (avgS1 (avgS0 A)))) :=
    hasCertificate_C_mul (1 / 2)
      (hasCertificate_sub h3
        (hasCertificate_of_signChange_invariant tauVec tauVec_sq hF.actTau_eq h3))
  have h5 : HasCertificate F q (avgSigma0 (avgNegTau (avgS2 (avgS1 (avgS0 A))))) :=
    hasCertificate_C_mul (1 / 2)
      (h4.add (hasCertificate_of_rename_invariant sigma0Perm hF.actSigma0_eq h4))
  exact hasCertificate_C_mul (1 / 2)
    (h5.add (hasCertificate_of_rename_invariant sigma1Perm hF.actSigma1_eq h5))

end QuadricContactResidual
