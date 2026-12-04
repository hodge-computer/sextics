import Proposal.PairedExchangeSymmetry

/-!
# Split quadric sections, the §3D.8 deformation family, Fermat nodality, and the seed data

This module formalizes the polynomial and geometric algebra of Chapter 3D, §3D.8:
- The split quadrics `q_s = δ0 + s δ1`, `q_{-s} = δ0 - s δ1`, and the `H`-invariant
  quartic `q_s q_{-s} = δ0^2 - s^2 δ1^2`;
- The deformed family `F' = F - R q_s q_{-s}` over `𝒦 = S_2^H × 𝔾_m`;
- Exact §3D.8 tangent-variation cancellation (Eq. (1) & Eq. (4)), two-form pairing
  symmetrization (`δ1 q_{-s} ↦ δ0 δ1`), and Remark 2's `(δ1, δ0, -s^2 R, s⁻¹)` duality;
- The six-node base locus `L = {X0 = Y0 = X1 = Y1 = 0}`, transversality of `targetF`
  along `L`, and a complete proof of Fermat nodality (`Sing(Y_2) ⊆ L` at `F_0, s = 2`);
- The exact §3D.8 seed `(F_star, R_seed, F_seed_prime, lambda_seed)`, including exact
  `H`-character properties and mod-5 reduction to the smooth Fermat sextic;
- Exact certification that the `r_0 = -1/2` K3-quartic slice (Comment 4) develops a
  singularity at `P_+ = [1 : 0 : 0 : i : 0 : 0]` and thus lies outside §3D.8's smooth locus.
-/

set_option autoImplicit false

noncomputable section

namespace QuadricContactResidual

open MvPolynomial HodgeComputer
open scoped BigOperators

/-! ### Split quadrics and the `H`-invariant deformed family `F' = F - R q_s q_{-s}` -/

/-- `δ0 = X0^2 - Y0^2`, anti-invariant under `σ0` and fixed by the other generators of `H`. -/
def delta0 : Poly := X0 ^ 2 - Y0 ^ 2

/-- `δ1 = X1^2 - Y1^2`, anti-invariant under `σ1` and fixed by the other generators of `H`. -/
def delta1 : Poly := X1 ^ 2 - Y1 ^ 2

/-- The rank-4 split quadric `q_s = δ0 + s δ1`. -/
def q_s (s : ℂ) : Poly := delta0 + C s * delta1

/-- The conjugate split quadric `q_{-s} = δ0 - s δ1`. -/
def q_neg_s (s : ℂ) : Poly := delta0 - C s * delta1

/-- The `H`-invariant quartic `q_s q_{-s} = δ0^2 - s^2 δ1^2`. -/
def quartic (s : ℂ) : Poly := q_s s * q_neg_s s

/-- Basis of the 4-dimensional space `S_2^H` of `H`-invariant quadrics. -/
def r0_basis : Poly := X0 ^ 2 + Y0 ^ 2
def r1_basis : Poly := X1 ^ 2 + Y1 ^ 2
def r2_basis : Poly := X2 ^ 2
def r3_basis : Poly := Y2 ^ 2

/-- General `H`-invariant quadric `R = r0(X0^2+Y0^2) + r1(X1^2+Y1^2) + r2 X2^2 + r3 Y2^2`. -/
def quadricR (r0 r1 r2 r3 : ℂ) : Poly :=
  C r0 * r0_basis + C r1 * r1_basis + C r2 * r2_basis + C r3 * r3_basis

/-- The §3D.8 deformed sextic fourfold `F' = F - R q_s q_{-s}`. -/
def deformedF (F R : Poly) (s : ℂ) : Poly :=
  F - R * quartic s

theorem quartic_eq (s : ℂ) : quartic s = delta0 ^ 2 - C (s ^ 2) * delta1 ^ 2 := by
  simp only [quartic, q_s, q_neg_s, map_pow]
  ring

private theorem isHomogeneous_X_pow' (i : Fin 6) (k : ℕ) :
    (MvPolynomial.X (R := ℂ) i ^ k).IsHomogeneous k := by
  simpa using (isHomogeneous_X ℂ i).pow k

private theorem isHomogeneous_C_mul' {P : Poly} {k : ℕ} (c : ℂ)
    (h : P.IsHomogeneous k) : (C c * P).IsHomogeneous k := by
  simpa using (isHomogeneous_C (Fin 6) c).mul h

theorem delta0_isHomogeneous : delta0.IsHomogeneous 2 := by
  unfold delta0 X0 Y0
  exact (isHomogeneous_X_pow' 0 2).sub (isHomogeneous_X_pow' 3 2)

theorem delta1_isHomogeneous : delta1.IsHomogeneous 2 := by
  unfold delta1 X1 Y1
  exact (isHomogeneous_X_pow' 1 2).sub (isHomogeneous_X_pow' 4 2)

theorem q_s_isHomogeneous (s : ℂ) : (q_s s).IsHomogeneous 2 :=
  delta0_isHomogeneous.add (isHomogeneous_C_mul' s delta1_isHomogeneous)

theorem q_neg_s_isHomogeneous (s : ℂ) : (q_neg_s s).IsHomogeneous 2 :=
  delta0_isHomogeneous.sub (isHomogeneous_C_mul' s delta1_isHomogeneous)

theorem quartic_isHomogeneous (s : ℂ) : (quartic s).IsHomogeneous 4 :=
  (q_s_isHomogeneous s).mul (q_neg_s_isHomogeneous s)

theorem quadricR_isHomogeneous (r0 r1 r2 r3 : ℂ) : (quadricR r0 r1 r2 r3).IsHomogeneous 2 := by
  unfold quadricR r0_basis r1_basis r2_basis r3_basis X0 X1 X2 Y0 Y1 Y2
  have h0 : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 2 +
      MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow' 0 2).add (isHomogeneous_X_pow' 3 2)
  have h1 : (MvPolynomial.X (R := ℂ) (1 : Fin 6) ^ 2 +
      MvPolynomial.X (R := ℂ) (4 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow' 1 2).add (isHomogeneous_X_pow' 4 2)
  exact ((isHomogeneous_C_mul' r0 h0).add (isHomogeneous_C_mul' r1 h1)).add
    ((isHomogeneous_C_mul' r2 (isHomogeneous_X_pow' 2 2)).add
      (isHomogeneous_C_mul' r3 (isHomogeneous_X_pow' 5 2))) |> fun h => by
    simpa only [add_assoc] using h

theorem deformedF_isHomogeneous {F R : Poly} (hF : F.IsHomogeneous 6)
    (hR : R.IsHomogeneous 2) (s : ℂ) : (deformedF F R s).IsHomogeneous 6 :=
  hF.sub (hR.mul (quartic_isHomogeneous s))

theorem delta0_eigen : IsHEigen 1 1 1 1 (-1) 1 delta0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [delta0]

theorem delta1_eigen : IsHEigen 1 1 1 1 1 (-1) delta1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [delta1]

theorem delta0_mul_delta1_isChiEigen : IsChiEigen (delta0 * delta1) := by
  simpa using delta0_eigen.mul delta1_eigen

theorem delta0_sq_isHInvariant : IsHInvariant (delta0 ^ 2) := by
  rw [sq]
  simpa using delta0_eigen.mul delta0_eigen

theorem delta1_sq_isHInvariant : IsHInvariant (delta1 ^ 2) := by
  rw [sq]
  simpa using delta1_eigen.mul delta1_eigen

theorem actSigma0_q_s (s : ℂ) : actSigma0 (q_s s) = -q_neg_s s := by
  simp only [q_s, q_neg_s, map_add, map_mul, actSigma0_C, delta0_eigen.sigma0,
    delta1_eigen.sigma0, map_neg, map_one, neg_mul, one_mul]
  ring

theorem actSigma1_q_s (s : ℂ) : actSigma1 (q_s s) = q_neg_s s := by
  simp only [q_s, q_neg_s, map_add, map_mul, actSigma1_C, delta0_eigen.sigma1,
    delta1_eigen.sigma1, map_neg, map_one, neg_mul, one_mul]
  ring

theorem quartic_isHInvariant (s : ℂ) : IsHInvariant (quartic s) := by
  rw [quartic_eq]
  exact delta0_sq_isHInvariant.sub (delta1_sq_isHInvariant.C_mul (s ^ 2))

theorem quadricR_isHInvariant (r0 r1 r2 r3 : ℂ) : IsHInvariant (quadricR r0 r1 r2 r3) := by
  have hr0 : IsHInvariant r0_basis := u0_isHInvariant
  have hr1 : IsHInvariant r1_basis := u1_isHInvariant
  have hr2 : IsHInvariant r2_basis := u2_isHInvariant
  have hr3 : IsHInvariant r3_basis := v2_isHInvariant
  unfold quadricR
  exact (((hr0.C_mul r0).add (hr1.C_mul r1)).add (hr2.C_mul r2)).add (hr3.C_mul r3)

theorem deformedF_isHInvariant {F R : Poly} (hF : IsHInvariant F)
    (hR : IsHInvariant R) (s : ℂ) : IsHInvariant (deformedF F R s) :=
  hF.sub (hR.mul_inv (quartic_isHInvariant s))

/-! ### Tangent variation algebra (Eq. (1), Eq. (4), symmetrization, and Remark 2) -/

/-- First-order variation `∂_a F' = -dR q_s q_{-s} + 2 s ds R δ1^2` along `(dR, ds) ∈ T_{(R,s)} 𝒦`. -/
def dF'_dir (R dR : Poly) (s ds : ℂ) : Poly :=
  -dR * quartic s + C (2 * s * ds) * R * delta1 ^ 2

/-- Wedge quadric `κ = dR1 ds2 - dR2 ds1 ∈ S_2^H` entering the §3D.8 two-form formula. -/
def kappa (dR1 dR2 : Poly) (ds1 ds2 : ℂ) : Poly :=
  C ds2 * dR1 - C ds1 * dR2

theorem dF'_dir_isHomogeneous {R dR : Poly} (hR : R.IsHomogeneous 2)
    (hdR : dR.IsHomogeneous 2) (s ds : ℂ) : (dF'_dir R dR s ds).IsHomogeneous 6 := by
  unfold dF'_dir
  have h1 : (-dR * quartic s).IsHomogeneous 6 := hdR.neg.mul (quartic_isHomogeneous s)
  have h2 : (C (2 * s * ds) * R * delta1 ^ 2).IsHomogeneous 6 := by
    rw [mul_assoc]
    exact isHomogeneous_C_mul' (2 * s * ds) (hR.mul (by simpa using delta1_isHomogeneous.pow 2))
  exact h1.add h2

theorem dF'_dir_isHInvariant {R dR : Poly} (hR : IsHInvariant R)
    (hdR : IsHInvariant dR) (s ds : ℂ) : IsHInvariant (dF'_dir R dR s ds) := by
  unfold dF'_dir
  have h1 : IsHInvariant (-dR * quartic s) :=
    IsHInvariant.mul_inv hdR.neg (quartic_isHInvariant s)
  have h2 : IsHInvariant (C (2 * s * ds) * R * delta1 ^ 2) := by
    rw [mul_assoc]
    exact (hR.mul_inv delta1_sq_isHInvariant).C_mul (2 * s * ds)
  exact h1.add h2

theorem kappa_isHomogeneous {dR1 dR2 : Poly} (h1 : dR1.IsHomogeneous 2)
    (h2 : dR2.IsHomogeneous 2) (ds1 ds2 : ℂ) : (kappa dR1 dR2 ds1 ds2).IsHomogeneous 2 :=
  (isHomogeneous_C_mul' ds2 h1).sub (isHomogeneous_C_mul' ds1 h2)

theorem kappa_isHInvariant {dR1 dR2 : Poly} (h1 : IsHInvariant dR1)
    (h2 : IsHInvariant dR2) (ds1 ds2 : ℂ) : IsHInvariant (kappa dR1 dR2 ds1 ds2) :=
  (h1.C_mul ds2).sub (h2.C_mul ds1)

/-- Exact §3D.8 Equation (4) cancellation: the `2 s ds R δ1^2` terms cancel identically in
`ds1 ∂_2 F' - ds2 ∂_1 F' = q_s * (κ * q_{-s})`. -/
theorem tangent_elimination_eq (R dR1 dR2 : Poly) (s ds1 ds2 : ℂ) :
    C ds1 * dF'_dir R dR2 s ds2 - C ds2 * dF'_dir R dR1 s ds1 =
      q_s s * (kappa dR1 dR2 ds1 ds2 * q_neg_s s) := by
  simp only [dF'_dir, kappa, quartic, map_mul]
  ring

/-- Complementary §3D.8 Remark 1 elimination: eliminating `quartic s` between two tangent
variations isolates `-2 s κ R δ1^2`. -/
theorem tangent_delta1_elimination_eq (R dR1 dR2 : Poly) (s ds1 ds2 : ℂ) :
    dR2 * dF'_dir R dR1 s ds1 - dR1 * dF'_dir R dR2 s ds2 =
      -C (2 * s) * kappa dR1 dR2 ds1 ds2 * R * delta1 ^ 2 := by
  simp only [dF'_dir, kappa, map_mul]
  ring

theorem delta1_mul_q_neg_s (s : ℂ) :
    delta1 * q_neg_s s = delta0 * delta1 - C s * delta1 ^ 2 := by
  simp only [q_neg_s]
  ring

/-- The symmetrized two-form integrand `λ A κ δ0 δ1` is `H`-invariant. -/
theorem pairing_term_isHInvariant {lam A kap : Poly}
    (hlam : IsDetEigen lam) (hA : IsChiDetEigen A) (hkap : IsHInvariant kap) :
    IsHInvariant (lam * A * kap * (delta0 * delta1)) := by
  have h1 := hlam.mul hA
  have h2 := h1.mul hkap
  have h3 := h2.mul delta0_mul_delta1_isChiEigen
  simpa using h3

/-- The discarded term `λ A κ δ1^2` in `δ1 q_{-s} = δ0 δ1 - s δ1^2` changes sign under `σ0`. -/
theorem pairing_odd_term_antiSigma0 {lam A kap : Poly}
    (hlam : IsDetEigen lam) (hA : IsChiDetEigen A) (hkap : IsHInvariant kap) :
    actSigma0 (lam * A * kap * delta1 ^ 2) = -(lam * A * kap * delta1 ^ 2) := by
  have h1 := ((hlam.mul hA).mul hkap).mul delta1_sq_isHInvariant
  simpa using h1.sigma0

/-- For any `σ0`-invariant linear functional `soc` (in particular the socle of `R(F')`),
`soc(λ A κ δ1 q_{-s}) = soc(λ A κ δ0 δ1)` as in §3D.8's two-form formula. -/
theorem pairing_symmetrization_eq (soc : Poly →ₗ[ℂ] ℂ)
    (hsoc : ∀ P : Poly, soc (actSigma0 P) = soc P)
    {lam A kap : Poly} (hlam : IsDetEigen lam) (hA : IsChiDetEigen A) (hkap : IsHInvariant kap)
    (s : ℂ) :
    soc (lam * A * kap * (delta1 * q_neg_s s)) = soc (lam * A * kap * (delta0 * delta1)) := by
  have hodd : soc (lam * A * kap * delta1 ^ 2) = 0 := by
    have h1 := hsoc (lam * A * kap * delta1 ^ 2)
    rw [pairing_odd_term_antiSigma0 hlam hA hkap, map_neg] at h1
    have h2 : soc (lam * A * kap * delta1 ^ 2) + soc (lam * A * kap * delta1 ^ 2) = 0 := by
      linear_combination -h1
    have h3 : (2 : ℂ) * soc (lam * A * kap * delta1 ^ 2) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hsplit : lam * A * kap * (delta1 * q_neg_s s) =
      lam * A * kap * (delta0 * delta1) - C s * (lam * A * kap * delta1 ^ 2) := by
    rw [delta1_mul_q_neg_s]
    ring
  rw [hsplit, map_sub, show C s * (lam * A * kap * delta1 ^ 2) =
    s • (lam * A * kap * delta1 ^ 2) by simp [Algebra.smul_def], map_smul, hodd, smul_zero,
    sub_zero]

/-- §3D.8 Remark 2 duality: replacing `(δ0, δ1, R, s)` by `(δ1, δ0, -s^2 R, s⁻¹)` fixes `F'`. -/
theorem quartic_swap_invariance (R : Poly) {s : ℂ} (hs : s ≠ 0) :
    (-C (s ^ 2) * R) * (delta1 ^ 2 - C (s⁻¹ ^ 2) * delta0 ^ 2) = R * quartic s := by
  rw [quartic_eq]
  have hinv : C (s ^ 2) * C (s⁻¹ ^ 2) = (1 : Poly) := by
    rw [← map_mul, show s ^ 2 * s⁻¹ ^ 2 = (s * s⁻¹) ^ 2 by ring, mul_inv_cancel₀ hs,
      one_pow, map_one]
  calc
    (-C (s ^ 2) * R) * (delta1 ^ 2 - C (s⁻¹ ^ 2) * delta0 ^ 2)
      = (C (s ^ 2) * C (s⁻¹ ^ 2)) * (R * delta0 ^ 2) - R * (C (s ^ 2) * delta1 ^ 2) := by ring
    _ = R * (delta0 ^ 2 - C (s ^ 2) * delta1 ^ 2) := by rw [hinv]; ring

/-! ### The six-node base locus `L` and Fermat nodality at `s = 2` -/

/-- Restriction homomorphism to the line `L = {X0 = Y0 = X1 = Y1 = 0}`, with coordinates `(X2, Y2)`. -/
def evalL : Poly →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![0, 0, MvPolynomial.X 0, 0, 0, MvPolynomial.X 1]

@[simp] theorem evalL_C (c : ℂ) : evalL (C c) = C c := by simp [evalL]
@[simp] theorem evalL_X0 : evalL X0 = 0 := by simp [evalL, X0]
@[simp] theorem evalL_X1 : evalL X1 = 0 := by simp [evalL, X1]
@[simp] theorem evalL_X2 : evalL X2 = MvPolynomial.X 0 := by simp [evalL, X2]
@[simp] theorem evalL_Y0 : evalL Y0 = 0 := by simp [evalL, Y0]
@[simp] theorem evalL_Y1 : evalL Y1 = 0 := by simp [evalL, Y1]
@[simp] theorem evalL_Y2 : evalL Y2 = MvPolynomial.X 1 := by simp [evalL, Y2]

theorem evalL_quartic (s : ℂ) : evalL (quartic s) = 0 := by
  simp [quartic, q_s, q_neg_s, delta0, delta1]

theorem evalL_deformedF (F R : Poly) (s : ℂ) : evalL (deformedF F R s) = evalL F := by
  simp [deformedF, evalL_quartic]

theorem evalL_F_fermat : evalL F_fermat = MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 := by
  simp [F_fermat]

theorem evalL_targetF : evalL targetF = MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 := by
  simp [targetF, F_fermat, Q_cross, Q_mix]

/-- All four partial derivatives of `targetF` normal to `L` vanish identically on `L`,
so `targetF` meets `L` transversely at the six distinct nodes `X2^6 + Y2^6 = 0`. -/
theorem evalL_normal_pderiv_targetF :
    evalL (pderiv 0 targetF) = 0 ∧
    evalL (pderiv 1 targetF) = 0 ∧
    evalL (pderiv 3 targetF) = 0 ∧
    evalL (pderiv 4 targetF) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [targetF, F_fermat, Q_cross, Q_mix, X0, X1, X2, Y0, Y1, Y2, evalL]

/-- **Fermat nodality (§3D.8):** at the Fermat member `F_0` and `s = 2`, every point
`z ∈ ℂ^6` on `Y_2 = V(F_0) ∩ V(q_2)` where `dF_0(z) = c dq_2(z)` lies on the vertex
line `L = {X0 = Y0 = X1 = Y1 = 0}` (so `Sing(Y_2) = Σ = V(F_0) ∩ L`). -/
theorem fermat_nodality_at_2 (z : Fin 6 → ℂ) (c : ℂ)
    (hq : MvPolynomial.eval z (q_s 2) = 0)
    (hgrad : ∀ i : Fin 6, MvPolynomial.eval z (pderiv i F_fermat) =
      c * MvPolynomial.eval z (pderiv i (q_s 2))) :
    z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 ∧ z 4 = 0 := by
  have hpq0 : pderiv 0 (q_s 2) = C 2 * X0 := by
    simp only [q_s, delta0, delta1, X0, X1, Y0, Y1, map_add, map_sub, pderiv_mul,
      pderiv_pow, pderiv_C]
    simp only [map_ofNat]
    norm_num
  have hpq1 : pderiv 1 (q_s 2) = C 4 * X1 := by
    simp only [q_s, delta0, delta1, X0, X1, Y0, Y1, map_add, map_sub, pderiv_mul,
      pderiv_pow, pderiv_C]
    simp only [map_ofNat]
    norm_num
    ring
  have hpq3 : pderiv 3 (q_s 2) = -(C 2 * Y0) := by
    simp only [q_s, delta0, delta1, X0, X1, Y0, Y1, map_add, map_sub, pderiv_mul,
      pderiv_pow, pderiv_C]
    simp only [map_ofNat]
    norm_num
  have hpq4 : pderiv 4 (q_s 2) = -(C 4 * Y1) := by
    simp only [q_s, delta0, delta1, X0, X1, Y0, Y1, map_add, map_sub, pderiv_mul,
      pderiv_pow, pderiv_C]
    simp only [map_ofNat]
    norm_num
    ring
  have h0 : (6 : ℂ) * z 0 ^ 5 = c * (2 * z 0) := by
    have hg := hgrad 0
    rw [pderiv_F_fermat 0, hpq0] at hg
    simpa [X0] using hg
  have h1 : (6 : ℂ) * z 1 ^ 5 = c * (4 * z 1) := by
    have hg := hgrad 1
    rw [pderiv_F_fermat 1, hpq1] at hg
    simpa [X1] using hg
  have h3 : (6 : ℂ) * z 3 ^ 5 = c * (-(2 * z 3)) := by
    have hg := hgrad 3
    rw [pderiv_F_fermat 3, hpq3] at hg
    simpa [Y0] using hg
  have h4 : (6 : ℂ) * z 4 ^ 5 = c * (-(4 * z 4)) := by
    have hg := hgrad 4
    rw [pderiv_F_fermat 4, hpq4] at hg
    simpa [Y1] using hg
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0 h1 h3 h4
    exact ⟨eq_zero_of_pow_eq_zero h0, eq_zero_of_pow_eq_zero h1,
      eq_zero_of_pow_eq_zero h3, eq_zero_of_pow_eq_zero h4⟩
  · set t : ℂ := c / 3 with ht_def
    have ht : t ≠ 0 := div_ne_zero hc (by norm_num)
    have htnorm : 0 < ‖t‖ := norm_pos_iff.mpr ht
    set u0 : ℂ := z 0 ^ 2
    set v0 : ℂ := z 3 ^ 2
    set u1 : ℂ := z 1 ^ 2
    set v1 : ℂ := z 4 ^ 2
    have hu0_or : u0 = 0 ∨ u0 ^ 2 = t := by
      have hf : z 0 * (u0 ^ 2 - t) = 0 := by
        have : (6 : ℂ) * (z 0 * (u0 ^ 2 - t)) = 0 := by
          simp only [u0, ht_def]; linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hf with hz0 | hsq
      · left; simp [u0, hz0]
      · right; exact sub_eq_zero.mp hsq
    have hv0_or : v0 = 0 ∨ v0 ^ 2 = -t := by
      have hf : z 3 * (v0 ^ 2 + t) = 0 := by
        have : (6 : ℂ) * (z 3 * (v0 ^ 2 + t)) = 0 := by
          simp only [v0, ht_def]; linear_combination h3
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hf with hz3 | hsq
      · left; simp [v0, hz3]
      · right; exact eq_neg_of_add_eq_zero_left hsq
    have hu1_or : u1 = 0 ∨ u1 ^ 2 = 2 * t := by
      have hf : z 1 * (u1 ^ 2 - 2 * t) = 0 := by
        have : (6 : ℂ) * (z 1 * (u1 ^ 2 - 2 * t)) = 0 := by
          simp only [u1, ht_def]; linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hf with hz1 | hsq
      · left; simp [u1, hz1]
      · right; exact sub_eq_zero.mp hsq
    have hv1_or : v1 = 0 ∨ v1 ^ 2 = -(2 * t) := by
      have hf : z 4 * (v1 ^ 2 + 2 * t) = 0 := by
        have : (6 : ℂ) * (z 4 * (v1 ^ 2 + 2 * t)) = 0 := by
          simp only [v1, ht_def]; linear_combination h4
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hf with hz4 | hsq
      · left; simp [v1, hz4]
      · right; exact eq_neg_of_add_eq_zero_left hsq
    have hq_eq : u0 - v0 = -(2 * (u1 - v1)) := by
      have hq' : (u0 - v0) + 2 * (u1 - v1) = 0 := by
        simpa [q_s, delta0, delta1, X0, X1, Y0, Y1, u0, v0, u1, v1] using hq
      linear_combination hq'
    have hnorm_eq : ‖u0 - v0‖ ^ 2 = 4 * ‖u1 - v1‖ ^ 2 := by
      have hne : ‖u0 - v0‖ = 2 * ‖u1 - v1‖ := by
        rw [hq_eq, norm_neg, norm_mul]
        norm_num
      rw [hne]
      ring
    have hu0_le : ‖u0‖ ^ 2 ≤ ‖t‖ := by
      rcases hu0_or with h | h
      · rw [h, norm_zero, zero_pow (by norm_num)]
        exact norm_nonneg t
      · rw [← norm_pow, h]
    have hv0_le : ‖v0‖ ^ 2 ≤ ‖t‖ := by
      rcases hv0_or with h | h
      · rw [h, norm_zero, zero_pow (by norm_num)]
        exact norm_nonneg t
      · rw [← norm_pow, h, norm_neg]
    have hupper : ‖u0 - v0‖ ^ 2 ≤ 4 * ‖t‖ := by
      have htri : ‖u0 - v0‖ ≤ ‖u0‖ + ‖v0‖ := norm_sub_le u0 v0
      have h0le : 0 ≤ ‖u0 - v0‖ := norm_nonneg _
      have hsq : ‖u0 - v0‖ ^ 2 ≤ (‖u0‖ + ‖v0‖) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (‖u0‖ - ‖v0‖)]
    rcases hu1_or with hu1z | hu1sq <;> rcases hv1_or with hv1z | hv1sq
    · have huv0 : u0 = v0 := by
        rw [hu1z, hv1z] at hq_eq
        linear_combination hq_eq
      have hu0z : u0 = 0 := by
        rcases hu0_or with h | h
        · exact h
        · rcases hv0_or with hv | hv
          · rw [huv0, hv]
          · rw [← huv0] at hv
            have h2t : (2 : ℂ) * t = 0 := by linear_combination -h + hv
            exact absurd ((mul_eq_zero.mp h2t).resolve_left (by norm_num)) ht
      have hv0z : v0 = 0 := by rw [← huv0, hu0z]
      exact ⟨eq_zero_of_pow_eq_zero hu0z, eq_zero_of_pow_eq_zero hu1z,
        eq_zero_of_pow_eq_zero hv0z, eq_zero_of_pow_eq_zero hv1z⟩
    · exfalso
      have hlow : ‖u1 - v1‖ ^ 2 = 2 * ‖t‖ := by
        rw [hu1z, zero_sub, norm_neg, ← norm_pow, hv1sq, norm_neg, norm_mul]
        norm_num
      linarith
    · exfalso
      have hlow : ‖u1 - v1‖ ^ 2 = 2 * ‖t‖ := by
        rw [hv1z, sub_zero, ← norm_pow, hu1sq, norm_mul]
        norm_num
      linarith
    · exfalso
      have hdiffsq : (u1 - v1) ^ 2 = -(2 * u1 * v1) := by
        linear_combination hu1sq + hv1sq
      have hpow4 : ‖u1 - v1‖ ^ 4 = 16 * ‖t‖ ^ 2 := by
        have h1' : ‖(u1 - v1) ^ 2‖ ^ 2 = ‖-(2 * u1 * v1)‖ ^ 2 := by rw [hdiffsq]
        have h2' : ‖u1‖ ^ 2 = 2 * ‖t‖ := by
          rw [← norm_pow, hu1sq, norm_mul]; norm_num
        have h3' : ‖v1‖ ^ 2 = 2 * ‖t‖ := by
          rw [← norm_pow, hv1sq, norm_neg, norm_mul]; norm_num
        rw [norm_pow, norm_neg, norm_mul, norm_mul] at h1'
        have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hnorm2] at h1'
        calc
          ‖u1 - v1‖ ^ 4 = (‖u1 - v1‖ ^ 2) ^ 2 := by ring
          _ = (2 * ‖u1‖ * ‖v1‖) ^ 2 := h1'
          _ = 4 * ‖u1‖ ^ 2 * ‖v1‖ ^ 2 := by ring
          _ = 4 * (2 * ‖t‖) * (2 * ‖t‖) := by rw [h2', h3']
          _ = 16 * ‖t‖ ^ 2 := by ring
      have hle_t : ‖u1 - v1‖ ^ 2 ≤ ‖t‖ := by linarith
      have hle_sq : ‖u1 - v1‖ ^ 4 ≤ ‖t‖ ^ 2 := by
        have hnn : 0 ≤ ‖u1 - v1‖ ^ 2 := sq_nonneg _
        nlinarith
      nlinarith

/-! ### Exact §3D.8 seed `(F_star, R_seed, F_seed_prime, lambda_seed)` -/

/-- The mod-5-smooth §3D.8 seed sextic `F_* = F_0 + 5 (X0^2 + Y0^2) X1 Y1 X2 Y2`. -/
def F_star : Poly :=
  F_fermat + C 5 * (X0 ^ 2 + Y0 ^ 2) * X1 * Y1 * X2 * Y2

/-- The §3D.8 seed quadric `R = 5 (X0^2 + Y0^2 + X1^2 + Y1^2 + X2^2 + 2 Y2^2)`. -/
def R_seed : Poly :=
  quadricR 5 5 5 10

/-- The §3D.8 deformed seed fourfold `F' = F_* - R q_2 q_{-2}`. -/
def F_seed_prime : Poly :=
  deformedF F_star R_seed 2

/-- The explicit degree-12 `S_{12}^{[det]}` seed class numerator `λ` of §3D.8. -/
def lambda_seed : Poly :=
  (X0 ^ 9 * Y0 - X0 * Y0 ^ 9) * (X1 ^ 2 - Y1 ^ 2) +
    (X0 ^ 8 - Y0 ^ 8) * (X1 ^ 3 * Y1 - X1 * Y1 ^ 3)

theorem F_star_isHomogeneous : F_star.IsHomogeneous 6 := by
  have hterm : C 5 * (X0 ^ 2 + Y0 ^ 2) * X1 * Y1 * X2 * Y2 =
      C 5 * ((X0 ^ 2 + Y0 ^ 2) * (X1 * Y1 * X2 * Y2)) := by ring
  rw [F_star, hterm]
  have h1 : (X0 ^ 2 + Y0 ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow' 0 2).add (isHomogeneous_X_pow' 3 2)
  have h2 : (X1 * Y1 * X2 * Y2).IsHomogeneous 4 :=
    (((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 4)).mul
      (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 5)
  exact F_fermat_isHomogeneous.add (isHomogeneous_C_mul' 5 (h1.mul h2))

theorem R_seed_isHomogeneous : R_seed.IsHomogeneous 2 :=
  quadricR_isHomogeneous 5 5 5 10

theorem F_seed_prime_isHomogeneous : F_seed_prime.IsHomogeneous 6 :=
  deformedF_isHomogeneous F_star_isHomogeneous R_seed_isHomogeneous 2

theorem F_star_isHInvariant : IsHInvariant F_star := by
  have hterm : F_star = F_fermat + C 5 * (u0 * (p1 * t2)) := by
    simp only [F_star, u0, p1, t2]
    ring
  rw [hterm]
  exact F_fermat_isHInvariant.add ((u0_isHInvariant.mul_inv p1_mul_t2_isHInvariant).C_mul 5)

theorem R_seed_isHInvariant : IsHInvariant R_seed :=
  quadricR_isHInvariant 5 5 5 10

theorem F_seed_prime_isHInvariant : IsHInvariant F_seed_prime :=
  deformedF_isHInvariant F_star_isHInvariant R_seed_isHInvariant 2

theorem lambda_seed_isHomogeneous : lambda_seed.IsHomogeneous 12 := by
  unfold lambda_seed X0 X1 Y0 Y1
  have h1a : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 9 * MvPolynomial.X (R := ℂ) (3 : Fin 6) -
      MvPolynomial.X (R := ℂ) (0 : Fin 6) * MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 9).IsHomogeneous 10 :=
    ((isHomogeneous_X_pow' 0 9).mul (isHomogeneous_X ℂ 3)).sub
      ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X_pow' 3 9))
  have h1b : (MvPolynomial.X (R := ℂ) (1 : Fin 6) ^ 2 -
      MvPolynomial.X (R := ℂ) (4 : Fin 6) ^ 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow' 1 2).sub (isHomogeneous_X_pow' 4 2)
  have h2a : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ 8 -
      MvPolynomial.X (R := ℂ) (3 : Fin 6) ^ 8).IsHomogeneous 8 :=
    (isHomogeneous_X_pow' 0 8).sub (isHomogeneous_X_pow' 3 8)
  have h2b : (MvPolynomial.X (R := ℂ) (1 : Fin 6) ^ 3 * MvPolynomial.X (R := ℂ) (4 : Fin 6) -
      MvPolynomial.X (R := ℂ) (1 : Fin 6) * MvPolynomial.X (R := ℂ) (4 : Fin 6) ^ 3).IsHomogeneous 4 :=
    ((isHomogeneous_X_pow' 1 3).mul (isHomogeneous_X ℂ 4)).sub
      ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X_pow' 4 3))
  exact (h1a.mul h1b).add (h2a.mul h2b)

/-- `lambda_seed` transforms by the determinant character `det` of `H`
(odd under `τ, σ0, σ1`, even under `s0, s1, s2`), so its residue lies in `H^{2,2}(X')^H_prim`. -/
theorem lambda_seed_isDetEigen : IsDetEigen lambda_seed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lambda_seed, map_add, map_sub, map_mul, map_pow, actTau_X0, actTau_X1,
      actTau_Y0, actTau_Y1, map_neg, map_one]; ring
  · simp only [lambda_seed, map_add, map_sub, map_mul, map_pow, actS0_X0, actS0_X1,
      actS0_Y0, actS0_Y1, map_one]; ring
  · simp only [lambda_seed, map_add, map_sub, map_mul, map_pow, actS1_X0, actS1_X1,
      actS1_Y0, actS1_Y1, map_one]; ring
  · simp only [lambda_seed, map_add, map_sub, map_mul, map_pow, actS2_X0, actS2_X1,
      actS2_Y0, actS2_Y1, map_one]; ring
  · simp only [lambda_seed, map_add, map_sub, map_mul, map_pow, actSigma0_X0, actSigma0_X1,
      actSigma0_Y0, actSigma0_Y1, map_neg, map_one]; ring
  · simp only [lambda_seed, map_add, map_sub, map_mul, map_pow, actSigma1_X0, actSigma1_X1,
      actSigma1_Y0, actSigma1_Y1, map_neg, map_one]; ring

theorem evalL_F_star : evalL F_star = MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 := by
  simp [F_star, evalL_F_fermat]

theorem evalL_F_seed_prime : evalL F_seed_prime = MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 := by
  rw [F_seed_prime, evalL_deformedF, evalL_F_star]

/-- Integer model of `F_star`, certifying mod-5 reduction to `F_fermat_mod5`. -/
def F_star_Z : MvPolynomial (Fin 6) ℤ :=
  F_fermat_poly ℤ +
    C 5 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 3 ^ 2) *
      MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 2 * MvPolynomial.X 5

/-- Integer model of `F_seed_prime`, certifying mod-5 reduction to `F_fermat_mod5`. -/
def F_seed_prime_Z : MvPolynomial (Fin 6) ℤ :=
  F_star_Z -
    (C 5 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 3 ^ 2) +
      C 5 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 4 ^ 2) +
      C 5 * MvPolynomial.X 2 ^ 2 + C 10 * MvPolynomial.X 5 ^ 2) *
      ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 3 ^ 2) ^ 2 -
        C 4 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 4 ^ 2) ^ 2)

theorem F_star_hasMod5FermatReduction : HasMod5FermatReduction F_star := by
  refine ⟨1, F_star_Z, by norm_num, by decide, ?_, ?_⟩
  · simp only [F_star_Z, F_fermat_poly, F_star, F_fermat, X0, X1, X2, Y0, Y1, Y2,
      Fin.sum_univ_six, map_add, map_mul, map_pow, map_C, map_X, Int.coe_castRingHom,
      Int.cast_one, map_one, one_mul, Int.cast_ofNat]
  · have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
    simp only [F_star_Z, F_fermat_mod5, F_fermat_poly, map_add, map_mul, map_pow,
      map_C, map_X, map_sum, Int.coe_castRingHom, Int.cast_one, map_one, one_mul,
      h5, map_zero, zero_mul, add_zero]

theorem F_seed_prime_hasMod5FermatReduction : HasMod5FermatReduction F_seed_prime := by
  refine ⟨1, F_seed_prime_Z, by norm_num, by decide, ?_, ?_⟩
  · simp only [F_seed_prime_Z, F_star_Z, F_fermat_poly, F_seed_prime, deformedF, F_star,
      R_seed, quadricR, r0_basis, r1_basis, r2_basis, r3_basis, quartic_eq, delta0, delta1,
      F_fermat, X0, X1, X2, Y0, Y1, Y2, Fin.sum_univ_six, map_add, map_sub, map_mul,
      map_pow, map_X, Int.cast_one, map_one, one_mul, map_ofNat]
    norm_num
  · have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
    have h10 : ((10 : ℤ) : ZMod 5) = 0 := by decide
    simp only [F_seed_prime_Z, F_star_Z, F_fermat_mod5, F_fermat_poly, map_add, map_sub,
      map_mul, map_pow, map_C, map_X, map_sum, Int.coe_castRingHom, Int.cast_one, map_one,
      one_mul, h5, h10, map_zero, zero_mul, add_zero, sub_zero]

/-! ### Comment 4 obstruction: the `r_0 = -1/2` K3-quartic slice is always singular at `[1:0:0:i:0:0]` -/

/-- The point `P_+ = (1, 0, 0, i, 0, 0) ∈ ℂ^6 \ {0}` where the `r_0 = -1/2` slice is singular. -/
def P_plus : Fin 6 → ℂ := ![1, 0, 0, Complex.I, 0, 0]

theorem P_plus_ne_zero : P_plus ≠ 0 := by
  intro h
  have h0 := congrArg (fun f => f 0) h
  simp [P_plus] at h0

/-- Along the entire hyperplane `r_0 = -1/2` (which contains the 2D K3-quartic slice of `why.md`
and Comment 4), the deformed fourfold `F' = targetF - quadricR (-1/2) r1 r2 r3 * quartic s`
is singular at `P_+ = [1 : 0 : 0 : i : 0 : 0]` and therefore lies outside §3D.8's smooth locus `𝒦°`. -/
theorem k3_slice_singular_at_P_plus (r1 r2 r3 s : ℂ) :
    MvPolynomial.eval P_plus (deformedF targetF (quadricR (-1 / 2) r1 r2 r3) s) = 0 ∧
    ∀ i : Fin 6, MvPolynomial.eval P_plus
      (pderiv i (deformedF targetF (quadricR (-1 / 2) r1 r2 r3) s)) = 0 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc
      Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
      _ = (-1) ^ 2 * Complex.I := by rw [hI2]
      _ = Complex.I := by norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    calc
      Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [hI2]
      _ = -1 := by norm_num
  constructor
  · simp only [deformedF, targetF, F_fermat, Q_cross, Q_mix, quadricR, r0_basis, r1_basis,
      r2_basis, r3_basis, quartic_eq, delta0, delta1, X0, X1, X2, Y0, Y1, Y2,
      map_add, map_sub, map_mul, map_pow, eval_C, eval_X, P_plus, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hI2, hI6]
    norm_num
  · intro i
    simp only [deformedF, targetF, F_fermat, Q_cross, Q_mix, quadricR, r0_basis, r1_basis,
      r2_basis, r3_basis, quartic_eq, delta0, delta1, X0, X1, X2, Y0, Y1, Y2,
      map_add, map_sub, map_mul, map_pow, pderiv_mul, pderiv_pow, pderiv_C,
      eval_C, eval_X, P_plus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hI2, hI5]
    simp only [Nat.cast_ofNat, map_zero, map_ofNat]
    ring

end QuadricContactResidual
