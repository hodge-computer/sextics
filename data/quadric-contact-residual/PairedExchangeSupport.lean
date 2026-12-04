import Proposal.SplitQuadricFamily

/-!
# Paired-exchange support architecture (Chapter 3D, §3D.8) and isolated open subgoals

This module sets up the complete formal pipeline of the paired-exchange support
theorem of Chapter 3D, §3D.8, connecting the proved algebra in
`Proposal.TargetGeometry`, `Proposal.PairedExchangeSymmetry`, and
`Proposal.SplitQuadricFamily` to `HodgeComputer.HasCertificate targetF 1 targetA`.

All remaining unproved mathematical ingredients are isolated into four explicitly
typed `sorry` theorems:
1. `fermat_higgs_verification` — the two weight-four Higgs linear-algebra checks at `F_0`;
2. `seed_pairing_verification` — surjectivity of `μ_λ` and nonvanishing of the socle
   pairing at the mod-5-smooth seed `(F_*, R_seed, s = 2)`;
3. `generic_paired_exchange_certificate` — moving algebraic surface correspondence,
   weight-four Higgs irreducibility, and Chapter 1 support-to-certificate on a nonempty
   Zariski-open locus `U ⊆ S_6^H`;
4. `specialize_paired_exchange_certificate` — smooth mod-5 Fermat reduction and §3.6
   supported-projector specialization from `U` to any smooth mod-5-Fermat member of `S_6^H`.
-/

set_option autoImplicit false

noncomputable section

namespace QuadricContactResidual

open MvPolynomial HodgeComputer
open scoped BigOperators

/-! ### Family locus `S_6^H` and Zariski-open subsets -/

/-- The 40-dimensional linear system `S_6^H` of homogeneous `H`-invariant sextics. -/
def SH6 : Set Poly :=
  {F : Poly | F.IsHomogeneous 6 ∧ IsHInvariant F}

theorem F_fermat_mem_SH6 : F_fermat ∈ SH6 :=
  ⟨F_fermat_isHomogeneous, F_fermat_isHInvariant⟩

theorem targetF_mem_SH6 : targetF ∈ SH6 :=
  ⟨targetF_isHomogeneous, targetF_isHInvariant⟩

theorem F_star_mem_SH6 : F_star ∈ SH6 :=
  ⟨F_star_isHomogeneous, F_star_isHInvariant⟩

theorem F_seed_prime_mem_SH6 : F_seed_prime ∈ SH6 :=
  ⟨F_seed_prime_isHomogeneous, F_seed_prime_isHInvariant⟩

/-- A subset `U ⊆ SH6` contains a nonempty principal Zariski-open subset of `S_6^H` if
there exist finitely many `ℂ`-linear functionals `ℓ_1, ..., ℓ_m` on `Poly` and a
polynomial `P ∈ ℂ[T_1, ..., T_m]` not identically zero on `SH6` whose nonvanishing locus
in `SH6` lies inside `U`. -/
def ContainsNonemptyZariskiOpenSH6 (U : Set Poly) : Prop :=
  ∃ (m : ℕ) (P : MvPolynomial (Fin m) ℂ) (ℓ : Fin m → Poly →ₗ[ℂ] ℂ),
    (∃ F₀ ∈ SH6, MvPolynomial.eval (fun i => ℓ i F₀) P ≠ 0) ∧
    ∀ F ∈ SH6, MvPolynomial.eval (fun i => ℓ i F) P ≠ 0 → F ∈ U

/-! ### Finite Jacobian-ring data structures of Chapter 3D, §3D.8 -/

/-- The two hypotheses of the Weight-Four Higgs Lemma of §3D.8 at the Fermat member `F_0`,
stated directly in `AmbientPoly 5` modulo `jacobianIdeal F_fermat` using `socFermat`. -/
structure FermatHiggsData : Prop where
  /-- Condition 1: multiplication `R(F_0)_6^H ⊗ R(F_0)_6^{[χ·det]} → R(F_0)_{12}^{[χ·det]}`
  is surjective (rank `102 / 102`). -/
  mul_surj :
    ∀ W : Poly, W.IsHomogeneous 12 → IsChiDetEigen W →
      ∃ (k : ℕ) (g a : Fin k → Poly),
        (∀ i, (g i).IsHomogeneous 6 ∧ IsHInvariant (g i)) ∧
        (∀ i, (a i).IsHomogeneous 6 ∧ IsChiDetEigen (a i)) ∧
        W - ∑ i : Fin k, g i * a i ∈ jacobianIdeal F_fermat
  /-- Condition 2: every linear endomorphism `Ξ` on `R(F_0)_6^{[χ·det]}` symmetric with
  respect to all bilinear forms `θ_{g,h}(a, b) = socFermat(g h a b)` (`g, h ∈ S_6^H`)
  is a scalar multiple of the identity (rank `1088 / 1089`). -/
  commutant_scalar :
    ∀ Ξ : Poly →ₗ[ℂ] Poly,
      (∀ a, a.IsHomogeneous 6 → IsChiDetEigen a →
        (Ξ a).IsHomogeneous 6 ∧ IsChiDetEigen (Ξ a)) →
      (∀ a ∈ jacobianIdeal F_fermat, Ξ a ∈ jacobianIdeal F_fermat) →
      (∀ g h a b : Poly,
        g.IsHomogeneous 6 → IsHInvariant g →
        h.IsHomogeneous 6 → IsHInvariant h →
        a.IsHomogeneous 6 → IsChiDetEigen a →
        b.IsHomogeneous 6 → IsChiDetEigen b →
        socFermat (g * h * Ξ a * b) = socFermat (g * h * a * Ξ b)) →
      ∃ c : ℂ, ∀ a : Poly, a.IsHomogeneous 6 → IsChiDetEigen a →
        Ξ a - C c * a ∈ jacobianIdeal F_fermat

/-- The finite Jacobian-ring seed verification of §3D.8 at `(F_star, R_seed, s = 2)`:
surjectivity of the infinitesimal Hodge-locus map `μ_λ : T_{(R,s)} 𝒦 → R(F')_{18}^{[det]}`
and nonvanishing of the symmetrized two-form socle pairing on `A = X0^3 Y0^3`. -/
structure SeedPairingData where
  /-- An `H`-invariant linear functional representing `soc_{R(F')}` on `R(F')_{24}`. -/
  soc : Poly →ₗ[ℂ] ℂ
  soc_jacobian : ∀ P ∈ jacobianIdeal F_seed_prime, soc P = 0
  soc_tau : ∀ P, soc (actTau P) = soc P
  soc_s0 : ∀ P, soc (actS0 P) = soc P
  soc_s1 : ∀ P, soc (actS1 P) = soc P
  soc_s2 : ∀ P, soc (actS2 P) = soc P
  soc_sigma0 : ∀ P, soc (actSigma0 P) = soc P
  soc_sigma1 : ∀ P, soc (actSigma1 P) = soc P
  /-- Two tangent vectors `(dR1, ds1)` and `(dR2, ds2)` in `ker μ_λ ⊂ S_2^H × ℂ`. -/
  dR1 : Poly
  dR2 : Poly
  ds1 : ℂ
  ds2 : ℂ
  dR1_hom : dR1.IsHomogeneous 2
  dR1_inv : IsHInvariant dR1
  dR2_hom : dR2.IsHomogeneous 2
  dR2_inv : IsHInvariant dR2
  ker1 : dF'_dir R_seed dR1 2 ds1 * lambda_seed ∈ jacobianIdeal F_seed_prime
  ker2 : dF'_dir R_seed dR2 2 ds2 * lambda_seed ∈ jacobianIdeal F_seed_prime
  /-- Surjectivity of `μ_λ` onto the 3-dimensional space `R(F')_{18}^{[det]}`. -/
  mu_surj :
    ∀ W : Poly, W.IsHomogeneous 18 → IsDetEigen W →
      ∃ (dR : Poly) (ds : ℂ),
        dR.IsHomogeneous 2 ∧ IsHInvariant dR ∧
        W - dF'_dir R_seed dR 2 ds * lambda_seed ∈ jacobianIdeal F_seed_prime
  /-- Nonvanishing of the §3D.8 two-form pairing `soc_{R(F')}(λ A κ δ0 δ1) ≠ 0`. -/
  pairing_ne_zero :
    soc (lambda_seed * targetA * kappa dR1 dR2 ds1 ds2 * (delta0 * delta1)) ≠ 0

/-- Immediate consequence of `pairing_symmetrization_eq`: on any `SeedPairingData`,
the un-symmetrized two-form pairing `soc(λ A κ δ1 q_{-2})` also does not vanish. -/
theorem SeedPairingData.unsymmetrized_pairing_ne_zero (h : SeedPairingData) :
    h.soc (lambda_seed * targetA * kappa h.dR1 h.dR2 h.ds1 h.ds2 * (delta1 * q_neg_s 2)) ≠ 0 := by
  rw [pairing_symmetrization_eq h.soc h.soc_sigma0 lambda_seed_isDetEigen
    targetA_isChiDetEigen (kappa_isHInvariant h.dR1_inv h.dR2_inv h.ds1 h.ds2) 2]
  exact h.pairing_ne_zero

theorem directional_mem_jacobianIdeal (F : Poly) (N : Fin 6 → Poly) :
    HodgeTestbed.directional F N ∈ jacobianIdeal F := by
  unfold HodgeTestbed.directional jacobianIdeal
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Ideal.mul_mem_right (N i) _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **§3D.8 Remark 1 (proved in full generality):** for any `SeedPairingData` and any
polynomial vector field `N : Fin 6 → Poly` (including all 36 coordinate vector fields
`Z_i ∂_j`), the un-symmetrized two-form pairing vanishes on `A = N(F_*)`, reflecting that
the residue of `N(F_*) Ω / F_*^2` has no `(3, 1)`-component. -/
theorem SeedPairingData.remark1_vanishes_on_directional (h : SeedPairingData) (N : Fin 6 → Poly) :
    h.soc (lambda_seed * HodgeTestbed.directional F_star N *
      kappa h.dR1 h.dR2 h.ds1 h.ds2 * (delta1 * q_neg_s 2)) = 0 := by
  set kap : Poly := kappa h.dR1 h.dR2 h.ds1 h.ds2
  have hkq : kap * quartic 2 * lambda_seed ∈ jacobianIdeal F_seed_prime := by
    have hlin : (C h.ds1 * dF'_dir R_seed h.dR2 2 h.ds2 -
        C h.ds2 * dF'_dir R_seed h.dR1 2 h.ds1) * lambda_seed ∈ jacobianIdeal F_seed_prime := by
      have h1 := Ideal.mul_mem_left _ (C h.ds1) h.ker2
      have h2 := Ideal.mul_mem_left _ (C h.ds2) h.ker1
      have hsub := Ideal.sub_mem _ h1 h2
      simpa only [sub_mul, mul_assoc] using hsub
    have heq : (C h.ds1 * dF'_dir R_seed h.dR2 2 h.ds2 -
        C h.ds2 * dF'_dir R_seed h.dR1 2 h.ds1) * lambda_seed =
        kap * quartic 2 * lambda_seed := by
      rw [tangent_elimination_eq]
      simp only [kap, quartic]
      ring
    rwa [heq] at hlin
  have hkd1 : kap * R_seed * delta1 ^ 2 * lambda_seed ∈ jacobianIdeal F_seed_prime := by
    have hlin : (h.dR2 * dF'_dir R_seed h.dR1 2 h.ds1 -
        h.dR1 * dF'_dir R_seed h.dR2 2 h.ds2) * lambda_seed ∈ jacobianIdeal F_seed_prime := by
      have h1 := Ideal.mul_mem_left _ h.dR2 h.ker1
      have h2 := Ideal.mul_mem_left _ h.dR1 h.ker2
      have hsub := Ideal.sub_mem _ h1 h2
      simpa only [sub_mul, mul_assoc] using hsub
    rw [tangent_delta1_elimination_eq] at hlin
    have hscale := Ideal.mul_mem_left _ (C (-1 / 4 : ℂ)) hlin
    have hinv : (C (-1 / 4 : ℂ) : Poly) * (-C (2 * 2 : ℂ)) = 1 := by
      rw [mul_neg, ← map_mul]
      norm_num
    have heq : C (-1 / 4 : ℂ) * (-C (2 * 2 : ℂ) * kap * R_seed * delta1 ^ 2 * lambda_seed) =
        kap * R_seed * delta1 ^ 2 * lambda_seed := by
      calc
        C (-1 / 4 : ℂ) * (-C (2 * 2 : ℂ) * kap * R_seed * delta1 ^ 2 * lambda_seed)
          = (C (-1 / 4 : ℂ) * (-C (2 * 2 : ℂ))) * (kap * R_seed * delta1 ^ 2 * lambda_seed) := by
              ring
        _ = kap * R_seed * delta1 ^ 2 * lambda_seed := by rw [hinv, one_mul]
    rwa [heq] at hscale
  have hkd0 : kap * R_seed * delta0 ^ 2 * lambda_seed ∈ jacobianIdeal F_seed_prime := by
    have h1 := Ideal.mul_mem_left _ R_seed hkq
    have h2 := Ideal.mul_mem_left _ (C (4 : ℂ)) hkd1
    have hsum := Ideal.add_mem _ h1 h2
    have heq : R_seed * (kap * quartic 2 * lambda_seed) +
        C (4 : ℂ) * (kap * R_seed * delta1 ^ 2 * lambda_seed) =
        kap * R_seed * delta0 ^ 2 * lambda_seed := by
      rw [quartic_eq]
      have h4 : (2 : ℂ) ^ 2 = 4 := by norm_num
      rw [h4]
      ring
    rwa [heq] at hsum
  have hFstar : F_star = F_seed_prime + R_seed * (q_s 2 * q_neg_s 2) := by
    simp only [F_seed_prime, deformedF, quartic]
    ring
  have hdir_sum : ∀ P Q : Poly,
      HodgeTestbed.directional (P + Q) N =
        HodgeTestbed.directional P N + HodgeTestbed.directional Q N := by
    intro P Q
    simp only [HodgeTestbed.directional, map_add, add_mul, Finset.sum_add_distrib]
  have hdirF : HodgeTestbed.directional F_star N =
      HodgeTestbed.directional F_seed_prime N +
        HodgeTestbed.directional R_seed N * quartic 2 +
        R_seed * HodgeTestbed.directional (q_s 2) N * q_neg_s 2 +
        R_seed * q_s 2 * HodgeTestbed.directional (q_neg_s 2) N := by
    rw [hFstar, hdir_sum, HodgeTestbed.directional_product, HodgeTestbed.directional_product]
    simp only [quartic]
    ring
  have hmem : lambda_seed * HodgeTestbed.directional F_star N * kap * (delta1 * q_neg_s 2) ∈
      jacobianIdeal F_seed_prime := by
    rw [hdirF]
    have hdecomp : lambda_seed *
        (HodgeTestbed.directional F_seed_prime N +
          HodgeTestbed.directional R_seed N * quartic 2 +
          R_seed * HodgeTestbed.directional (q_s 2) N * q_neg_s 2 +
          R_seed * q_s 2 * HodgeTestbed.directional (q_neg_s 2) N) * kap * (delta1 * q_neg_s 2) =
        (lambda_seed * kap * (delta1 * q_neg_s 2)) * HodgeTestbed.directional F_seed_prime N +
        (HodgeTestbed.directional R_seed N * delta1 * q_neg_s 2 +
          R_seed * HodgeTestbed.directional (q_neg_s 2) N * delta1) *
            (kap * quartic 2 * lambda_seed) +
        (HodgeTestbed.directional (q_s 2) N * delta1) *
            (kap * R_seed * delta0 ^ 2 * lambda_seed) +
        (HodgeTestbed.directional (q_s 2) N * (-C 4 * delta0 + C 4 * delta1)) *
            (kap * R_seed * delta1 ^ 2 * lambda_seed) := by
      simp only [quartic, q_neg_s, map_ofNat]
      ring
    rw [hdecomp]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
    · exact Ideal.mul_mem_left _ _ (directional_mem_jacobianIdeal F_seed_prime N)
    · exact Ideal.mul_mem_left _ _ hkq
    · exact Ideal.mul_mem_left _ _ hkd0
    · exact Ideal.mul_mem_left _ _ hkd1
  exact h.soc_jacobian _ hmem

/-! ### Four isolated open subgoals (`sorry` milestones) -/

/-- **Open Subgoal 1 (`fermat_higgs_verification`).**
Verify the two finite-dimensional linear-algebra hypotheses of the §3D.8 Weight-Four
Higgs Lemma in the Fermat Jacobian ring `R(F_0)`: surjectivity of multiplication
`R(F_0)_6^H ⊗ R(F_0)_6^{[χ·det]} → R(F_0)_{12}^{[χ·det]}` (rank `102 / 102`) and
scalar-only commutant on the 33-dimensional space `R(F_0)_6^{[χ·det]}` (rank `1088 / 1089`).
Checked modulo `109` in `scripts/verify-hodge-locus-span.py` (`paired_exchange_higgs`). -/
theorem fermat_higgs_verification : FermatHiggsData := by
  sorry

/-- **Open Subgoal 2 (`seed_pairing_verification`).**
Verify the finite Jacobian-ring seed computation of §3D.8 at `(F_*, R_seed, s = 2)`:
`dim R(F')_{18}^{[det]} = 3`, `dim R(F')_{24}^H = 1`, `rk(μ_λ) = 3` (2-dimensional kernel),
and nonvanishing of `soc_{R(F')}(λ · X0^3 Y0^3 · κ · δ0 δ1)`.
Checked modulo `109` in `scripts/verify-hodge-locus-span.py` (`paired_exchange_seed`) and
lifted to `ℚ` via `ℤ_{(109)}`-freeness from smooth mod-5 Fermat reduction. -/
theorem seed_pairing_verification : Nonempty SeedPairingData := by
  sorry

/-- **Open Subgoal 3 (`generic_paired_exchange_certificate`).**
The §3D.8 moving-surface correspondence, weight-four Higgs irreducibility, and Chapter 1
support-to-certificate theorem on a nonempty Zariski-open locus `U ⊆ S_6^H`:
combining `FermatHiggsData`, `SeedPairingData`, and Fermat nodality (`fermat_nodality_at_2`)
via Green's density criterion on `X' = V(F - R q_s q_{-s})`, the Hodge conjecture on the
smooth Fano reflection quotient `X' / ⟨σ0⟩`, the two-form formula on the nodal resolution
`Ỹ_s`, and Chapter 1's prescribed-support theorem yields an `H`-invariant-denominator
certificate for every `F ∈ U` and every `A ∈ S_6^{[χ·det]}`. -/
theorem generic_paired_exchange_certificate
    (_hHiggs : FermatHiggsData)
    (_hSeed : Nonempty SeedPairingData)
    (_hNodal : ∀ (z : Fin 6 → ℂ) (c : ℂ),
      MvPolynomial.eval z (q_s 2) = 0 →
      (∀ i : Fin 6, MvPolynomial.eval z (pderiv i F_fermat) =
        c * MvPolynomial.eval z (pderiv i (q_s 2))) →
      z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 ∧ z 4 = 0) :
    ∃ U : Set Poly, U ⊆ SH6 ∧ ContainsNonemptyZariskiOpenSH6 U ∧
      ∀ F ∈ U, IsSmoothHypersurface F ∧
        ∀ A : Poly, A.IsHomogeneous 6 → IsChiDetEigen A →
          ∃ D N Q, IsHInvariant D ∧ HodgeComputer.Verify F A 6 1 D N Q := by
  sorry

/-- **Open Subgoal 4 (`specialize_paired_exchange_certificate`).**
Smooth mod-5 Fermat reduction and §3.6 supported-projector specialization:
given a nonempty Zariski-open locus `U ⊆ S_6^H` on which every member is smooth and
supports `S_6^{[χ·det]}` via `H`-invariant certificates, together with `FermatHiggsData`,
any member `F ∈ S_6^H` admitting good smooth reduction modulo 5 to `F_fermat` (hence
smooth over `ℂ`) inherits `HodgeComputer.HasCertificate F 1 A` for every `A ∈ S_6^{[χ·det]}`
via properness of relative Hilbert schemes (§3.6) and Chapter 1's support-to-certificate
theorem. -/
theorem specialize_paired_exchange_certificate
    (_hHiggs : FermatHiggsData)
    (U : Set Poly)
    (_hU_sub : U ⊆ SH6)
    (_hU_open : ContainsNonemptyZariskiOpenSH6 U)
    (_hU_cert : ∀ F ∈ U, IsSmoothHypersurface F ∧
      ∀ A : Poly, A.IsHomogeneous 6 → IsChiDetEigen A →
        ∃ D N Q, IsHInvariant D ∧ HodgeComputer.Verify F A 6 1 D N Q)
    (F : Poly) (_hF_mem : F ∈ SH6) (_hF_mod5 : HasMod5FermatReduction F)
    (A : Poly) (_hA_hom : A.IsHomogeneous 6) (_hA_chi : IsChiDetEigen A) :
    HodgeComputer.HasCertificate F 1 A := by
  sorry

/-! ### Assembled pipeline and target certificate (sorry-free glue) -/

/-- Full §3D.8 pipeline for any `H`-invariant sextic with good mod-5 Fermat reduction
and any sextic numerator `A ∈ S_6^{[χ·det]}`. -/
theorem paired_exchange_certificate_of_mod5_fermat
    (F : Poly) (hF_mem : F ∈ SH6) (hF_mod5 : HasMod5FermatReduction F)
    (A : Poly) (hA_hom : A.IsHomogeneous 6) (hA_chi : IsChiDetEigen A) :
    HodgeComputer.HasCertificate F 1 A := by
  have hHiggs : FermatHiggsData := fermat_higgs_verification
  have hSeed : Nonempty SeedPairingData := seed_pairing_verification
  obtain ⟨U, hU_sub, hU_open, hU_cert⟩ :=
    generic_paired_exchange_certificate hHiggs hSeed fermat_nodality_at_2
  exact specialize_paired_exchange_certificate
    hHiggs U hU_sub hU_open hU_cert F hF_mem hF_mod5 A hA_hom hA_chi

/-- Instantiation on the exact protected sextic `targetF` and numerator `targetA = X0^3 Y0^3`. -/
theorem target_certificate : HodgeComputer.HasCertificate targetF 1 targetA :=
  paired_exchange_certificate_of_mod5_fermat
    targetF targetF_mem_SH6 targetF_hasMod5FermatReduction
    targetA targetA_isHomogeneous targetA_isChiDetEigen

/-- Any certificate for a source `P` whose `[χ·det]`-projection equals `targetA`
also yields a certificate for `targetA` (via `H`-invariance of `targetF`). -/
theorem target_certificate_of_projChiDet {P : Poly}
    (hP : projChiDet P = targetA) (hcert : HodgeComputer.HasCertificate targetF 1 P) :
    HodgeComputer.HasCertificate targetF 1 targetA := by
  rw [← hP]
  exact hasCertificate_projChiDet targetF_isHInvariant hcert

end QuadricContactResidual
