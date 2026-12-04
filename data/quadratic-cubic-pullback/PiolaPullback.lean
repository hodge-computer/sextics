import HodgeTarget
import Proposal.Quadrics
import HodgeComputer.CertificateOperations
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Polynomial Piola pullback and exact certificate for `δ = det (∂Q_i / ∂Z_j)`

Proves the polynomial Piola identity `∑ j, ∂_j (adj(dQ)_{j k}) = 0` over any
commutative ring via `Finset.sum_involution` and `MvPolynomial.pderiv_comm`,
without division or matrix expansion. Applying this identity to the Fermat
subset-Euler field `(Q₀/3, Q₁/3, Q₂/3, 0, 0, 0)` yields a complete, sorry-free
strict degree-6 certificate `Verify F δ 6 1 (Q₀³ + Q₁³ + Q₂³) N_δ 0` for the
determinant density `δ`, and reduces `HasCertificate F 1 A` to
`HasCertificate F 1 (A - C c * δ)` for any scalar `c : ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace QuadraticCubicPullback

open MvPolynomial HodgeTestbed HodgeComputer HodgeComputer.Sextic
open scoped BigOperators

section PolynomialPiola

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The `(n+1) × (n+1)` Jacobian matrix `(∂Q_i / ∂Z_j)` of a polynomial map. -/
def jacMatrix (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) R) :=
  Matrix.of (fun i j => pderiv j (P i))

/-- Product rule for `pderiv` on a `Finset` product. -/
theorem pderiv_finset_prod {σ ι : Type*} [DecidableEq ι]
    (j : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    pderiv j (∏ i ∈ s, f i) =
      ∑ i ∈ s, pderiv j (f i) * ∏ r ∈ s.erase i, f r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (by simp [ha])]
    ring

/-- Explicit cofactor expansion of `M.adjugate j k` as a sum over permutations with `σ k = j`. -/
theorem adjugate_eq_sum_erase (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) R))
    (j k : Fin (n + 1)) :
    M.adjugate j k =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        if σ k = j then
          Equiv.Perm.sign σ • ∏ r ∈ Finset.univ.erase k, M r (σ r)
        else 0 := by
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Matrix.updateRow_self, Pi.single_apply]
  have hrest :
      ∏ x ∈ Finset.univ.erase k, M.updateRow k (Pi.single j 1) x (σ x) =
        ∏ x ∈ Finset.univ.erase k, M x (σ x) := by
    apply Finset.prod_congr rfl
    intro r hr
    exact congrFun (Matrix.updateRow_ne (Finset.mem_erase.mp hr).1) (σ r)
  rw [hrest]
  by_cases h : σ k = j
  · simp [h, Units.smul_def, zsmul_eq_mul]
  · simp [h]

/-- **Polynomial Piola identity**: every column of `adj(dP)` is divergence-free over any
commutative ring `R`. -/
theorem column_adjugate_divergence_zero (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), pderiv j ((jacMatrix P).adjugate j k) = 0 := by
  simp_rw [adjugate_eq_sum_erase, map_sum]
  rw [Finset.sum_comm]
  have hcollapse : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ∑ j : Fin (n + 1),
        pderiv j (if σ k = j then
          Equiv.Perm.sign σ • ∏ r ∈ Finset.univ.erase k, jacMatrix P r (σ r)
        else 0) =
      Equiv.Perm.sign σ •
        pderiv (σ k) (∏ r ∈ Finset.univ.erase k, jacMatrix P r (σ r)) := by
    intro σ
    rw [Finset.sum_eq_single (σ k)]
    · simp only [↓reduceIte, Units.smul_def, map_zsmul]
    · intro j _ hjk
      have hne : σ k ≠ j := Ne.symm hjk
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse, pderiv_finset_prod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro s hs
  have hsk : s ≠ k := (Finset.mem_erase.mp hs).1
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap k s) ?_ ?_ ?_ ?_
  · intro σ _
    have hsign : Equiv.Perm.sign (σ * Equiv.swap k s) = -Equiv.Perm.sign σ := by
      rw [map_mul, Equiv.Perm.sign_swap hsk.symm]
      simp
    have hk_val : (σ * Equiv.swap k s) k = σ s := by
      simp [Equiv.Perm.mul_apply]
    have hs_val : (σ * Equiv.swap k s) s = σ k := by
      simp [Equiv.Perm.mul_apply]
    have hmixed :
        pderiv ((σ * Equiv.swap k s) k) (jacMatrix P s ((σ * Equiv.swap k s) s)) =
          pderiv (σ k) (jacMatrix P s (σ s)) := by
      rw [hk_val, hs_val]
      simp only [jacMatrix, Matrix.of_apply]
      exact pderiv_comm (σ s) (σ k) (P s)
    have hprod :
        ∏ r ∈ (Finset.univ.erase k).erase s, jacMatrix P r ((σ * Equiv.swap k s) r) =
          ∏ r ∈ (Finset.univ.erase k).erase s, jacMatrix P r (σ r) := by
      apply Finset.prod_congr rfl
      intro r hr
      have hrs : r ≠ s := (Finset.mem_erase.mp hr).1
      have hrk : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrk hrs]
    rw [hsign, hmixed, hprod]
    simp [Units.smul_def]
  · intro σ _ _ heq
    have h1 : Equiv.swap k s = 1 := mul_left_cancel (heq.trans (mul_one σ).symm)
    have h2 := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e k) h1
    simp at h2
    exact hsk h2
  · intro _ _
    exact Finset.mem_univ _
  · intro σ _
    simp [mul_assoc]

/-- The adjugate entries of a matrix of degree-1 homogeneous polynomials are homogeneous of
degree `n`. -/
theorem isHomogeneous_adjugate_linear
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) R))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (j k : Fin (n + 1)) :
    (M.adjugate j k).IsHomogeneous n := by
  rw [adjugate_eq_sum_erase]
  refine IsHomogeneous.sum _ _ _ ?_
  intro σ _
  by_cases h : σ k = j
  · simp only [h, ↓reduceIte]
    have hprod : (∏ r ∈ Finset.univ.erase k, M r (σ r)).IsHomogeneous n := by
      have hcard : (Finset.univ.erase k).card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
        omega
      have hp := IsHomogeneous.prod (Finset.univ.erase k)
        (fun r => M r (σ r)) (fun _ => 1) (fun r _ => hM r (σ r))
      simpa [hcard] using hp
    have hcast : (Equiv.Perm.sign σ : ℤ) • (∏ r ∈ Finset.univ.erase k, M r (σ r)) =
        C ((Equiv.Perm.sign σ : ℤ) : R) * (∏ r ∈ Finset.univ.erase k, M r (σ r)) := by
      rw [zsmul_eq_mul, map_intCast]
    rw [Units.smul_def, hcast]
    simpa using (isHomogeneous_C (Fin (n + 1)) ((Equiv.Perm.sign σ : ℤ) : R)).mul hprod
  · simp only [h, ↓reduceIte]
    exact isHomogeneous_zero (Fin (n + 1)) R n

/-- The pulled-back Piola vector field `N_j = ∑ k, adj(dP)_{j k} * v_k`. -/
def piolaPullbackField (P v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
  fun j => ∑ k, (jacMatrix P).adjugate j k * v k

/-- Contraction of `P i` against `piolaPullbackField P v` equals `det(dP) * v i`. -/
theorem piola_directional_Q (P v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (i : Fin (n + 1)) :
    directional (P i) (piolaPullbackField P v) = (jacMatrix P).det * v i := by
  unfold directional piolaPullbackField
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin (n + 1),
      ∑ j : Fin (n + 1), pderiv j (P i) * ((jacMatrix P).adjugate j k * v k) =
        ((jacMatrix P) * (jacMatrix P).adjugate) i k * v k := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [jacMatrix, Matrix.of_apply]
    ring
  simp_rw [hinner, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : i ≠ k := Ne.symm hki
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Directional derivative of a sum of cubes `∑ i, (P i)^3` along a Piola pullback field. -/
theorem piola_directional_sum_cubes (P v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) :
    directional (∑ i : Fin (n + 1), (P i) ^ 3) (piolaPullbackField P v) =
      3 * (jacMatrix P).det * ∑ i : Fin (n + 1), (P i) ^ 2 * v i := by
  unfold directional
  simp_rw [map_sum, pderiv_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), (3 : MvPolynomial (Fin (n + 1)) R) * (P i) ^ 2 *
          pderiv j (P i) * piolaPullbackField P v j =
        3 * (jacMatrix P).det * ((P i) ^ 2 * v i) := by
    intro i
    have hpull :
        ∑ j : Fin (n + 1), (3 : MvPolynomial (Fin (n + 1)) R) * (P i) ^ 2 *
            pderiv j (P i) * piolaPullbackField P v j =
          3 * (P i) ^ 2 * directional (P i) (piolaPullbackField P v) := by
      unfold directional
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hpull, piola_directional_Q]
    ring
  simp_rw [Nat.cast_ofNat, Nat.reduceSub, hterm, ← Finset.mul_sum]

/-- Divergence of a Piola pullback field: the adjugate derivatives cancel identically. -/
theorem piola_divergence (P v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) :
    divergence (piolaPullbackField P v) =
      ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
        (jacMatrix P).adjugate j k * pderiv j (v k) := by
  unfold divergence piolaPullbackField
  simp_rw [map_sum, pderiv_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_add_distrib]
  have hzero :
      ∑ j : Fin (n + 1), pderiv j ((jacMatrix P).adjugate j k) * v k = 0 := by
    rw [← Finset.sum_mul, column_adjugate_divergence_zero P k, zero_mul]
  rw [hzero, zero_add]

/-- When `v k = C (c k) * P k`, the divergence of `piolaPullbackField P v` is `det(dP) * ∑ c_k`. -/
theorem piola_divergence_linear_Q (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (c : Fin (n + 1) → R) :
    divergence (piolaPullbackField P (fun k => C (c k) * P k)) =
      (jacMatrix P).det * C (∑ k : Fin (n + 1), c k) := by
  rw [piola_divergence]
  have hterm : ∀ k : Fin (n + 1),
      ∑ j : Fin (n + 1), (jacMatrix P).adjugate j k * pderiv j (C (c k) * P k) =
        (jacMatrix P).det * C (c k) := by
    intro k
    have hmul :
        ∑ j : Fin (n + 1), (jacMatrix P).adjugate j k * pderiv j (C (c k) * P k) =
          ((jacMatrix P) * (jacMatrix P).adjugate) k k * C (c k) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [pderiv_mul, pderiv_C, zero_mul, jacMatrix, Matrix.of_apply]
      ring
    rw [hmul, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, map_sum]

/-- Homogeneity of a Piola pullback field for quadrics `P` and degree-`m` vector `v`. -/
theorem piola_isHomogeneous (P v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) {m : ℕ}
    (hP : ∀ i, (P i).IsHomogeneous 2) (hv : ∀ k, (v k).IsHomogeneous m) (j : Fin (n + 1)) :
    (piolaPullbackField P v j).IsHomogeneous (n + m) := by
  unfold piolaPullbackField
  refine IsHomogeneous.sum _ _ _ ?_
  intro k _
  have hJ : ∀ a b, (jacMatrix P a b).IsHomogeneous 1 := fun a b =>
    isHomogeneous_pderiv (hP a) b
  exact (isHomogeneous_adjugate_linear (jacMatrix P) hJ j k).mul (hv k)

end PolynomialPiola

/-! ### Explicit strict degree-6 certificate for `δ = det (∂Q_i / ∂Z_j)` -/

/-- The degree-6 denominator `D_δ = Q₀³ + Q₁³ + Q₂³` pulled back from the Fermat cubic. -/
def D_delta : Poly := Q 0 ^ 3 + Q 1 ^ 3 + Q 2 ^ 3

/-- Scalar weights `(1/3, 1/3, 1/3, 0, 0, 0)` of the Fermat subset-Euler field on `C`. -/
def subsetEulerCoeff (k : Fin 6) : ℂ :=
  if k.val < 3 then (1 / 3 : ℂ) else 0

/-- The pulled-back degree-7 Piola numerator vector field serving `δ` over `D_delta`. -/
def N_delta : Fin 6 → Poly :=
  piolaPullbackField Q (fun k => C (subsetEulerCoeff k) * Q k)

theorem D_delta_isHomogeneous : D_delta.IsHomogeneous 6 := by
  unfold D_delta
  exact ((Q_isHomogeneous 0).pow 3).add ((Q_isHomogeneous 1).pow 3) |>.add
    ((Q_isHomogeneous 2).pow 3)

theorem D_delta_ne_zero : D_delta ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ)) h
  simp [D_delta, Q] at he

theorem N_delta_isHomogeneous (j : Fin 6) : (N_delta j).IsHomogeneous 7 := by
  have hv : ∀ k : Fin 6, (C (subsetEulerCoeff k) * Q k).IsHomogeneous 2 := fun k => by
    simpa using (isHomogeneous_C (Fin 6) (subsetEulerCoeff k)).mul (Q_isHomogeneous k)
  unfold N_delta
  convert piola_isHomogeneous Q (fun k => C (subsetEulerCoeff k) * Q k) Q_isHomogeneous hv j

theorem e1_delta : (1 : Poly) * directional HodgeSubmission.F N_delta = delta * D_delta := by
  rw [one_mul, ← F_eq_sum_Q_cube]
  unfold N_delta
  rw [piola_directional_sum_cubes]
  change 3 * delta * ∑ i : Fin 6, Q i ^ 2 * (C (subsetEulerCoeff i) * Q i) = delta * D_delta
  have hsum :
      3 * (∑ i : Fin 6, Q i ^ 2 * (C (subsetEulerCoeff i) * Q i)) = D_delta := by
    simp only [Fin.sum_univ_six, subsetEulerCoeff, D_delta]
    apply MvPolynomial.funext
    intro x
    simp
    ring
  calc
    3 * delta * ∑ i : Fin 6, Q i ^ 2 * (C (subsetEulerCoeff i) * Q i)
      = delta * (3 * ∑ i : Fin 6, Q i ^ 2 * (C (subsetEulerCoeff i) * Q i)) := by ring
    _ = delta * D_delta := by rw [hsum]

theorem e2_delta : divergenceNumerator D_delta N_delta = HodgeSubmission.F ^ 1 * 0 := by
  rw [mul_zero]
  unfold divergenceNumerator
  have hdiv : divergence N_delta = delta := by
    unfold N_delta
    rw [piola_divergence_linear_Q]
    change delta * C (∑ k : Fin 6, subsetEulerCoeff k) = delta
    have hsum : (∑ k : Fin 6, subsetEulerCoeff k) = 1 := by
      simp [Fin.sum_univ_six, subsetEulerCoeff]
      norm_num
    rw [hsum, map_one, mul_one]
  have hdir : directional D_delta N_delta = delta * D_delta := by
    unfold D_delta
    have hcube : ∀ i : Fin 6,
        directional (Q i ^ 3) N_delta = 3 * Q i ^ 2 * (delta * (C (subsetEulerCoeff i) * Q i)) := by
      intro i
      unfold directional
      simp_rw [pderiv_pow]
      have hpull :
          ∑ j : Fin 6, ((3 : ℕ) : Poly) * Q i ^ (3 - 1) * pderiv j (Q i) * N_delta j =
            3 * Q i ^ 2 * directional (Q i) N_delta := by
        unfold directional
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Nat.cast_ofNat, Nat.reduceSub]
        ring
      rw [hpull]
      unfold N_delta
      rw [piola_directional_Q]
      rfl
    have hadd : ∀ P₁ P₂ : Poly,
        directional (P₁ + P₂) N_delta = directional P₁ N_delta + directional P₂ N_delta := by
      intro P₁ P₂
      simp [directional, add_mul, Finset.sum_add_distrib]
    rw [hadd, hadd, hcube 0, hcube 1, hcube 2]
    apply MvPolynomial.funext
    intro x
    simp [subsetEulerCoeff]
    ring
  rw [hdiv, hdir]
  ring

/-- Complete, sorry-free strict degree-6 Piola pullback certificate for `δ = det (∂Q_i / ∂Z_j)`. -/
theorem verify_delta : Verify HodgeSubmission.F delta 6 1 D_delta N_delta 0 :=
  Verify.of_normalized F_ne_zero F_isHomogeneous delta_homogeneous
    D_delta_ne_zero D_delta_isHomogeneous N_delta_isHomogeneous (by norm_num)
    isRelPrime_F_D_delta (by simpa using e1_delta) e2_delta

/-- The pullback determinant density `δ` admits a `q = 1` certificate on `HodgeSubmission.F`. -/
theorem hasCertificate_delta : HasCertificate HodgeSubmission.F 1 delta :=
  verify_delta.hasCertificate

/-! ### Scalar scaling and canonical shift reduction -/

theorem verify_C_mul {n d q : ℕ} {F B D Q_rem : AmbientPoly n}
    {N : Fin (n + 1) → AmbientPoly n} (c : ℂ)
    (h : Verify F B d q D N Q_rem) :
    Verify F (C c * B) d q D (fun i => C c * N i) (C c * Q_rem) where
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
    have hdiv : divergenceNumerator D (fun i => C c * N i) = C c * divergenceNumerator D N := by
      unfold divergenceNumerator
      rw [divergence_mul, directional_mul]
      have hdC : directional (C c) N = 0 := by
        simp [directional]
      rw [hdC, zero_add]
      ring
    have hid : defect F (C c * B) D q (fun i => C c * N i) = C c * defect F B D q N := by
      unfold defect
      rw [hdir, hdiv]
      ring
    rw [hid, h.identity]
    ring

theorem hasCertificate_C_mul {n q : ℕ} {F B : AmbientPoly n} (c : ℂ)
    (h : HasCertificate F q B) :
    HasCertificate F q (C c * B) := by
  obtain ⟨D, N, Q_rem, hv⟩ := h
  exact ⟨D, fun i => C c * N i, C c * Q_rem, verify_C_mul c hv⟩

/-- Shifting the target `A` by any scalar multiple `c * δ` reduces certificate existence
equivalently to the shifted residual target `A - C c * δ`. -/
theorem hasCertificate_of_residual_shift (c : ℂ)
    (h : HasCertificate HodgeSubmission.F 1 (HodgeSubmission.A - C c * delta)) :
    HasCertificate HodgeSubmission.F 1 HodgeSubmission.A := by
  have hsum := h.add (hasCertificate_C_mul c hasCertificate_delta)
  have heq : (HodgeSubmission.A - C c * delta) + C c * delta = HodgeSubmission.A := by ring
  simpa only [heq] using hsum

/-- Conversely, a certificate for `A` yields a certificate for `A - C c * δ`. -/
theorem hasCertificate_residual_shift_of_target (c : ℂ)
    (h : HasCertificate HodgeSubmission.F 1 HodgeSubmission.A) :
    HasCertificate HodgeSubmission.F 1 (HodgeSubmission.A - C c * delta) := by
  have hsum := h.add (hasCertificate_C_mul (-c) hasCertificate_delta)
  have heq : HodgeSubmission.A + C (-c) * delta = HodgeSubmission.A - C c * delta := by
    rw [map_neg]
    ring
  simpa only [heq] using hsum

end QuadraticCubicPullback
