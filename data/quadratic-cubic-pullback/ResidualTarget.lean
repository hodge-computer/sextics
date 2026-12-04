import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Trace.Basic
import HodgeComputer.Verify
import HodgeComputer.CertificateOperations
import HodgeComputer.Constructions.FiniteAlgebra.FractionDerivation
import HodgeTarget
import Proposal.Quadrics
import Proposal.PiolaPullback
import Proposal.StructuralObstructions

/-!
# Calibrated Residual Target, `m = 1` Piola E1 Witness, and Trace-Descent Milestones

This module performs the lossless reduction from the target sextic source
`A = X₀³ Y₀³` to a homogeneous tangent-correction problem for the calibrated
residual `A₀ = A - c · δ ∈ (Q₀, ..., Q₅)` (Discussion #175, Comments 3–4),
constructs the canonical `m = 1` Piola `E1` witness `(D_ram, N_ram)` on
`D_ram = δ · ∏ Q_k`, proves exact equivalence (`↔`) between `HasCertificate F 1 A`
and homogeneous tangent corrections to `(D_ram, N_ram)`, proves trace descent
from a finite covering-field primitive `CoveringFieldPrimitive` to a
`RegularTangentCorrection`, and isolates the two open milestones as named
`sorry` theorems:

1. `exists_covering_field_primitive` (core open geometric/correspondence frontier)
2. `homogenize_regular_tangent_correction` (graded projective extraction from a
   regular affine tangent correction)
-/

set_option autoImplicit false

namespace QuadraticCubicPullback

open MvPolynomial HodgeComputer HodgeComputer.Sextic HodgeTestbed

noncomputable section

/-! ### Part 1: Canonical calibrated residual target `A₀ = A - C c * δ` -/

/-- The unique scalar `c : ℂ` such that `A - C c * δ ∈ (Q₀, ..., Q₅)` with `Y`-odd quartic
coefficients (guaranteed by `existsUnique_traceConstant`). -/
def canonicalTraceConstant : ℂ :=
  Classical.choose existsUnique_traceConstant.exists

/-- Canonical `Y`-odd quartic tuple `(H₀, ..., H₅)` satisfying `A - C c * δ = ∑ Q_k H_k`. -/
def residualQuartics : Fin 6 → Poly :=
  Classical.choose (Classical.choose_spec existsUnique_traceConstant.exists)

/-- The calibrated residual target `A₀ = A - C c * δ` lying inside `(Q₀, ..., Q₅)`. -/
def residualTarget : Poly :=
  HodgeSubmission.A - C canonicalTraceConstant * delta

theorem residualQuartics_spec (k : Fin 6) :
    (residualQuartics k).IsHomogeneous 4 ∧
      signChange tau (residualQuartics k) = -(residualQuartics k) :=
  (Classical.choose_spec (Classical.choose_spec existsUnique_traceConstant.exists)).1 k

theorem residualTarget_eq_sum_Q_mul :
    residualTarget = ∑ k : Fin 6, Q k * residualQuartics k :=
  (Classical.choose_spec (Classical.choose_spec existsUnique_traceConstant.exists)).2

theorem canonicalTraceConstant_unique {c : ℂ} {H : Fin 6 → Poly}
    (hH : ∀ k, (H k).IsHomogeneous 4 ∧ signChange tau (H k) = -(H k))
    (heq : HodgeSubmission.A - C c * delta = ∑ k : Fin 6, Q k * H k) :
    c = canonicalTraceConstant :=
  existsUnique_traceConstant.unique ⟨H, hH, heq⟩
    (Classical.choose_spec existsUnique_traceConstant.exists)

theorem canonicalTraceConstant_ne_zero : canonicalTraceConstant ≠ 0 := by
  intro h0
  have hA : HodgeSubmission.A = ∑ k : Fin 6, Q k * residualQuartics k := by
    have h := residualTarget_eq_sum_Q_mul
    rw [residualTarget, h0, map_zero, zero_mul, sub_zero] at h
    exact h
  exact A_not_mem_quadric_ideal residualQuartics residualQuartics_spec hA

theorem residualTarget_isHomogeneous : residualTarget.IsHomogeneous 6 :=
  A_isHomogeneous.sub (by
    simpa using (isHomogeneous_C (Fin 6) canonicalTraceConstant).mul delta_isHomogeneous)

theorem residualTarget_homogeneous : Homogeneous residualTarget 6 :=
  Homogeneous.of_isHomogeneous residualTarget_isHomogeneous

theorem residualTarget_tau_odd : signChange tau residualTarget = -residualTarget := by
  unfold residualTarget
  rw [map_sub, map_mul, signChange_C, A_tau_odd, delta_tau_odd, mul_neg]
  abel

theorem residualTarget_not_mem_jacobian (B : Fin 6 → Poly) :
    residualTarget ≠ ∑ i : Fin 6, B i * pderiv i HodgeSubmission.F :=
  residual_not_mem_jacobian canonicalTraceConstant B

/-! ### Part 2: Canonical `m = 1` Piola E1 transfer on `D_ram = δ · ∏ Q_k` -/

/-- The degree-18 ramification-and-quadric denominator `D_ram = δ · ∏_{k=0}^5 Q_k`. -/
def D_ram : Poly :=
  delta * ∏ k : Fin 6, Q k

/-- The degree-14 Piola coefficient vector `v_k = (1/3) · H_k · ∏_{i ≠ k} Q_i`. -/
def ramCoeff (k : Fin 6) : Poly :=
  C (1 / 3 : ℂ) * residualQuartics k * ∏ i ∈ Finset.univ.erase k, Q i

/-- The degree-19 Piola pullback vector field `N_ram = adj(dQ) · v`, solving `E1` identically
for `residualTarget` on denominator `D_ram`. -/
def N_ram : Fin 6 → Poly :=
  piolaPullbackField Q ramCoeff

theorem prod_Q_isHomogeneous : (∏ k : Fin 6, Q k).IsHomogeneous 12 := by
  have h : (∏ k : Fin 6, Q k).IsHomogeneous (∑ _k : Fin 6, 2) :=
    IsHomogeneous.prod Finset.univ Q (fun _ => 2) (fun k _ => Q_isHomogeneous k)
  simpa using h

theorem D_ram_isHomogeneous : D_ram.IsHomogeneous 18 := by
  unfold D_ram
  simpa using delta_isHomogeneous.mul prod_Q_isHomogeneous

theorem isRelPrime_F_D_ram : IsRelPrime HodgeSubmission.F D_ram :=
  isRelPrime_F_delta.mul_right isRelPrime_F_prod_Q

theorem D_ram_ne_zero : D_ram ≠ 0 := by
  intro h0
  have hunit : IsUnit HodgeSubmission.F := by
    have hrel := isRelPrime_F_D_ram
    rw [h0] at hrel
    exact hrel dvd_rfl (dvd_zero _)
  have hdeg0 : HodgeSubmission.F.totalDegree = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have hmul : HodgeSubmission.F * ((u⁻¹ : Polyˣ) : Poly) = 1 := by
      rw [← hu]
      exact u.mul_inv
    have hF0 : HodgeSubmission.F ≠ 0 := F_ne_zero
    have hu0 : ((u⁻¹ : Polyˣ) : Poly) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hmul
      exact zero_ne_one hmul
    have hdeg := totalDegree_mul_of_isDomain hF0 hu0
    rw [hmul, totalDegree_one] at hdeg
    omega
  rw [F_totalDegree] at hdeg0
  omega

theorem ramCoeff_isHomogeneous (k : Fin 6) : (ramCoeff k).IsHomogeneous 14 := by
  unfold ramCoeff
  have hprod : (∏ i ∈ Finset.univ.erase k, Q i).IsHomogeneous 10 := by
    have h := IsHomogeneous.prod (Finset.univ.erase k) Q (fun _ => 2)
      (fun i _ => Q_isHomogeneous i)
    have hsum : (∑ _i ∈ Finset.univ.erase k, 2) = 10 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
      rfl
    simpa [hsum] using h
  have h1 : (C (1 / 3 : ℂ) * residualQuartics k).IsHomogeneous 4 := by
    simpa using (isHomogeneous_C (Fin 6) (1 / 3 : ℂ)).mul (residualQuartics_spec k).1
  simpa using h1.mul hprod

theorem N_ram_isHomogeneous (i : Fin 6) : (N_ram i).IsHomogeneous 19 := by
  unfold N_ram
  convert piola_isHomogeneous Q ramCoeff Q_isHomogeneous ramCoeff_isHomogeneous i

/-- **Exact `E1` identity for the canonical `m = 1` Piola witness**:
`directional F N_ram = A₀ * D_ram`. -/
theorem E1_residual_ram :
    directional HodgeSubmission.F N_ram = residualTarget * D_ram := by
  rw [← F_eq_sum_Q_cube]
  unfold N_ram
  rw [piola_directional_sum_cubes]
  change 3 * delta * ∑ k : Fin 6, Q k ^ 2 * ramCoeff k = residualTarget * D_ram
  have h3 : (3 : Poly) * C (1 / 3 : ℂ) = 1 := by
    rw [show (3 : Poly) = C (3 : ℂ) from rfl, ← map_mul]
    norm_num
  have hterm : ∀ k : Fin 6,
      3 * (Q k ^ 2 * ramCoeff k) = (Q k * residualQuartics k) * ∏ i : Fin 6, Q i := by
    intro k
    unfold ramCoeff
    have hprod : Q k * ∏ i ∈ Finset.univ.erase k, Q i = ∏ i : Fin 6, Q i :=
      Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ k)
    calc
      3 * (Q k ^ 2 * (C (1 / 3 : ℂ) * residualQuartics k * ∏ i ∈ Finset.univ.erase k, Q i))
        = (3 * C (1 / 3 : ℂ)) * (Q k * residualQuartics k) *
            (Q k * ∏ i ∈ Finset.univ.erase k, Q i) := by
          rw [pow_two]
          ring
      _ = (Q k * residualQuartics k) * ∏ i : Fin 6, Q i := by
          rw [h3, one_mul, hprod]
  calc
    3 * delta * ∑ k : Fin 6, Q k ^ 2 * ramCoeff k
      = delta * ∑ k : Fin 6, 3 * (Q k ^ 2 * ramCoeff k) := by
          rw [mul_comm (3 : Poly) delta, mul_assoc, Finset.mul_sum]
    _ = delta * ∑ k : Fin 6, (Q k * residualQuartics k) * ∏ i : Fin 6, Q i :=
          congrArg (delta * ·) (Finset.sum_congr rfl fun k _ => hterm k)
    _ = delta * ((∑ k : Fin 6, Q k * residualQuartics k) * ∏ i : Fin 6, Q i) := by
          rw [← Finset.sum_mul]
    _ = residualTarget * D_ram := by
          rw [← residualTarget_eq_sum_Q_mul, D_ram, mul_left_comm]

/-- Because `(D_ram, N_ram)` solves `E1` identically, its `q = 1` defect collapses to
`F * divergenceNumerator D_ram N_ram`. -/
theorem defect_residual_ram :
    defect HodgeSubmission.F residualTarget D_ram 1 N_ram =
      HodgeSubmission.F * divergenceNumerator D_ram N_ram := by
  unfold defect
  rw [Nat.cast_one, one_mul, E1_residual_ram]
  let a := residualTarget
  let d := D_ram
  let f := HodgeSubmission.F
  let dv := divergenceNumerator D_ram N_ram
  change a * d ^ 2 - d * (a * d) + f * dv = f * dv
  ring

/-! ### Part 3: General quotient-divergence algebra and lossless `↔` reduction -/

private theorem directional_linear_comb {n : ℕ} (P a b : AmbientPoly n)
    (U V : Fin (n + 1) → AmbientPoly n) :
    directional P (fun i => a * U i + b * V i) =
      a * directional P U + b * directional P V := by
  unfold directional
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl; intro i _; ring
  · apply Finset.sum_congr rfl; intro i _; ring

private theorem directional_mul_poly {n : ℕ} (P Q : AmbientPoly n)
    (U : Fin (n + 1) → AmbientPoly n) :
    directional (P * Q) U = Q * directional P U + P * directional Q U := by
  unfold directional
  simp_rw [pderiv_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl; intro i _; ring
  · apply Finset.sum_congr rfl; intro i _; ring

private theorem divergence_linear_comb {n : ℕ} (a b : AmbientPoly n)
    (U V : Fin (n + 1) → AmbientPoly n) :
    divergence (fun i => a * U i + b * V i) =
      a * divergence U + directional a U + b * divergence V + directional b V := by
  unfold divergence directional
  simp_rw [map_add, pderiv_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (∑ i : Fin (n + 1), pderiv i a * U i) = ∑ i : Fin (n + 1), pderiv i a * U i := rfl
  have h2 : (∑ i : Fin (n + 1), a * pderiv i (U i)) = a * ∑ i : Fin (n + 1), pderiv i (U i) :=
    (Finset.mul_sum ..).symm
  have h3 : (∑ i : Fin (n + 1), b * pderiv i (V i)) = b * ∑ i : Fin (n + 1), pderiv i (V i) :=
    (Finset.mul_sum ..).symm
  let s1 := ∑ i : Fin (n + 1), pderiv i a * U i
  let s2 := ∑ i : Fin (n + 1), a * pderiv i (U i)
  let s3 := ∑ i : Fin (n + 1), pderiv i b * V i
  let s4 := ∑ i : Fin (n + 1), b * pderiv i (V i)
  change (s1 + s2) + (s3 + s4) = s2 + s1 + s4 + s3
  abel

/-- Additivity of the cleared divergence numerator for `U / D₁ + V / D₂`:
`divNum (D₁ * D₂) (D₂ * U + D₁ * V) = D₂² * divNum D₁ U + D₁² * divNum D₂ V`. -/
theorem divergenceNumerator_add_quotient {n : ℕ} (D₁ D₂ : AmbientPoly n)
    (U V : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator (D₁ * D₂) (fun i => D₂ * U i + D₁ * V i) =
      D₂ ^ 2 * divergenceNumerator D₁ U + D₁ ^ 2 * divergenceNumerator D₂ V := by
  unfold divergenceNumerator
  rw [divergence_linear_comb, directional_mul_poly, directional_linear_comb,
    directional_linear_comb]
  let a := D₁
  let b := D₂
  let dU := divergence U
  let dV := divergence V
  let aU := directional D₁ U
  let aV := directional D₁ V
  let bU := directional D₂ U
  let bV := directional D₂ V
  change a * b * (b * dU + bU + a * dV + aV) -
      (b * (b * aU + a * aV) + a * (b * bU + a * bV)) =
    b ^ 2 * (a * dU - aU) + a ^ 2 * (b * dV - bV)
  ring

/-- Scaling invariance of the cleared divergence numerator:
`divNum (S * D) (S * U) = S² * divNum D U`. -/
theorem divergenceNumerator_cancel_factor {n : ℕ} (S D : AmbientPoly n)
    (U : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator (S * D) (fun i => S * U i) =
      S ^ 2 * divergenceNumerator D U := by
  unfold divergenceNumerator
  rw [divergence_mul, directional_mul_poly, directional_mul, directional_mul]
  let s := S
  let d := D
  let dU := divergence U
  let sU := directional S U
  let dU' := directional D U
  change s * d * (sU + s * dU) - (d * (s * sU) + s * (s * dU')) = s ^ 2 * (d * dU - dU')
  ring

/-- Negation of the vector field negates `divergenceNumerator`. -/
theorem divergenceNumerator_neg {n : ℕ} (D : AmbientPoly n)
    (U : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator D (fun i => -U i) = -divergenceNumerator D U := by
  unfold divergenceNumerator divergence directional
  simp_rw [map_neg, mul_neg, Finset.sum_neg_distrib]
  ring

/-- A **homogeneous tangent correction** of denominator degree `e` to `(D_ram, N_ram)`:
a rational vector field `M / E` tangent to `X = V(F)` (with `dF(M) = F * B`) that cancels
`div(N_ram / D_ram)` modulo `F` (i.e. `div(N_ram / D_ram + M / E) - B / E ≡ 0 (mod F)`). -/
structure TangentCorrection (D₀ : Poly) (N₀ : Fin 6 → Poly) (e : ℕ) where
  E : Poly
  M : Fin 6 → Poly
  B : Poly
  Q_rem : Poly
  E_ne_zero : E ≠ 0
  E_hom : E.IsHomogeneous e
  E_legal : IsRelPrime HodgeSubmission.F E
  M_hom : ∀ i, (M i).IsHomogeneous (e + 1)
  tangent : directional HodgeSubmission.F M = HodgeSubmission.F * B
  div_cancel :
    E ^ 2 * divergenceNumerator D₀ N₀ + D₀ ^ 2 * (divergenceNumerator E M - E * B) =
      HodgeSubmission.F * Q_rem

/-- A homogeneous tangent correction to `(D_ram, N_ram)` directly yields a `Verify` certificate
for the calibrated residual target `residualTarget` on denominator `D_ram * E`. -/
theorem TangentCorrection.verify_residual {e : ℕ}
    (tc : TangentCorrection D_ram N_ram e) :
    Verify HodgeSubmission.F residualTarget 6 1
      (D_ram * tc.E) (fun i => tc.E * N_ram i + D_ram * tc.M i) tc.Q_rem := by
  have hD_ne : D_ram * tc.E ≠ 0 := mul_ne_zero D_ram_ne_zero tc.E_ne_zero
  have hD_hom : (D_ram * tc.E).IsHomogeneous (18 + e) := D_ram_isHomogeneous.mul tc.E_hom
  have hN_hom : ∀ i, (tc.E * N_ram i + D_ram * tc.M i).IsHomogeneous (18 + e + 1) := by
    intro i
    have h1 : (tc.E * N_ram i).IsHomogeneous (18 + e + 1) := by
      have := tc.E_hom.mul (N_ram_isHomogeneous i)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have h2 : (D_ram * tc.M i).IsHomogeneous (18 + e + 1) := by
      have := D_ram_isHomogeneous.mul (tc.M_hom i)
      simpa [Nat.add_assoc] using this
    exact h1.add h2
  have hdeg : (D_ram * tc.E).totalDegree = 18 + e := hD_hom.totalDegree hD_ne
  refine
    { hypersurface_ne_zero := F_ne_zero
      hypersurface_homogeneous := F_isHomogeneous
      source_homogeneous := residualTarget_homogeneous
      denominator_ne_zero := hD_ne
      denominator_homogeneous := by simpa [hdeg] using hD_hom
      numerator_homogeneous := fun i => by
        have hdegN : ((18 + e + 1 : ℕ) : ℤ) = ((18 + e : ℕ) : ℤ) + (6 : ℕ) * (1 : ℕ) - (5 : ℕ) := by
          omega
        rw [hdeg, ← hdegN]
        exact Homogeneous.of_isHomogeneous (hN_hom i)
      denominator_legal := isRelPrime_F_D_ram.mul_right tc.E_legal
      identity := ?_ }
  unfold defect
  rw [Nat.cast_one, one_mul, directional_linear_comb, E1_residual_ram, tc.tangent,
    divergenceNumerator_add_quotient]
  have halg :
      residualTarget * (D_ram * tc.E) ^ 2 -
          D_ram * tc.E * (tc.E * (residualTarget * D_ram) + D_ram * (HodgeSubmission.F * tc.B)) +
          HodgeSubmission.F *
            (tc.E ^ 2 * divergenceNumerator D_ram N_ram +
              D_ram ^ 2 * divergenceNumerator tc.E tc.M) =
        HodgeSubmission.F *
          (tc.E ^ 2 * divergenceNumerator D_ram N_ram +
            D_ram ^ 2 * (divergenceNumerator tc.E tc.M - tc.E * tc.B)) := by
    let Fv := HodgeSubmission.F
    let Av := residualTarget
    let Dv := D_ram
    let Ev := tc.E
    let Bv := tc.B
    let d1 := divergenceNumerator D_ram N_ram
    let d2 := divergenceNumerator tc.E tc.M
    change Av * (Dv * Ev) ^ 2 - Dv * Ev * (Ev * (Av * Dv) + Dv * (Fv * Bv)) +
        Fv * (Ev ^ 2 * d1 + Dv ^ 2 * d2) =
      Fv * (Ev ^ 2 * d1 + Dv ^ 2 * (d2 - Ev * Bv))
    ring
  rw [halg, tc.div_cancel, pow_two, mul_assoc]

theorem TangentCorrection.hasCertificate_residual {e : ℕ}
    (tc : TangentCorrection D_ram N_ram e) :
    HasCertificate HodgeSubmission.F 1 residualTarget :=
  tc.verify_residual.hasCertificate

/-- **Exact lossless equivalence (`↔`)**: the target `HodgeSubmission.A` admits a `q = 1`
certificate on `X = V(F)` if and only if the canonical `m = 1` Piola witness `(D_ram, N_ram)`
admits a homogeneous tangent correction. -/
theorem hasCertificate_target_iff_tangentCorrection :
    HasCertificate HodgeSubmission.F 1 HodgeSubmission.A ↔
      ∃ e : ℕ, Nonempty (TangentCorrection D_ram N_ram e) := by
  constructor
  · intro hA
    have hres : HasCertificate HodgeSubmission.F 1 residualTarget :=
      hasCertificate_residual_shift_of_target canonicalTraceConstant hA
    obtain ⟨E', M', Q', hv⟩ := hres
    let e' := E'.totalDegree
    have hE'_hom : E'.IsHomogeneous e' := hv.denominator_homogeneous
    have hM'_hom : ∀ i, (M' i).IsHomogeneous (e' + 1) := by
      intro i
      have hm := hv.numerator_homogeneous i
      have hm' : Homogeneous (M' i) ((e' + 1 : ℕ) : ℤ) := by
        convert hm using 1
        rw [F_totalDegree]
        omega
      have hpos : (0 : ℤ) ≤ (e' + 1 : ℕ) := Int.natCast_nonneg _
      simpa using hm'.isHomogeneous hpos
    refine ⟨18 + 2 * e', ⟨{
      E := D_ram * E' ^ 2
      M := fun i => E' * (D_ram * M' i - E' * N_ram i)
      B := D_ram * (divergenceNumerator E' M' - HodgeSubmission.F * Q')
      Q_rem := D_ram ^ 4 * E' ^ 2 * Q'
      E_ne_zero := mul_ne_zero D_ram_ne_zero (pow_ne_zero 2 hv.denominator_ne_zero)
      E_hom := by
        have hsq : (E' ^ 2).IsHomogeneous (2 * e') := by
          convert hE'_hom.pow 2 using 1
          omega
        exact D_ram_isHomogeneous.mul hsq
      E_legal := isRelPrime_F_D_ram.mul_right (hv.denominator_legal.pow_right)
      M_hom := fun i => by
        have h1 : (D_ram * M' i).IsHomogeneous (18 + (e' + 1)) :=
          D_ram_isHomogeneous.mul (hM'_hom i)
        have h2 : (E' * N_ram i).IsHomogeneous (18 + (e' + 1)) := by
          convert hE'_hom.mul (N_ram_isHomogeneous i) using 1
          omega
        have hsub := h1.sub h2
        convert hE'_hom.mul hsub using 1
        omega
      tangent := ?_
      div_cancel := ?_
    }⟩⟩
    · have hM_lin : (fun i => E' * (D_ram * M' i - E' * N_ram i)) =
          (fun i => (E' * D_ram) * M' i + (-(E' ^ 2)) * N_ram i) := by
        funext i
        ring
      rw [hM_lin, directional_linear_comb, E1_residual_ram]
      have hid := hv.identity
      unfold defect at hid
      rw [Nat.cast_one, one_mul] at hid
      have hdirM' : E' * directional HodgeSubmission.F M' - residualTarget * E' ^ 2 =
          HodgeSubmission.F * divergenceNumerator E' M' - HodgeSubmission.F ^ 2 * Q' := by
        let Fv := HodgeSubmission.F
        let Av := residualTarget
        let Ev := E'
        let dirM := directional HodgeSubmission.F M'
        let divM := divergenceNumerator E' M'
        let Qv := Q'
        change Ev * dirM - Av * Ev ^ 2 = Fv * divM - Fv ^ 2 * Qv
        change Av * Ev ^ 2 - Ev * dirM + Fv * divM = Fv ^ 2 * Qv at hid
        linear_combination -hid
      let Fv := HodgeSubmission.F
      let Av := residualTarget
      let Dv := D_ram
      let Ev := E'
      let dirM := directional HodgeSubmission.F M'
      let divM := divergenceNumerator E' M'
      let Qv := Q'
      change Ev * Dv * dirM + -(Ev ^ 2) * (Av * Dv) = Fv * (Dv * (divM - Fv * Qv))
      change Ev * dirM - Av * Ev ^ 2 = Fv * divM - Fv ^ 2 * Qv at hdirM'
      linear_combination Dv * hdirM'
    · have hE_eq : D_ram * E' ^ 2 = E' * (E' * D_ram) := by ring
      have hM_eq : (fun i => E' * (D_ram * M' i - E' * N_ram i)) =
          (fun i => E' * (D_ram * M' i + E' * (-N_ram i))) := by
        funext i
        ring
      rw [hE_eq, hM_eq, divergenceNumerator_cancel_factor,
        divergenceNumerator_add_quotient E' D_ram M' (fun i => -N_ram i),
        divergenceNumerator_neg]
      let Fv := HodgeSubmission.F
      let Dv := D_ram
      let Ev := E'
      let d1 := divergenceNumerator D_ram N_ram
      let d2 := divergenceNumerator E' M'
      let Qv := Q'
      change (Ev * (Ev * Dv)) ^ 2 * d1 +
          Dv ^ 2 * (Ev ^ 2 * (Dv ^ 2 * d2 + Ev ^ 2 * -d1) - Ev * (Ev * Dv) * (Dv * (d2 - Fv * Qv))) =
        Fv * (Dv ^ 4 * Ev ^ 2 * Qv)
      ring
  · rintro ⟨e, ⟨tc⟩⟩
    exact hasCertificate_of_residual_shift canonicalTraceConstant tc.hasCertificate_residual

/-! ### Part 4: Finite covering-field trace descent (sorry-free) and open milestones -/

/-- An **ungraded (affine) regular tangent correction** to `(D_ram, N_ram)`: the same
tangency and divergence-cancellation equations with `IsRelPrime F E`, prior to graded
homogeneous extraction. -/
structure RegularTangentCorrection (D₀ : Poly) (N₀ : Fin 6 → Poly) where
  E : Poly
  M : Fin 6 → Poly
  B : Poly
  Q_rem : Poly
  E_ne_zero : E ≠ 0
  E_legal : IsRelPrime HodgeSubmission.F E
  tangent : directional HodgeSubmission.F M = HodgeSubmission.F * B
  div_cancel :
    E ^ 2 * divergenceNumerator D₀ N₀ + D₀ ^ 2 * (divergenceNumerator E M - E * B) =
      HodgeSubmission.F * Q_rem

/-- Ambient function field `K = Frac(ℂ[Z₀, ..., Z₅])`. -/
abbrev AmbientField := FractionRing Poly

/-- Coordinate partial derivation `∂/∂Z_i` extended from `ℂ[Z]` to `K = Frac(ℂ[Z])` via
`QuadricContactFraction.extend`. -/
def fieldDeriv (i : Fin 6) :=
  QuadricContactFraction.extend (P := Poly) (F := AmbientField)
    ((pderiv i : Derivation ℂ Poly Poly).restrictScalars ℚ)

private theorem deriv_nat_inv_mul {K : Type*} [Field K] [Algebra ℚ K]
    (D : Derivation ℚ K K) (d : ℕ) (x : K) :
    D ((d : K)⁻¹ * x) = (d : K)⁻¹ * D x := by
  have hq : (d : K)⁻¹ = algebraMap ℚ K (d : ℚ)⁻¹ := by simp
  rw [hq, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero,
    add_zero]

/-- A **finite covering-field tangent primitive** over `K = Frac(ℂ[Z])`:
a finite extension `L / K` equipped with lifted coordinate derivations `D_L` commuting with
`Algebra.trace K L`, a rational vector field `M_L` on `L` tangent to `X = V(F)` cancelling
`div(N_ram / D_ram)` modulo `F`, whose normalized trace `(1 / [L : K]) · Tr_{L/K}` is
regular along `X = V(F)`. -/
structure CoveringFieldPrimitive where
  L : Type
  [instField : Field L]
  [instAlgK : Algebra AmbientField L]
  [instFinDim : FiniteDimensional AmbientField L]
  [instAlgQ : Algebra ℚ L]
  [instTower : IsScalarTower ℚ AmbientField L]
  D_L : Fin 6 → Derivation ℚ L L
  trace_comm : ∀ i x, fieldDeriv i (Algebra.trace AmbientField L x) = Algebra.trace AmbientField L (D_L i x)
  M_L : Fin 6 → L
  B_L : L
  Q_L : L
  tangent_L :
    ∑ i : Fin 6, algebraMap AmbientField L (algebraMap Poly AmbientField (pderiv i HodgeSubmission.F)) * M_L i =
      algebraMap AmbientField L (algebraMap Poly AmbientField HodgeSubmission.F) * B_L
  divergence_L :
    (∑ i : Fin 6, D_L i (M_L i)) - B_L +
        algebraMap AmbientField L
          (algebraMap Poly AmbientField (divergenceNumerator D_ram N_ram) /
            algebraMap Poly AmbientField D_ram ^ 2) =
      algebraMap AmbientField L (algebraMap Poly AmbientField HodgeSubmission.F) * Q_L
  E_raw : Poly
  M_raw : Fin 6 → Poly
  B_raw : Poly
  Q_raw : Poly
  E_raw_ne_zero : E_raw ≠ 0
  E_raw_legal : IsRelPrime HodgeSubmission.F E_raw
  trace_M_eq : ∀ i,
    ((Module.finrank AmbientField L : AmbientField)⁻¹ * Algebra.trace AmbientField L (M_L i)) =
      algebraMap Poly AmbientField (M_raw i) / algebraMap Poly AmbientField E_raw
  trace_B_eq :
    ((Module.finrank AmbientField L : AmbientField)⁻¹ * Algebra.trace AmbientField L B_L) =
      algebraMap Poly AmbientField B_raw / algebraMap Poly AmbientField E_raw
  trace_Q_eq :
    ((Module.finrank AmbientField L : AmbientField)⁻¹ * Algebra.trace AmbientField L Q_L) =
      algebraMap Poly AmbientField Q_raw /
        (algebraMap Poly AmbientField D_ram ^ 2 * algebraMap Poly AmbientField E_raw ^ 2)

attribute [instance] CoveringFieldPrimitive.instField CoveringFieldPrimitive.instAlgK
  CoveringFieldPrimitive.instFinDim CoveringFieldPrimitive.instAlgQ
  CoveringFieldPrimitive.instTower

/-- **Sorry-free Trace Descent Theorem**: any `CoveringFieldPrimitive` descends via the
normalized field trace `(1 / [L : K]) · Tr_{L/K}` to a `RegularTangentCorrection` on
`(D_ram, N_ram)`. -/
def CoveringFieldPrimitive.descend_trace (p : CoveringFieldPrimitive) :
    RegularTangentCorrection D_ram N_ram := by
  letI := p.instField
  letI := p.instAlgK
  letI := p.instFinDim
  letI := p.instAlgQ
  letI := p.instTower
  let ι : Poly →+* AmbientField := algebraMap Poly AmbientField
  let d : ℕ := Module.finrank AmbientField p.L
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : AmbientField) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hι_inj : Function.Injective ι := IsFractionRing.injective Poly AmbientField
  have hE_ne : ι p.E_raw ≠ 0 := fun h => p.E_raw_ne_zero (hι_inj (by simpa using h))
  have hD_ne : ι D_ram ≠ 0 := fun h => D_ram_ne_zero (hι_inj (by simpa using h))
  have htr_alg : ∀ x : AmbientField,
      (d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L (algebraMap AmbientField p.L x) = x := by
    intro x
    rw [Algebra.trace_algebraMap, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  have htr_mul : ∀ (a : AmbientField) (y : p.L),
      (d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L (algebraMap AmbientField p.L a * y) =
        a * ((d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L y) := by
    intro a y
    have hsm : algebraMap AmbientField p.L a * y = a • y := (Algebra.smul_def a y).symm
    rw [hsm, map_smul, smul_eq_mul, mul_left_comm]
  have hderiv_inv_d : ∀ (i : Fin 6) (x : AmbientField),
      fieldDeriv i ((d : AmbientField)⁻¹ * x) = (d : AmbientField)⁻¹ * fieldDeriv i x :=
    fun i x => deriv_nat_inv_mul (fieldDeriv i) d x
  have htan : directional HodgeSubmission.F p.M_raw = HodgeSubmission.F * p.B_raw := by
    have h := congrArg (fun z : p.L => (d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L z)
      p.tangent_L
    rw [map_sum, Finset.mul_sum, htr_mul] at h
    have hL :
        (∑ i : Fin 6, (d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L
          (algebraMap AmbientField p.L (ι (pderiv i HodgeSubmission.F)) * p.M_L i)) =
        ι (directional HodgeSubmission.F p.M_raw) / ι p.E_raw := by
      unfold directional
      rw [map_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [htr_mul, p.trace_M_eq i, map_mul, mul_div_assoc]
    rw [hL, p.trace_B_eq] at h
    have hcross : ι (directional HodgeSubmission.F p.M_raw) =
        ι (HodgeSubmission.F * p.B_raw) := by
      rw [map_mul]
      have hmul := congrArg (fun z => z * ι p.E_raw) h
      change ι (directional HodgeSubmission.F p.M_raw) / ι p.E_raw * ι p.E_raw =
        ι HodgeSubmission.F * (ι p.B_raw / ι p.E_raw) * ι p.E_raw at hmul
      rw [div_mul_cancel₀ _ hE_ne, mul_assoc, div_mul_cancel₀ _ hE_ne] at hmul
      exact hmul
    exact hι_inj hcross
  have hdiv :
      p.E_raw ^ 2 * divergenceNumerator D_ram N_ram +
          D_ram ^ 2 * (divergenceNumerator p.E_raw p.M_raw - p.E_raw * p.B_raw) =
        HodgeSubmission.F * p.Q_raw := by
    have h := congrArg (fun z : p.L => (d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L z)
      p.divergence_L
    rw [map_add, map_sub, map_sum, mul_add, mul_sub, Finset.mul_sum, htr_alg, htr_mul,
      p.trace_B_eq, p.trace_Q_eq] at h
    have hsumD :
        (∑ i : Fin 6, (d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L (p.D_L i (p.M_L i))) =
          ι (divergenceNumerator p.E_raw p.M_raw) / ι p.E_raw ^ 2 := by
      have hterm : ∀ i : Fin 6,
          (d : AmbientField)⁻¹ * Algebra.trace AmbientField p.L (p.D_L i (p.M_L i)) =
            (ι (pderiv i (p.M_raw i)) * ι p.E_raw -
              ι (p.M_raw i) * ι (pderiv i p.E_raw)) / ι p.E_raw ^ 2 := by
        intro i
        rw [← p.trace_comm i (p.M_L i), ← hderiv_inv_d i, p.trace_M_eq i]
        exact QuadricContactFraction.extend_div
          ((pderiv i : Derivation ℂ Poly Poly).restrictScalars ℚ) (p.M_raw i) p.E_raw p.E_raw_ne_zero
      unfold divergenceNumerator divergence directional
      simp_rw [hterm, ← Finset.sum_div, map_sub, map_mul, map_sum, Finset.mul_sum,
        Finset.sum_sub_distrib]
      refine congrArg (· / ι p.E_raw ^ 2) (congrArg₂ (· - ·) ?_ ?_)
      · apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]
      · apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, mul_comm]
    rw [hsumD] at h
    have hD2E2_ne : ι D_ram ^ 2 * ι p.E_raw ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hD_ne) (pow_ne_zero 2 hE_ne)
    have hmul := congrArg (fun z => z * (ι D_ram ^ 2 * ι p.E_raw ^ 2)) h
    apply hι_inj
    have hK :
        ι (p.E_raw ^ 2 * divergenceNumerator D_ram N_ram +
            D_ram ^ 2 * (divergenceNumerator p.E_raw p.M_raw - p.E_raw * p.B_raw)) =
          ι (HodgeSubmission.F * p.Q_raw) := by
      simp only [map_add, map_sub, map_mul, map_pow]
      have hL1 :
          (ι (divergenceNumerator p.E_raw p.M_raw) / ι p.E_raw ^ 2 -
              ι p.B_raw / ι p.E_raw +
              ι (divergenceNumerator D_ram N_ram) / ι D_ram ^ 2) *
            (ι D_ram ^ 2 * ι p.E_raw ^ 2) =
            ι p.E_raw ^ 2 * ι (divergenceNumerator D_ram N_ram) +
              ι D_ram ^ 2 * (ι (divergenceNumerator p.E_raw p.M_raw) - ι p.E_raw * ι p.B_raw) := by
        field_simp [hD_ne, hE_ne]
        ring
      have hR1 :
          ι HodgeSubmission.F * (ι p.Q_raw / (ι D_ram ^ 2 * ι p.E_raw ^ 2)) *
            (ι D_ram ^ 2 * ι p.E_raw ^ 2) =
            ι HodgeSubmission.F * ι p.Q_raw := by
        rw [mul_assoc, div_mul_cancel₀ _ hD2E2_ne]
      change (ι (divergenceNumerator p.E_raw p.M_raw) / ι p.E_raw ^ 2 -
              ι p.B_raw / ι p.E_raw +
              ι (divergenceNumerator D_ram N_ram) / ι D_ram ^ 2) *
            (ι D_ram ^ 2 * ι p.E_raw ^ 2) =
          ι HodgeSubmission.F * (ι p.Q_raw / (ι D_ram ^ 2 * ι p.E_raw ^ 2)) *
            (ι D_ram ^ 2 * ι p.E_raw ^ 2) at hmul
      rw [hL1, hR1] at hmul
      exact hmul
    exact hK
  exact
    { E := p.E_raw
      M := p.M_raw
      B := p.B_raw
      Q_rem := p.Q_raw
      E_ne_zero := p.E_raw_ne_zero
      E_legal := p.E_raw_legal
      tangent := htan
      div_cancel := hdiv }

/-! ### Part 5: Open milestones (`sorry` frontier) -/

/-- **Open Milestone 1 (Core Geometric / Correspondence Frontier)**:
Construct a finite covering-field tangent primitive over `K = Frac(ℂ[Z])` cancelling the
divergence of the canonical `m = 1` Piola witness `N_ram / D_ram` modulo `F`, with normalized
trace regular along `X = V(F)`.

Per Discussion #175 (Comments 3–6), the residual `A₀ = A - c · δ` lies strictly outside the
Fermat pullback direction `δ` and outside both `X`-block and `Y`-block ternary quadratic nets
(proved in `StructuralObstructions.lean`). Constructing this primitive — e.g. from a moving-branch
or correspondence construction on the degree-16 cover `X / τ → C_Fermat` or an explicit auxiliary
correspondence — is the central open mathematical step. -/
theorem exists_covering_field_primitive : Nonempty CoveringFieldPrimitive := by
  sorry

/-- **Open Milestone 2 (Graded Extraction / Projective Homogenization)**:
Extract a homogeneous `TangentCorrection D_ram N_ram e` from an ungraded
`RegularTangentCorrection D_ram N_ram`.

Mathematically, reducing `E_raw` modulo `F` to its highest non-`F`-divisible homogeneous
component `E_k` and taking the degree-0 Laurent component of the rational identity yields a
homogeneous tangent correction (using irreducibility of `F`). -/
theorem homogenize_regular_tangent_correction :
    RegularTangentCorrection D_ram N_ram →
      ∃ e : ℕ, Nonempty (TangentCorrection D_ram N_ram e) := by
  sorry

end

end QuadraticCubicPullback
