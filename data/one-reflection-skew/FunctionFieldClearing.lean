import HodgeComputer.Constructions.HoldoutCover.FiniteTrace
import HodgeComputer.Constructions.HoldoutCover.HomogeneousCertificate
import HodgeComputer.Constructions.HoldoutCover.Piola
import HodgeComputer.Constructions.HoldoutCover.PolynomialCalculus
import HodgeComputer.Constructions.HoldoutCover.ResidueClearing
import HodgeComputer.Constructions.HoldoutCover.ResidueDerivatives
import Proposal.TargetSymmetry
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Hypersurface function field, tangent derivations, and legal certificate clearing

This module constructs (with zero `sorry`):
- The coordinate domain `SkewCoordinateRing := AdjoinRoot skewUniPoly` and function
  field `SkewFunctionField := FractionRing SkewCoordinateRing` of `HodgeSubmission.F = 0`.
- The five commuting tangent derivations `skewTangent (i : Fin 5)` corresponding to
  `∂_{X0}, ∂_{X1}, ∂_{X2}, ∂_{Y0}, ∂_{Y1}` on `F = 0` with `Y2` implicit.
- The exact zero-sorry clearing and homogenization bridge
  `hasCertificate_of_cone_divergence` (and its finite-extension trace-descent version
  `hasCertificate_of_finite_extension_cone_divergence`), reducing
  `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`
  to the ordinary divergence equation `∑ i, skewTangent i (u i) = 5 * x0^3 * y0^3 / (36 * y2^11)`.
-/

set_option autoImplicit false
noncomputable section

namespace OneReflectionSkew

open MvPolynomial HodgeComputer HodgeComputer.Sextic HoldoutConstruction
open scoped BigOperators

/-- Coordinate ring `ℂ[X0, X1, X2, Y0, Y1, Y2] / (HodgeSubmission.F)`, presented
as `AdjoinRoot skewUniPoly` in `Y2` over `ℂ[X0, X1, X2, Y0, Y1]`. -/
abbrev SkewCoordinateRing : Type := AdjoinRoot skewUniPoly

instance skewCoordinateRing_isDomain : IsDomain SkewCoordinateRing :=
  AdjoinRoot.isDomain_of_prime skewUniPoly_irreducible.prime

/-- Function field of the affine cone `HodgeSubmission.F = 0`. -/
abbrev SkewFunctionField : Type := FractionRing SkewCoordinateRing

instance (priority := high) skewFunctionField_intAlgebra :
    Algebra ℤ SkewFunctionField := Ring.toIntAlgebra _

/-- Surjective quotient projection `ℂ[X0..Y2] →+* SkewCoordinateRing`. -/
def skewProjection : Poly →+* SkewCoordinateRing :=
  (AdjoinRoot.mk skewUniPoly).comp skewToUni.toRingHom

theorem skewProjection_surjective : Function.Surjective skewProjection :=
  (AdjoinRoot.mk_surjective (g := skewUniPoly)).comp skewToUni.surjective

theorem skewProjection_kernel (p : Poly) :
    skewProjection p = 0 ↔ HodgeSubmission.F ∣ p := by
  change AdjoinRoot.mk skewUniPoly (skewToUni p) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero, ← skewToUni_F]
  exact map_dvd_iff skewToUni

/-- Residue homomorphism `ℂ[X0..Y2] →+* SkewFunctionField`. -/
def skewResidueMap : Poly →+* SkewFunctionField :=
  (algebraMap SkewCoordinateRing SkewFunctionField).comp skewProjection

theorem skewResidueMap_kernel (p : Poly) :
    skewResidueMap p = 0 ↔ HodgeSubmission.F ∣ p :=
  residue_fractionMap_kernel skewProjection HodgeSubmission.F skewProjection_kernel p

theorem skewResidueMap_F : skewResidueMap HodgeSubmission.F = 0 :=
  (skewResidueMap_kernel HodgeSubmission.F).mpr (dvd_refl _)

/-- Any nonzero polynomial of `Y2`-degree strictly less than `6` has nonzero image
in `SkewFunctionField`. -/
theorem skewResidueMap_ne_zero_of_natDegree_lt_six (p : Poly)
    (hp : p ≠ 0) (hdeg : (skewToUni p).natDegree < 6) :
    skewResidueMap p ≠ 0 := by
  intro hz
  have hdvd : HodgeSubmission.F ∣ p := (skewResidueMap_kernel p).mp hz
  have hdvd' : skewUniPoly ∣ skewToUni p := by
    rw [← skewToUni_F]
    exact map_dvd skewToUni hdvd
  obtain ⟨q, hq⟩ := hdvd'
  have hq0 : q ≠ 0 := by
    intro hqz
    rw [hqz, mul_zero] at hq
    exact hp (skewToUni.injective (hq.trans (map_zero skewToUni).symm))
  have hnd := Polynomial.natDegree_mul skewUniPoly_monic.ne_zero hq0
  rw [← hq, skewUniPoly_natDegree] at hnd
  omega

/-- Any nonzero polynomial in the five base variables `(X0, X1, X2, Y0, Y1)` has
nonzero image in `SkewFunctionField`. -/
theorem skewResidueMap_base_ne_zero (p : Poly) (q : Coeff)
    (heq : skewToUni p = Polynomial.C q) (hq : q ≠ 0) :
    skewResidueMap p ≠ 0 := by
  apply skewResidueMap_ne_zero_of_natDegree_lt_six p
  · intro hp0
    rw [hp0, map_zero] at heq
    exact hq (Polynomial.C_eq_zero.mp heq.symm)
  · rw [heq, Polynomial.natDegree_C]
    decide

theorem skewResidueMap_C_injective :
    Function.Injective (skewResidueMap.comp MvPolynomial.C) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hc0
  exact skewResidueMap_base_ne_zero (C c) (C c) (skewToUni_C c) (MvPolynomial.C_ne_zero.mpr hc0) hc

instance skewFunctionField_charZero : CharZero SkewFunctionField :=
  charZero_of_injective_ringHom (f := skewResidueMap.comp MvPolynomial.C)
    skewResidueMap_C_injective

/-- Ambient coordinates in `SkewFunctionField`. -/
def x0 : SkewFunctionField := skewResidueMap (X (0 : Fin 6))
def x1 : SkewFunctionField := skewResidueMap (X (1 : Fin 6))
def x2 : SkewFunctionField := skewResidueMap (X (2 : Fin 6))
def y0 : SkewFunctionField := skewResidueMap (X (3 : Fin 6))
def y1 : SkewFunctionField := skewResidueMap (X (4 : Fin 6))
def y2 : SkewFunctionField := skewResidueMap (X (5 : Fin 6))

theorem x0_ne_zero : x0 ≠ 0 :=
  skewResidueMap_base_ne_zero (X 0) (X 0) skewToUni_X0 (MvPolynomial.X_ne_zero 0)

theorem x1_ne_zero : x1 ≠ 0 :=
  skewResidueMap_base_ne_zero (X 1) (X 1) skewToUni_X1 (MvPolynomial.X_ne_zero 1)

theorem x2_ne_zero : x2 ≠ 0 :=
  skewResidueMap_base_ne_zero (X 2) (X 2) skewToUni_X2 (MvPolynomial.X_ne_zero 2)

theorem y0_ne_zero : y0 ≠ 0 :=
  skewResidueMap_base_ne_zero (X 3) (X 3) skewToUni_X3 (MvPolynomial.X_ne_zero 3)

theorem y1_ne_zero : y1 ≠ 0 :=
  skewResidueMap_base_ne_zero (X 4) (X 4) skewToUni_X4 (MvPolynomial.X_ne_zero 4)

theorem y2_ne_zero : y2 ≠ 0 := by
  apply skewResidueMap_ne_zero_of_natDegree_lt_six (X 5) (MvPolynomial.X_ne_zero 5)
  rw [skewToUni_X_last, Polynomial.natDegree_X]
  decide

theorem skew_normal_eq :
    skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.F) = 6 * y2 ^ 5 := by
  change skewResidueMap (MvPolynomial.pderiv (5 : Fin 6) HodgeSubmission.F) = 6 * y2 ^ 5
  rw [pderiv_Y2_F, map_mul, map_ofNat, map_pow]
  rfl

theorem skew_normal_ne_zero :
    skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.F) ≠ 0 := by
  rw [skew_normal_eq]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 5 y2_ne_zero)

/-- Five commuting tangent derivations of `SkewFunctionField` corresponding to
`∂_{X0}, ∂_{X1}, ∂_{X2}, ∂_{Y0}, ∂_{Y1}` on `HodgeSubmission.F = 0` with `Y2` implicit. -/
def skewTangent (i : Fin 5) : Derivation ℤ SkewFunctionField SkewFunctionField :=
  residueTangent (K := SkewFunctionField) skewProjection skewProjection_surjective
    (integerPartial (5 : Fin 6)) (integerPartial i.castSucc) HodgeSubmission.F
    skewProjection_kernel skew_normal_ne_zero

theorem skewTangent_apply (i : Fin 5) (p : Poly) :
    skewTangent i (skewResidueMap p) =
      skewResidueMap (integerPartial i.castSucc p) -
        skewResidueMap (integerPartial i.castSucc HodgeSubmission.F) /
          skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.F) *
            skewResidueMap (integerPartial (5 : Fin 6) p) :=
  residueTangent_apply (K := SkewFunctionField) skewProjection skewProjection_surjective
    (integerPartial (5 : Fin 6)) (integerPartial i.castSucc) HodgeSubmission.F
    skewProjection_kernel skew_normal_ne_zero p

theorem skewTangents_commute (i j : Fin 5) :
    Function.Commute (skewTangent i) (skewTangent j) :=
  residueTangent_commute (K := SkewFunctionField) skewProjection skewProjection_surjective
    (integerPartial (5 : Fin 6)) (integerPartial i.castSucc) (integerPartial j.castSucc)
    HodgeSubmission.F skewProjection_kernel skew_normal_ne_zero
    (integerPartial_commute i.castSucc 5) (integerPartial_commute j.castSucc 5)
    (integerPartial_commute i.castSucc j.castSucc)

@[simp] theorem skewTangent_C (i : Fin 5) (c : ℂ) :
    skewTangent i (skewResidueMap (C c)) = 0 := by
  rw [skewTangent_apply]
  simp

theorem skewTangent_coord (i j : Fin 5) :
    skewTangent i (skewResidueMap (X j.castSucc)) = if j = i then 1 else 0 := by
  rw [skewTangent_apply, integerPartial_X_of_ne 5 j.castSucc (Fin.castSucc_ne_last j)]
  simp only [map_zero, mul_zero, sub_zero]
  by_cases hij : j = i
  · subst j
    simp
  · have hne : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective 5 h)
    simp [integerPartial_X_of_ne _ _ hne, hij]

theorem skewTangent_x0 (i : Fin 5) : skewTangent i x0 = if i = 0 then 1 else 0 := by
  simpa [x0, eq_comm] using skewTangent_coord i 0

theorem skewTangent_x1 (i : Fin 5) : skewTangent i x1 = if i = 1 then 1 else 0 := by
  simpa [x1, eq_comm] using skewTangent_coord i 1

theorem skewTangent_x2 (i : Fin 5) : skewTangent i x2 = if i = 2 then 1 else 0 := by
  simpa [x2, eq_comm] using skewTangent_coord i 2

theorem skewTangent_y0 (i : Fin 5) : skewTangent i y0 = if i = 3 then 1 else 0 := by
  simpa [y0, eq_comm] using skewTangent_coord i 3

theorem skewTangent_y1 (i : Fin 5) : skewTangent i y1 = if i = 4 then 1 else 0 := by
  simpa [y1, eq_comm] using skewTangent_coord i 4

theorem skewTangent_y2 (i : Fin 5) :
    skewTangent i y2 =
      -skewResidueMap (integerPartial i.castSucc HodgeSubmission.F) / (6 * y2 ^ 5) := by
  change skewTangent i (skewResidueMap (X (5 : Fin 6))) = _
  rw [skewTangent_apply, integerPartial_X_of_ne i.castSucc 5 (Ne.symm (Fin.castSucc_ne_last i)),
    integerPartial_X_self, skew_normal_eq]
  simp [neg_div]

theorem skew_normal_source_eq :
    (skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.A) *
        skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.F) -
      skewResidueMap HodgeSubmission.A *
        skewResidueMap (integerPartial (5 : Fin 6) (integerPartial (5 : Fin 6) HodgeSubmission.F))) /
      skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.F) ^ 2 =
      -(5 * x0 ^ 3 * y0 ^ 3) / (6 * y2 ^ 6) := by
  have hA0 : integerPartial (5 : Fin 6) HodgeSubmission.A = 0 := pderiv_Y2_A
  have hF2 : integerPartial (5 : Fin 6) (integerPartial (5 : Fin 6) HodgeSubmission.F) =
      30 * X (5 : Fin 6) ^ 4 := pderiv_Y2_pderiv_Y2_F
  have hA : skewResidueMap HodgeSubmission.A = x0 ^ 3 * y0 ^ 3 := by
    simp [HodgeSubmission.A, x0, y0]
  rw [hA0, hF2, skew_normal_eq, hA]
  simp only [map_zero, zero_mul, zero_sub, map_mul, map_ofNat, map_pow]
  change -(x0 ^ 3 * y0 ^ 3 * (30 * y2 ^ 4)) / (6 * y2 ^ 5) ^ 2 = _
  have hy2 : y2 ≠ 0 := y2_ne_zero
  field_simp [hy2]
  ring

/-- **Cone-divergence-to-certificate bridge**: any five-tuple `u : Fin 5 → SkewFunctionField`
solving the ordinary divergence equation `∑ i, skewTangent i (u i) = 5 * x0^3 * y0^3 / (36 * y2^11)`
on `SkewFunctionField` produces a fully legal, homogenized polynomial certificate
`HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. -/
theorem hasCertificate_of_cone_divergence
    (u : Fin 5 → SkewFunctionField)
    (hdiv : ∑ i : Fin 5, skewTangent i (u i) =
      5 * x0 ^ 3 * y0 ^ 3 / (36 * y2 ^ 11)) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let g0 : SkewFunctionField := skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.F)
  let w : Fin 5 → SkewFunctionField := fun i => g0 * u i
  have hg0 : g0 ≠ 0 := skew_normal_ne_zero
  have hg0_eq : g0 = 6 * y2 ^ 5 := skew_normal_eq
  have hresdiv : residueDivergence skewTangent g0 w = 5 * x0 ^ 3 * y0 ^ 3 / (6 * y2 ^ 6) := by
    rw [residueDivergence_cancel_density skewTangent g0 hg0 u]
    change g0 * ∑ i : Fin 5, skewTangent i (u i) = _
    rw [hdiv, hg0_eq]
    have hy2 : y2 ≠ 0 := y2_ne_zero
    field_simp [hy2]
    ring
  have heq :
      (skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.A) * g0 -
        skewResidueMap HodgeSubmission.A *
          skewResidueMap (integerPartial (5 : Fin 6) (integerPartial (5 : Fin 6) HodgeSubmission.F))) /
        g0 ^ 2 +
      ∑ i : Fin 5, (skewTangent i (w i) - w i * skewTangent i g0 / g0) = 0 := by
    have hsum : (∑ i : Fin 5, (skewTangent i (w i) - w i * skewTangent i g0 / g0)) =
        residueDivergence skewTangent g0 w := by
      simp only [residueDivergence, fieldDivergence, Finset.sum_sub_distrib,
        div_eq_mul_inv, Finset.sum_mul]
    have hsrc :
        (skewResidueMap (integerPartial (5 : Fin 6) HodgeSubmission.A) * g0 -
          skewResidueMap HodgeSubmission.A *
            skewResidueMap (integerPartial (5 : Fin 6) (integerPartial (5 : Fin 6) HodgeSubmission.F))) /
          g0 ^ 2 = -(5 * x0 ^ 3 * y0 ^ 3) / (6 * y2 ^ 6) :=
      skew_normal_source_eq
    rw [hsum, hresdiv, hsrc]
    ring
  obtain ⟨D, N0, N, Q, _hD, hlegal, hnormal, hdivP, _hdefect⟩ :=
    residue_solution_clearing skewResidueMap
      (integerPartial (5 : Fin 6)) (fun i : Fin 5 => integerPartial i.castSucc)
      skewTangent HodgeSubmission.F HodgeSubmission.A w
      skewF_irreducible skewResidueMap_kernel skew_normal_ne_zero
      (fun i => integerPartial_commute i.castSucc 5 _)
      skewTangent_apply
      (residue_common_representatives skewProjection skewProjection_surjective w)
      heq
  let Nall : Fin 6 → Poly := Fin.lastCases N0 N
  have hnorm_all : HodgeTestbed.directional HodgeSubmission.F Nall = HodgeSubmission.A * D := by
    rw [HodgeTestbed.directional, Fin.sum_univ_castSucc]
    simp only [Nall, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hcomm :
        (∑ i : Fin 5, MvPolynomial.pderiv i.castSucc HodgeSubmission.F * N i) +
          MvPolynomial.pderiv (Fin.last 5) HodgeSubmission.F * N0 =
        N0 * integerPartial (5 : Fin 6) HodgeSubmission.F +
          ∑ i : Fin 5, N i * integerPartial i.castSucc HodgeSubmission.F := by
      have h1 : MvPolynomial.pderiv (Fin.last 5) HodgeSubmission.F * N0 =
          N0 * integerPartial (5 : Fin 6) HodgeSubmission.F := mul_comm _ _
      have h2 : (∑ i : Fin 5, MvPolynomial.pderiv i.castSucc HodgeSubmission.F * N i) =
          ∑ i : Fin 5, N i * integerPartial i.castSucc HodgeSubmission.F := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      rw [h1, h2]
      exact add_comm _ _
    exact hcomm.trans hnormal
  have hdiv_all : HodgeTestbed.divergenceNumerator D Nall = HodgeSubmission.F * Q := by
    have hdiv1 : HodgeTestbed.divergence Nall =
        integerPartial (5 : Fin 6) N0 + ∑ i : Fin 5, integerPartial i.castSucc (N i) := by
      rw [HodgeTestbed.divergence, Fin.sum_univ_castSucc]
      simp only [Nall, Fin.lastCases_castSucc, Fin.lastCases_last]
      exact add_comm _ _
    have hdir1 : HodgeTestbed.directional D Nall =
        N0 * integerPartial (5 : Fin 6) D +
          ∑ i : Fin 5, N i * integerPartial i.castSucc D := by
      rw [HodgeTestbed.directional, Fin.sum_univ_castSucc]
      simp only [Nall, Fin.lastCases_castSucc, Fin.lastCases_last]
      have h1 : MvPolynomial.pderiv (Fin.last 5) D * N0 =
          N0 * integerPartial (5 : Fin 6) D := mul_comm _ _
      have h2 : (∑ i : Fin 5, MvPolynomial.pderiv i.castSucc D * N i) =
          ∑ i : Fin 5, N i * integerPartial i.castSucc D := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      rw [h1, h2]
      exact add_comm _ _
    have hdiv_eq : HodgeTestbed.divergenceNumerator D Nall =
        residueDivNum (integerPartial (5 : Fin 6))
          (fun i : Fin 5 => integerPartial i.castSucc) D N0 N := by
      rw [HodgeTestbed.divergenceNumerator, hdiv1, hdir1]
      rfl
    exact hdiv_eq.trans hdivP
  change HodgeComputer.HasCertificate HodgeSubmission.F 1 HodgeSubmission.A
  exact hasCertificate_of_normalized HodgeSubmission.F HodgeSubmission.A D Nall Q
    skewF_isHomogeneous skewA_isHomogeneous skewF_prime hlegal hnorm_all hdiv_all
    (5 : Fin 6) skewF_not_dvd_pderiv_Y2

/-- **Finite-extension descent for cone divergence**: any solution `u : Fin 5 → L`
in an arbitrary finite field extension `L / SkewFunctionField` with compatible derivations
descends via `Algebra.normalizedTrace` to a certificate for `one-reflection-skew`. -/
theorem hasCertificate_of_finite_extension_cone_divergence
    {L : Type*} [Field L] [Algebra SkewFunctionField L]
    [FiniteDimensional SkewFunctionField L]
    (E' : Fin 5 → Derivation ℤ L L)
    (hcompat : ∀ i x, E' i (algebraMap SkewFunctionField L x) =
      algebraMap SkewFunctionField L (skewTangent i x))
    (u : Fin 5 → L)
    (hdiv : ∑ i : Fin 5, E' i (u i) =
      algebraMap SkewFunctionField L (5 * x0 ^ 3 * y0 ^ 3 / (36 * y2 ^ 11))) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply hasCertificate_of_cone_divergence
    (fun i => Algebra.normalizedTrace SkewFunctionField L (u i))
  calc
    ∑ i : Fin 5, skewTangent i (Algebra.normalizedTrace SkewFunctionField L (u i))
        = ∑ i : Fin 5, Algebra.normalizedTrace SkewFunctionField L (E' i (u i)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (finiteNormalizedTrace_derivation (skewTangent i) (E' i) (hcompat i) (u i)).symm
    _ = Algebra.normalizedTrace SkewFunctionField L (∑ i : Fin 5, E' i (u i)) :=
          (map_sum _ _ _).symm
    _ = 5 * x0 ^ 3 * y0 ^ 3 / (36 * y2 ^ 11) := by
          rw [hdiv, Algebra.normalizedTrace_algebraMap_apply_eq_self]

end OneReflectionSkew
