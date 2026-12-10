import Proposal.QcrMonomials
import Proposal.QcrSymbols
import HodgeTarget
import HodgeComputer.Verify
import HodgeComputer.Constructions.ResidueCalculus.HomogeneousCertificate
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain
import HodgeComputer.Constructions.ResidueTransport.CoordinateIndependence
import HodgeTestbed.Algebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Target binding and polynomial interfaces for ordinary-hypersurface specialization -/

set_option autoImplicit false
noncomputable section

namespace QcrSpecialization

open MvPolynomial QcrMonomials QcrSymbols
open scoped BigOperators

/-- The protected numerator is exactly the distinguished orbit of the first layer. -/
private theorem source_eq : orbitPoly ℂ (B6 (28 : Fin 33)) = HodgeSubmission.A :=
  orbitPoly_source ℂ

private theorem monomial_six (R : Type*) [CommRing R] (a : Tuple) :
    monomial (toExp a) (1 : R) =
      X 0 ^ a 0 * (X 1 ^ a 1 * (X 2 ^ a 2 * (X 3 ^ a 3 * (X 4 ^ a 4 * X 5 ^ a 5)))) := by
  rw [monomial_toExp]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private theorem target_orbit_0 (R : Type*) [CommRing R] :
    orbitPoly R (E40 0) = X 5 ^ 6 := by
  have h : orbitFinset (E40 0) = {![0, 0, 0, 0, 0, 6]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_singleton]
  simp [monomial_six]

private theorem target_orbit_3 (R : Type*) [CommRing R] :
    orbitPoly R (E40 3) = X 2 ^ 6 := by
  have h : orbitFinset (E40 3) = {![0, 0, 6, 0, 0, 0]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_singleton]
  simp [monomial_six]

private theorem target_orbit_15 (R : Type*) [CommRing R] :
    orbitPoly R (E40 15) = X 1 ^ 6 + X 4 ^ 6 := by
  have h : orbitFinset (E40 15) = {![0, 6, 0, 0, 0, 0], ![0, 0, 0, 0, 6, 0]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_pair (by decide +kernel)]
  simp [monomial_six]

private theorem target_orbit_18 (R : Type*) [CommRing R] :
    orbitPoly R (E40 18) = X 0 * X 1 * X 3 * X 4 * X 5 ^ 2 := by
  have h : orbitFinset (E40 18) = {![1, 1, 0, 1, 1, 2]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_singleton]
  simp [monomial_six, mul_assoc]

private theorem target_orbit_19 (R : Type*) [CommRing R] :
    orbitPoly R (E40 19) = X 0 * X 1 * X 2 ^ 2 * X 3 * X 4 := by
  have h : orbitFinset (E40 19) = {![1, 1, 2, 1, 1, 0]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_singleton]
  simp [monomial_six, mul_assoc]

private theorem target_orbit_24 (R : Type*) [CommRing R] :
    orbitPoly R (E40 24) = X 0 ^ 2 * X 2 ^ 2 * X 5 ^ 2 + X 2 ^ 2 * X 3 ^ 2 * X 5 ^ 2 := by
  have h : orbitFinset (E40 24) = {![2, 0, 2, 0, 0, 2], ![0, 0, 2, 2, 0, 2]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_pair (by decide +kernel)]
  simp [monomial_six, mul_assoc]

private theorem target_orbit_27 (R : Type*) [CommRing R] :
    orbitPoly R (E40 27) = X 0 ^ 2 * X 1 * X 2 * X 4 * X 5 + X 1 * X 2 * X 3 ^ 2 * X 4 * X 5 := by
  have h : orbitFinset (E40 27) = {![2, 1, 1, 0, 1, 1], ![0, 1, 1, 2, 1, 1]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_pair (by decide +kernel)]
  simp [monomial_six, mul_assoc]

private theorem target_orbit_29 (R : Type*) [CommRing R] :
    orbitPoly R (E40 29) = X 0 ^ 2 * X 1 ^ 2 * X 4 ^ 2 + X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2 := by
  have h : orbitFinset (E40 29) = {![2, 2, 0, 0, 2, 0], ![0, 2, 0, 2, 2, 0]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_pair (by decide +kernel)]
  simp [monomial_six, mul_assoc]

private theorem target_orbit_36 (R : Type*) [CommRing R] :
    orbitPoly R (E40 36) = X 0 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 4 := by
  have h : orbitFinset (E40 36) = {![4, 0, 0, 2, 0, 0], ![2, 0, 0, 4, 0, 0]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_pair (by decide +kernel)]
  simp [monomial_six]

private theorem target_orbit_39 (R : Type*) [CommRing R] :
    orbitPoly R (E40 39) = X 0 ^ 6 + X 3 ^ 6 := by
  have h : orbitFinset (E40 39) = {![6, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0]} := by decide +kernel
  rw [orbitPoly, h]
  rw [Finset.sum_pair (by decide +kernel)]
  simp [monomial_six]

/-- Evaluation of the universal family at the protected rational parameter point. -/
private theorem target_eq :
    map (eval (fun e ↦ (targetPointQ e : ℂ))) (universalF ℂ) = HodgeSubmission.F := by
  simp only [universalF, map_sum, map_mul, map_C, eval_X, orbitPoly_map]
  let S : Finset (Fin 40) := {0, 3, 15, 18, 19, 24, 27, 29, 36, 39}
  have hs : ∀ e, e ∉ S → targetPointQ e = 0 := by decide +kernel
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  ·
    norm_num [S, targetPointQ]
    rw [target_orbit_0, target_orbit_3, target_orbit_15, target_orbit_18, target_orbit_19, target_orbit_24, target_orbit_27, target_orbit_29, target_orbit_36, target_orbit_39]
    simp only [HodgeSubmission.F]
    rw [show (10 / 7 : ℂ) = 10 * (1 / 7) by clear * -; grind only,
      show (5 / 7 : ℂ) = 5 * (1 / 7) by clear * -; grind only]
    simp only [map_mul, map_ofNat]
    clear * -; grind only
  · intro e _ he
    rw [hs e he, Rat.cast_zero, map_zero, zero_mul]

private theorem source_homogeneous : HodgeSubmission.A.IsHomogeneous 6 :=
  (isHomogeneous_X_pow (0 : Fin 6) 3).mul (isHomogeneous_X_pow (3 : Fin 6) 3)

private theorem toExp_degree (t : Tuple) : (toExp t).degree = totalDeg t := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [toExp_apply, Nat.cast_id, nsmul_eq_mul, mul_one, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, totalDeg, Fin.reduceSucc, add_assoc]

private theorem orbit_degree {t a : Tuple} (ha : a ∈ orbitFinset t) :
    totalDeg a = totalDeg t := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · rfl
  · simp [totalDeg, sw0]; omega
  · simp [totalDeg, sw1]; omega
  · simp [totalDeg, sw0, sw1]; omega

private theorem orbitPoly_homogeneous (R : Type*) [CommRing R] (t : Tuple) :
    (orbitPoly R t).IsHomogeneous (totalDeg t) := by
  classical
  apply (homogeneousSubmodule (Fin 6) R (totalDeg t)).sum_mem
  intro a ha
  exact isHomogeneous_monomial 1 ((toExp_degree a).trans (orbit_degree ha))

private theorem universalF_homogeneous (R : Type*) [CommRing R] :
    (universalF R).IsHomogeneous 6 := by
  classical
  apply (homogeneousSubmodule (Fin 6) (MvPolynomial (Fin 40) R) 6).sum_mem
  intro e _
  change (C (X e) * orbitPoly (MvPolynomial (Fin 40) R) (E40 e)).IsHomogeneous 6
  have h := (isHomogeneous_C (σ := Fin 6) (X e : MvPolynomial (Fin 40) R)).mul
    (orbitPoly_homogeneous (MvPolynomial (Fin 40) R) (E40 e))
  simpa only [zero_add, E40_deg] using h

private theorem target_homogeneous : HodgeSubmission.F.IsHomogeneous 6 := by
  rw [← target_eq]
  exact (universalF_homogeneous ℂ).map _

private def targetAsPolynomial : Polynomial (MvPolynomial (Fin 5) ℂ) :=
  finSuccEquiv ℂ 5 HodgeSubmission.F

private theorem finSucc_X1 : finSuccEquiv ℂ 5 (X (1 : Fin 6)) =
    Polynomial.C (X (0 : Fin 5)) := finSuccEquiv_X_succ (j := 0)

private theorem finSucc_X2 : finSuccEquiv ℂ 5 (X (2 : Fin 6)) =
    Polynomial.C (X (1 : Fin 5)) := finSuccEquiv_X_succ (j := 1)

private theorem finSucc_X3 : finSuccEquiv ℂ 5 (X (3 : Fin 6)) =
    Polynomial.C (X (2 : Fin 5)) := finSuccEquiv_X_succ (j := 2)

private theorem finSucc_X4 : finSuccEquiv ℂ 5 (X (4 : Fin 6)) =
    Polynomial.C (X (3 : Fin 5)) := finSuccEquiv_X_succ (j := 3)

private theorem finSucc_X5 : finSuccEquiv ℂ 5 (X (5 : Fin 6)) =
    Polynomial.C (X (4 : Fin 5)) := finSuccEquiv_X_succ (j := 4)

private theorem finSucc_C (c : ℂ) :
    finSuccEquiv ℂ 5 (C c) = Polynomial.C (C c) := by
  rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]

private def targetCoeff4 : MvPolynomial (Fin 5) ℂ := 5 * X 2 ^ 2

private def targetCoeff2 : MvPolynomial (Fin 5) ℂ :=
  5 * (X 0 ^ 2 * X 3 ^ 2 + X 0 * X 1 * X 3 * X 4 + X 1 ^ 2 * X 4 ^ 2 + X 2 ^ 4)

private def targetCoeff1 : MvPolynomial (Fin 5) ℂ :=
  (5 * X 0 * X 1 ^ 2 * X 2 * X 3 + 10 * X 0 * X 2 * X 3 * X 4 ^ 2) * C (1 / 7)

private def targetCoeff0 : MvPolynomial (Fin 5) ℂ :=
  X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6 + X 4 ^ 6 +
    5 * X 2 ^ 2 * (X 0 ^ 2 * X 3 ^ 2 + X 0 * X 1 * X 3 * X 4 + X 1 ^ 2 * X 4 ^ 2)

private theorem targetAsPolynomial_eq : targetAsPolynomial =
    Polynomial.X ^ 6 + Polynomial.C targetCoeff4 * Polynomial.X ^ 4 +
      Polynomial.C targetCoeff2 * Polynomial.X ^ 2 +
      Polynomial.C targetCoeff1 * Polynomial.X + Polynomial.C targetCoeff0 := by
  simp only [targetAsPolynomial, HodgeSubmission.F, targetCoeff4, targetCoeff2,
    targetCoeff1, targetCoeff0, map_add, map_mul, map_pow, map_ofNat,
    finSuccEquiv_X_zero, finSucc_X1, finSucc_X2, finSucc_X3, finSucc_X4,
    finSucc_X5, finSucc_C]
  grind only

private theorem targetAsPolynomial_monic : targetAsPolynomial.Monic := by
  rw [targetAsPolynomial_eq]
  monicity <;> norm_num

private theorem target_ne_zero : HodgeSubmission.F ≠ 0 := by
  intro h
  exact targetAsPolynomial_monic.ne_zero (by
    simp only [targetAsPolynomial, h, map_zero])

/-- A monic specialization to a Fermat curve proves irreducibility of the protected sextic. -/
private theorem target_irreducible : Irreducible HodgeSubmission.F := by
  let φ : MvPolynomial (Fin 5) ℂ →+* Polynomial ℂ :=
    eval₂Hom Polynomial.C
      ![Polynomial.C Complex.I * (Polynomial.X - 1), 0, 0, 0, 1]
  have hmap : targetAsPolynomial.map φ =
      (Polynomial.X : Polynomial (Polynomial ℂ)) ^ 6 +
        Polynomial.C (1 - (Polynomial.X - 1) ^ 6 : Polynomial ℂ) := by
    rw [targetAsPolynomial_eq]
    simp only [targetCoeff4, targetCoeff2, targetCoeff1, targetCoeff0,
      map_add, map_mul, map_pow, map_ofNat]
    norm_num [φ]
    rw [mul_pow, ← map_pow, ← map_pow, show Complex.I ^ 6 = -1 by norm_num]
    simp only [map_neg, map_one]
    clear * -; grind only
  apply Irreducible.of_map (f := finSuccEquiv ℂ 5)
  change Irreducible targetAsPolynomial
  apply targetAsPolynomial_monic.irreducible_of_irreducible_map φ
  rw [hmap]
  have hg : (1 - (Polynomial.X - 1) ^ 6 : Polynomial ℂ) =
      6 * Polynomial.X - 15 * Polynomial.X ^ 2 + 20 * Polynomial.X ^ 3 -
        15 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 5 - Polynomial.X ^ 6 := by clear * -; grind only
  rw [hg]
  exact ResidueCalculus.irreducible_power_add_constant _
    (by norm_num) (by norm_num) 6 (by decide)

private theorem target_prime : Prime HodgeSubmission.F :=
  irreducible_iff_prime.mp target_irreducible

private theorem target_coeff_six :
    HodgeSubmission.F.coeff (Finsupp.single (0 : Fin 6) 6) = 1 := by
  rw [← Finsupp.cons_zero_eq_single_zero, ← finSuccEquiv_coeff_coeff]
  change (targetAsPolynomial.coeff 6).coeff 0 = 1
  rw [targetAsPolynomial_eq]
  norm_num [Polynomial.coeff_C_mul_X_pow]

private theorem target_partial_zero_ne_zero : pderiv (0 : Fin 6) HodgeSubmission.F ≠ 0 := by
  intro hz
  have hc := congrArg (fun P : MvPolynomial (Fin 6) ℂ ↦ P.coeff (Finsupp.single 0 5)) hz
  rw [coeff_pderiv, ← Finsupp.single_add, target_coeff_six] at hc
  norm_num at hc

private theorem target_normal_chart :
    IsRelPrime HodgeSubmission.F (pderiv (0 : Fin 6) HodgeSubmission.F) := by
  apply target_irreducible.isRelPrime_iff_not_dvd.mpr
  intro hdvd
  have hdeg := totalDegree_le_of_dvd_of_isDomain hdvd target_partial_zero_ne_zero
  have hlt := ResidueCoordinateIndependence.pderiv_degree_lt HodgeSubmission.F 0 (by
    rw [target_homogeneous.totalDegree target_ne_zero]
    decide)
  exact (not_le_of_gt hlt) hdeg

/-- The exact cleared defect over an arbitrary coefficient ring. -/
private def defectPoly {K : Type*} [CommRing K]
    (F A D : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K) :
    MvPolynomial (Fin 6) K :=
  HodgeTestbed.clearedDefect F A D N

private inductive DefectData {K : Type*} [CommRing K]
    (F A : MvPolynomial (Fin 6) K) (legal : MvPolynomial (Fin 6) K → Prop) : Prop where
  | intro (D : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K)
      (Q : MvPolynomial (Fin 6) K) (hne : D ≠ 0) (hlegal : legal D)
      (hdefect : defectPoly F A D N = F ^ 2 * Q) : DefectData F A legal

private theorem defectPoly_map {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (F A D : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K) :
    map φ (defectPoly F A D N) =
      defectPoly (map φ F) (map φ A) (map φ D) (fun i ↦ map φ (N i)) := by
  simp only [defectPoly, HodgeTestbed.clearedDefect, HodgeTestbed.directional,
    HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence, map_add, map_sub, map_mul,
    map_sum, map_pow, pderiv_map]

/-- Rational representative of the source coordinate in the generic frame. -/
private theorem rationalFrame_source :
    rationalFrame genericF (Pi.single (Sum.inl (28 : Fin 33)) (1 : GenericField)) =
      (algebraMap (MvPolynomial (Fin 6) GenericField) (FractionRing (MvPolynomial (Fin 6) GenericField)))
        (orbitPoly GenericField (B6 (28 : Fin 33))) /
          ((algebraMap (MvPolynomial (Fin 6) GenericField) (FractionRing (MvPolynomial (Fin 6) GenericField))) genericF) ^ 2 := by
  classical
  simp [rationalFrame, Pi.single_apply, labelPole, labelTuple]

/-- The supplied divergence equation is exactly membership of the source coordinate
in the rational frame kernel. -/
private theorem source_mem_kernel_iff :
    Pi.single (Sum.inl (28 : Fin 33)) (1 : GenericField) ∈ genericFrameKernel ↔
      ∃ (W : Fin 6 → GenericSpatialRat) (r : GenericSpatialRat),
        r ∈ regularSubmodule genericF ∧ div W + r =
          (algebraMap (MvPolynomial (Fin 6) GenericField) (FractionRing (MvPolynomial (Fin 6) GenericField)))
            (orbitPoly GenericField (B6 (28 : Fin 33))) /
              ((algebraMap (MvPolynomial (Fin 6) GenericField) (FractionRing (MvPolynomial (Fin 6) GenericField))) genericF) ^ 2 := by
  simp only [mem_genericFrameKernel_iff, rationalFrame_source, eq_comm]

private theorem single_pole_sum {L : Type*} [Field L] (f e : L)
    (n dn de df : Fin 6 → L) :
    (∑ i, (f * e)⁻¹ ^ 2 * (f * e * dn i - n i * (f * de i + e * df i))) =
      (f * (e * ∑ i, dn i) - f * (∑ i, de i * n i) - e * (∑ i, df i * n i)) /
        (f ^ 2 * e ^ 2) := by
  have ht (i : Fin 6) :
      (f * e)⁻¹ ^ 2 * (f * e * dn i - n i * (f * de i + e * df i)) =
        (f * (e * dn i) - f * (de i * n i) - e * (df i * n i)) / (f ^ 2 * e ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, mul_pow, mul_add, sub_mul,
      sub_sub, mul_assoc, mul_left_comm, mul_comm]
  simp only [ht, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Divergence of a primitive with a single hypersurface pole, with every denominator cleared. -/
private theorem div_single_pole {K : Type*} [Field K]
    (F D : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K) :
    div (fun i ↦ (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (N i) / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F * (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) D)) =
      ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F * (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (HodgeTestbed.divergenceNumerator D N) -
        (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) D * (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (HodgeTestbed.directional F N)) /
          ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F ^ 2 * (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) D ^ 2) := by
  simp only [div, Derivation.leibniz_div, Derivation.leibniz,
    spatialPartial_algebraMap, smul_eq_mul]
  simpa only [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence,
    HodgeTestbed.directional, map_sub, map_mul, map_sum, mul_sub] using
    single_pole_sum ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) D) (fun i ↦ (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (N i))
      (fun i ↦ (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (pderiv i (N i))) (fun i ↦ (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (pderiv i D))
      (fun i ↦ (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (pderiv i F))

private theorem defect_fraction_scalar {L : Type*} [Field L]
    (f a d u v : L) (hd : d ≠ 0) :
    (a * d ^ 2 - d * u + f * v) / (f ^ 2 * d ^ 2) =
      a / f ^ 2 + (f * v - d * u) / (f ^ 2 * d ^ 2) := by
  rw [sub_add_eq_add_sub, add_sub_assoc, add_div,
    mul_div_mul_right _ _ (pow_ne_zero 2 hd)]

/-- The verifier's defect has the plus-divergence sign convention. -/
private theorem defectPoly_fraction {K : Type*} [Field K]
    (F A D : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K)
    (hD : D ≠ 0) :
    (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K)))
        (defectPoly F A D N) /
      (((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ 2 *
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) D) ^ 2) =
    (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) A /
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ 2 +
      div (fun i ↦ (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (N i) /
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F *
          (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) D)) := by
  have hd : (algebraMap (MvPolynomial (Fin 6) K)
      (FractionRing (MvPolynomial (Fin 6) K))) D ≠ 0 :=
    fun h ↦ hD (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  rw [div_single_pole F D N]
  simp only [defectPoly, HodgeTestbed.clearedDefect, map_add, map_sub, map_mul, map_pow]
  exact defect_fraction_scalar _ _ _ _ _ hd

/-- Multiplication preserves regularity along the hypersurface. -/
private theorem regular_mul {K : Type*} [Field K] (F : MvPolynomial (Fin 6) K)
    {x y : FractionRing (MvPolynomial (Fin 6) K)}
    (hx : x ∈ regularSubmodule F) (hy : y ∈ regularSubmodule F) :
    x * y ∈ regularSubmodule F := by
  obtain ⟨P, D, hD, hFD, hx⟩ := (mem_regularSubmodule_iff F x).mp hx
  obtain ⟨Q, E, hE, hFE, hy⟩ := (mem_regularSubmodule_iff F y).mp hy
  apply (mem_regularSubmodule_iff F _).mpr
  refine ⟨P * Q, D * E, mul_ne_zero hD hE, hFD.mul_right hFE, ?_⟩
  simp only [hx, hy, map_mul, div_mul_div_comm]

/-- Division by a legal chart polynomial preserves regularity. -/
private theorem regular_div_poly {K : Type*} [Field K] (F g : MvPolynomial (Fin 6) K)
    (hg : g ≠ 0) (hFg : IsRelPrime F g)
    {x : FractionRing (MvPolynomial (Fin 6) K)} (hx : x ∈ regularSubmodule F) :
    x / (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) g ∈ regularSubmodule F := by
  have hi : ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) g)⁻¹ ∈ regularSubmodule F := by
    apply (mem_regularSubmodule_iff F _).mpr
    exact ⟨1, g, hg, hFg, by simp⟩
  simpa only [div_eq_mul_inv] using regular_mul F hx hi

private theorem single_chart_decomposition {L : Type*} [Field L]
    (f : L) (g N : Fin 6 → L) (R : L) (p : Fin 6) (hp : g p ≠ 0)
    (hN : ∑ i, N i * g i = f * R) (i : Fin 6) :
    N i = f * (if i = p then R / g p else 0) +
      ∑ j, ((if j = p then N i / g p else 0) -
        (if i = p then N j / g p else 0)) * g j := by
  classical
  by_cases hi : i = p
  · subst i
    simp only [ite_true, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    rw [div_mul_cancel₀ _ hp]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, hN, ← mul_div_assoc]
    rw [← add_sub_assoc, add_sub_cancel_left]
  · simp only [ite_eq_right hi, sub_zero, mul_zero, zero_add, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (div_mul_cancel₀ _ hp).symm

/-- Single-chart pole lowering with regular coefficients, using the explicit bivector.
The syzygy identity is the leading-pole condition; no Koszul exactness theorem is assumed. -/
private theorem explicit_pole_lowering {K : Type*} [Field K] [CharZero K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) (k : ℕ)
    (N : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (R : FractionRing (MvPolynomial (Fin 6) K)) (p : Fin 6)
    (hg : pderiv p F ≠ 0) (hchart : IsRelPrime F (pderiv p F))
    (hNreg : ∀ i, N i ∈ regularSubmodule F) (hRreg : R ∈ regularSubmodule F)
    (hN : ∑ i, N i * (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (pderiv i F) =
      (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F * R) :
    ∃ M : Fin 6 → FractionRing (MvPolynomial (Fin 6) K),
      (∀ i, M i ∈ regularSubmodule F) ∧
      div (fun i ↦ N i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ (k + 2)) =
      div (fun i ↦ M i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ (k + 1)) := by
  classical
  have hgp : (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (pderiv p F) ≠ 0 :=
    fun h ↦ hg (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let g : Fin 6 → FractionRing (MvPolynomial (Fin 6) K) :=
    fun i ↦ algebraMap (MvPolynomial (Fin 6) K) _ (pderiv i F)
  let V := fun i ↦ if i = p then R / g p else 0
  let B := fun i j ↦ (if j = p then N i / g p else 0) -
    (if i = p then N j / g p else 0)
  apply koszul_pole_lowering_regular F hF k N V B
  · intro i j
    simp only [B, neg_sub]
  · exact single_chart_decomposition _ g N R p hgp hN
  · intro i
    dsimp only [V]
    split_ifs
    · exact regular_div_poly F (pderiv p F) hg hchart hRreg
    · exact (regularSubmodule F).zero_mem
  · intro i j
    dsimp only [B]
    apply (regularSubmodule F).sub_mem
    · split_ifs
      · exact regular_div_poly F (pderiv p F) hg hchart (hNreg i)
      · exact (regularSubmodule F).zero_mem
    · split_ifs
      · exact regular_div_poly F (pderiv p F) hg hchart (hNreg j)
      · exact (regularSubmodule F).zero_mem

private theorem directional_sub {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 6) K) (N M : Fin 6 → MvPolynomial (Fin 6) K) :
    HodgeTestbed.directional F (fun i ↦ N i - M i) =
      HodgeTestbed.directional F N - HodgeTestbed.directional F M := by
  simp only [HodgeTestbed.directional, mul_sub, Finset.sum_sub_distrib]

private theorem divNum_sub {K : Type*} [CommRing K]
    (D : MvPolynomial (Fin 6) K) (N M : Fin 6 → MvPolynomial (Fin 6) K) :
    HodgeTestbed.divergenceNumerator D (fun i ↦ N i - M i) =
      HodgeTestbed.divergenceNumerator D N - HodgeTestbed.divergenceNumerator D M := by
  simp only [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence, map_sub,
    Finset.sum_sub_distrib, directional_sub]
  grind only

private theorem directional_single {K : Type*} [CommRing K]
    (F P : MvPolynomial (Fin 6) K) (i : Fin 6) :
    HodgeTestbed.directional F (Pi.single i P) = pderiv i F * P := by
  classical
  simp [HodgeTestbed.directional, Pi.single_apply]

private theorem divergence_single {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 6) K) (i : Fin 6) :
    HodgeTestbed.divergence (Pi.single i P) = pderiv i P := by
  classical
  simp [HodgeTestbed.divergence, Pi.single_apply, apply_ite]

private theorem defect_normal_form {R : Type*} [CommRing R] [IsDomain R]
    (F A D B V Q : R) (hF : Prime F) (hD : ¬ F ∣ D)
    (h : A * D ^ 2 - D * B + F * V = F ^ 2 * Q) :
    ∃ T, B = A * D + F * T ∧ V = D * T + F * Q := by
  have hdvd : F ∣ D * (B - A * D) :=
    ⟨V - F * Q, by clear * - h; grind only⟩
  obtain ⟨T, hT⟩ := (hF.dvd_mul.mp hdvd).resolve_left hD
  have hB : B = A * D + F * T := by clear * - hT; grind only
  refine ⟨T, hB, ?_⟩
  apply mul_left_cancel₀ hF.ne_zero
  clear * - h hB; grind only

/-- A legal pole-one defect can be normalized on any legal normal chart.
The adjustment of the primitive is regular along the hypersurface. -/
private theorem normalize_defect {K : Type*} [Field K]
    (F A D : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K)
    (Q : MvPolynomial (Fin 6) K) (hF : Prime F) (hD : D ≠ 0)
    (hlegal : IsRelPrime F D) (p : Fin 6) (hg : pderiv p F ≠ 0)
    (hchart : IsRelPrime F (pderiv p F))
    (hdefect : defectPoly F A D N = F ^ 2 * Q) :
    ∃ (E : MvPolynomial (Fin 6) K) (M : Fin 6 → MvPolynomial (Fin 6) K)
      (V : MvPolynomial (Fin 6) K), E ≠ 0 ∧ IsRelPrime F E ∧
      HodgeTestbed.directional F M = A * E ∧
      HodgeTestbed.divergenceNumerator E M = F * V := by
  classical
  obtain ⟨T, hnormal, hdivnum⟩ := defect_normal_form F A D
    (HodgeTestbed.directional F N) (HodgeTestbed.divergenceNumerator D N) Q hF
    (hF.irreducible.isRelPrime_iff_not_dvd.mp hlegal) hdefect
  let g := pderiv p F
  let M : Fin 6 → MvPolynomial (Fin 6) K :=
    fun i ↦ g * N i - (Pi.single p (F * T) : Fin 6 → MvPolynomial (Fin 6) K) i
  let V := g ^ 2 * Q + T * (g * pderiv p D + D * pderiv p g) -
    g * D * pderiv p T
  refine ⟨g * D, M, V, mul_ne_zero hg hD, hchart.mul_right hlegal, ?_, ?_⟩
  · rw [show HodgeTestbed.directional F M =
        HodgeTestbed.directional F (fun i ↦ g * N i) -
          HodgeTestbed.directional F (Pi.single p (F * T)) from directional_sub _ _ _,
      HodgeTestbed.directional_mul, directional_single, hnormal]
    dsimp only [g]
    clear * -; grind only
  · dsimp only [M]
    rw [divNum_sub, HodgeTestbed.divergenceNumerator_mul, hdivnum]
    rw [HodgeTestbed.divergenceNumerator, divergence_single, directional_single]
    rw [pderiv_mul, pderiv_mul]
    dsimp only [V, g]
    clear * -; grind only

/-- Legal, possibly inhomogeneous pole-one polynomial data suffice for the protected target.
Homogeneity is supplied by the shared finite homogeneous extraction theorem. -/
private theorem hasCertificate_of_legal_defect
    (D : MvPolynomial (Fin 6) ℂ) (N : Fin 6 → MvPolynomial (Fin 6) ℂ)
    (Q : MvPolynomial (Fin 6) ℂ) (hD : D ≠ 0)
    (hlegal : IsRelPrime HodgeSubmission.F D)
    (hdefect : defectPoly HodgeSubmission.F HodgeSubmission.A D N =
      HodgeSubmission.F ^ 2 * Q) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨E, M, V, _, hE, hnormal, hdiv⟩ := normalize_defect
    HodgeSubmission.F HodgeSubmission.A D N Q target_prime hD hlegal 0
      target_partial_zero_ne_zero target_normal_chart hdefect
  exact ResidueCalculus.hasCertificate_of_normalized HodgeSubmission.F HodgeSubmission.A
    E M V target_homogeneous source_homogeneous target_prime hE hnormal hdiv 0
      (target_irreducible.isRelPrime_iff_not_dvd.mp target_normal_chart)

private theorem regular_polynomial {K : Type*} [Field K]
    (F P : MvPolynomial (Fin 6) K) :
    (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) P ∈
      regularSubmodule F := by
  apply (mem_regularSubmodule_iff F _).mpr
  exact ⟨P, 1, one_ne_zero, isRelPrime_one_right, by simp⟩

/-- Every rational vector field has a common finite hypersurface pole, with numerators
regular along the prime hypersurface. -/
private theorem bounded_primitive {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : Prime F)
    (W : Fin 6 → FractionRing (MvPolynomial (Fin 6) K)) :
    ∃ (m : ℕ) (N : Fin 6 → FractionRing (MvPolynomial (Fin 6) K)),
      (∀ i, N i ∈ regularSubmodule F) ∧
      ∀ i, W i = N i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ m := by
  let P := MvPolynomial (Fin 6) K
  let L := FractionRing P
  let ι : P →+* L := algebraMap P L
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors P) W
  choose N hN using hb
  have hb0 : (b : P) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  have hfin : FiniteMultiplicity F (b : P) := FiniteMultiplicity.of_prime_left hF hb0
  obtain ⟨D, hD, hnot⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hD0 : D ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hD
    exact hb0 hD
  have hd : ι D ≠ 0 := fun h ↦ hD0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hf : ι F ≠ 0 := fun h ↦ hF.ne_zero
    (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let m := multiplicity F (b : P)
  refine ⟨m, fun i ↦ ι (N i) / ι D, ?_, ?_⟩
  · intro i
    exact (mem_regularSubmodule_iff F _).mpr
      ⟨N i, D, hD0, hF.irreducible.isRelPrime_iff_not_dvd.mpr hnot, rfl⟩
  · intro i
    apply (eq_div_iff (pow_ne_zero m hf)).mpr
    apply (eq_div_iff hd).mpr
    have he : ι (N i) = ι (b : P) * W i := by
      simpa only [Algebra.smul_def] using hN i
    rw [he, hD, map_mul, map_pow]
    ring

private theorem deriv_div_power {L : Type*} [Field L] [Algebra ℤ L]
    (D : Derivation ℤ L L) (a f : L) (k : ℕ) :
    D (a / f ^ (k + 2)) = D a / f ^ (k + 2) -
      ((k + 2 : ℕ) : L) * (a * D f) / f ^ (k + 3) := by
  simp only [div_eq_mul_inv, ← inv_pow]
  rw [D.leibniz, D.leibniz_pow, D.leibniz_inv]
  simp only [smul_eq_mul, nsmul_eq_mul, show k + 2 - 1 = k + 1 by omega, pow_succ]
  grind only

/-- The exact divergence formula at an arbitrary finite hypersurface pole. -/
private theorem div_pole {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K)
    (N : Fin 6 → FractionRing (MvPolynomial (Fin 6) K)) (k : ℕ) :
    div (fun i ↦ N i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ (k + 2)) =
    div N / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ (k + 2) -
      ((k + 2 : ℕ) : FractionRing (MvPolynomial (Fin 6) K)) *
        (∑ i : Fin 6, N i * (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (pderiv i F)) /
          ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ (k + 3) := by
  simp only [div, deriv_div_power, spatialPartial_algebraMap, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum]

private theorem leading_pole_identity {L : Type*} [Field L] [CharZero L]
    (f a d s : L) (k : ℕ) (hf : f ≠ 0) :
    s / f = (((k + 2 : ℕ) : L)⁻¹) *
      (d - a * f ^ k + (a / f ^ 2 -
        (d / f ^ (k + 2) - ((k + 2 : ℕ) : L) * s / f ^ (k + 3))) * f ^ (k + 2)) := by
  have hk : ((k + 2 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  simp only [pow_succ]
  clear * -; grind only

/-- Regularity of the error forces the leading normal contraction to be divisible by `F`
in its local ring. This extracts the needed syzygy without a polynomial divisibility argument. -/
private theorem leading_contraction_regular {K : Type*} [Field K] [CharZero K]
    (F A : MvPolynomial (Fin 6) K) (hF : F ≠ 0)
    (N : Fin 6 → FractionRing (MvPolynomial (Fin 6) K)) (k : ℕ)
    (hN : ∀ i, N i ∈ regularSubmodule F)
    (herror : (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) A /
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ 2 -
      div (fun i ↦ N i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ (k + 2)) ∈
        regularSubmodule F) :
    (∑ i : Fin 6, N i * (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (pderiv i F)) /
        (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F ∈ regularSubmodule F := by
  let L := FractionRing (MvPolynomial (Fin 6) K)
  let ι : MvPolynomial (Fin 6) K →+* L := algebraMap _ _
  let f := ι F
  let a := ι A
  let r := a / f ^ 2 - div (fun i ↦ N i / f ^ (k + 2))
  let S := ∑ i : Fin 6, N i * ι (pderiv i F)
  have hf : f ≠ 0 := fun h ↦ hF (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hdiv : div N ∈ regularSubmodule F :=
    (regularSubmodule F).sum_mem fun i _ ↦ spatialPartial_regular F i (hN i)
  have hfk (j : ℕ) : f ^ j ∈ regularSubmodule F := by
    simpa only [map_pow] using regular_polynomial F (F ^ j)
  have hpoly : a * f ^ k ∈ regularSubmodule F :=
    regular_mul F (regular_polynomial F A) (hfk k)
  have hr : r * f ^ (k + 2) ∈ regularSubmodule F := regular_mul F herror (hfk (k + 2))
  have hz := (regularSubmodule F).add_mem ((regularSubmodule F).sub_mem hdiv hpoly) hr
  have hs := (regularSubmodule F).smul_mem (((k + 2 : ℕ) : K)⁻¹) hz
  have he : S / f = algebraMap K L (((k + 2 : ℕ) : K)⁻¹) *
      (div N - a * f ^ k + r * f ^ (k + 2)) := by
    rw [map_inv₀, map_natCast]
    dsimp only [r]
    have hd := div_pole F N k
    change div (fun i ↦ N i / f ^ (k + 2)) =
      div N / f ^ (k + 2) - ((k + 2 : ℕ) : L) * S / f ^ (k + 3) at hd
    rw [hd]
    exact leading_pole_identity f a (div N) S k hf
  rw [← Algebra.smul_def] at he
  exact he.symm ▸ hs

private theorem lower_poles {L : Type*} [Field L] (P : L → Prop)
    (d : (Fin 6 → L) → L) (f a : L) (hf : f ≠ 0)
    (hmul : ∀ x, P x → P (f * x))
    (step : ∀ (k : ℕ) (N : Fin 6 → L), (∀ i, P (N i)) → P (a / f ^ 2 - d (fun i ↦ N i / f ^ (k + 2))) →
      ∃ M : Fin 6 → L, (∀ i, P (M i)) ∧
        d (fun i ↦ N i / f ^ (k + 2)) = d (fun i ↦ M i / f ^ (k + 1)))
    (m : ℕ) (N : Fin 6 → L) (hN : ∀ i, P (N i))
    (he : P (a / f ^ 2 - d (fun i ↦ N i / f ^ m))) :
    ∃ M : Fin 6 → L, (∀ i, P (M i)) ∧ d (fun i ↦ N i / f ^ m) = d (fun i ↦ M i / f) := by
  induction m generalizing N with
  | zero =>
    refine ⟨fun i ↦ f * N i, fun i ↦ hmul _ (hN i), ?_⟩
    simp only [pow_zero, div_one]
    exact congrArg d (funext fun i ↦ (mul_div_cancel_left₀ (N i) hf).symm)
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨N, hN, ?_⟩
      simp only [pow_succ, pow_zero, one_mul]
    | succ k =>
      obtain ⟨M, hM, hdiv⟩ := step k N hN he
      obtain ⟨V, hV, hVeq⟩ := ih M hM (hdiv ▸ he)
      exact ⟨V, hV, hdiv.trans hVeq⟩

/-- A primitive with a finite hypersurface pole can be lowered all the way to pole one,
without changing its divergence. -/
private theorem pole_one_of_bounded {K : Type*} [Field K] [CharZero K]
    (F A : MvPolynomial (Fin 6) K) (hF : F ≠ 0) (p : Fin 6)
    (hg : pderiv p F ≠ 0) (hchart : IsRelPrime F (pderiv p F))
    (m : ℕ) (N : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (hN : ∀ i, N i ∈ regularSubmodule F)
    (herror : (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) A /
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ 2 -
      div (fun i ↦ N i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ m) ∈
        regularSubmodule F) :
    ∃ M : Fin 6 → FractionRing (MvPolynomial (Fin 6) K),
      (∀ i, M i ∈ regularSubmodule F) ∧
      div (fun i ↦ N i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ m) =
        div (fun i ↦ M i / (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) := by
  let L := FractionRing (MvPolynomial (Fin 6) K)
  let f : L := algebraMap (MvPolynomial (Fin 6) K) L F
  have hf : f ≠ 0 := fun h ↦ hF (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  refine lower_poles (fun x ↦ x ∈ regularSubmodule F) div f
    (algebraMap (MvPolynomial (Fin 6) K) L A) hf
    (fun x hx ↦ regular_mul F (regular_polynomial F F) hx) ?_ m N hN herror
  intro k V hV he
  let R := (∑ i, V i * algebraMap (MvPolynomial (Fin 6) K) L (pderiv i F)) / f
  exact explicit_pole_lowering F hF k V R p hg hchart hV
    (leading_contraction_regular F A hF V k hV he) (mul_div_cancel₀ _ hf).symm

/-- Pole-one primitives exist for every rational divergence equation regular along a prime
hypersurface with a legal normal chart. -/
private theorem pole_one_primitive {K : Type*} [Field K] [CharZero K]
    (F A : MvPolynomial (Fin 6) K) (hF : Prime F) (p : Fin 6)
    (hg : pderiv p F ≠ 0) (hchart : IsRelPrime F (pderiv p F))
    (W : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (herror : (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) A /
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ 2 - div W ∈ regularSubmodule F) :
    ∃ M : Fin 6 → FractionRing (MvPolynomial (Fin 6) K),
      (∀ i, M i ∈ regularSubmodule F) ∧ div W =
        div (fun i ↦ M i / (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) := by
  obtain ⟨m, N, hN, hW⟩ := bounded_primitive F hF W
  have he : W = fun i ↦ N i / ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ m := funext hW
  rw [he] at herror ⊢
  exact pole_one_of_bounded F A hF.ne_zero p hg hchart m N hN herror

/-- A finite vector of regular fractions has one common legal polynomial denominator. -/
private theorem clear_regular_vector {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K)
    (M : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (hM : ∀ i, M i ∈ regularSubmodule F) :
    ∃ (D : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K),
      D ≠ 0 ∧ IsRelPrime F D ∧ ∀ i, M i =
        (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) (N i) /
          (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) D := by
  classical
  choose P E hE hFE hrep using fun i ↦ (mem_regularSubmodule_iff F (M i)).mp (hM i)
  let D := ∏ i : Fin 6, E i
  let N : Fin 6 → MvPolynomial (Fin 6) K :=
    fun i ↦ P i * ∏ j ∈ (Finset.univ : Finset (Fin 6)).erase i, E j
  refine ⟨D, N, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hE i),
    IsRelPrime.prod_right (fun i _ ↦ hFE i), ?_⟩
  intro i
  let B := ∏ j ∈ (Finset.univ : Finset (Fin 6)).erase i, E j
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hE j
  have hD : D = E i * B := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  let ι : MvPolynomial (Fin 6) K →+* FractionRing (MvPolynomial (Fin 6) K) := algebraMap _ _
  have hnz (p : MvPolynomial (Fin 6) K) (hp : p ≠ 0) : ι p ≠ 0 :=
    fun h ↦ hp (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  rw [hrep i]
  change ι (P i) / ι (E i) = ι (P i * B) / ι D
  rw [hD, map_mul, map_mul]
  field_simp [hnz (E i) (hE i), hnz B hB]

/-- Clearing a legal simple-pole primitive gives the exact polynomial defect identity.
The sign of the numerators is reversed to match the verifier's plus-divergence convention. -/
private theorem legal_defect_of_pole_one {K : Type*} [Field K]
    (F A : MvPolynomial (Fin 6) K) (hF : Prime F)
    (M : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (hM : ∀ i, M i ∈ regularSubmodule F)
    (herror : (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) A /
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ 2 -
      div (fun i ↦ M i / (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ∈ regularSubmodule F) :
    DefectData F A (IsRelPrime F) := by
  let P := MvPolynomial (Fin 6) K
  let L := FractionRing P
  let ι : P →+* L := algebraMap P L
  let f := ι F
  have hnz (p : P) (hp : p ≠ 0) : ι p ≠ 0 :=
    fun h ↦ hp (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hf : f ≠ 0 := hnz F hF.ne_zero
  obtain ⟨D, N, hD, hlegal, hrep⟩ := clear_regular_vector F M hM
  change ∀ i, M i = ι (N i) / ι D at hrep
  let N' : Fin 6 → P := fun i ↦ -N i
  have hvec : (fun i ↦ ι (N' i) / (f * ι D)) = fun i ↦ -(M i / f) := by
    funext i
    rw [hrep i]
    dsimp only [N']
    simp only [map_neg, neg_div, div_div, mul_comm]
  have hdiv : div (fun i ↦ ι (N' i) / (f * ι D)) = -div (fun i ↦ M i / f) := by
    rw [hvec]
    simp only [div, map_neg, Finset.sum_neg_distrib]
  let r := ι A / f ^ 2 - div (fun i ↦ M i / f)
  obtain ⟨B, E, hE, hFE, hr⟩ := (mem_regularSubmodule_iff F r).mp herror
  have hfrac := defectPoly_fraction F A D N' hD
  change ι (defectPoly F A D N') / (f ^ 2 * (ι D) ^ 2) =
    ι A / f ^ 2 + div (fun i ↦ ι (N' i) / (f * ι D)) at hfrac
  rw [hdiv, ← sub_eq_add_neg, show ι A / f ^ 2 - div (fun i ↦ M i / f) = r from rfl,
    hr] at hfrac
  have hcross : defectPoly F A D N' * E = F ^ 2 * (B * D ^ 2) := by
    apply IsFractionRing.injective P L
    have hc := (div_eq_div_iff
      (mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 2 (hnz D hD))) (hnz E hE)).mp hfrac
    change ι (defectPoly F A D N' * E) = ι (F ^ 2 * (B * D ^ 2))
    simp only [map_mul, map_pow]
    change ι (defectPoly F A D N') * ι E = f ^ 2 * (ι B * (ι D) ^ 2)
    exact hc.trans (mul_left_comm _ _ _)
  have hpow : IsRelPrime (F ^ 2) E := hFE.pow_left
  obtain ⟨Q, hQ⟩ := hpow.dvd_of_dvd_mul_right
    (show F ^ 2 ∣ defectPoly F A D N' * E from ⟨B * D ^ 2, hcross⟩)
  exact ⟨D, N', Q, hD, hlegal, hQ⟩

/-- Complete pole lowering and legal polynomial clearing for an arbitrary rational primitive. -/
private theorem legal_defect_of_rational_primitive {K : Type*} [Field K] [CharZero K]
    (F A : MvPolynomial (Fin 6) K) (hF : Prime F) (p : Fin 6)
    (hg : pderiv p F ≠ 0) (hchart : IsRelPrime F (pderiv p F))
    (W : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (herror : (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) A /
        ((algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K))) F) ^ 2 - div W ∈ regularSubmodule F) :
    DefectData F A (IsRelPrime F) := by
  obtain ⟨M, hM, hdiv⟩ := pole_one_primitive F A hF p hg hchart W herror
  apply legal_defect_of_pole_one F A hF M hM
  rwa [← hdiv]

private theorem generic_partial_zero_ne_zero : pderiv (0 : Fin 6) genericF ≠ 0 := by
  have hfer : pderiv (0 : Fin 6) (fermatF ℂ) ≠ 0 := by
    have he : eval (Pi.single (0 : Fin 6) (1 : ℂ)) (pderiv 0 (fermatF ℂ)) = 6 := by
      norm_num [fermatF, Fin.sum_univ_succ, map_add, Derivation.leibniz_pow, Pi.single_apply]
    intro hz
    rw [hz, map_zero] at he
    exact (by norm_num : (0 : ℂ) ≠ 6) he
  intro h
  rw [genericF, pderiv_map] at h
  have hp : pderiv (0 : Fin 6) (universalF ℂ) = 0 :=
    MvPolynomial.map_injective (algebraMap ParamPoly GenericField)
      (IsFractionRing.injective ParamPoly GenericField) (h.trans (map_zero _).symm)
  have he := congrArg (map (eval (fermatPoint ℂ))) hp
  rw [← pderiv_map, map_universalF_fermat, map_zero] at he
  exact hfer he

private theorem generic_normal_chart : IsRelPrime genericF (pderiv (0 : Fin 6) genericF) := by
  apply genericF_irreducible.isRelPrime_iff_not_dvd.mpr
  intro hdvd
  have hdeg := totalDegree_le_of_dvd_of_isDomain hdvd generic_partial_zero_ne_zero
  have hhom : genericF.IsHomogeneous 6 := (universalF_homogeneous ℂ).map _
  have hlt := ResidueCoordinateIndependence.pderiv_degree_lt genericF 0
    (by rw [hhom.totalDegree genericF_ne_zero]; decide)
  exact (not_le_of_gt hlt) hdeg

/-- A generic source-kernel relation yields legal pole-one polynomial defect data. -/
private theorem generic_defect_of_target_in_genericFrameKernel
    (h : Pi.single (Sum.inl (28 : Fin 33)) (1 : GenericField) ∈ genericFrameKernel) :
    DefectData genericF (orbitPoly GenericField (B6 (28 : Fin 33)))
      (fun D ↦ ¬ genericF ∣ D) := by
  obtain ⟨W, r, hr, he⟩ := source_mem_kernel_iff.mp h
  have herror : (algebraMap (MvPolynomial (Fin 6) GenericField) (FractionRing (MvPolynomial (Fin 6) GenericField)))
      (orbitPoly GenericField (B6 (28 : Fin 33))) /
        ((algebraMap (MvPolynomial (Fin 6) GenericField) (FractionRing (MvPolynomial (Fin 6) GenericField))) genericF) ^ 2 - div W ∈
      regularSubmodule genericF := by
    rw [← he]
    simpa only [add_sub_cancel_left] using hr
  obtain ⟨D, N, Q, hD, hlegal, hdefect⟩ := legal_defect_of_rational_primitive genericF
    (orbitPoly GenericField (B6 (28 : Fin 33))) genericF_prime 0
      generic_partial_zero_ne_zero generic_normal_chart W herror
  exact ⟨D, N, Q, hD, genericF_irreducible.isRelPrime_iff_not_dvd.mp hlegal, hdefect⟩

private theorem defectPoly_scale {K : Type*} [CommRing K]
    (F A D H : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K) :
    defectPoly F A (H * D) (fun i ↦ H * N i) = H ^ 2 * defectPoly F A D N := by
  simp only [defectPoly, HodgeTestbed.clearedDefect, HodgeTestbed.directional_mul,
    HodgeTestbed.divergenceNumerator_mul]
  grind only

section ClearParameters

attribute [local instance] algebraMvPolynomial

/-- Clear all parameter denominators simultaneously, preserving legality over the generic field. -/
private theorem clear_generic_defect
    (D : GenericSpatialPoly) (N : Fin 6 → GenericSpatialPoly) (Q : GenericSpatialPoly)
    (hD : D ≠ 0) (hnot : ¬ genericF ∣ D)
    (hdefect : defectPoly genericF (orbitPoly GenericField (B6 (28 : Fin 33))) D N =
      genericF ^ 2 * Q) :
    DefectData (universalF ℂ) (orbitPoly ParamPoly (B6 (28 : Fin 33)))
      (fun D ↦ ¬ genericF ∣ map (algebraMap ParamPoly GenericField) D) := by
  let P := MvPolynomial (Fin 6) ParamPoly
  let ι : ParamPoly →+* GenericField := algebraMap ParamPoly GenericField
  let S : Submonoid P := (nonZeroDivisors ParamPoly).map C
  let U : Option (Option (Fin 6)) → GenericSpatialPoly
    | none => D
    | some none => Q
    | some (some i) => N i
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite S U
  choose V hV using hb
  obtain ⟨c, hc, he⟩ := b.property
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  let H : GenericSpatialPoly := C (ι c)
  have hmap (j : Option (Option (Fin 6))) : map ι (V j) = H * U j := by
    have h := hV j
    change map ι (V j) = map ι (b : P) * U j at h
    rw [← he, map_C] at h
    exact h
  have hH : IsUnit H := (isUnit_iff_ne_zero.mpr (fun h ↦
    hc0 (IsFractionRing.injective ParamPoly GenericField (h.trans (map_zero _).symm)))).map C
  let D₀ := V none
  let N₀ : Fin 6 → P := fun i ↦ V (some (some i))
  let Q₀ := C c * V (some none)
  have hDmap : map ι D₀ = H * D := hmap none
  have hNmap (i : Fin 6) : map ι (N₀ i) = H * N i := hmap (some (some i))
  have hQmap : map ι Q₀ = H ^ 2 * Q := by
    simp only [Q₀, map_mul, map_C, hmap]
    change H * (H * Q) = _
    clear * -; grind only
  have hinj : Function.Injective (map ι : P →+* GenericSpatialPoly) :=
    MvPolynomial.map_injective ι (IsFractionRing.injective ParamPoly GenericField)
  have hD₀ : D₀ ≠ 0 := by
    intro hz
    have h := congrArg (map ι) hz
    rw [hDmap, map_zero] at h
    exact (mul_ne_zero hH.ne_zero hD) h
  have hlegal : ¬ genericF ∣ map ι D₀ := by
    rw [hDmap]
    intro h
    rcases genericF_prime.dvd_mul.mp h with h | h
    · exact genericF_prime.not_isUnit (isUnit_of_dvd_unit h hH)
    · exact hnot h
  refine ⟨D₀, N₀, Q₀, hD₀, hlegal, ?_⟩
  apply hinj
  rw [defectPoly_map]
  simp only [map_mul, map_pow, orbitPoly_map, hDmap, hNmap, hQmap]
  change defectPoly genericF (orbitPoly GenericField (B6 (28 : Fin 33)))
    (H * D) (fun i ↦ H * N i) = genericF ^ 2 * (H ^ 2 * Q)
  rw [defectPoly_scale, hdefect]
  clear * -; grind only

end ClearParameters

private theorem exists_zero_not_zero {σ : Type*} [Finite σ]
    (F D : MvPolynomial σ ℂ) (hF : Prime F) (hD : ¬ F ∣ D) :
    ∃ x : σ → ℂ, eval x F = 0 ∧ eval x D ≠ 0 := by
  classical
  by_contra hn
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.span {F}
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hF
  have hz : D ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    intro x hx
    have hxF : eval x F = 0 := by
      simpa only [aeval_eq_eval] using hx F (Ideal.subset_span (Set.mem_singleton F))
    change eval x D = 0
    by_contra hxD
    exact hn ⟨x, hxF, hxD⟩
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hz
  exact hD (Ideal.mem_span_singleton.mp hz)

private abbrev FlatPoly := MvPolynomial (Fin 6 ⊕ Fin 40) ℂ

private def flatten : MvPolynomial (Fin 6) ParamPoly ≃ₐ[ℂ] FlatPoly :=
  (sumAlgEquiv ℂ (Fin 6) (Fin 40)).symm

private theorem flatten_eval (x : Fin 6 ⊕ Fin 40 → ℂ)
    (P : MvPolynomial (Fin 6) ParamPoly) :
    eval x (flatten P) =
      eval (fun i ↦ x (.inl i)) (map (eval (fun e ↦ x (.inr e))) P) := by
  have hc (a : ParamPoly) : eval x (flatten (C a)) = eval (fun e ↦ x (.inr e)) a := by
    induction a using MvPolynomial.induction_on with
    | C c => simp [flatten]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p e hp =>
      rw [map_mul, map_mul, map_mul, map_mul]
      simp only [flatten, sumAlgEquiv_symm_C_X, eval_X]
      exact congrArg (fun a : ℂ ↦ a * x (.inr e)) hp
  induction P using MvPolynomial.induction_on with
  | C a => simp only [hc, map_C, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, flatten, sumAlgEquiv_symm_X, map_X, eval_X]
    exact congrArg (fun a : ℂ ↦ a * x (.inl i)) hp

/-- A generic legal denominator has a genuine complex point on the universal hypersurface
where it remains nonzero. This supplies the endpoint of a parameter line. -/
private theorem exists_universal_zero_not_zero (D : MvPolynomial (Fin 6) ParamPoly)
    (hD : ¬ genericF ∣ map (algebraMap ParamPoly GenericField) D) :
    ∃ (t : Fin 40 → ℂ) (z : Fin 6 → ℂ),
      eval z (map (eval t) (universalF ℂ)) = 0 ∧ eval z (map (eval t) D) ≠ 0 := by
  have hF : Prime (flatten (universalF ℂ)) :=
    irreducible_iff_prime.mp (universalF_irreducible.map flatten.toMulEquiv)
  have hflat : ¬ flatten (universalF ℂ) ∣ flatten D := by
    intro h
    have hp := map_dvd flatten.symm h
    have hu : universalF ℂ ∣ D := by simpa only [AlgEquiv.symm_apply_apply] using hp
    exact hD (map_dvd (map (algebraMap ParamPoly GenericField)) hu)
  obtain ⟨x, hxF, hxD⟩ := exists_zero_not_zero _ _ hF hflat
  rw [flatten_eval] at hxF hxD
  exact ⟨fun e ↦ x (.inr e), fun i ↦ x (.inl i), hxF, hxD⟩

/-- Affine parameter line, with the target at zero and a chosen witness at one. -/
private def parameterLine (t₀ t₁ : Fin 40 → ℂ) : ParamPoly →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C
    (fun e ↦ Polynomial.C (t₀ e) + Polynomial.C (t₁ e - t₀ e) * Polynomial.X)

@[simp] private theorem parameterLine_eval_zero (t₀ t₁ : Fin 40 → ℂ) (P : ParamPoly) :
    (parameterLine t₀ t₁ P).eval 0 = eval t₀ P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [parameterLine]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p e hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    simp [parameterLine]

@[simp] private theorem parameterLine_eval_one (t₀ t₁ : Fin 40 → ℂ) (P : ParamPoly) :
    (parameterLine t₀ t₁ P).eval 1 = eval t₁ P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [parameterLine]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p e hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    simp [parameterLine]
private theorem denominator_pure_time {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (F D : Polynomial R) (hF : Prime F)
    (hF₀ : Prime (F.eval 0)) (hD : ¬ F ∣ D) :
    ∃ (m : ℕ) (E U : Polynomial R),
      D = Polynomial.X ^ m * E + F * U ∧ ¬ F.eval 0 ∣ E.eval 0 := by
  let I : Ideal (Polynomial R) := Ideal.span {F}
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hF
  let J : Ideal R := Ideal.span {F.eval 0}
  let : J.IsPrime := Ideal.isPrime_span_singleton_of_prime hF₀
  let π : Polynomial R →+* Polynomial R ⧸ I := Ideal.Quotient.mk I
  let ψ : Polynomial R →+* R ⧸ J :=
    (Ideal.Quotient.mk J).comp (Polynomial.evalRingHom 0)
  have hψF : ψ F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton (F.eval 0)))
  have hψ (a : Polynomial R) (ha : a ∈ I) : ψ a = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hψF, zero_mul]
  let ρ : Polynomial R ⧸ I →+* R ⧸ J := Ideal.Quotient.lift I ψ hψ
  have hX : ¬ IsUnit (π Polynomial.X) := by
    intro hu
    have hz : ρ (π Polynomial.X) = 0 := by
      change ψ Polynomial.X = 0
      simp [ψ]
    exact not_isUnit_zero (hz ▸ hu.map ρ)
  have hπD : π D ≠ 0 := by
    intro hz
    exact hD (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  obtain ⟨m, e, hnd, he⟩ := WfDvdMonoid.max_power_factor' hπD hX
  obtain ⟨E, hE⟩ := Ideal.Quotient.mk_surjective e
  have hdiff : D - Polynomial.X ^ m * E ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (D - Polynomial.X ^ m * E) = 0
    rw [map_sub, map_mul, map_pow, hE, he, sub_self]
  obtain ⟨U, hU⟩ := Ideal.mem_span_singleton.mp hdiff
  refine ⟨m, E, U, ?_, ?_⟩
  · exact (sub_eq_iff_eq_add.mp hU).trans (add_comm _ _)
  · rintro ⟨u, hu⟩
    have hz : (E - F * Polynomial.C u).eval 0 = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hu, sub_self]
    obtain ⟨T, hT⟩ := Polynomial.X_dvd_iff.mpr
      ((Polynomial.coeff_zero_eq_eval_zero _).trans hz)
    apply hnd
    refine ⟨π T, ?_⟩
    have hπF : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton F))
    have ht := congrArg π hT
    rw [map_sub, map_mul, hπF, zero_mul, sub_zero, map_mul, hE] at ht
    exact ht

private theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : MvPolynomial σ R) : (map φ P).totalDegree ≤ P.totalDegree := by
  rw [totalDegree, Finset.sup_le_iff]
  intro d hd
  apply le_totalDegree
  apply mem_support_iff.mpr
  intro hz
  have hn := mem_support_iff.mp hd
  exact hn (by rw [coeff_map, hz, map_zero])

/-- A primitive homogeneous family is irreducible if specialization preserves its degree
and produces an irreducible polynomial. Primitivity is stated directly for scalar divisors. -/
private theorem irreducible_of_degree_preserving_specialization
    {σ R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (P : MvPolynomial σ R)
    (hirr : Irreducible (map φ P)) (hdeg : (map φ P).totalDegree = P.totalDegree)
    (hcontent : ∀ a : R, C a ∣ P → IsUnit a) : Irreducible P := by
  refine ⟨fun hu ↦ hirr.not_isUnit (hu.map (map φ)), ?_⟩
  intro G H hGH
  have hm : map φ P = map φ G * map φ H := by rw [hGH, map_mul]
  have hGm : map φ G ≠ 0 := left_ne_zero_of_mul (hm ▸ hirr.ne_zero)
  have hHm : map φ H ≠ 0 := right_ne_zero_of_mul (hm ▸ hirr.ne_zero)
  have hG : G ≠ 0 := fun hz ↦ hGm (by rw [hz, map_zero])
  have hH : H ≠ 0 := fun hz ↦ hHm (by rw [hz, map_zero])
  have hdegrees : (map φ G).totalDegree + (map φ H).totalDegree =
      G.totalDegree + H.totalDegree := by
    rw [← totalDegree_mul_of_isDomain hGm hHm, ← map_mul, ← hGH, hdeg, hGH,
      totalDegree_mul_of_isDomain hG hH]
  have hGle := totalDegree_map_le φ G
  have hHle := totalDegree_map_le φ H
  rcases hirr.isUnit_or_isUnit hm with hu | hu
  · left
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hzero : G.totalDegree = 0 := by omega
    have hc := (totalDegree_eq_zero_iff_eq_C (p := G)).mp hzero
    rw [hc]
    exact (hcontent _ (by rw [← hc]; exact ⟨H, hGH⟩)).map C
  · right
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hzero : H.totalDegree = 0 := by omega
    have hc := (totalDegree_eq_zero_iff_eq_C (p := H)).mp hzero
    rw [hc]
    exact (hcontent _ (by rw [← hc]; exact ⟨G, hGH.trans (mul_comm G H)⟩)).map C

private theorem coeff_orbit_tuple {R : Type*} [CommRing R] (a b : Tuple) :
    (orbitPoly R b).coeff (toExp a) = if a ∈ orbitFinset b then 1 else 0 := by
  classical
  simp [orbitPoly, coeff_monomial, toExp_injective.eq_iff]

/-- Every parameter is an actual coefficient of the universal sextic. -/
private theorem universalF_coeff (e : Fin 40) :
    (universalF ℂ).coeff (toExp (E40 e)) = X e := by
  classical
  rw [universalF, coeff_sum, Finset.sum_eq_single e]
  · rw [coeff_C_mul, coeff_orbit_tuple]
    simp [orbitFinset]
  · intro j _ hje
    have hnot : E40 e ∉ orbitFinset (E40 j) := by
      intro hm
      have hc := canonical_of_mem hm
      rw [E40_canonical, E40_canonical] at hc
      exact hje (E40_injective hc).symm
    rw [coeff_C_mul, coeff_orbit_tuple, ite_eq_right hnot, mul_zero]
  · simp

/-- The legal witness can avoid a parameter hyperplane, ensuring a primitive line family. -/
private theorem exists_universal_zero_with_direction (D : MvPolynomial (Fin 6) ParamPoly)
    (hD : ¬ genericF ∣ map (algebraMap ParamPoly GenericField) D) :
    ∃ (t : Fin 40 → ℂ) (z : Fin 6 → ℂ),
      eval z (map (eval t) (universalF ℂ)) = 0 ∧
        eval z (map (eval t) D) ≠ 0 ∧ t 1 ≠ 0 := by
  let ι : ParamPoly →+* GenericField := algebraMap ParamPoly GenericField
  have hX : ι (X (1 : Fin 40)) ≠ 0 :=
    by simpa only [map_zero] using
      (IsFractionRing.injective ParamPoly GenericField).ne (X_ne_zero 1)
  have hunit : IsUnit (C (ι (X (1 : Fin 40))) : GenericSpatialPoly) :=
    (isUnit_iff_ne_zero.mpr hX).map C
  have hprod : ¬ genericF ∣ map ι (D * C (X (1 : Fin 40))) := by
    rw [map_mul, map_C]
    intro h
    rcases genericF_prime.dvd_mul.mp h with h | h
    · exact hD h
    · exact genericF_prime.not_isUnit (isUnit_of_dvd_unit h hunit)
  obtain ⟨t, z, hF, hprod⟩ := exists_universal_zero_not_zero _ hprod
  have hn : eval z (map (eval t) D) * t 1 ≠ 0 := by
    simpa only [map_mul, map_C, eval_C, eval_X] using hprod
  exact ⟨t, z, hF, (mul_ne_zero_iff.mp hn).1, (mul_ne_zero_iff.mp hn).2⟩

private theorem line_scalar_content (t₁ : Fin 40 → ℂ) (ht₁ : t₁ 1 ≠ 0)
    (a : Polynomial ℂ)
    (ha : C a ∣ map (parameterLine (fun e ↦ (targetPointQ e : ℂ)) t₁) (universalF ℂ)) :
    IsUnit a := by
  let θ := parameterLine (fun e ↦ (targetPointQ e : ℂ)) t₁
  have h₀ := (C_dvd_iff_dvd_coeff a (map θ (universalF ℂ))).mp ha (toExp (E40 0))
  have h₁ := (C_dvd_iff_dvd_coeff a (map θ (universalF ℂ))).mp ha (toExp (E40 1))
  rw [coeff_map, universalF_coeff] at h₀ h₁
  norm_num [θ, parameterLine, targetPointQ] at h₀ h₁
  have hX : a ∣ Polynomial.X := by
    have h := h₁.trans (dvd_mul_left _ (Polynomial.C ((t₁ 1)⁻¹)))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht₁, map_one, one_mul] at h
  apply isUnit_of_dvd_one
  have h := dvd_sub h₀ (hX.trans (dvd_mul_left _ (Polynomial.C (t₁ 0) - 1)))
  simpa only [add_sub_cancel_right] using h

/-- A transverse line through the protected fiber defines an irreducible sextic family. -/
private theorem parameterLine_irreducible (t₁ : Fin 40 → ℂ) (ht₁ : t₁ 1 ≠ 0) :
    Irreducible (map (parameterLine (fun e ↦ (targetPointQ e : ℂ)) t₁) (universalF ℂ)) := by
  let θ := parameterLine (fun e ↦ (targetPointQ e : ℂ)) t₁
  let F := map θ (universalF ℂ)
  let φ : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 0
  have hzero : φ.comp θ = eval (fun e ↦ (targetPointQ e : ℂ)) :=
    RingHom.ext (parameterLine_eval_zero _ t₁)
  have hF : map φ F = HodgeSubmission.F := by
    change map φ (map θ (universalF ℂ)) = HodgeSubmission.F
    rw [MvPolynomial.map_map, hzero, target_eq]
  have hne : F ≠ 0 := fun hz ↦ target_ne_zero (hF.symm.trans (by rw [hz, map_zero]))
  apply irreducible_of_degree_preserving_specialization φ F
  · rw [hF]
    exact target_irreducible
  · rw [hF, target_homogeneous.totalDegree target_ne_zero,
      ((universalF_homogeneous ℂ).map θ).totalDegree hne]
  · exact line_scalar_content t₁ ht₁

/-- Reorder the polynomial variables so the parameter is the outer univariate variable. -/
private def spatialTimeEquiv : MvPolynomial (Fin 6) (Polynomial ℂ) ≃ₐ[ℂ]
    Polynomial (MvPolynomial (Fin 6) ℂ) :=
  (optionEquivRight ℂ (Fin 6)).symm.trans (optionEquivLeft ℂ (Fin 6))

private theorem spatialTimeEquiv_C_C (c : ℂ) :
    spatialTimeEquiv (C (Polynomial.C c)) = Polynomial.C (C c) := by
  change optionEquivLeft ℂ (Fin 6)
    ((optionEquivRight ℂ (Fin 6)).symm (C (Polynomial.C c))) = _
  rw [← optionEquivRight_C, AlgEquiv.symm_apply_apply, optionEquivLeft_C]

private theorem spatialTimeEquiv_C_X :
    spatialTimeEquiv (C (Polynomial.X : Polynomial ℂ)) = Polynomial.X := by
  change optionEquivLeft ℂ (Fin 6)
    ((optionEquivRight ℂ (Fin 6)).symm (C Polynomial.X)) = _
  rw [← optionEquivRight_X_none, AlgEquiv.symm_apply_apply, optionEquivLeft_X_none]

private theorem spatialTimeEquiv_X (i : Fin 6) :
    spatialTimeEquiv (X i) = Polynomial.C (X i) := by
  change optionEquivLeft ℂ (Fin 6) ((optionEquivRight ℂ (Fin 6)).symm (X i)) = _
  rw [← optionEquivRight_X_some, AlgEquiv.symm_apply_apply, optionEquivLeft_X_some]

private theorem spatialTimeEquiv_C (q : Polynomial ℂ) :
    spatialTimeEquiv (C q) = q.map C := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, spatialTimeEquiv_C_C, spatialTimeEquiv_C_X,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

/-- Evaluation after reordering the variables is ordinary parameter specialization. -/
private theorem spatialTimeEquiv_eval (a : ℂ) (P : MvPolynomial (Fin 6) (Polynomial ℂ)) :
    (spatialTimeEquiv P).eval (C a) = map (Polynomial.evalRingHom a) P := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [spatialTimeEquiv_C, map_C]
    change (q.map C).eval (C a) = C (q.eval a)
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
    | monomial n c =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, spatialTimeEquiv_X, Polynomial.eval_mul, Polynomial.eval_C, hp, map_X]

/-- Restriction with finite vertical-denominator reduction on an irreducible line family. -/
private theorem reduced_line_data_of_target_in_genericFrameKernel
    (h : Pi.single (Sum.inl (28 : Fin 33)) (1 : GenericField) ∈ genericFrameKernel) :
    ∃ (t₁ : Fin 40 → ℂ) (D Q : MvPolynomial (Fin 6) (Polynomial ℂ))
      (N : Fin 6 → MvPolynomial (Fin 6) (Polynomial ℂ)) (m : ℕ)
      (E U : Polynomial (MvPolynomial (Fin 6) ℂ)),
      let θ := parameterLine (fun e ↦ (targetPointQ e : ℂ)) t₁
      let F := map θ (universalF ℂ)
      Prime (spatialTimeEquiv F) ∧ ¬ F ∣ D ∧
      defectPoly F (orbitPoly (Polynomial ℂ) (B6 (28 : Fin 33))) D N = F ^ 2 * Q ∧
      spatialTimeEquiv D = Polynomial.X ^ m * E + spatialTimeEquiv F * U ∧
      ¬ HodgeSubmission.F ∣ E.eval 0 := by
  obtain ⟨D, N, Q, hD, hlegal, hdefect⟩ := generic_defect_of_target_in_genericFrameKernel h
  obtain ⟨D₀, N₀, Q₀, _, hlegal₀, hdefect₀⟩ :=
    clear_generic_defect D N Q hD hlegal hdefect
  obtain ⟨t₁, z, hzF, hzD, ht₁⟩ := exists_universal_zero_with_direction D₀ hlegal₀
  let t₀ : Fin 40 → ℂ := fun e ↦ (targetPointQ e : ℂ)
  let θ := parameterLine t₀ t₁
  let F := map θ (universalF ℂ)
  let Ds := map θ D₀
  have hone : (Polynomial.evalRingHom 1).comp θ = eval t₁ :=
    RingHom.ext (parameterLine_eval_one t₀ t₁)
  have hlegalS : ¬ F ∣ Ds := by
    intro hd
    have he := map_dvd (map (Polynomial.evalRingHom 1)) hd
    simp only [F, Ds, MvPolynomial.map_map, hone] at he
    have hz := map_dvd (eval z) he
    rw [hzF, zero_dvd_iff] at hz
    exact hzD hz
  have hprime : Prime (spatialTimeEquiv F) := irreducible_iff_prime.mp
    ((parameterLine_irreducible t₁ ht₁).map spatialTimeEquiv.toMulEquiv)
  have hzero : (Polynomial.evalRingHom 0).comp θ = eval t₀ :=
    RingHom.ext (parameterLine_eval_zero t₀ t₁)
  have hF₀ : (spatialTimeEquiv F).eval 0 = HodgeSubmission.F := by
    rw [← C_0, spatialTimeEquiv_eval]
    change map (Polynomial.evalRingHom 0) (map θ (universalF ℂ)) = _
    rw [MvPolynomial.map_map, hzero, target_eq]
  have hnot : ¬ spatialTimeEquiv F ∣ spatialTimeEquiv Ds := by
    intro hd
    have he := map_dvd spatialTimeEquiv.symm hd
    exact hlegalS (by simpa only [AlgEquiv.symm_apply_apply] using he)
  obtain ⟨m, E, U, hfactor, hE⟩ := denominator_pure_time
    (spatialTimeEquiv F) (spatialTimeEquiv Ds) hprime (hF₀.symm ▸ target_prime) hnot
  refine ⟨t₁, Ds, map θ Q₀, fun i ↦ map θ (N₀ i), m, E, U, hprime, hlegalS, ?_, hfactor, ?_⟩
  · have he := congrArg (map θ) hdefect₀
    simpa only [defectPoly_map, orbitPoly_map, map_mul, map_pow] using he
  · rwa [hF₀] at hE

private theorem directional_first_add {K : Type*} [CommRing K]
    (P Q : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K) :
    HodgeTestbed.directional (P + Q) N =
      HodgeTestbed.directional P N + HodgeTestbed.directional Q N := by
  simp only [HodgeTestbed.directional, map_add, add_mul, Finset.sum_add_distrib]

private theorem directional_first_mul {K : Type*} [CommRing K]
    (P Q : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K) :
    HodgeTestbed.directional (P * Q) N =
      P * HodgeTestbed.directional Q N + Q * HodgeTestbed.directional P N := by
  have ht (i : Fin 6) : pderiv i (P * Q) * N i =
      P * (pderiv i Q * N i) + Q * (pderiv i P * N i) := by
    rw [pderiv_mul]
    grind only
  simp only [HodgeTestbed.directional, ht, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem divNum_denominator_add_product {K : Type*} [CommRing K]
    (D F U : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K) :
    HodgeTestbed.divergenceNumerator (D + F * U) N =
      HodgeTestbed.divergenceNumerator D N + F * HodgeTestbed.divergenceNumerator U N -
        U * HodgeTestbed.directional F N := by
  simp only [HodgeTestbed.divergenceNumerator, directional_first_add, directional_first_mul]
  grind only

/-- Replacing a legal denominator by a congruent one modulo the hypersurface preserves
an exact polynomial pole-one defect identity. -/
private theorem replace_defect_denominator {K : Type*} [CommRing K] [IsDomain K]
    (F A D E U Q : MvPolynomial (Fin 6) K) (N : Fin 6 → MvPolynomial (Fin 6) K)
    (hF : Prime F) (hD : ¬ F ∣ D) (heq : D = E + F * U)
    (hdefect : defectPoly F A D N = F ^ 2 * Q) :
    ∃ Q', defectPoly F A E N = F ^ 2 * Q' := by
  obtain ⟨T, hnormal, hdivnum⟩ := defect_normal_form F A D
    (HodgeTestbed.directional F N) (HodgeTestbed.divergenceNumerator D N) Q hF hD hdefect
  refine ⟨2 * U * T + A * U ^ 2 + Q - HodgeTestbed.divergenceNumerator U N, ?_⟩
  rw [heq, divNum_denominator_add_product, hnormal, heq] at hdivnum
  dsimp only [defectPoly, HodgeTestbed.clearedDefect]
  rw [hnormal, heq]
  clear * - hdivnum; grind only
namespace TimeExtraction

open ResidueCalculus

private abbrev CorePoly := MvPolynomial (Fin 6) ℂ
private abbrev CoreRat := FractionRing CorePoly
private abbrev PolyS := Polynomial CorePoly
private abbrev RatS := FractionRing PolyS

/-- Build a `ℤ`-derivation for any `Algebra ℤ R` instance from an additive map with Leibniz rule. -/
private def mkIntDeriv {R : Type*} [CommRing R] [Algebra ℤ R]
    (f : R →+ R) (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a • f b + b • f a) :
    Derivation ℤ R R where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun n x => by
    rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, map_zsmul, RingHom.id_apply]
  map_one_eq_zero' := h1
  leibniz' := hleib

/-- Re-tag a `ℤ`-derivation between any two `Algebra ℤ R` instances. -/
private def retagIntDeriv {R : Type*} [CommRing R] {i1 i2 : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ i1 _ _) : @Derivation ℤ R R _ _ _ i2 _ _ :=
  let _ : Algebra ℤ R := i1
  @mkIntDeriv R _ i2
    { toFun := D, map_zero' := D.map_zero, map_add' := D.map_add }
    D.map_one_eq_zero D.leibniz

/-- Spatial partial derivation `∂_{z_i}` extended coefficientwise to `(ℂ[z])[s]`,
packaged with `Ring.toIntAlgebra PolyS`. -/
private def polySpatialDeriv (i : Fin 6) :
    @Derivation ℤ PolyS PolyS _ _ _ (Ring.toIntAlgebra PolyS) _ _ :=
  @retagIntDeriv PolyS _ _ (Ring.toIntAlgebra PolyS)
    (coefficientPolynomialDerivation (pderivInt (R := ℂ) i))

private theorem polySpatialDeriv_coeff (i : Fin 6) (p : PolyS) (n : ℕ) :
    (polySpatialDeriv i p).coeff n = pderiv i (p.coeff n) := rfl

private theorem polySpatialDeriv_C (i : Fin 6) (a : CorePoly) :
    polySpatialDeriv i (Polynomial.C a) = Polynomial.C (pderiv i a) :=
  coefficientPolynomialDerivation_C (pderivInt (R := ℂ) i) a

/-- Parameter derivation `∂_s` on `(ℂ[z])[s]`, packaged with `Ring.toIntAlgebra PolyS`. -/
private def polyTimeDeriv :
    @Derivation ℤ PolyS PolyS _ _ _ (Ring.toIntAlgebra PolyS) _ _ :=
  @retagIntDeriv PolyS _ _ (Ring.toIntAlgebra PolyS) (timePolynomialDerivation (E := CorePoly))

private theorem polyTime_spatial_commute (i : Fin 6) :
    Function.Commute polyTimeDeriv (polySpatialDeriv i) :=
  time_coefficientPolynomialDerivation_commute (pderivInt (R := ℂ) i)

/-- Spatial partial derivation `∂_{z_i}` on `Frac((ℂ[z])[s])` (default `Algebra ℤ RatS`). -/
private def ratSpatialDeriv (i : Fin 6) : Derivation ℤ RatS RatS :=
  retagIntDeriv (i1 := Ring.toIntAlgebra RatS)
    (extendRingDerivation (P := PolyS) (L := RatS) (polySpatialDeriv i))

/-- Parameter derivation `∂_s` on `Frac((ℂ[z])[s])` (default `Algebra ℤ RatS`). -/
private def ratTimeDeriv : Derivation ℤ RatS RatS :=
  retagIntDeriv (i1 := Ring.toIntAlgebra RatS)
    (extendRingDerivation (P := PolyS) (L := RatS) polyTimeDeriv)

private abbrev coreRatDeriv (i : Fin 6) : Derivation ℤ CoreRat CoreRat := spatialPartial ℂ i

private theorem ratTimeDeriv_commute_spatial (i : Fin 6) (x : RatS) :
    ratTimeDeriv (ratSpatialDeriv i x) = ratSpatialDeriv i (ratTimeDeriv x) :=
  extendRingDerivation_commute (P := PolyS) (L := RatS) polyTimeDeriv (polySpatialDeriv i)
    (polyTime_spatial_commute i) x

private theorem ratSpatialDeriv_algebraMap (i : Fin 6) (p : PolyS) :
    ratSpatialDeriv i (algebraMap PolyS RatS p) = algebraMap PolyS RatS (polySpatialDeriv i p) :=
  extendRingDerivation_apply (P := PolyS) (L := RatS) (polySpatialDeriv i) p

private theorem ratTimeDeriv_algebraMap (p : PolyS) :
    ratTimeDeriv (algebraMap PolyS RatS p) = algebraMap PolyS RatS p.derivative :=
  extendRingDerivation_apply (P := PolyS) (L := RatS) polyTimeDeriv p

private theorem coreRatDeriv_algebraMap (i : Fin 6) (p : CorePoly) :
    coreRatDeriv i ((algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) p) =
      (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) (pderiv i p) := spatialPartial_algebraMap ℂ i p

private theorem div_add_div_field {F : Type*} [Field F]
    (a1 b1 a2 b2 : F) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) :
    a1 / b1 + a2 / b2 = (a1 * b2 + a2 * b1) / (b1 * b2) := by
  simpa only [mul_comm a2 b1] using div_add_div a1 a2 hb1 hb2

private theorem algebraMap_polyS_ne_zero {b : PolyS} (hb : b.coeff 0 ≠ 0) :
    algebraMap PolyS RatS b ≠ 0 := by
  intro h
  have hb0 : b = 0 := IsFractionRing.injective PolyS RatS (by simpa using h)
  exact hb (by simp [hb0])

private theorem algebraMap_core_ne_zero {c : CorePoly} (hc : c ≠ 0) :
    (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) c ≠ 0 := by
  intro h
  exact hc (IsFractionRing.injective CorePoly CoreRat (by simpa using h))

private def RegularAtZero (x : RatS) : Prop :=
  ∃ a b : PolyS, b.coeff 0 ≠ 0 ∧ x = algebraMap PolyS RatS a / algebraMap PolyS RatS b

private theorem regularAtZero_algebraMap (a : PolyS) : RegularAtZero (algebraMap PolyS RatS a) :=
  ⟨a, 1, by simp, by simp⟩

private theorem regularAtZero_add {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    RegularAtZero (x + y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero hb₁ hb₂
  · simp only [map_add, map_mul]
    exact div_add_div_field _ _ _ _ (algebraMap_polyS_ne_zero hb₁) (algebraMap_polyS_ne_zero hb₂)

private theorem regularAtZero_mul {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    RegularAtZero (x * y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂, ?_⟩
  simp only [map_mul, div_mul_div_comm]

private theorem regularAtZero_natCast (n : ℕ) : RegularAtZero (n : RatS) :=
  ⟨(n : PolyS), 1, by rw [Polynomial.coeff_one]; simp,
    by simp only [map_natCast, map_one, div_one]⟩

private theorem regularAtZero_div_poly {a b : PolyS} (hb : b.coeff 0 ≠ 0) :
    RegularAtZero (algebraMap PolyS RatS a / algebraMap PolyS RatS b) :=
  ⟨a, b, hb, rfl⟩

private theorem regularAtZero_ratDeriv (D : Derivation ℤ RatS RatS) (d : PolyS → PolyS)
    (hd : ∀ p, D (algebraMap PolyS RatS p) = algebraMap PolyS RatS (d p))
    {x : RatS} (hx : RegularAtZero x) : RegularAtZero (D x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  rw [Derivation.leibniz_div, hd a, hd b]
  refine ⟨d a * b - a * d b, b ^ 2, ?_, ?_⟩
  · rw [pow_two, Polynomial.mul_coeff_zero]
    exact mul_ne_zero hb hb
  · simp only [map_sub, map_mul, map_pow, smul_eq_mul,
      div_eq_mul_inv, inv_pow, mul_comm]

private theorem regularAtZero_ratSpatialDeriv (i : Fin 6) {x : RatS} (hx : RegularAtZero x) :
    RegularAtZero (ratSpatialDeriv i x) :=
  regularAtZero_ratDeriv (ratSpatialDeriv i) (polySpatialDeriv i) (ratSpatialDeriv_algebraMap i) hx

private theorem regularAtZero_ratTimeDeriv {x : RatS} (hx : RegularAtZero x) :
    RegularAtZero (ratTimeDeriv x) :=
  regularAtZero_ratDeriv ratTimeDeriv Polynomial.derivative ratTimeDeriv_algebraMap hx

private def evalAtZero (x : RatS) (hx : RegularAtZero x) : CoreRat :=
  (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) ((Classical.choose hx).coeff 0) /
    (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) ((Classical.choose (Classical.choose_spec hx)).coeff 0)

private theorem evalAtZero_congr {x y : RatS} (hxy : x = y) (hx : RegularAtZero x) (hy : RegularAtZero y) :
    evalAtZero x hx = evalAtZero y hy := by
  subst hxy
  rfl

private theorem evalAtZero_eq {x : RatS} (hx : RegularAtZero x) (a b : PolyS) (hb : b.coeff 0 ≠ 0)
    (heq : x = algebraMap PolyS RatS a / algebraMap PolyS RatS b) :
    evalAtZero x hx =
      (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) (a.coeff 0) / (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) (b.coeff 0) := by
  unfold evalAtZero
  set a₁ := Classical.choose hx
  set b₁ := Classical.choose (Classical.choose_spec hx)
  have hb₁ : b₁.coeff 0 ≠ 0 := (Classical.choose_spec (Classical.choose_spec hx)).1
  have heq₁ : x = algebraMap PolyS RatS a₁ / algebraMap PolyS RatS b₁ :=
    (Classical.choose_spec (Classical.choose_spec hx)).2
  have hb₁_ne := algebraMap_polyS_ne_zero hb₁
  have hb_ne := algebraMap_polyS_ne_zero hb
  have hcross : a₁ * b = a * b₁ := by
    apply IsFractionRing.injective PolyS RatS
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb₁_ne hb_ne).mp (heq₁.symm.trans heq)
  have hcross0 : a₁.coeff 0 * b.coeff 0 = a.coeff 0 * b₁.coeff 0 := by
    have h0 := congrArg (fun p : PolyS => p.coeff 0) hcross
    simpa only [Polynomial.mul_coeff_zero] using h0
  have hb₁_core := algebraMap_core_ne_zero hb₁
  have hb_core := algebraMap_core_ne_zero hb
  rw [div_eq_div_iff hb₁_core hb_core, ← map_mul, ← map_mul, hcross0]

private theorem evalAtZero_algebraMap (a : PolyS) :
    evalAtZero (algebraMap PolyS RatS a) (regularAtZero_algebraMap a) =
      (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) (a.coeff 0) := by
  rw [evalAtZero_eq _ a 1 (by simp) (by simp)]
  simp

private theorem evalAtZero_add {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    evalAtZero (x + y) (regularAtZero_add hx hy) = evalAtZero x hx + evalAtZero y hy := by
  have ⟨a₁, b₁, hb₁, hx_eq⟩ := hx
  have ⟨a₂, b₂, hb₂, hy_eq⟩ := hy
  have hb₁_ne := algebraMap_polyS_ne_zero hb₁
  have hb₂_ne := algebraMap_polyS_ne_zero hb₂
  have hsum : x + y = algebraMap PolyS RatS (a₁ * b₂ + a₂ * b₁) /
      algebraMap PolyS RatS (b₁ * b₂) := by
    rw [hx_eq, hy_eq, map_add, map_mul, map_mul, map_mul]
    exact div_add_div_field _ _ _ _ hb₁_ne hb₂_ne
  rw [evalAtZero_eq _ _ _ (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂) hsum,
      evalAtZero_eq hx a₁ b₁ hb₁ hx_eq, evalAtZero_eq hy a₂ b₂ hb₂ hy_eq]
  have hb₁c := algebraMap_core_ne_zero hb₁
  have hb₂c := algebraMap_core_ne_zero hb₂
  simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, map_add, map_mul]
  exact (div_add_div_field _ _ _ _ hb₁c hb₂c).symm

private theorem evalAtZero_mul {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    evalAtZero (x * y) (regularAtZero_mul hx hy) = evalAtZero x hx * evalAtZero y hy := by
  have ⟨a₁, b₁, hb₁, hx_eq⟩ := hx
  have ⟨a₂, b₂, hb₂, hy_eq⟩ := hy
  have hmul : x * y = algebraMap PolyS RatS (a₁ * a₂) / algebraMap PolyS RatS (b₁ * b₂) := by
    rw [hx_eq, hy_eq, map_mul, map_mul, div_mul_div_comm]
  rw [evalAtZero_eq _ _ _ (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂) hmul,
      evalAtZero_eq hx a₁ b₁ hb₁ hx_eq, evalAtZero_eq hy a₂ b₂ hb₂ hy_eq]
  simp only [Polynomial.mul_coeff_zero, map_mul, div_mul_div_comm]

private theorem evalAtZero_spatialDeriv (i : Fin 6) {x : RatS} (hx : RegularAtZero x) :
    evalAtZero (ratSpatialDeriv i x) (regularAtZero_ratSpatialDeriv i hx) =
      coreRatDeriv i (evalAtZero x hx) := by
  have ⟨a, b, hb, hx_eq⟩ := hx
  have hdx : ratSpatialDeriv i x =
      algebraMap PolyS RatS (polySpatialDeriv i a * b - a * polySpatialDeriv i b) /
        algebraMap PolyS RatS (b ^ 2) := by
    rw [hx_eq, Derivation.leibniz_div,
      ratSpatialDeriv_algebraMap, ratSpatialDeriv_algebraMap]
    simp only [map_sub, map_mul, map_pow, smul_eq_mul,
      div_eq_mul_inv, inv_pow, mul_comm]
  rw [evalAtZero_eq _ _ _ (by rw [pow_two, Polynomial.mul_coeff_zero]; exact mul_ne_zero hb hb) hdx,
      evalAtZero_eq hx a b hb hx_eq,
      Derivation.leibniz_div,
      coreRatDeriv_algebraMap, coreRatDeriv_algebraMap]
  simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, pow_two, polySpatialDeriv_coeff,
    map_sub, map_mul, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_comm]

private theorem evalAtZero_sum {ι : Type*} [Fintype ι] (f : ι → RatS)
    (hf : ∀ i, RegularAtZero (f i)) :
    ∃ hr : RegularAtZero (∑ i, f i),
      evalAtZero (∑ i, f i) hr = ∑ i, evalAtZero (f i) (hf i) := by
  classical
  have hs (t : Finset ι) : ∃ hr : RegularAtZero (∑ i ∈ t, f i),
      evalAtZero (∑ i ∈ t, f i) hr = ∑ i ∈ t, evalAtZero (f i) (hf i) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨by simpa only [map_zero] using regularAtZero_algebraMap 0, ?_⟩
      simpa only [map_zero, Polynomial.coeff_zero] using evalAtZero_algebraMap 0
    | @insert i t hi ih =>
      obtain ⟨hr, he⟩ := ih
      simp only [Finset.sum_insert hi]
      exact ⟨regularAtZero_add (hf i) hr,
        (evalAtZero_add (hf i) hr).trans (congrArg (evalAtZero (f i) (hf i) + ·) he)⟩
  exact hs Finset.univ

private def divS (W : Fin 6 → RatS) : RatS := ∑ i, ratSpatialDeriv i (W i)

private theorem divS_time (W : Fin 6 → RatS) :
    ratTimeDeriv (divS W) = divS (fun i ↦ ratTimeDeriv (W i)) := by
  simp only [divS, map_sum, ratTimeDeriv_commute_spatial]

private theorem evalAtZero_divS (W : Fin 6 → RatS) (hW : ∀ i, RegularAtZero (W i)) :
    ∃ hr : RegularAtZero (divS W), evalAtZero (divS W) hr =
      div (fun i ↦ evalAtZero (W i) (hW i)) := by
  obtain ⟨hr, he⟩ := evalAtZero_sum (fun i ↦ ratSpatialDeriv i (W i))
    (fun i ↦ regularAtZero_ratSpatialDeriv i (hW i))
  exact ⟨hr, he.trans (Finset.sum_congr rfl fun i _ ↦ evalAtZero_spatialDeriv i (hW i))⟩

/-- Fractions whose time-zero denominator is legal along a fixed hypersurface. -/
private def LegalAtZero (F : CorePoly) (x : RatS) : Prop :=
  ∃ a b : PolyS, b.coeff 0 ≠ 0 ∧ IsRelPrime F (b.coeff 0) ∧
    x = algebraMap PolyS RatS a / algebraMap PolyS RatS b

private theorem LegalAtZero.regular {F : CorePoly} {x : RatS} (hx : LegalAtZero F x) :
    RegularAtZero x := by
  obtain ⟨a, b, hb, _, he⟩ := hx
  exact ⟨a, b, hb, he⟩

private theorem LegalAtZero.time {F : CorePoly} {x : RatS} (hx : LegalAtZero F x) :
    LegalAtZero F (ratTimeDeriv x) := by
  obtain ⟨a, b, hb, hlegal, rfl⟩ := hx
  rw [Derivation.leibniz_div,
    ratTimeDeriv_algebraMap, ratTimeDeriv_algebraMap]
  refine ⟨a.derivative * b - a * b.derivative, b ^ 2, ?_, ?_, ?_⟩
  · rw [pow_two, Polynomial.mul_coeff_zero]
    exact mul_ne_zero hb hb
  · simpa only [pow_two, Polynomial.mul_coeff_zero] using hlegal.pow_right (n := 2)
  · simp only [map_sub, map_mul, map_pow, smul_eq_mul,
      div_eq_mul_inv, inv_pow, mul_comm]

private theorem LegalAtZero.eval {F : CorePoly} {x : RatS} (hx : LegalAtZero F x) :
    evalAtZero x hx.regular ∈ regularSubmodule F := by
  obtain ⟨a, b, hb, hlegal, he⟩ := hx
  rw [evalAtZero_eq _ a b hb he]
  exact (mem_regularSubmodule_iff F _).mpr ⟨a.coeff 0, b.coeff 0, hb, hlegal, rfl⟩

private theorem LegalAtZero.iterate {F : CorePoly} {x : RatS} (hx : LegalAtZero F x) (k : ℕ) :
    LegalAtZero F ((ratTimeDeriv : RatS → RatS)^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact (Function.iterate_succ_apply' _ _ _).symm ▸ ih.time

private theorem regularAtZero_iterate {x : RatS} (hx : RegularAtZero x) (k : ℕ) :
    RegularAtZero ((ratTimeDeriv : RatS → RatS)^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih => simpa only [Function.iterate_succ_apply'] using regularAtZero_ratTimeDeriv ih

/-- The finite Taylor calculation needed for a pure time pole. -/
private theorem iterate_time_mul_X_pow (x : RatS) (hx : RegularAtZero x) (m : ℕ) :
    ∀ k ≤ m, ∃ r : RatS, RegularAtZero r ∧
      (ratTimeDeriv : RatS → RatS)^[k] (algebraMap PolyS RatS Polynomial.X ^ m * x) =
        (m.descFactorial k : RatS) * algebraMap PolyS RatS Polynomial.X ^ (m - k) * x +
          algebraMap PolyS RatS Polynomial.X ^ (m - k + 1) * r := by
  let s : RatS := algebraMap PolyS RatS Polynomial.X
  have hds (j : ℕ) : ratTimeDeriv (s ^ j) = (j : RatS) * s ^ (j - 1) := by
    rw [show s ^ j = algebraMap PolyS RatS (Polynomial.X ^ j) from (map_pow _ _ _).symm,
      ratTimeDeriv_algebraMap, Polynomial.derivative_X_pow]
    simp only [map_mul, map_natCast, map_pow, s]
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, by simpa only [map_zero] using regularAtZero_algebraMap 0, ?_⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨r, hr, he⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', he, map_add]
    have hmk : m - k = m - (k + 1) + 1 := by omega
    have hsub : m - k - 1 = m - (k + 1) := by omega
    have hdesc : (m.descFactorial (k + 1) : RatS) =
        (m.descFactorial k : RatS) * ((m - k : ℕ) : RatS) := by
      rw [Nat.descFactorial_succ]
      push_cast
      clear * -; grind only
    have hnat (n : ℕ) : ratTimeDeriv (n : RatS) = 0 := ratTimeDeriv.map_natCast n
    have hfirst : ratTimeDeriv ((m.descFactorial k : RatS) * s ^ (m - k) * x) =
        (m.descFactorial (k + 1) : RatS) * s ^ (m - (k + 1)) * x +
          s ^ (m - (k + 1) + 1) * ((m.descFactorial k : RatS) * ratTimeDeriv x) := by
      rw [ratTimeDeriv.leibniz, ratTimeDeriv.leibniz, hnat, hds, hsub, hdesc]
      simp only [smul_eq_mul]
      rw [hmk]
      clear * -; grind only
    have hsecond : ratTimeDeriv (s ^ (m - k + 1) * r) =
        s ^ (m - (k + 1) + 1) *
          (((m - k + 1 : ℕ) : RatS) * r + s * ratTimeDeriv r) := by
      rw [ratTimeDeriv.leibniz, hds]
      simp only [smul_eq_mul]
      have he₁ : m - k + 1 - 1 = m - (k + 1) + 1 := by omega
      have he₂ : m - k + 1 = (m - (k + 1) + 1) + 1 := by omega
      rw [he₁, he₂, pow_succ]
      clear * -; grind only
    refine ⟨(m.descFactorial k : RatS) * ratTimeDeriv x +
      (((m - k + 1 : ℕ) : RatS) * r + s * ratTimeDeriv r), ?_, ?_⟩
    · exact regularAtZero_add
        (regularAtZero_mul (regularAtZero_natCast _) (regularAtZero_ratTimeDeriv hx))
        (regularAtZero_add (regularAtZero_mul (regularAtZero_natCast _) hr)
          (regularAtZero_mul (regularAtZero_algebraMap _) (regularAtZero_ratTimeDeriv hr)))
    · change ratTimeDeriv ((m.descFactorial k : RatS) * s ^ (m - k) * x) +
        ratTimeDeriv (s ^ (m - k + 1) * r) = _
      rw [hfirst, hsecond]
      clear * -; grind only

private theorem evalAtZero_natCast (n : ℕ) :
    evalAtZero (n : RatS) (regularAtZero_natCast n) = (n : CoreRat) := by
  simpa using evalAtZero_algebraMap (n : PolyS)

/-- Evaluation of the extracted coefficient, with its exact factorial. -/
private theorem eval_iterate_time_mul_X_pow (x : RatS) (hx : RegularAtZero x) (m : ℕ) :
    let hs := regularAtZero_mul (regularAtZero_algebraMap (Polynomial.X ^ m)) hx
    evalAtZero ((ratTimeDeriv : RatS → RatS)^[m]
      (algebraMap PolyS RatS (Polynomial.X ^ m) * x)) (regularAtZero_iterate hs m) =
        (m.factorial : CoreRat) * evalAtZero x hx := by
  obtain ⟨r, hr, he⟩ := iterate_time_mul_X_pow x hx m m le_rfl
  have heq : (ratTimeDeriv : RatS → RatS)^[m]
      (algebraMap PolyS RatS (Polynomial.X ^ m) * x) =
        (m.factorial : RatS) * x + algebraMap PolyS RatS Polynomial.X * r := by
    simpa only [Nat.sub_self, Nat.descFactorial_self, pow_zero, mul_one, zero_add,
      pow_one, map_pow] using he
  dsimp only
  have hnat := regularAtZero_natCast m.factorial
  have hX := regularAtZero_algebraMap (Polynomial.X : PolyS)
  rw [evalAtZero_congr heq _
      (regularAtZero_add (regularAtZero_mul hnat hx) (regularAtZero_mul hX hr)),
    evalAtZero_add (regularAtZero_mul hnat hx) (regularAtZero_mul hX hr),
    evalAtZero_mul hnat hx, evalAtZero_mul hX hr, evalAtZero_natCast,
    evalAtZero_algebraMap]
  simp only [Polynomial.coeff_X_zero, map_zero, zero_mul, add_zero]

private theorem coefficient_identity (F : CorePoly) (x : RatS) (hx : RegularAtZero x)
    (m : ℕ) (W : Fin 6 → RatS) (hW : ∀ i, RegularAtZero (W i))
    (r : RatS) (hr : LegalAtZero F r)
    (he : algebraMap PolyS RatS (Polynomial.X ^ m) * x = divS W + r) :
    ∃ (V : Fin 6 → CoreRat) (R : CoreRat), R ∈ regularSubmodule F ∧
      (m.factorial : CoreRat) * evalAtZero x hx = div V + R := by
  have hiter (k : ℕ) : (ratTimeDeriv : RatS → RatS)^[k]
      (algebraMap PolyS RatS (Polynomial.X ^ m) * x) =
        divS (fun i ↦ (ratTimeDeriv : RatS → RatS)^[k] (W i)) +
          (ratTimeDeriv : RatS → RatS)^[k] r := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_add, divS_time]
      simp only [Function.iterate_succ_apply']
  let V : Fin 6 → CoreRat := fun i ↦ evalAtZero
    ((ratTimeDeriv : RatS → RatS)^[m] (W i)) (regularAtZero_iterate (hW i) m)
  obtain ⟨hdiv, hdivEq⟩ := evalAtZero_divS
    (fun i ↦ (ratTimeDeriv : RatS → RatS)^[m] (W i))
    (fun i ↦ regularAtZero_iterate (hW i) m)
  have hright := regularAtZero_add hdiv (hr.iterate m).regular
  have hleft := regularAtZero_iterate
    (regularAtZero_mul (regularAtZero_algebraMap (Polynomial.X ^ m)) hx) m
  have hev := evalAtZero_congr (hiter m) hleft hright
  rw [eval_iterate_time_mul_X_pow x hx m,
    evalAtZero_add hdiv (hr.iterate m).regular, hdivEq] at hev
  exact ⟨V, _, (hr.iterate m).eval, hev⟩

private theorem polySpatialDeriv_switch (i : Fin 6)
    (P : MvPolynomial (Fin 6) (Polynomial ℂ)) :
    polySpatialDeriv i (spatialTimeEquiv P) = spatialTimeEquiv (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [spatialTimeEquiv_C, pderiv_C, map_zero]
    ext n
    rw [polySpatialDeriv_coeff, Polynomial.coeff_map, pderiv_C, Polynomial.coeff_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, spatialTimeEquiv_X, (polySpatialDeriv i).leibniz, hp, pderiv_mul,
      map_add, map_mul, map_mul, spatialTimeEquiv_X]
    simp only [smul_eq_mul]
    have hX : polySpatialDeriv i (Polynomial.C (X j : CorePoly)) =
        spatialTimeEquiv (pderiv i (X j : MvPolynomial (Fin 6) (Polynomial ℂ))) := by
      rw [polySpatialDeriv_C]
      by_cases h : j = i
      · subst h
        simp only [pderiv_X_self, map_one]
      · simp only [pderiv_X_of_ne h, map_zero]
    rw [hX]
    clear * -; grind only

private abbrev switchToRat : MvPolynomial (Fin 6) (Polynomial ℂ) →+* RatS :=
  (algebraMap PolyS RatS).comp spatialTimeEquiv.toRingHom

private theorem ratSpatialDeriv_switch (i : Fin 6) (P : MvPolynomial (Fin 6) (Polynomial ℂ)) :
    ratSpatialDeriv i (switchToRat P) = switchToRat (pderiv i P) := by
  change ratSpatialDeriv i (algebraMap PolyS RatS (spatialTimeEquiv P)) = _
  rw [ratSpatialDeriv_algebraMap, polySpatialDeriv_switch]
  rfl

private theorem switch_coeff_zero (P : MvPolynomial (Fin 6) (Polynomial ℂ)) :
    (spatialTimeEquiv P).coeff 0 = map (Polynomial.evalRingHom 0) P := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← C_0, spatialTimeEquiv_eval]

private theorem divS_single_pole (F E : MvPolynomial (Fin 6) (Polynomial ℂ))
    (N : Fin 6 → MvPolynomial (Fin 6) (Polynomial ℂ)) :
    divS (fun i ↦ switchToRat (N i) / (switchToRat F * switchToRat E)) =
      (switchToRat F * switchToRat (HodgeTestbed.divergenceNumerator E N) -
        switchToRat E * switchToRat (HodgeTestbed.directional F N)) /
          (switchToRat F ^ 2 * switchToRat E ^ 2) := by
  simp only [divS, Derivation.leibniz_div, Derivation.leibniz,
    ratSpatialDeriv_switch, smul_eq_mul]
  simpa only [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence,
    HodgeTestbed.directional, map_sub, map_mul, map_sum, mul_sub] using
    single_pole_sum (switchToRat F) (switchToRat E) (fun i ↦ switchToRat (N i))
      (fun i ↦ switchToRat (pderiv i (N i))) (fun i ↦ switchToRat (pderiv i E))
      (fun i ↦ switchToRat (pderiv i F))

private theorem cleared_fraction_scalar {L : Type*} [Field L]
    (s a e f u v q : L) (hf : f ≠ 0) (he : e ≠ 0)
    (h : s * a * e ^ 2 - e * u + f * v = f ^ 2 * q) :
    s * (a / f ^ 2) = -((f * v - e * u) / (f ^ 2 * e ^ 2)) + q / e ^ 2 := by
  have ht := defect_fraction_scalar f (s * a) e u v he
  rw [h, mul_div_mul_left _ _ (pow_ne_zero 2 hf)] at ht
  calc
    s * (a / f ^ 2) = (s * a) / f ^ 2 := (mul_div_assoc _ _ _).symm
    _ = q / e ^ 2 - (f * v - e * u) / (f ^ 2 * e ^ 2) := eq_sub_of_add_eq ht.symm
    _ = _ := sub_eq_neg_add _ _

private theorem rational_identity_of_saturated_defect (m : ℕ)
    (F E Q : MvPolynomial (Fin 6) (Polynomial ℂ))
    (N : Fin 6 → MvPolynomial (Fin 6) (Polynomial ℂ))
    (hf : switchToRat F ≠ 0) (he : switchToRat E ≠ 0)
    (hdefect : C (Polynomial.X ^ m) * orbitPoly (Polynomial ℂ) (B6 (28 : Fin 33)) * E ^ 2 -
      E * HodgeTestbed.directional F N + F * HodgeTestbed.divergenceNumerator E N = F ^ 2 * Q) :
    algebraMap PolyS RatS (Polynomial.X ^ m) *
      (switchToRat (orbitPoly (Polynomial ℂ) (B6 (28 : Fin 33))) / switchToRat F ^ 2) =
        divS (fun i ↦ -(switchToRat (N i) / (switchToRat F * switchToRat E))) +
          switchToRat Q / switchToRat E ^ 2 := by
  have hneg (W : Fin 6 → RatS) : divS (fun i ↦ -W i) = -divS W := by
    simp only [divS, map_neg, Finset.sum_neg_distrib]
  rw [hneg, divS_single_pole F E N]
  have hm := congrArg switchToRat hdefect
  simp only [map_add, map_sub, map_mul, map_pow] at hm
  have hs : switchToRat (C (Polynomial.X ^ m)) =
      algebraMap PolyS RatS (Polynomial.X ^ m) := by
    change algebraMap PolyS RatS (spatialTimeEquiv (C (Polynomial.X ^ m))) = _
    rw [spatialTimeEquiv_C, Polynomial.map_pow, Polynomial.map_X]
  have hs' : switchToRat (C (Polynomial.X : Polynomial ℂ)) ^ m =
      algebraMap PolyS RatS (Polynomial.X ^ m) := by
    calc
      _ = switchToRat (C (Polynomial.X ^ m)) := by rw [map_pow, map_pow]
      _ = _ := hs
  rw [hs'] at hm
  exact cleared_fraction_scalar _ _ _ _ _ _ _ hf he hm

/-- Extract the target primitive and regular error from the saturated line identity. -/
private theorem specialize_saturated_defect (m : ℕ)
    (F E Q : MvPolynomial (Fin 6) (Polynomial ℂ))
    (N : Fin 6 → MvPolynomial (Fin 6) (Polynomial ℂ))
    (hF : map (Polynomial.evalRingHom 0) F = HodgeSubmission.F)
    (hE : ¬ HodgeSubmission.F ∣ map (Polynomial.evalRingHom 0) E)
    (hdefect : C (Polynomial.X ^ m) * orbitPoly (Polynomial ℂ) (B6 (28 : Fin 33)) * E ^ 2 -
      E * HodgeTestbed.directional F N + F * HodgeTestbed.divergenceNumerator E N = F ^ 2 * Q) :
    ∃ (V : Fin 6 → CoreRat) (R : CoreRat), R ∈ regularSubmodule HodgeSubmission.F ∧
      (m.factorial : CoreRat) *
        ((algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) HodgeSubmission.A /
          ((algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) HodgeSubmission.F) ^ 2) = div V + R := by
  let ι : PolyS →+* RatS := algebraMap PolyS RatS
  let f := spatialTimeEquiv F
  let d := spatialTimeEquiv E
  have hf₀ : f.coeff 0 = HodgeSubmission.F := (switch_coeff_zero F).trans hF
  have hd₀ : ¬ HodgeSubmission.F ∣ d.coeff 0 := by
    rwa [switch_coeff_zero]
  have hd0 : d.coeff 0 ≠ 0 := by
    intro hz
    apply hd₀
    rw [hz]
    exact dvd_zero _
  have hf0 : f.coeff 0 ≠ 0 := hf₀ ▸ target_ne_zero
  have hdlegal : IsRelPrime HodgeSubmission.F (d.coeff 0) :=
    target_irreducible.isRelPrime_iff_not_dvd.mpr hd₀
  have hf : switchToRat F ≠ 0 := algebraMap_polyS_ne_zero hf0
  have hd : switchToRat E ≠ 0 := algebraMap_polyS_ne_zero hd0
  have hff : (f ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, Polynomial.mul_coeff_zero]
    exact mul_ne_zero hf0 hf0
  let a := spatialTimeEquiv (orbitPoly (Polynomial ℂ) (B6 (28 : Fin 33)))
  let x : RatS := ι a / ι (f ^ 2)
  have hx : RegularAtZero x := regularAtZero_div_poly hff
  let W : Fin 6 → RatS := fun i ↦
    -(switchToRat (N i) / (switchToRat F * switchToRat E))
  have hW (i : Fin 6) : RegularAtZero (W i) := by
    have hfd : (f * d).coeff 0 ≠ 0 := by
      rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero hf0 hd0
    refine ⟨-spatialTimeEquiv (N i), f * d, hfd, ?_⟩
    change -(switchToRat (N i) / (switchToRat F * switchToRat E)) =
      (algebraMap PolyS RatS) (-spatialTimeEquiv (N i)) /
        (algebraMap PolyS RatS) (f * d)
    rw [map_neg, map_mul]
    change -(ι (spatialTimeEquiv (N i)) / (ι f * ι d)) =
      -ι (spatialTimeEquiv (N i)) / (ι f * ι d)
    exact (neg_div _ _).symm
  let r : RatS := switchToRat Q / ι (d ^ 2)
  have hr : LegalAtZero HodgeSubmission.F r := by
    refine ⟨spatialTimeEquiv Q, d ^ 2, ?_, ?_, rfl⟩
    · rw [pow_two, Polynomial.mul_coeff_zero]
      exact mul_ne_zero hd0 hd0
    · simpa only [pow_two, Polynomial.mul_coeff_zero] using hdlegal.pow_right (n := 2)
  have he : ι (Polynomial.X ^ m) * x = divS W + r := by
    have hi := rational_identity_of_saturated_defect m F E Q N hf hd hdefect
    change ι (Polynomial.X ^ m) * (ι a / ι f ^ 2) =
      divS W + ι (spatialTimeEquiv Q) / ι d ^ 2 at hi
    change ι (Polynomial.X ^ m) * (ι a / ι (f ^ 2)) =
      divS W + ι (spatialTimeEquiv Q) / ι (d ^ 2)
    simpa only [map_pow] using hi
  have ha₀ : a.coeff 0 = HodgeSubmission.A := by
    rw [switch_coeff_zero, orbitPoly_map, source_eq]
  have heval : evalAtZero x hx = (algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) HodgeSubmission.A /
      ((algebraMap (MvPolynomial (Fin 6) ℂ) (FractionRing (MvPolynomial (Fin 6) ℂ))) HodgeSubmission.F) ^ 2 := by
    rw [evalAtZero_eq hx a (f ^ 2) hff rfl, pow_two, Polynomial.mul_coeff_zero,
      ha₀, hf₀, map_mul, pow_two]
  obtain ⟨V, R, hR, hVR⟩ := coefficient_identity HodgeSubmission.F x hx m W hW r hr he
  rw [heval] at hVR
  exact ⟨V, R, hR, hVR⟩

end TimeExtraction

/-- After saturation, the only vertical factor is a pure parameter power on the source. -/
private theorem saturated_line_data_of_target_in_genericFrameKernel
    (h : Pi.single (Sum.inl (28 : Fin 33)) (1 : GenericField) ∈ genericFrameKernel) :
    ∃ (m : ℕ) (F E Q : MvPolynomial (Fin 6) (Polynomial ℂ))
      (N : Fin 6 → MvPolynomial (Fin 6) (Polynomial ℂ)),
      map (Polynomial.evalRingHom 0) F = HodgeSubmission.F ∧
      ¬ HodgeSubmission.F ∣ map (Polynomial.evalRingHom 0) E ∧
      C (Polynomial.X ^ m) * orbitPoly (Polynomial ℂ) (B6 (28 : Fin 33)) * E ^ 2 -
        E * HodgeTestbed.directional F N + F * HodgeTestbed.divergenceNumerator E N =
          F ^ 2 * Q := by
  obtain ⟨t₁, D, Q, N, m, Et, Ut, hprime, hnot, hdefect, hfactor, hE⟩ :=
    reduced_line_data_of_target_in_genericFrameKernel h
  let θ := parameterLine (fun e ↦ (targetPointQ e : ℂ)) t₁
  let F := map θ (universalF ℂ)
  let A := orbitPoly (Polynomial ℂ) (B6 (28 : Fin 33))
  let S : MvPolynomial (Fin 6) (Polynomial ℂ) := C (Polynomial.X ^ m)
  let E := spatialTimeEquiv.symm Et
  let U := spatialTimeEquiv.symm Ut
  have hF : Prime F := irreducible_iff_prime.mp
    (Irreducible.of_map (f := spatialTimeEquiv) hprime.irreducible)
  have hF₀ : map (Polynomial.evalRingHom 0) F = HodgeSubmission.F := by
    have hzero : (Polynomial.evalRingHom 0).comp θ =
        eval (fun e ↦ (targetPointQ e : ℂ)) :=
      RingHom.ext (parameterLine_eval_zero _ t₁)
    change map (Polynomial.evalRingHom 0) (map θ (universalF ℂ)) = _
    rw [MvPolynomial.map_map, hzero, target_eq]
  have hE₀ : ¬ HodgeSubmission.F ∣ map (Polynomial.evalRingHom 0) E := by
    have he : map (Polynomial.evalRingHom 0) E = Et.eval 0 := by
      rw [← spatialTimeEquiv_eval]
      simp only [E, AlgEquiv.apply_symm_apply, C_0]
    rwa [he]
  have heq : D = S * E + F * U := by
    apply spatialTimeEquiv.injective
    simpa only [map_add, map_mul, S, spatialTimeEquiv_C, Polynomial.map_pow,
      Polynomial.map_X, E, U, AlgEquiv.apply_symm_apply] using hfactor
  obtain ⟨Q₁, hQ₁⟩ := replace_defect_denominator F A D (S * E) U Q N hF hnot heq hdefect
  have hS : S ≠ 0 := C_ne_zero.mpr (pow_ne_zero m Polynomial.X_ne_zero)
  have hnotS : ¬ F ∣ S := by
    intro hd
    have hdeg := totalDegree_le_of_dvd_of_isDomain hd hS
    rw [((universalF_homogeneous ℂ).map θ).totalDegree hF.ne_zero, totalDegree_C] at hdeg
    omega
  have hcop : IsRelPrime (F ^ 2) S :=
    (hF.irreducible.isRelPrime_iff_not_dvd.mpr hnotS).pow_left
  have hscale : defectPoly F A (S * E) N = S *
      (S * A * E ^ 2 - E * HodgeTestbed.directional F N +
        F * HodgeTestbed.divergenceNumerator E N) := by
    have hdir : HodgeTestbed.directional S N = 0 := by
      simp only [S, HodgeTestbed.directional, pderiv_C, zero_mul, Finset.sum_const_zero]
    simp only [defectPoly, HodgeTestbed.clearedDefect, HodgeTestbed.divergenceNumerator,
      directional_first_mul, hdir]
    clear * -; grind only
  obtain ⟨Q₂, hQ₂⟩ := hcop.dvd_of_dvd_mul_left
    (show F ^ 2 ∣ S * (S * A * E ^ 2 - E * HodgeTestbed.directional F N +
      F * HodgeTestbed.divergenceNumerator E N) from ⟨Q₁, hscale.symm.trans hQ₁⟩)
  exact ⟨m, F, E, Q₂, N, hF₀, hE₀, hQ₂⟩

/-- A generic rational frame-kernel relation for the protected source produces an exact
certificate on the protected complex sextic. -/
theorem hasCertificate_of_target_in_genericFrameKernel
    (h : Pi.single (Sum.inl (28 : Fin 33)) (1 : GenericField) ∈
      QcrSymbols.genericFrameKernel) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨m, F, E, Q, N, hF, hE, hdefect⟩ :=
    saturated_line_data_of_target_in_genericFrameKernel h
  obtain ⟨V, R, hR, hVR⟩ :=
    TimeExtraction.specialize_saturated_defect m F E Q N hF hE hdefect
  let c : ℂ := m.factorial
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let a : TimeExtraction.CoreRat :=
    algebraMap TimeExtraction.CorePoly TimeExtraction.CoreRat HodgeSubmission.A /
      (algebraMap TimeExtraction.CorePoly TimeExtraction.CoreRat HodgeSubmission.F) ^ 2
  have hrel : c • a = div V + R := by
    rw [Algebra.smul_def]
    dsimp only [c]
    rw [map_natCast]
    exact hVR
  let W : Fin 6 → TimeExtraction.CoreRat := c⁻¹ • V
  have hdiv : div W = c⁻¹ • div V := (divLin ℂ).map_smul c⁻¹ V
  have hscaled := congrArg (fun z : TimeExtraction.CoreRat ↦ c⁻¹ • z) hrel
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_add, ← hdiv] at hscaled
  have herror : a - div W ∈ regularSubmodule HodgeSubmission.F := by
    rw [hscaled, add_sub_cancel_left]
    exact (regularSubmodule HodgeSubmission.F).smul_mem c⁻¹ hR
  obtain ⟨D₀, N₀, Q₀, hD₀, hlegal₀, hdefect₀⟩ := legal_defect_of_rational_primitive
    HodgeSubmission.F HodgeSubmission.A target_prime 0 target_partial_zero_ne_zero
      target_normal_chart W herror
  exact hasCertificate_of_legal_defect D₀ N₀ Q₀ hD₀ hlegal₀ hdefect₀

end QcrSpecialization
