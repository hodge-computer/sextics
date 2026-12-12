import Proposal.GeometricCartierNormalLift
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Regularity of rational primitives and restriction to the function field

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## A normalized principal normal over an arbitrary coefficient ring

The quotient's formal smoothness splits the square-zero thickening.
The actual principal ideal coordinate then defines a derivation along
the quotient whose value on the original equation is one.

This is the base-ring generalization of the normalized normal used by
PrincipalSmoothAdjunction. Development elaboration and independent kernel replay are recorded separately from
full certificate verification.
-/

noncomputable section
namespace CycleQ2PrincipalNormalDerivation

open Module
open scoped TensorProduct
open CycleQ2GeometricCartierNormalLift (principalIdealEquiv)

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- A regular principal quotient, formally smooth over the coefficient
ring, has an actual normalized normal derivation. -/
theorem exists_normalized_derivation [Algebra.FormallySmooth k S]
    (f : R) (hf : IsSMulRegular R f)
    (hI : RingHom.ker (algebraMap R S) = Ideal.span {f})
    (hsurj : Function.Surjective (algebraMap R S)) :
    ∃ v : Derivation k R S, v f = 1 := by
  let I := RingHom.ker (algebraMap R S)
  have hmem : f ∈ I := by
    change f ∈ RingHom.ker (algebraMap R S)
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton f)
  let e : I := ⟨f, hmem⟩
  let E := principalIdealEquiv I f hf hI
  let c : I →ₗ[R] S := (Algebra.linearMap R S).comp E.symm.toLinearMap
  have hc : ∀ x y : I, c (x * y) = 0 := by
    intro x y
    change c ((x : R) • y) = 0
    rw [map_smul]
    rw [Algebra.smul_def]
    rw [x.property, zero_mul]
  let ν : I.Cotangent →ₗ[R] S := Ideal.Cotangent.lift c hc
  have he : E 1 = e := by
    apply Subtype.ext
    change 1 * f = f
    exact one_mul f
  have hν : ν (I.toCotangent e) = 1 := by
    change algebraMap R S (E.symm e) = 1
    rw [← he, LinearEquiv.symm_apply_apply, map_one]
  let q := IsScalarTower.toAlgHom k R S
  have hs : Function.Surjective q.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hsurj
  have hz : RingHom.ker q.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  let s := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id k S) q.kerSquareLift hs ⟨2, hz⟩
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) hsurj).symm
    ⟨s, Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _⟩
  let v : Derivation k R S :=
    (ν ∘ₗ l ∘ₗ TensorProduct.mk R S (KaehlerDifferential k R) 1).compDer
      (KaehlerDifferential.D k R)
  refine ⟨v, ?_⟩
  exact (congrArg ν (LinearMap.congr_fun hl (I.toCotangent e))).trans hν

end CycleQ2PrincipalNormalDerivation
end

/-!
## Regular rational primitives on an actual smooth curve local ring

The pole-order and fraction-coordinate calculations are reorganized from
GeometricUniversalWeightedDeRham at the pinned commit. Uniformizer
normalization is supplied by the new principal normal derivation, applied
to the genuine residue-field quotient. No cohomological restriction
injection is assumed.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent kernel
replay are recorded separately from full certificate verification.
-/

noncomputable section

namespace CycleQ2DVRPrimitivePole

open IsDiscreteValuationRing

variable {k R F : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Field F]
  [Algebra k R] [Algebra k F] [Algebra R F] [IsFractionRing R F]
  (d : Derivation k R R) (D : Derivation k F F)
  (hD : ∀ r : R, D (algebraMap R F r) = algebraMap R F (d r))
  (π : R) (hπ : ¬ IsUnit π) (hδ : d π = 1)

private theorem cast_nat_isUnit (k₀ : Type*) [Field k₀] [CharZero k₀] [Algebra k₀ R]
    (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
  have h : IsUnit (n : k₀) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  simpa only [map_natCast] using h.map (algebraMap k₀ R)

include hD hπ hδ in
theorem derivative_not_regular_of_pole (m : ℕ) (u : Rˣ) (z : F)
    (hz : (algebraMap R F π) ^ (m+1) * z = algebraMap R F ↑u) :
    ¬ ∃ r : R, D z = algebraMap R F r := by
  rintro ⟨r, hr⟩
  let t := algebraMap R F π
  have ht : D t = 1 := by simp only [t, hD, hδ, map_one]
  have hp : D (t ^ (m+1)) = (m+1 : F) * t ^ m := by
    rw [Derivation.leibniz_pow, ht, smul_eq_mul, mul_one]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have he := congrArg D hz
  change D (t ^ (m+1) * z) = D (algebraMap R F ↑u) at he
  rw [Derivation.leibniz, hp, hr, hD] at he
  simp only [smul_eq_mul] at he
  have hf : ((m+1 : F) * algebraMap R F ↑u) =
      t * (algebraMap R F (d ↑u) - t^(m+1) * algebraMap R F r) := by
    have hm : t * (z * ((m+1 : F) * t ^ m)) = (m+1 : F) * algebraMap R F ↑u := by
      rw [← hz, pow_succ]
      change (algebraMap R F π) * _ = _
      ring
    rw [← hm, ← he]
    ring
  have hg : ((m+1 : R) * (u : R)) = π * (d ↑u - π^(m+1) * r) := by
    apply IsFractionRing.injective R F
    simpa only [t, map_mul, map_sub, map_pow, map_add, map_one, map_natCast] using hf
  have hu : IsUnit ((m+1 : R) * (u : R)) := by
    simpa only [Nat.cast_succ] using
      (cast_nat_isUnit (R := R) k (m+1) (Nat.succ_ne_zero _)).mul u.isUnit
  have hd : π ∣ ((m+1 : R) * (u : R)) := ⟨_, hg⟩
  exact hπ (isUnit_iff_dvd_one.mpr (hd.trans (isUnit_iff_dvd_one.mp hu)))

include hD hδ in
/-- A derivation with a unit coordinate uniformizer detects every pole in
the fraction field of a characteristic-zero curve local ring. -/
theorem regular_of_derivative_regular [IsDiscreteValuationRing R] (hπ' : Irreducible π)
    (z : F) (h : ∃ r : R, D z = algebraMap R F r) :
    ∃ r : R, z = algebraMap R F r := by
  by_cases hz : z = 0
  · exact ⟨0, hz.trans (map_zero _).symm⟩
  obtain ⟨n,u,hu⟩ := exists_units_eq_smul_zpow_of_irreducible (K := F) hπ' hz
  cases n with
  | ofNat n =>
    refine ⟨(u : R) * π^n, ?_⟩
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.smul_def, Algebra.smul_def, map_mul, map_pow] using hu
  | negSucc m =>
    exfalso
    apply derivative_not_regular_of_pole d D hD π hπ'.not_isUnit hδ m u z _ h
    have ht : algebraMap R F π ≠ 0 := by
      simpa only [map_zero] using (IsFractionRing.injective R F).ne hπ'.ne_zero
    rw [hu, zpow_negSucc]
    simp only [Algebra.smul_def, Units.smul_def]
    field_simp

end CycleQ2DVRPrimitivePole

namespace CycleQ2DVRFractionOneForms

open Algebra KaehlerDifferential Module TensorProduct

variable {k A K : Type} [CommRing k] [CommRing A] [IsDomain A] [Field K]
  [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]

local instance : Algebra.FormallyEtale A K :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors A)

abbrev mapRegular : Ω[A⁄k] →ₗ[A] Ω[K⁄k] := KaehlerDifferential.map k k A K

variable (c : Ω[A⁄k] ≃ₗ[A] A)

def fractionBasis : Basis (Fin 1) K Ω[K⁄k] :=
  ((((Basis.singleton (Fin 1) A).map c.symm).baseChange K)).map
    (tensorKaehlerEquivOfFormallyEtale k A K)

theorem fractionBasis_apply (i : Fin 1) :
    fractionBasis (K := K) c i = mapRegular (c.symm 1) := by
  rw [fractionBasis, Basis.map_apply, Basis.baseChange_apply, Basis.map_apply, Basis.singleton_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul]

def fractionCoordinates : Ω[K⁄k] ≃ₗ[K] K :=
  (fractionBasis c).equivFun.trans (LinearEquiv.funUnique (Fin 1) K K)

theorem fractionCoordinates_basis :
    fractionCoordinates (K := K) c (mapRegular (c.symm 1)) = 1 := by
  rw [← fractionBasis_apply c (0 : Fin 1)]
  change (fractionBasis (K := K) c).equivFun (fractionBasis c (0 : Fin 1)) 0 = 1
  rw [Basis.equivFun_self, if_pos rfl]

theorem regular_coordinates (ω : Ω[A⁄k]) :
    fractionCoordinates (K := K) c (mapRegular ω) = algebraMap A K (c ω) := by
  have h : ω = (c ω) • c.symm 1 := by
    apply c.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs =>
    enter [2, 2]
    rw [h]
  rw [map_smul, ← IsScalarTower.algebraMap_smul K, map_smul, fractionCoordinates_basis,
    smul_eq_mul, mul_one]

theorem regular_iff_coordinates (ω : Ω[K⁄k]) :
    (∃ a : Ω[A⁄k], ω = mapRegular a) ↔
      ∃ u : A, fractionCoordinates c ω = algebraMap A K u := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨c a, regular_coordinates c a⟩
  · rintro ⟨u,h⟩
    refine ⟨c.symm u, (fractionCoordinates c).injective ?_⟩
    rw [regular_coordinates, LinearEquiv.apply_symm_apply, h]

theorem fraction_reconstruct (ω : Ω[K⁄k]) :
    ω = (fractionCoordinates c ω) • mapRegular (c.symm 1) := by
  apply (fractionCoordinates c).injective
  rw [map_smul, fractionCoordinates_basis, smul_eq_mul, mul_one]

end CycleQ2DVRFractionOneForms

namespace CycleQ2DVRPrimitiveRegularity

open Algebra IsLocalRing IsDiscreteValuationRing KaehlerDifferential
open CycleQ2DVRFractionOneForms

variable {k R F : Type} [Field k] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra k R]
  [Algebra.IsSeparable k (ResidueField R)]

/-- The actual universal differential of a uniformizer is a cotangent generator. -/
theorem coefficient_isUnit (e : Ω[R⁄k] ≃ₗ[R] R) {π : R} (hπ : Irreducible π) :
    IsUnit (e (D k R π)) := by
  let κ := ResidueField R
  letI : Algebra.FormallyEtale k κ := Algebra.FormallyEtale.of_isSeparable k κ
  have hker : RingHom.ker (algebraMap R κ) = Ideal.span {π} :=
    (Ideal.mk_ker).trans hπ.maximalIdeal_eq
  obtain ⟨v, hv⟩ := CycleQ2PrincipalNormalDerivation.exists_normalized_derivation
    (k := k) (S := κ) π (IsSMulRegular.of_ne_zero hπ.ne_zero) hker
      Ideal.Quotient.mk_surjective
  by_contra h
  have hmem : e (D k R π) ∈ maximalIdeal R :=
    (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h)
  have hz : algebraMap R κ (e (D k R π)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have he : D k R π = e (D k R π) • e.symm 1 := by
    apply e.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have he' := congrArg v.liftKaehlerDifferential he
  rw [Derivation.liftKaehlerDifferential_comp_D, hv, map_smul,
    Algebra.smul_def, hz, zero_mul] at he'
  exact one_ne_zero he'

/-- Coordinates normalized by the differential of the actual uniformizer. -/
def normalizedCoordinates (e : Ω[R⁄k] ≃ₗ[R] R) {π : R} (hπ : Irreducible π) :
    Ω[R⁄k] ≃ₗ[R] R :=
  e.trans (LinearEquiv.smulOfUnit ((coefficient_isUnit e hπ).unit⁻¹))

theorem normalizedCoordinates_uniformizer (e : Ω[R⁄k] ≃ₗ[R] R)
    {π : R} (hπ : Irreducible π) : normalizedCoordinates e hπ (D k R π) = 1 := by
  let u := (coefficient_isUnit e hπ).unit
  have hu : (u : R) = e (D k R π) := (coefficient_isUnit e hπ).unit_spec
  change (↑u⁻¹ : R) * e (D k R π) = 1
  rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]

variable [CharZero k] [Field F] [Algebra k F] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]

/-- A rational function whose universal differential is regular belongs
to the original DVR. -/
theorem regular_of_differential_regular (e : Ω[R⁄k] ≃ₗ[R] R) (z : F)
    (h : ∃ ω : Ω[R⁄k], D k F z = KaehlerDifferential.map k k R F ω) :
    ∃ r : R, z = algebraMap R F r := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let c := normalizedCoordinates e hπ
  let dR : Derivation k R R :=
    (KaehlerDifferential.linearMapEquivDerivation k R) c.toLinearMap
  let dF : Derivation k F F :=
    (KaehlerDifferential.linearMapEquivDerivation k F)
      (fractionCoordinates (K := F) c).toLinearMap
  have hcomp (r : R) : dF (algebraMap R F r) = algebraMap R F (dR r) := by
    change fractionCoordinates c (D k F (algebraMap R F r)) =
      algebraMap R F (c (D k R r))
    rw [← KaehlerDifferential.map_D k k R F r, regular_coordinates]
  have hπd : dR π = 1 := normalizedCoordinates_uniformizer e hπ
  apply CycleQ2DVRPrimitivePole.regular_of_derivative_regular dR dF hcomp π hπd hπ z
  obtain ⟨ω, hω⟩ := h
  refine ⟨c ω, ?_⟩
  change fractionCoordinates c (D k F z) = algebraMap R F (c ω)
  rw [hω, regular_coordinates]

end CycleQ2DVRPrimitiveRegularity
end

/-!
## Ordinary local cotangent frames for normal affine curves

These generic algebraic arguments are extracted into independent namespaces
from the pinned proposal. They avoid importing the entire incidence-family
construction merely to use a local ring's ordinary cotangent frame.
The original rings, localizations, and universal differentials are retained.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent kernel
replay are recorded separately from full certificate verification.
-/

noncomputable section
open IsLocalRing Polynomial
open scoped Polynomial

namespace CycleQ2AffinePrimitiveSmooth

variable {K A : Type*} [Field K] [PerfectField K] [CommRing A]
  [Algebra K A] [Algebra.FiniteType K A]

/-- A uniformizer on the localization at a nonzero prime can be chosen in the original ring. -/
theorem exists_local_parameter [IsDedekindDomain A] (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ a ∈ q, a ≠ 0 ∧ maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap A (Localization.AtPrime q) a} := by
  let B := Localization.AtPrime q
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq B
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl z
  change z * algebraMap A B s = algebraMap A B a at hs
  have ha : Associated z (algebraMap A B a) := by
    rw [← hs]
    exact associated_mul_unit_right _ _ (IsLocalization.map_units B s)
  have hgen := hz.maximalIdeal_eq.trans (Ideal.span_singleton_eq_span_singleton.mpr ha)
  refine ⟨a, (IsLocalization.AtPrime.to_map_mem_maximal_iff B q a).mp ?_, ?_, hgen⟩
  · rw [hgen]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro he
    exact (ha.irreducible hz).ne_zero (by simp [he])

/-- A uniformizer defines an étale coordinate, giving smoothness at the closed point. -/
theorem isSmoothAt_of_local_parameter [IsDomain A] (q : Ideal A) [q.IsMaximal] (a : A) (ha : a ∈ q)
    (h0 : a ≠ 0) (hgen : maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap A (Localization.AtPrime q) a}) : Algebra.IsSmoothAt K q := by
  let : Algebra K[X] A := (aeval a).toAlgebra
  have : IsScalarTower K K[X] A := .of_algebraMap_eq fun x ↦ ((aeval a).commutes x).symm
  have : Algebra.FiniteType K[X] A := .of_restrictScalars_finiteType K _ _
  have : Algebra.FinitePresentation K[X] A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have : Module.IsTorsionFree K[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (transcendental_iff_injective.mp fun h ↦ (inferInstance : q.IsPrime).ne_top <|
      Ideal.eq_top_of_isUnit_mem _ ha ((isAlgebraic_iff_isIntegral.mp h).isUnit h0))
  let p := q.under K[X]
  have hX : (X : K[X]) ∈ p := by
    change aeval a (X : K[X]) ∈ q
    simpa using ha
  have : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance fun h ↦
    Polynomial.X_ne_zero (R := K) (by simpa [h] using hX)
  let := Localization.AtPrime.algebraOfLiesOver p q
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field q
  have : Module.Finite K (K[X] ⧸ p) := finite_of_finite_type_of_isJacobsonRing _ _
  have : PerfectField (K[X] ⧸ p) := Algebra.IsAlgebraic.perfectField K
  have : Module.Finite (K[X] ⧸ p) (A ⧸ q) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsUnramifiedAt K[X] q := by
    apply (Algebra.isUnramifiedAt_iff_map_eq _ p q).mpr
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply K[X] A (Localization.AtPrime q)]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).mpr hx
    · rw [hgen, Ideal.span_singleton_le_iff_mem]
      have he : algebraMap K[X] (Localization.AtPrime q) X =
          algebraMap A (Localization.AtPrime q) a := by
        rw [IsScalarTower.algebraMap_apply K[X] A (Localization.AtPrime q)]
        change algebraMap A (Localization.AtPrime q) (aeval a (X : K[X])) = _
        rw [aeval_X]
      rw [← he]
      exact Ideal.mem_map_of_mem _ hX
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := K[X]) q
  exact Algebra.FormallySmooth.comp K K[X] (Localization.AtPrime q)

/-- A finite-type normal affine curve over a perfect field is smooth. -/
theorem smooth_of_isDedekindDomain [IsDedekindDomain A] : Algebra.Smooth K A := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  by_cases hF : IsField A
  · letI := hF.toField
    exact ⟨inferInstance, inferInstance⟩
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun x ↦ ?_), ‹_›⟩
  obtain ⟨m, hm, hxm⟩ := x.asIdeal.exists_le_maximal x.isPrime.ne_top
  obtain ⟨a, ha, h0, hgen⟩ := exists_local_parameter m (Ring.ne_bot_of_isMaximal_of_not_isField hm hF)
  have hsm : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus K A :=
    isSmoothAt_of_local_parameter m a ha h0 hgen
  exact ((PrimeSpectrum.le_iff_specializes x ⟨m, hm.isPrime⟩).mp hxm).mem_open
    Algebra.isOpen_smoothLocus hsm

end CycleQ2AffinePrimitiveSmooth

namespace CycleQ2AffinePrimitiveFrames

open Algebra KaehlerDifferential IsLocalRing

variable {k A K : Type} [Field k] [CharZero k] [CommRing A] [IsDedekindDomain A]
  [Algebra k A] [Algebra.FiniteType k A] [Field K]
  [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]

variable (q : Ideal A) [q.IsMaximal]

local instance : q.IsPrime := Ideal.IsMaximal.isPrime inferInstance

abbrev R := Localization.AtPrime q

/-- It suffices to normalize the rank once, at the generic function field. -/
def localFrame [Algebra (R q) K] [IsScalarTower A (R q) K] [IsScalarTower k (R q) K]
    (hrank : Module.finrank K Ω[K⁄k] = 1) : Ω[R q⁄k] ≃ₗ[R q] R q := by
  letI : Algebra.Smooth k A := CycleQ2AffinePrimitiveSmooth.smooth_of_isDedekindDomain
  letI : Algebra.FormallySmooth A (R q) :=
    Algebra.FormallySmooth.of_isLocalization (Rₘ := R q) q.primeCompl
  letI : Algebra.FormallySmooth k (R q) := Algebra.FormallySmooth.comp k A (R q)
  letI : Algebra.EssFiniteType A (R q) := Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  letI : Algebra.EssFiniteType k (R q) := Algebra.EssFiniteType.comp _ A _
  letI : Module.Free (R q) Ω[R q⁄k] := Module.free_of_flat_of_isLocalRing
  letI : IsFractionRing (R q) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl (R q) K
  letI : IsLocalizedModule (nonZeroDivisors (R q)) (KaehlerDifferential.map k k (R q) K) :=
    KaehlerDifferential.isLocalizedModule_map _ _ _ (nonZeroDivisors (R q))
  have he := Module.finrank_of_isLocalizedModule_of_free K
    (nonZeroDivisors (R q)) (KaehlerDifferential.map k k (R q) K)
  exact (Module.nonempty_linearEquiv_of_finrank_eq_one (he.symm.trans hrank)).some.symm

theorem residue_finite : Module.Finite k (ResidueField (R q)) := by
  letI := Ideal.Quotient.field q
  letI : Module.Finite k (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ q)
  letI : Module.Finite (A ⧸ q) q.ResidueField := Module.Finite.of_surjective
    (Algebra.linearMap (A ⧸ q) q.ResidueField) q.bijective_algebraMap_quotient_residueField.2
  exact Module.Finite.trans (R := k) (A ⧸ q) q.ResidueField

theorem residue_separable : Algebra.IsSeparable k (ResidueField (R q)) := by
  letI : Module.Finite k (ResidueField (R q)) := residue_finite q
  infer_instance

end CycleQ2AffinePrimitiveFrames
namespace CycleQ2PrimitiveLocalization

open Algebra KaehlerDifferential

variable {k A K : Type} [CommRing k] [CommRing A] [IsDomain A] [Field K]
  [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]

def localFractionMap (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (p : Ideal A) [p.IsPrime] : Localization.AtPrime p →ₐ[A] K :=
  Localization.mapToFractionRing K p.primeCompl _ p.primeCompl_le_nonZeroDivisors

def localFractionAlgebra (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (p : Ideal A) [p.IsPrime] : Algebra (Localization.AtPrime p) K :=
  (localFractionMap K p).toRingHom.toAlgebra

theorem localFractionTower (p : Ideal A) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) K := localFractionAlgebra K p
    IsScalarTower A (Localization.AtPrime p) K := by
  letI : Algebra (Localization.AtPrime p) K := localFractionAlgebra K p
  exact IsScalarTower.of_algebraMap_eq (fun x => ((localFractionMap K p).commutes x).symm)

theorem localFractionBaseTower (p : Ideal A) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) K := localFractionAlgebra K p
    IsScalarTower k (Localization.AtPrime p) K := by
  letI : Algebra (Localization.AtPrime p) K := localFractionAlgebra K p
  letI : IsScalarTower A (Localization.AtPrime p) K := localFractionTower p
  exact IsScalarTower.to₁₃₄ k A (Localization.AtPrime p) K

theorem localFractionField (p : Ideal A) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) K := localFractionAlgebra K p
    IsFractionRing (Localization.AtPrime p) K := by
  letI : Algebra (Localization.AtPrime p) K := localFractionAlgebra K p
  letI : IsScalarTower A (Localization.AtPrime p) K := localFractionTower p
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ K

end CycleQ2PrimitiveLocalization

namespace CycleQ2PrimitiveCotangentTower
open Algebra KaehlerDifferential
variable {k A B C : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower k A B] [IsScalarTower k B C] [IsScalarTower k A C] [IsScalarTower A B C]

theorem map_tower (ω : Ω[A⁄k]) :
    KaehlerDifferential.map k k B C (KaehlerDifferential.map k k A B ω) =
      KaehlerDifferential.map k k A C ω := by
  have h : (KaehlerDifferential.map k k B C).restrictScalars A ∘ₗ
      KaehlerDifferential.map k k A B = KaehlerDifferential.map k k A C := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change KaehlerDifferential.map k k B C
      (KaehlerDifferential.map k k A B (D k A a)) =
        KaehlerDifferential.map k k A C (D k A a)
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
      IsScalarTower.algebraMap_apply A B C]
  exact LinearMap.congr_fun h ω
end CycleQ2PrimitiveCotangentTower
end

/-!
## Rational primitives of regular curve differentials

The local theorem uses the actual universal differential on a smooth-curve
DVR. The affine theorem checks the original localizations and intersects
them inside the original fraction field. No cohomological restriction
injection or global cotangent frame is assumed.

Development elaboration and independent kernel replay are recorded separately
from full certificate verification.
-/

noncomputable section
namespace CycleQ2CurveRegularPrimitive

open Algebra KaehlerDifferential IsLocalRing IsDiscreteValuationRing
open CycleQ2DVRFractionOneForms

section Local
variable {k R F : Type} [Field k] [CharZero k]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
  [Algebra k R] [Algebra k F] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]
  [Algebra.IsSeparable k (ResidueField R)]

theorem local_regular_of_differential_regular
    (e : Ω[R⁄k] ≃ₗ[R] R) (z : F)
    (h : ∃ ω : Ω[R⁄k], D k F z = mapRegular ω) :
    ∃ r : R, z = algebraMap R F r :=
  CycleQ2DVRPrimitiveRegularity.regular_of_differential_regular e z h
end Local

section Affine

open CycleQ2PrimitiveLocalization
open CycleQ2PrimitiveCotangentTower
open CycleQ2AffinePrimitiveFrames

variable {k A F : Type} [Field k] [CharZero k]
  [CommRing A] [IsDedekindDomain A] [Field F]
  [Algebra k A] [Algebra.FiniteType k A] [Algebra k F]
  [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]

/-- A rational function with regular universal differential on a normal
affine curve is a function on that same affine curve. No global choice
of a trivialization of its cotangent line is required. -/
theorem affine_regular_of_differential_regular
    (hA : ¬ IsField A) (hrank : Module.finrank F Ω[F⁄k] = 1)
    (z : F) (h : ∃ ω : Ω[A⁄k], D k F z = mapRegular ω) :
    ∃ a : A, z = algebraMap A F a := by
  have hlocal (p : MaximalSpectrum A) :
      z ∈ Localization.subalgebra.ofField F p.asIdeal.primeCompl
        p.asIdeal.primeCompl_le_nonZeroDivisors := by
    let R := Localization.AtPrime p.asIdeal
    have hp : p.asIdeal ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField p.isMaximal hA
    letI : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp R
    letI : Algebra R F := localFractionAlgebra F p.asIdeal
    letI : IsFractionRing R F := localFractionField p.asIdeal
    letI : IsScalarTower A R F := localFractionTower p.asIdeal
    letI : IsScalarTower k R F := localFractionBaseTower p.asIdeal
    letI : Algebra.IsSeparable k (ResidueField R) := residue_separable p.asIdeal
    let e : Ω[R⁄k] ≃ₗ[R] R := localFrame p.asIdeal hrank
    have hR : ∃ η : Ω[R⁄k], D k F z = mapRegular η := by
      obtain ⟨ω, hω⟩ := h
      refine ⟨KaehlerDifferential.map k k A R ω, ?_⟩
      exact hω.trans (map_tower (k := k) (A := A) (B := R) (C := F) ω).symm
    obtain ⟨a, ha⟩ := local_regular_of_differential_regular e z hR
    change z = localFractionMap F p.asIdeal a at ha
    rw [ha]
    exact (Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField F
      p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors
      R (localFractionMap F p.asIdeal a)).mp ⟨a, rfl⟩
  have hi : z ∈
      ⨅ p : MaximalSpectrum A, Localization.subalgebra.ofField F p.asIdeal.primeCompl
        p.asIdeal.primeCompl_le_nonZeroDivisors := by
    rw [Algebra.mem_iInf]
    exact hlocal
  rw [MaximalSpectrum.iInf_localization_eq_bot] at hi
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hi
  exact ⟨a, ha.symm⟩

end Affine

end CycleQ2CurveRegularPrimitive
end

/-!
## Restriction of affine curve de Rham classes to the actual function field

The map is the original `deRhamComplexMap` of the structural algebra map.
Regular primitives lift its degree-zero boundaries, and localization of the
ordinary cotangent module gives injectivity in degree one. No cohomological
restriction injection is assumed. This is the affine step; a comparison on
the proper parameter curve still requires the actual Čech gluing argument.
-/

noncomputable section
namespace CycleQ2CurveAffineDeRhamRestriction

open Algebra KaehlerDifferential HodgeComputer.CechDeRham
open scoped KaehlerDifferential

section Coordinates
variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

private abbrev zeroForm (a : A) : deRhamModule k A 0 :=
  (exteriorPower.zeroEquiv A Ω[A⁄k]).symm a

private abbrev oneForm (ω : Ω[A⁄k]) : deRhamModule k A 1 :=
  (exteriorPower.oneEquiv A Ω[A⁄k]).symm ω

private theorem zeroForm_coe (a : A) :
    (zeroForm (k := k) a).1 = algebraMap A (DeRhamAlg k A) a := by
  simp only [zeroForm, exteriorPower.zeroEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, Submodule.coe_smul_of_tower,
    ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
    Algebra.smul_def, mul_one]

private theorem oneForm_coe (ω : Ω[A⁄k]) :
    (oneForm ω).1 = ExteriorAlgebra.ι A ω := by
  simp [oneForm, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]

private theorem zeroForm_diff (a : A) :
    deRhamDiff k A 0 (zeroForm a) = oneForm (D k A a) := by
  apply Subtype.ext
  rw [deRhamDiff_coe, zeroForm_coe, oneForm_coe]
  exact deRhamTotalDiff_algebraMap k A a

private theorem zeroForm_map (f : A →ₐ[k] B) (a : A) :
    deRhamMap f 0 (zeroForm a) = zeroForm (f a) := by
  apply Subtype.ext
  rw [deRhamMap_coe, zeroForm_coe, zeroForm_coe]
  exact deRhamAlgMap_algebraMap f a

private theorem oneForm_map (f : A →ₐ[k] B) (ω : Ω[A⁄k]) :
    deRhamMap f 1 (oneForm ω) = oneForm (kaehlerMap f ω) := by
  apply Subtype.ext
  rw [deRhamMap_coe, oneForm_coe, oneForm_coe]
  exact deRhamAlgMap_ι f ω

end Coordinates

variable {k A F : Type} [Field k] [CharZero k]
  [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A]
  [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]

private abbrev fractionMap : A →ₐ[k] F := IsScalarTower.toAlgHom k A F

private theorem kaehlerMap_fraction (ω : Ω[A⁄k]) :
    kaehlerMap (fractionMap (k := k) (A := A) (F := F)) ω =
      KaehlerDifferential.map k k A F ω := by
  have hmem : ω ∈ Submodule.span A (Set.range (D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    rw [kaehlerMap_D, KaehlerDifferential.map_D]
    rfl
  · rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x _ hx
    rw [kaehlerMap_smul, map_smul, hx]
    exact algebraMap_smul F a _

/-- Ordinary one-forms on the same affine curve inject into its function field. -/
theorem oneFormRestriction_injective :
    Function.Injective (deRhamMap (fractionMap (k := k) (A := A) (F := F)) 1) := by
  letI : Algebra.Smooth k A := CycleQ2AffinePrimitiveSmooth.smooth_of_isDedekindDomain
  let g := KaehlerDifferential.map k k A F
  letI : IsLocalizedModule (nonZeroDivisors A) g :=
    KaehlerDifferential.isLocalizedModule_map k A F (nonZeroDivisors A)
  have hi : Function.Injective g :=
    (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A) g).mpr fun r =>
      Module.Flat.isSMulRegular_of_isRegular
        (isRegular_iff_ne_zero.mpr (nonZeroDivisors.ne_zero r.property))
  intro x y h
  obtain ⟨α, rfl⟩ := (exteriorPower.oneEquiv A Ω[A⁄k]).symm.surjective x
  obtain ⟨β, rfl⟩ := (exteriorPower.oneEquiv A Ω[A⁄k]).symm.surjective y
  rw [oneForm_map, oneForm_map] at h
  rw [kaehlerMap_fraction, kaehlerMap_fraction] at h
  apply congrArg (oneForm (k := k) (A := A))
  apply hi
  exact (exteriorPower.oneEquiv F Ω[F⁄k]).symm.injective h

/-- Every actual rational primitive lifts, with its original function-field
value, to a primitive on the same affine curve. -/
theorem primitive_lifts (hA : ¬ IsField A)
    (hrank : Module.finrank F Ω[F⁄k] = 1) (ω : deRhamModule k A 1)
    (z : deRhamModule k F 0)
    (hz : deRhamDiff k F 0 z = deRhamMap (fractionMap (k := k) (A := A)) 1 ω) :
    ∃ a : deRhamModule k A 0,
      deRhamMap (fractionMap (k := k) (A := A)) 0 a = z ∧
        deRhamDiff k A 0 a = ω := by
  obtain ⟨η, rfl⟩ := (exteriorPower.oneEquiv A Ω[A⁄k]).symm.surjective ω
  obtain ⟨b, rfl⟩ := (exteriorPower.zeroEquiv F Ω[F⁄k]).symm.surjective z
  rw [zeroForm_diff, oneForm_map] at hz
  rw [kaehlerMap_fraction] at hz
  have hb : D k F b = KaehlerDifferential.map k k A F η :=
    (exteriorPower.oneEquiv F Ω[F⁄k]).symm.injective hz
  obtain ⟨a, ha⟩ := CycleQ2CurveRegularPrimitive.affine_regular_of_differential_regular
    hA hrank b ⟨η, hb⟩
  refine ⟨zeroForm a, ?_, ?_⟩
  · rw [zeroForm_map]
    exact congrArg (zeroForm (k := k)) ha.symm
  apply oneFormRestriction_injective (k := k) (A := A) (F := F)
  rw [deRhamMap_diff, zeroForm_map]
  rw [zeroForm_diff, oneForm_map, kaehlerMap_fraction]
  rw [ha] at hz
  exact hz

/-- Every rational boundary of the image of a regular one-form is already
a boundary on the same affine curve. -/
theorem boundary_lifts (hA : ¬ IsField A)
    (hrank : Module.finrank F Ω[F⁄k] = 1) (ω : deRhamModule k A 1)
    (z : deRhamModule k F 0)
    (hz : deRhamDiff k F 0 z = deRhamMap (fractionMap (k := k) (A := A)) 1 ω) :
    ∃ a : deRhamModule k A 0, deRhamDiff k A 0 a = ω := by
  obtain ⟨a, _, ha⟩ := primitive_lifts hA hrank ω z hz
  exact ⟨a, ha⟩

/-- The original affine algebraic de Rham complex injects in degree one
into the original de Rham complex of its actual fraction field. -/
theorem mapH_one_injective (hA : ¬ IsField A)
    (hrank : Module.finrank F Ω[F⁄k] = 1) :
    Function.Injective
      ((deRhamComplexMap (fractionMap (k := k) (A := A) (F := F))).mapH 1) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨⟨ω, hω⟩, rfl⟩ := ((deRhamComplex k A).boundariesInCycles 1).mkQ_surjective x
  change (deRhamComplex k A).d 1 ω = 0 at hω
  change (deRhamComplexMap (fractionMap (k := k) (A := A) (F := F))).mapH 1
    ((deRhamComplex k A).mkH 1 ω hω) = 0 at hx
  rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hx
  obtain ⟨z, hz⟩ := ((deRhamComplex k F).mem_boundaries_succ_iff 0 _).mp hx
  have hz' : deRhamDiff k F 0 z =
      deRhamMap (fractionMap (k := k) (A := A)) 1 ω := hz
  obtain ⟨a, ha⟩ := boundary_lifts hA hrank ω z hz'
  apply ((deRhamComplex k A).mkH_eq_zero_iff 1 ω hω).mpr
  exact ((deRhamComplex k A).mem_boundaries_succ_iff 0 ω).mpr ⟨a, ha⟩

end CycleQ2CurveAffineDeRhamRestriction
end

/-!
## Actual section maps to the function field of the parameter curve

The coefficient map is the germ of the original structural coefficients.
Restriction compatibility uses the original sheaf germs, and regular
primitive lifting uses the actual affine section ring and fraction field.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately from full certificate verification.
-/

noncomputable section
namespace CycleQ2CurveGenericSections

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham
open scoped KaehlerDifferential

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k))

theorem generic_mem (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U))

local instance topNonempty : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

theorem germ_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (a : Sec s U) :
    X.germToFunctionField V (secRes s h a) = X.germToFunctionField U a :=
  TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE h) (genericPoint X)
    (generic_mem V) a

/-- The same function field, retaining the original base morphism in its type. -/
def GenericField (_s : X ⟶ Spec (CommRingCat.of k)) : Type := X.functionField

instance genericField : Field (GenericField s) :=
  inferInstanceAs (Field X.functionField)

def coefficients : k →+* GenericField s :=
  (X.germToFunctionField ⊤).hom.comp (secStrHom s ⊤)

theorem coefficient_germ (U : X.Opens) [Nonempty U] (c : k) :
    X.germToFunctionField U (secStrHom s U c) = coefficients s c := by
  have h := (secRes s (show U ≤ ⊤ from le_top)).commutes c
  change secRes s le_top (secStrHom s ⊤ c) = secStrHom s U c at h
  rw [← h, germ_restrict]
  rfl

instance fieldAlgebra : Algebra k (GenericField s) := (coefficients s).toAlgebra

/-- The original structural-field algebra map, not a chosen field embedding. -/
def toField (U : X.Opens) [Nonempty U] : Sec s U →ₐ[k] GenericField s where
  toRingHom := (X.germToFunctionField U).hom
  commutes' := coefficient_germ s U

local instance sectionFieldAlgebra (U : X.Opens) [Nonempty U] :
    Algebra (Sec s U) (GenericField s) := (toField s U).toRingHom.toAlgebra

local instance sectionFieldTower (U : X.Opens) [Nonempty U] :
    IsScalarTower k (Sec s U) (GenericField s) :=
  IsScalarTower.of_algebraMap_eq fun c => ((toField s U).commutes c).symm

theorem toField_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) :
    (toField s V).comp (secRes s h) = toField s U := by
  ext a
  exact germ_restrict s h a

theorem toField_injective (U : X.Opens) [Nonempty U] :
    Function.Injective (toField s U) := X.germToFunctionField_injective U

/-- All exterior degrees use the original ordinary de Rham pullback. -/
def formsToField (U : X.Opens) [Nonempty U] (p : ℕ) :
    deRhamSec s U p →ₗ[k] deRhamModule k (GenericField s) p :=
  deRhamMap (toField s U) p

theorem formsToField_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (p : ℕ) (ω : deRhamSec s U p) :
    formsToField s V p (deRhamSecRes s h p ω) = formsToField s U p ω := by
  change deRhamMap (toField s V) p (deRhamMap (secRes s h) p ω) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, toField_restrict]
  rfl

theorem formsToField_diff (U : X.Opens) [Nonempty U] (p : ℕ)
    (ω : deRhamSec s U p) :
    formsToField s U (p + 1) (deRhamDiff k (Sec s U) p ω) =
      deRhamDiff k (GenericField s) p (formsToField s U p ω) :=
  deRhamMap_diff (toField s U) p ω

private theorem zeroForm_map (U : X.Opens) [Nonempty U] (a : Sec s U) :
    formsToField s U 0 ((exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm a) =
      (exteriorPower.zeroEquiv (GenericField s) Ω[GenericField s⁄k]).symm (toField s U a) := by
  simp only [exteriorPower.zeroEquiv_symm_apply]
  apply Subtype.ext
  change deRhamAlgMap (toField s U)
    (a • ExteriorAlgebra.ιMulti (Sec s U) 0 _) =
      toField s U a • ExteriorAlgebra.ιMulti (GenericField s) 0 _
  simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
    Algebra.smul_def, mul_one, deRhamAlgMap_algebraMap]

theorem zeroFormsToField_injective (U : X.Opens) [Nonempty U] :
    Function.Injective (formsToField s U 0) := by
  intro a b h
  obtain ⟨a, rfl⟩ := (exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm.surjective a
  obtain ⟨b, rfl⟩ := (exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm.surjective b
  rw [zeroForm_map, zeroForm_map] at h
  apply congrArg (exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm
  exact toField_injective s U ((exteriorPower.zeroEquiv (GenericField s)
    Ω[GenericField s⁄k]).symm.injective h)

section Affine
variable [CharZero k] (U : X.Opens) [Nonempty U]
  [IsDedekindDomain (Sec s U)] [Algebra.FiniteType k (Sec s U)]

theorem oneFormsToField_injective (hU : IsAffineOpen U) :
    Function.Injective (formsToField s U 1) := by
  letI : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveAffineDeRhamRestriction.oneFormRestriction_injective
    (k := k) (A := Sec s U) (F := GenericField s)

/-- A primitive at the generic point extends to this very affine open,
with both its field value and its differential preserved. -/
theorem primitive_lifts (hU : IsAffineOpen U) (hA : ¬ IsField (Sec s U))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (ω : deRhamSec s U 1) (z : deRhamModule k (GenericField s) 0)
    (hz : deRhamDiff k (GenericField s) 0 z = formsToField s U 1 ω) :
    ∃ a : deRhamSec s U 0,
      formsToField s U 0 a = z ∧ deRhamDiff k (Sec s U) 0 a = ω := by
  letI : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveAffineDeRhamRestriction.primitive_lifts hA hrank ω z hz

end Affine
end CycleQ2CurveGenericSections
end
