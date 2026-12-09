import Proposal.PrincipalNormalDerivation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Regular rational primitives on an actual smooth curve local ring

The pole-order and fraction-coordinate calculations are reorganized from
GeometricUniversalWeightedDeRham at the pinned commit. Uniformizer
normalization is supplied by the new principal normal derivation, applied
to the genuine residue-field quotient. No cohomological restriction
injection is assumed.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent kernel
replay are recorded separately from full certificate verification.
-/

set_option autoImplicit false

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

#print axioms CycleQ2DVRPrimitiveRegularity.coefficient_isUnit
#print axioms CycleQ2DVRPrimitiveRegularity.regular_of_differential_regular
