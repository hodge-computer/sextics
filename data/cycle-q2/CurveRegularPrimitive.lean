import Proposal.CurveAffineLocalFrames

/-!
# Rational primitives of regular curve differentials

The local theorem uses the actual universal differential on a smooth-curve
DVR. The affine theorem checks the original localizations and intersects
them inside the original fraction field. No cohomological restriction
injection or global cotangent frame is assumed.

Development elaboration and independent kernel replay are recorded separately
from full certificate verification.
-/

set_option autoImplicit false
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

#print axioms CycleQ2CurveRegularPrimitive.local_regular_of_differential_regular
#print axioms CycleQ2CurveRegularPrimitive.affine_regular_of_differential_regular
