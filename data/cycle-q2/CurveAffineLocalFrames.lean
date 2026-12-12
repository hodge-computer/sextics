import Proposal.DVRPrimitiveRegularity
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

/-!
# Ordinary local cotangent frames for normal affine curves

These generic algebraic arguments are extracted into independent namespaces
from the pinned proposal. They avoid importing the entire incidence-family
construction merely to use a local ring's ordinary cotangent frame.
The original rings, localizations, and universal differentials are retained.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent kernel
replay are recorded separately from full certificate verification.
-/

set_option autoImplicit false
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

#print axioms CycleQ2AffinePrimitiveSmooth.smooth_of_isDedekindDomain
#print axioms CycleQ2AffinePrimitiveFrames.localFrame
#print axioms CycleQ2AffinePrimitiveFrames.residue_separable
#print axioms CycleQ2PrimitiveCotangentTower.map_tower
