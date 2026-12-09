import Proposal.GenericSexticGradientCertificate
import Proposal.GenericIncidenceParameterDefinitions
import Proposal.GenericSexticLeadingIndices
import Proposal.GenericNormalFirstChart
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The original generic monic coefficient point and its gradient certificate

Exact dependency extraction from the pinned aa6b96f proposal.
The original public declarations and mathematical normalizations are retained.
Verification and any ordinary-option elaboration repairs are recorded separately
in recovery/actual-volume-extraction.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2LiteralIncidenceCylinderMap
open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart

/-- Only the sextic variables enter the universal hypersurface. -/
def universalPoint : ParameterIndex → CycleQ2IncidenceTimeCurve.SexticRing :=
  Sum.elim (fun _ => 0) (Sum.elim X (fun _ => 0))


end CycleQ2LiteralIncidenceCylinderMap

namespace CycleQ2LiteralIncidenceNormalizedSlice
open MvPolynomial CycleQ2IncidenceNormalForm

abbrev MonicRing := MvPolynomial FullSexticTailIndex ℂ

def rawCoordinate (e : FullInvariantIndex 6) : MonicRing :=
  if h : (e.val 4).val < 3 then X ⟨e,h⟩ else 1

@[simp] theorem rawCoordinate_tail (e : FullSexticTailIndex) :
    rawCoordinate e.val = X e := by simp [rawCoordinate, e.property]

@[simp] theorem rawCoordinate_leading : rawCoordinate fullSexticLeadingIndex = 1 := by
  have h := (fullSextic_tail_iff_ne fullSexticLeadingIndex).not.mpr (not_not.mpr rfl)
  simp [rawCoordinate, h]

def rawToMonic : CycleQ2IncidenceTimeCurve.SexticRing →+* MonicRing :=
  eval₂Hom C rawCoordinate

@[simp] theorem rawToMonic_C (a : ℂ) : rawToMonic (C a) = C a := by simp [rawToMonic]
@[simp] theorem rawToMonic_X (e : FullInvariantIndex 6) : rawToMonic (X e) = rawCoordinate e := by
  simp [rawToMonic]


end CycleQ2LiteralIncidenceNormalizedSlice

namespace CycleQ2MonicGenericAmbientChart
open MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2IncidenceNormalForm
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2GeometricHodgeThreefoldIncidence (sexticEval)
open CycleQ2LiteralIncidenceCylinderMap (universalPoint)
open CycleQ2LiteralIncidenceNormalizedSlice

abbrev Raw := CycleQ2IncidenceTimeCurve.SexticRing
abbrev K := FractionRing MonicRing
abbrev rawPoint : CoeffRing →+* Raw := sexticEval universalPoint

def genericCoeff : Raw →+* K := (algebraMap MonicRing K).comp rawToMonic

theorem genericCoeff_vertex : (genericCoeff.comp rawPoint) vertexCoefficient = 1 := by
  change genericCoeff ((aeval _ : CoeffRing →ₐ[ℂ] Raw) (X fullSexticLeadingIndex)) = 1
  rw [aeval_X]
  change algebraMap MonicRing K (rawToMonic (X fullSexticLeadingIndex)) = 1
  rw [rawToMonic_X, rawCoordinate_leading, map_one]


end CycleQ2MonicGenericAmbientChart

namespace CycleQ2GeometricHodgeThreefold
open MvPolynomial CycleQ2GenericSexticGradient CycleQ2HodgeEuler
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)
  (hg : IsUnit (φ gradientOpen)) (i : Fin 4)
include hg

theorem chartGradient_span :
    Ideal.span (Set.range (fun j : Fin 4 => chartMap φ i (pderiv j (F φ i)))) = ⊤ := by
  let J := Ideal.span (Set.range (fun j : Fin 4 => chartMap φ i (pderiv j (F φ i))))
  have hret (j : Fin 4) : conePartial φ i (i.castSucc.succAbove j) ∈ J := by
    rw [partial_succAbove]
    exact Ideal.subset_span (Set.mem_range_self j)
  have he := radial_equation φ i
  rw [Fin.sum_univ_succAbove _ i.castSucc, radial_self, mul_one] at he
  have hall (j : Fin 5) : conePartial φ i j ∈ J := by
    refine Fin.succAboveCases i.castSucc ?_ hret j
    rw [eq_neg_of_add_eq_zero_left he]
    exact J.neg_mem (J.sum_mem fun k _ => J.mul_mem_right _ (hret k))
  let ρ := (chartMap φ i).toRingHom.comp (dehom (R := R) i).toRingHom
  have hI : CycleQ2HomogeneousIdealArithmetic.generatorIdeal
      (fun j => MvPolynomial.map φ (generators j)) ≤ J.comap ρ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ρ (MvPolynomial.map φ (X j * pderiv j universalF)) ∈ J
    rw [map_mul, map_mul, ← pderiv_map]
    exact J.mul_mem_left _ (hall j)
  apply J.eq_top_iff_one.mpr
  have h := hI (coordinate_power_mem φ hg i.castSucc)
  change ρ ((X i.castSucc)^coordinatePower i.castSucc) ∈ J at h
  simpa [ρ] using h

theorem conePartial_span : Ideal.span (Set.range (conePartial φ i)) = ⊤ := by
  apply top_le_iff.mp
  rw [← chartGradient_span φ hg i]
  apply Ideal.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨i.castSucc.succAbove j, partial_succAbove φ i j⟩


end CycleQ2GeometricHodgeThreefold

namespace CycleQ2MonicGenericSmooth
open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2IncidenceNormalForm CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2GenericSexticGradient CycleQ2GeometricHodgeThreefold
open CycleQ2MonicGenericAmbientChart

theorem seed_vertex : seedEvaluation vertexCoefficient = 1 := by
  rw [vertexCoefficient, seedEvaluation, eval_X, fermatCoefficients, fullSexticLeadingIndex_exponent]
  simp [CycleQ2FermatJacobian.fermat, X_pow_eq_monomial, coeff_monomial, Finsupp.single_eq_single_iff]

def fermatMonic : MonicRing →+* ℂ := eval (fun j : FullSexticTailIndex => fermatCoefficients j.val)

theorem fermat_factor : fermatMonic.comp rawToMonic = seedEvaluation := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [fermatMonic, seedEvaluation]
  · intro e
    change fermatMonic (rawToMonic (X e)) = seedEvaluation (X e)
    rw [rawToMonic_X]
    by_cases h : (e.val 4).val < 3
    · rw [rawCoordinate_tail (⟨e,h⟩ : FullSexticTailIndex)]
      simp [fermatMonic, seedEvaluation]
    · have he : e = fullSexticLeadingIndex := by
        by_contra he
        exact h ((fullSextic_tail_iff_ne e).mpr he)
      subst e
      rw [rawCoordinate_leading, map_one]
      exact seed_vertex.symm

private theorem rawPoint_identity : (rawPoint : CoeffRing →+* Raw) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change (aeval _ : CoeffRing →ₐ[ℂ] Raw) (C c) = C c
    simp
  · intro c
    change (aeval _ : CoeffRing →ₐ[ℂ] Raw) (X c) = X c
    rw [aeval_X]
    rfl

abbrev coeff : CoeffRing →+* K := genericCoeff.comp rawPoint

theorem gradientOpen_unit : IsUnit (coeff gradientOpen) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  change algebraMap MonicRing K (rawToMonic (rawPoint gradientOpen)) = 0 at h
  have h₀ := (IsFractionRing.injective MonicRing K) (h.trans (map_zero (algebraMap MonicRing K)).symm)
  have hz := congrArg fermatMonic h₀
  rw [rawPoint_identity, RingHom.id_apply, ← RingHom.comp_apply, fermat_factor, gradientOpen_seed,
    map_zero] at hz
  exact one_ne_zero hz


end CycleQ2MonicGenericSmooth

namespace CycleQ2GenericHodgeCanonicalTrace
open CycleQ2MonicGenericSmooth (coeff gradientOpen_unit)
open CycleQ2GeometricHodgeThreefold (chartGradient_span)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial gradient_span)

theorem normalGradient_span (i : Fin 4) :
    Ideal.span (Set.range (gradientEntry (polynomial coeff i))) = ⊤ :=
  gradient_span coeff i (chartGradient_span coeff gradientOpen_unit i)


end CycleQ2GenericHodgeCanonicalTrace
end
#print axioms CycleQ2MonicGenericAmbientChart.genericCoeff_vertex
#print axioms CycleQ2MonicGenericSmooth.gradientOpen_unit
#print axioms CycleQ2GenericHodgeCanonicalTrace.normalGradient_span
