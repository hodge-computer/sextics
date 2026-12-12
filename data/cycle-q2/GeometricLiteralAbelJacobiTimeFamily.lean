import Proposal.GeometricLiteralAbelJacobiIndependentRegular
import Proposal.GeometricLiteralAbelJacobiSeedLiftConeRegular
import Proposal.GeometricSeedSectionAffineInjective
import Proposal.GeometricPointedCurvePullback
import Proposal.GeometricLiteralIncidenceTimeFamily
import Proposal.GeometricLiteralAbelJacobiBertiniMinor
import Proposal.GeometricLiteralAbelJacobiSeedLiftDimension
import Proposal.GeometricFirstOrderNeighborhood

/-!
# Smoothness of the moving family over the pointed parameter curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## One section vector for the linkage charts and the cone pivots

On the original sixty-three affine refinements, failure of regularity is
detected by finitely many associated primes. Avoiding the corresponding
linear subspaces together with rational polynomial relations gives a section
vector that meets the linkage regularity conditions and the homogeneous
pivot conditions at once.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiChartRegular

open Matrix
open CycleQ2SeedConeSection CycleQ2IncidenceImageLine CycleQ2UniversalCurveCartier
  CycleQ2RegularSeedSection CycleQ2SimultaneousRegularSection
  CycleQ2SeedSectionIdealComparison CycleQ2SeedSectionInverse CycleQ2FirstOrderCurveChartFlat
  CycleQ2SeedSectionAffineInjective CycleQ2LiteralAbelJacobiIndependentRegular
  CycleQ2LiteralAbelJacobiSeedLiftConeRegular

/-- The same algebraically independent vector satisfies all 27 linkage
regularity conditions and all nine homogeneous cone regularity conditions. -/
theorem exists_independent_chartRegular :
    ∃ t : Fin 3 → ℂ, AlgebraicIndependent ℚ t ∧ t ≠ 0 ∧
      (∀ i : Fin 3, ChartRegular t i) ∧
      ∀ p : CycleQ2SegreCech.Chart, IsSMulRegular (CoefficientPivot seed p)
        (algebraMap (PointSurface seed) (CoefficientPivot seed p) (constantEquation seed t p.1)) := by
  classical
  obtain ⟨v, hv, hreg⟩ := exists_nonzero_simultaneous_regular (k := ℂ)
    RegularityRing regularityCoefficient regularityCoefficient_hasUnit
  let A := RegularityRing
  let : ∀ i, Fintype (associatedPrimes (A i) (A i)) :=
    fun i => (associatedPrimes.finite (A i) (A i)).fintype
  let Index := Σ i, associatedPrimes (A i) (A i)
  let bad : Option Index → Submodule ℂ (Fin 3 → ℂ) := fun i =>
    match i with
    | none => ⊥
    | some ⟨i, q⟩ => (q.val.restrictScalars ℂ).comap
        (coefficientCombination (regularityCoefficient i))
  have hvbad (i : Option Index) : v ∉ bad i := by
    cases i with
    | none => exact hv
    | some i =>
      intro hi
      have hm : (∑ j, v j • regularityCoefficient i.1 j) ∈
          ⋃ q ∈ associatedPrimes (A i.1) (A i.1), (q : Set (A i.1)) :=
        Set.mem_iUnion.mpr ⟨i.2.val, Set.mem_iUnion.mpr ⟨i.2.property, hi⟩⟩
      rw [biUnion_associatedPrimes_eq_compl_regular (A i.1) (A i.1)] at hm
      exact hm (hreg i.1)
  obtain ⟨t, ht, hgood⟩ := independent_avoiding_subspaces bad v hvbad
  have hregular (i : RegularityIndex) : IsSMulRegular (A i) (∑ j, t j • regularityCoefficient i j) := by
    by_contra hn
    have hm : (∑ j, t j • regularityCoefficient i j) ∈
        ⋃ q ∈ associatedPrimes (A i) (A i), (q : Set (A i)) := by
      rw [biUnion_associatedPrimes_eq_compl_regular (A i) (A i)]
      exact hn
    obtain ⟨q, hm⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hq, hmem⟩ := Set.mem_iUnion.mp hm
    exact hgood (some ⟨i, ⟨q, hq⟩⟩) hmem
  refine ⟨t, ht, hgood none, ?_, ?_⟩
  · intro i p
    have he : ((refinedFactorData i p).matrix *ᵥ refinedVector t i p) p.1 =
        ∑ j, t j • (refinedFactorData i p).matrix p.1 j := by
      simp only [Matrix.mulVec, dotProduct, refinedVector, Algebra.smul_def]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    rw [he]
    exact hregular (.inr (i, p))
  · intro p
    apply coefficientPivot_regular_of_affine t p
    rw [seedRefinedEquation_eq_sum]
    exact hregular (.inl ((0 : Fin 3).succ, p))

end CycleQ2LiteralAbelJacobiChartRegular

end

/-!
## Smooth moving curves over the original pointed fixed-sextic parameter curve

The smooth incidence neighborhood pulls back to an open in the original
one-dimensional time curve. Its retained tangent still gives the same
first-order section scheme. The normal to the seed cubic on that time
family has a nonzero value in the fixed threefold.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiTimeFamily

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  CycleQ2LiteralIncidenceTimeCurve CycleQ2IncidenceEtaleParameter
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2IncidenceFirstOrder
  CycleQ2FirstOrderNeighborhood CycleQ2FirstOrderCurve
  CycleQ2IncidenceSeedFiberCover CycleQ2IncidenceChartFiberScheme
  CycleQ2IncidenceProperNeighborhood CycleQ2RelativeConstantCurve
  CycleQ2RelativeCurveNeighborhood CycleQ2FirstOrderChartReduction
  CycleQ2LiteralAbelJacobiRelativeNormal

/-- Every independent original section vector integrates its first-order motion on a fixed-sextic curve. -/
theorem time_family_of_independent (t : Fin 3 → ℂ) (hi : AlgebraicIndependent ℚ t) :
      ∃ (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V),
        SmoothOfRelativeDimension 1 ((timeOpen V).ι ≫ toComplex) ∧
        SmoothOfRelativeDimension 1 (projection V t) ∧
        SmoothOfRelativeDimension 2 (projection V t ≫ (timeOpen V).ι ≫ toComplex) ∧
        IsProper (projection V t) ∧ Function.Surjective (projection V t) ∧
        tangentLift V hV ≠ structureDual ≫ seedLift V hV ∧
        ∃ hf : ∀ i, Module.Flat (DualNumber ℂ) (FirstOrderCurveChart t i),
          ∃ j : Fin 3, @relativeNormal t j.succ (hf j.succ)
            ((idealOnT t j.succ).toCotangent (cubicClass t j.succ)) ≠ 0 := by
  have hm := CycleQ2LiteralAbelJacobiBertiniMinor.prime_minor_of_independent t hi
  obtain ⟨_, hf, j, hj⟩ := CycleQ2LiteralAbelJacobiSeedLiftConeRegular.smooth_neighborhood_and_nonzero_normal
    t (CycleQ2LiteralAbelJacobiSeedLiftDimension.smooth_seed_of_seedMinorCover t hm)
  obtain ⟨V, hv, hs, hp, hsurj⟩ :=
    CycleQ2LiteralAbelJacobiSeedLiftDimension.dimension_one_neighborhood_of_seedMinorCover t hm
  have : Surjective ((relativeCurveToBase incidencePoint t) ∣_ V) := ⟨hsurj⟩
  have := smooth_parameter_curve
  have ht : SmoothOfRelativeDimension 1 ((timeOpen V).ι ≫ toComplex) :=
    smoothOfRelativeDimension_comp 0 1 _ _
  let _ : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have hc : SmoothOfRelativeDimension 1 (projection V t) :=
    MorphismProperty.pullback_fst _ _ hs
  refine ⟨V, hv, ht, hc, smoothOfRelativeDimension_comp 1 1 _ _, ?_, ?_,
    tangentLift_nonconstant V hv, hf, j, hj⟩
  · unfold projection
    infer_instance
  · exact (pullback.fst (toIncidence ∣_ V) ((relativeCurveToBase incidencePoint t) ∣_ V)).surjective

theorem exists_smooth_time_family :
    ∃ t : Fin 3 → ℂ, AlgebraicIndependent ℚ t ∧
      (∀ i : Fin 3, CycleQ2SeedSectionAffineInjective.ChartRegular t i) ∧
      ∃ (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V),
        SmoothOfRelativeDimension 1 ((timeOpen V).ι ≫ toComplex) ∧
        SmoothOfRelativeDimension 1 (projection V t) ∧
        SmoothOfRelativeDimension 2 (projection V t ≫ (timeOpen V).ι ≫ toComplex) ∧
        IsProper (projection V t) ∧ Function.Surjective (projection V t) ∧
        tangentLift V hV ≠ structureDual ≫ seedLift V hV ∧
        ∃ hf : ∀ i, Module.Flat (DualNumber ℂ) (FirstOrderCurveChart t i),
          ∃ j : Fin 3, @relativeNormal t j.succ (hf j.succ)
            ((idealOnT t j.succ).toCotangent (cubicClass t j.succ)) ≠ 0 := by
  obtain ⟨t, hi, _, hchart, _⟩ := CycleQ2LiteralAbelJacobiChartRegular.exists_independent_chartRegular
  exact ⟨t, hi, hchart, time_family_of_independent t hi⟩

end CycleQ2LiteralAbelJacobiTimeFamily
end
