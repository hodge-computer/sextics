import Proposal.CurveNormalGeometry
import Proposal.GeometricMarkedParameterSpread

/-!
# Restriction on the actual normalized parameter curve

The original normalization construction already proves valuation stalks and
the affine dimension bound. This file retains those facts in its existence
statement and binds the public degree-one restriction theorem to that same
normalization model. No cohomological injectivity is assumed.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ActualNormalizedCurveRestriction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open CycleQ2IntegralCurveNormalization (Model normalize)

section Normalization

variable {k : Type} [Field k] [CharZero k] {X Y : Scheme.{0}} [IsIntegral X]
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
  [IsIntegral (Model X)] [(Model X).IsSeparated] [Y.IsSeparated] [Nonempty Y]
  [SmoothOfRelativeDimension 1 (normalize X ≫ p)]
  (j : Y ⟶ Model X) [IsOpenImmersion j]

theorem H_dR_pullback_one_injective
    (hdim : ∀ U : X.affineOpens, Ring.KrullDimLE 1 Γ(X,U.1))
    (hmodel : ∀ U : (Model X).affineOpens, Ring.KrullDimLE 1 Γ(Model X,U.1))
    (hY : Nonempty (FinAffineCover Y)) (hC : Nonempty (FinAffineCover (Model X))) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ normalize X ≫ p)
        (sY := normalize X ≫ p) rfl hY hC 1) := by
  exact CycleQ2CurveNormalGeometry.H_dR_pullback_one_injective (normalize X ≫ p) j
    (CycleQ2NormalizedCurveValuations.valuation_stalk k p hdim) hmodel hY hC

end Normalization

section ActualParameter

open CycleQ2IncidenceEtaleParameter CycleQ2LiteralIncidenceRelativeSpread
  CycleQ2LiteralIncidenceNormalizedSlice CycleQ2LiteralIncidenceRelativeCylinder
  CycleQ2LiteralIncidenceGenericModel CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralAbelJacobiTimeFamily CycleQ2IncidenceFirstOrder
  CycleQ2LiteralIncidenceGenericSmoothCurve

variable (V : parameterScheme.Opens)

/-- The same normalized completion, retaining the two native geometric
facts needed by the checked restriction theorem. -/
theorem normalized_completion_with_geometry
    (U : (Time toRaw V).Opens) [IsIntegral U.toScheme] :
    ∃ (C : Scheme) (r : C ⟶ Fiber V) (hC : IsIntegral C),
      letI : IsIntegral C := hC
      IsProper (r ≫ projection V) ∧
      SmoothOfRelativeDimension 1 (r ≫ projection V) ∧
      (∀ x : C, ValuationRing (C.presheaf.stalk x)) ∧
      (∀ A : C.affineOpens, Ring.KrullDimLE 1 Γ(C,A.1)) ∧
      (∃ q : C ⟶ CycleQ2LaurentProjectiveLine.line K, IsFinite q ∧ IsDominant q ∧
        q ≫ CycleQ2ProjectiveLineStructure.structureMap K = r ≫ projection V) ∧
      ∃ (D : Scheme) (a : D ⟶ ((testMap V) ⁻¹ᵁ U).toScheme) (b : D ⟶ C),
        IsOpenImmersion a ∧ IsDominant a ∧ IsOpenImmersion b ∧ IsDominant b ∧
        a ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V = b ≫ r := by
  have := CycleQ2MarkedParameterSpread.integral_normalized_pullback V U
  have hU : (U : Set (Time toRaw V)).Nonempty :=
    Set.nonempty_coe_sort.mp (inferInstance : Nonempty U.toScheme)
  obtain ⟨L, hle, hL, hI, hC, hn, hp, hs, hsur, hd, D, hD, b, hbo, hbd,
      hds, hbn, hbi, _⟩ := test_proper_smooth_curve V U hU
  let n := @CycleQ2IntegralCurveNormalization.normalize _ hI
  let m := (L.ι ≫ inclusion V).imageι
  let r := n ≫ m
  let a := D.ι ≫ (TimeFiber V).homOfLE hle
  have : Nonempty D.toScheme := hD.to_subtype
  have : IsOpenImmersion a :=
    inferInstanceAs (IsOpenImmersion (D.ι ≫ (TimeFiber V).homOfLE hle))
  have ha : IsDominant a := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace _ a.isOpenMap⟩
  let Z := CycleQ2IncidenceIntegralComponent.Model (inclusion V) L
  let p := CycleQ2IncidenceIntegralComponent.toBase (inclusion V) (projection V) L
  let j := CycleQ2IncidenceIntegralComponent.openInclusion (inclusion V) L
  have : NoetherianSpace (Fiber V) := noetherian_of_proper (projection V)
  have : NoetherianSpace (TimeFiber V) := (inclusion V).isOpenEmbedding.isInducing.noetherianSpace
  have : NoetherianSpace L.toScheme := NoetherianSpace.set (L : Set (TimeFiber V))
  have : SmoothOfRelativeDimension 1 (j ≫ p) := by
    rw [CycleQ2IncidenceIntegralComponent.openInclusion_over]
    exact smoothOfRelativeDimension_comp 0 1 L.ι (inclusion V ≫ projection V)
  have hdim (A : Z.affineOpens) : Ring.KrullDimLE 1 Γ(Z,A.1) :=
    CycleQ2CurveChartDimension.chart_dimension j p A.2
  have hv := CycleQ2NormalizedCurveValuations.valuation_stalk K p hdim
  obtain ⟨hc, q, hqf, hqd, hq⟩ := CycleQ2NormalizedCurveProjection.projection K p hdim hd b
  change SmoothOfRelativeDimension 1 (n ≫ p) at hc
  change q ≫ CycleQ2ProjectiveLineStructure.structureMap K = n ≫ p at hq
  refine ⟨_, r, hC, ?_, ?_, hv, hd, ⟨q, hqf, hqd, ?_⟩,
    _, a, b, inferInstance, ha, hbo, hbd, ?_⟩
  · simpa only [r, m, p, Category.assoc, CycleQ2IncidenceIntegralComponent.toBase] using hp
  · simpa only [r, m, p, Category.assoc, CycleQ2IncidenceIntegralComponent.toBase] using hc
  · simpa only [r, m, p, Category.assoc, CycleQ2IncidenceIntegralComponent.toBase] using hq
  · simpa only [a, r, m, Category.assoc, Scheme.homOfLE_ι_assoc] using hbi.symm

end ActualParameter
end CycleQ2ActualNormalizedCurveRestriction
end

#print axioms CycleQ2ActualNormalizedCurveRestriction.H_dR_pullback_one_injective
#print axioms CycleQ2ActualNormalizedCurveRestriction.normalized_completion_with_geometry
