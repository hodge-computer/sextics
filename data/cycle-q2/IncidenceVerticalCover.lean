import Proposal.IncidenceVertical

/-!
# A two-open cover over the marked local base

On the seed, the complement of the chosen gradient chart lies in the
affine X₃-chart. Properness propagates this cover from the closed fiber
to the family over the local time ring.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceVertical

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2IncidenceDehomogenizedChart
open CycleQ2GeometricIncidenceProj
open CycleQ2IncidenceUniversalChart (ParameterIndex)
open CycleQ2RelativeCurveChart (affineSectionIdeal)
open CycleQ2LiteralAbelJacobiBertiniMinor (polynomialMap)
open CycleQ2SpecializedCurveCoordinateChart
open CycleQ2SpecializedProjectiveCurve
open CycleQ2LiteralAbelJacobiEvaluationFiber
open CycleQ2LiteralAbelJacobiContraction (toCurve)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve)
open CycleQ2LiteralAmbientCharts (fixedOpen chartInclusion)
open CycleQ2LiteralThreefoldVertexPoint (seed_chart_square)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold)
open CycleQ2MarkedGradientCover (patch)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open SmoothSeedTransverse (seed)
open MvPolynomial HomogeneousLocalization

attribute [local instance] CycleQ2LiteralAbelJacobiContraction.seedChartCommRing

-- Use the ring structures under which the specialized chart maps were defined.
attribute [local instance] CycleQ2SpecializedProjectiveCurve.nativePointSurfaceCommRing
  CycleQ2SpecializedProjectiveCurve.nativeSpecializedCurveCommRing
  CycleQ2SpecializedCurveCoordinateChart.coordinateRingCommRing
  CycleQ2SpecializedCurveCoordinateChart.affineCurveChartCommRing
  CycleQ2SpecializedCurveCoordinateChart.specializedCoordinateCommRing

variable (t : Fin 3 → ℂ)

private theorem ratio_surface (y : ParameterIndex → ℂ) (i j : Fin 4) :
    Away.isLocalizationElem (coordinate_mem_grade y i) (coordinate_mem_grade y j) =
      coordinateRatio y i j.castSucc := by
  apply HomogeneousLocalization.val_injective
  simp only [Away.isLocalizationElem, coordinateRatio, homogeneousFraction,
    weight_castSucc, Away.val_mk, pow_one]

private theorem ratio_value (y : ParameterIndex → ℂ) (i j : Fin 4) :
    specializedCoordinateChartEquiv y t i (specializedCoordinateMap y t i
      (Away.isLocalizationElem (coordinate_mem_grade y i) (coordinate_mem_grade y j))) =
    Ideal.Quotient.mk (affineSectionIdeal y t i) (dehomogenizedMap y i (linearCoordinate i j)) := by
  rw [ratio_surface, specializedCoordinateChartEquiv_map, coordinateRatio,
    familyCoordinateChartEquiv_homogeneousFraction, dehomogenize_castSucc]

private theorem map_ratio {R S σ τ : Type} [CommRing R] [CommRing S]
    [SetLike σ R] [SetLike τ S] [AddSubgroupClass σ R] [AddSubgroupClass τ S]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (g : 𝒜 →+*ᵍ ℬ)
    {x y : R} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    Away.isLocalizationElem (g.2 hx) (g.2 hy) = Away.map g x (Away.isLocalizationElem hx hy) := by
  unfold Away.isLocalizationElem
  rw [Away.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, pow_one]
  rfl

private theorem preimage_ratio {R S σ τ C : Type} [CommRing R] [CommRing S] [CommRing C]
    [SetLike σ R] [SetLike τ S] [AddSubgroupClass σ R] [AddSubgroupClass τ S]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (g : 𝒜 →+*ᵍ ℬ)
    {x y : R} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (e : Away ℬ (g x) ≃+* C)
    {z : C} (he : e (Away.map g x (Away.isLocalizationElem hx hy)) = z) :
    (Scheme.Spec.mapIso e.toCommRingCatIso.symm.op).inv ⁻¹ᵁ
      (Proj.awayι ℬ (g x) (g.2 hx) (by decide) ⁻¹ᵁ Proj.basicOpen ℬ (g y)) =
        PrimeSpectrum.basicOpen z := by
  erw [Proj.awayι_preimage_basicOpen _ (g.2 hx) (by decide) (g.2 hy) (by decide),
    map_ratio g hx hy]
  exact congrArg (fun a => PrimeSpectrum.basicOpen a) he

private theorem seed_preimage_aux (y : ParameterIndex → ℂ) (i j : Fin 4) :
    ((specializedCoordinateAffineChart y t i).inv ≫ (specializedCoordinatePatch y t i).ι) ⁻¹ᵁ
      specializedCoordinatePatch y t j = PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (affineSectionIdeal y t i) (dehomogenizedMap y i (linearCoordinate i j))) := by
  erw [specializedCoordinateAffineChart, Iso.trans_inv, Category.assoc]
  dsimp only [specializedCoordinatePatch]
  erw [Proj.basicOpenIsoSpec_inv_ι, Scheme.Hom.comp_preimage]
  exact preimage_ratio (𝒜 := surfaceGrade y) (ℬ := specializedCurveGrade y t)
    (specializedCurveRingMap y t) (coordinate_mem_grade y i)
    (coordinate_mem_grade y j) (specializedCoordinateChartEquiv y t i).toRingEquiv
    (ratio_value t y i j)

/-- The preimage of the Xⱼ-chart in the Xᵢ-chart is cut out by Xⱼ/Xᵢ. -/
theorem seed_preimage (i j : Fin 4) :
    seedChart t i ⁻¹ᵁ specializedCoordinatePatch seed t j =
      PrimeSpectrum.basicOpen (polynomialMap t i (linearCoordinate i j)) :=
  seed_preimage_aux t seed i j

private theorem chart_zero (ht : AlgebraicIndependent ℚ t) (x : Curve t)
    (hx : x ∉ specializedCoordinatePatch seed t 3) :
    x ∈ specializedCoordinatePatch seed t 0 := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((seed_coordinate_cover t).ge
    (show x ∈ (⊤ : (Curve t).Opens) from trivial))
  obtain ⟨z, rfl⟩ : x ∈ (seedChart t i).opensRange := (seedChart_opensRange t i).ge hi
  have he : polynomialMap t i (linearCoordinate i 3) ∈ z.asIdeal := by
    by_contra h
    exact hx ((seed_preimage t i 3).ge h)
  exact (seed_preimage t i 0).ge (seed_chart t ht i z he).1

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- Points of the marked section outside the X₃-open lie on the
unramified part of chart zero. -/
theorem seed_cover (ht : AlgebraicIndependent ℚ t) (x : Curve t) :
    (seedToTime t V hV ≫ toThreefold V t) x ∈ patch (0, none) ⊔ fixedOpen 3 := by
  by_cases hx : x ∈ specializedCoordinatePatch seed t 3
  · exact Or.inr (CycleQ2LiteralThreefoldVertexPoint.seed_chart_within V t hV 3 hx)
  obtain ⟨z, rfl⟩ : x ∈ (seedChart t 0).opensRange :=
    (seedChart_opensRange t 0).ge (chart_zero t ht x hx)
  have he : polynomialMap t 0 (linearCoordinate 0 3) ∈ z.asIdeal := by
    by_contra h
    exact hx ((seed_preimage t 0 3).ge h)
  left
  change (seedChart t 0 ≫ (seedToTime t V hV ≫ toThreefold V t)) z ∈ patch (0, none)
  have e : seedChart t 0 ≫ (seedToTime t V hV ≫ toThreefold V t) =
      Spec.map (CommRingCat.ofHom (toCurve t 0).toRingHom) ≫ chartInclusion 0 :=
    seed_chart_square V t hV 0
  rw [e]
  exact ⟨Spec.map (CommRingCat.ofHom (toCurve t 0).toRingHom) z,
    seed_vertical t ht z he, rfl⟩

open CycleQ2IncidenceTimeTrace (projection overTime_proper seedLift
  seedLift_isPullback germLift_project residue residue_surjective)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve)
open CycleQ2WeightedChartTransition (gradientOpen)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2RelativeColumn (coefficients markedToProjective marked_chart_preimage
  marked_gradient_preimage)
open IsLocalRing (closedPoint specializes_closedPoint)

private theorem full_of_closed_fiber {B k : Type} [CommRing B] [IsLocalRing B] [Field k]
    {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of B)} [IsProper p] {l : Y ⟶ X}
    {q : Y ⟶ Spec (CommRingCat.of k)} (r : B →+* k) (hr : Function.Surjective r)
    (h : IsPullback l q p (Spec.map (CommRingCat.ofHom r)))
    (U : X.Opens) (hU : ∀ y, l y ∈ U) : U = ⊤ := by
  let : IsLocalHom (CommRingCat.ofHom r).hom := IsLocalHom.of_surjective _ hr
  apply top_unique
  intro x _
  by_contra hx
  have hclosed := p.isClosedMap _ U.isOpen.isClosed_compl
  obtain ⟨z, hz, he⟩ := (specializes_closedPoint (p x)).mem_closed hclosed ⟨x, hx, rfl⟩
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback h z (closedPoint k)
    (he.trans (Spec_closedPoint (f := CommRingCat.ofHom r)).symm)
  exact hz (hy ▸ hU y)

variable {B : Type} [CommRing B] [IsLocalRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)
  (v : B →+* DualNumber ℂ) (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)

omit [IsLocalRing B] in
private theorem seed_project :
    seedLift t V hV a v hv ≫ projection t V a =
      (seedToTime t V hV ≫ toThreefold V t) ≫ markedToProjective := by
  rw [seedLift, Category.assoc, germLift_project]
  change seedCurveToFirstOrderCurve t ≫ germToTime t V hV ≫ toThreefold V t ≫ markedToProjective = _
  rw [seed_germ_to_time_assoc, Category.assoc]

private theorem cover_by_preimage {X Y Z W : Scheme.{0}}
    {l : X ⟶ Y} {p : Y ⟶ Z} {i : X ⟶ W} {j : W ⟶ Z}
    {U V : Z.Opens} {A B : W.Opens} (e : l ≫ p = i ≫ j)
    (hU : j ⁻¹ᵁ U = A) (hV : j ⁻¹ᵁ V = B) (h : ∀ x, i x ∈ A ⊔ B) :
    ∀ x, l x ∈ p ⁻¹ᵁ (U ⊔ V) := by
  intro x
  change (l ≫ p) x ∈ U ⊔ V
  rw [e]
  change i x ∈ j ⁻¹ᵁ (U ⊔ V)
  rw [Scheme.Hom.preimage_sup, hU, hV]
  exact h x

include hv in
/-- The common complement has empty closed fiber and therefore empty image. -/
theorem local_cover (ht : AlgebraicIndependent ℚ t) :
    projection t V a ⁻¹ᵁ (gradientOpen coefficients 0 3 ⊔ coordinateOpen coefficients 3) = ⊤ := by
  have := overTime_proper t V a
  exact full_of_closed_fiber (residue v) (residue_surjective V hV a v hv)
    (seedLift_isPullback t V hV a v hv) _
    (cover_by_preimage (seed_project t V hV a v hv) (marked_gradient_preimage 0 3 none rfl)
      (marked_chart_preimage 3) (seed_cover t V hV ht))

end CycleQ2IncidenceVertical
end

#print axioms CycleQ2IncidenceVertical.seed_cover
#print axioms CycleQ2IncidenceVertical.local_cover
