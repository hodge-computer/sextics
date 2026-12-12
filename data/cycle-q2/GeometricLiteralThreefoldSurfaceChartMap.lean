import Proposal.GeometricLiteralAmbientSurface
import Proposal.GeometricLiteralMovingDivisorCoordinate
import Proposal.GeometricLiteralAffineCotangent
import Proposal.GeometricGradedAwaySpecialization
import Proposal.GeometricLiteralAmbientChartOverlap
import Proposal.GeometricLiteralThreefoldSurfaceTestLifts
import Proposal.GeometricLiteralNativeTangentEvaluation

/-!
# Restriction of threefold charts to the closed surface

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Restriction of an ambient family chart to a closed surface intersection

Each vertex in the intersection contributes its weight-one coordinate to
the product denominator. Specializing the ambient chart, then restricting
to that product, recovers the native closed surface map and its fractions.
-/

noncomputable section
namespace CycleQ2LiteralAmbientSurfaceRestriction

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
  CycleQ2SeedTrace CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2CartierSurfaceGrading CycleQ2GeometricSurfaceOverlap CycleQ2SurfaceCoordinateSections
  CycleQ2SeedProjectiveImageCocycle CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedDeformationEquiv CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionRestrictions CycleQ2LiteralNativeHomogeneousFractions
  CycleQ2LiteralNativeCartierTransitions CycleQ2GradedAwaySpecialization
  CycleQ2SeedProjectiveFamily CycleQ2GeometricIncidenceProj CycleQ2SeedCubicFamily
  CycleQ2LiteralAmbientSurface CycleQ2LiteralAffineCotangent

local instance familyCommRing (r : ℂ) : CommRing (FamilyRing r) :=
  Ideal.Quotient.commRing (familyIdeal r)

private abbrev sg (i : Fin 4) :=
  CycleQ2GeometricSurfaceDehomogenizedCharts.coordinate_mem_grade 57 1 i
private abbrev fg (i : Fin 4) := CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i

theorem closedProduct_coordinate (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    closedProduct s = coordinateDen 57 1 v.2.succ * reduction (coordinateComplement s v) := by
  have hc : reduction (coordinateElement v.2) = coordinateDen 57 1 v.2.succ :=
    (reduction_coordinateElement v.2).trans
      (CycleQ2SurfaceSectionCoefficients.coordinateElement_eq 57 1 v.2)
  have h := congrArg reduction (thickProduct_coordinate s v hv)
  rw [map_mul, hc, mul_comm] at h
  exact (reduction_thickProduct s).symm.trans h

private theorem coordinate_specializes (i : Fin 4) :
    toSurfaceGraded (familyCoordinate 57 i.castSucc) = coordinateDen 57 1 i := by
  change surfaceQuotient 57 1 (MvPolynomial.map _ (X i.castSucc)) = surfaceQuotient 57 1 (X i.castSucc)
  rw [MvPolynomial.map_X]

private abbrev coordinateSpecialization (i : Fin 4) :=
  awayMapOfEq toSurfaceGraded (familyCoordinate 57 i.castSucc) (coordinateDen 57 1 i)
    (coordinate_specializes i)

/-- The actual ambient coordinate chart restricted to the closed intersection. -/
def restriction (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    CycleQ2SeedFamilyChart.ChartRing 57 v.2.succ →+* ClosedRing s :=
  (awayMap (surfaceGrade 57 1) (reductionGraded.2 (coordinateComplement_homogeneous s v))
    (closedProduct_coordinate s v hv)).comp (coordinateSpecialization v.2.succ)

private theorem mapped_homogeneous {n : ℕ} (p : FamilyPolynomial)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p).IsWeightedHomogeneous weight n := by
  intro e he
  apply hp
  intro hz
  exact he (by rw [coeff_map, hz, map_zero])

/-- Restricting a homogeneous family polynomial gives the reduction of its
actual normalized fraction on the first-order intersection. -/
theorem restriction_fraction (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (n : ℕ) (p : FamilyPolynomial) (hp : p.IsWeightedHomogeneous geometricWeight n) :
    restriction s v hv (CycleQ2SeedFamilyChart.homogeneousFraction 57 v.2.succ n p hp) =
      nativeReduction s (normalized s v hv
        (polynomialInGraded (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p))
        (quotientMap_mem_grade (includePolynomial_homogeneous (mapped_homogeneous p hp)))) := by
  apply HomogeneousLocalization.val_injective
  simp only [restriction, RingHom.comp_apply, CycleQ2SeedFamilyChart.homogeneousFraction,
    coordinateSpecialization, awayMapOfEq_mk _ _ _ _ (fg _) (sg _), awayMap_mk, normalized,
    nativeReduction_mk, Away.val_mk, map_mul, map_pow, reduction_polynomial]
  rfl

private theorem awayι_degree_congr {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G] (a : A) {d e : ℕ} (h : d = e)
    (hd : a ∈ G d) (he : a ∈ G e) (hd' : 0 < d) (he' : 0 < e) :
    Proj.awayι G a hd hd' = Proj.awayι G a he he' := by
  subst e
  rfl

private theorem restrict_surface (s : Finset Vertex) (hs : s.Nonempty) (v : Vertex) (hv : v ∈ s) :
    Spec.map (CommRingCat.ofHom (awayMap (surfaceGrade 57 1)
      (reductionGraded.2 (coordinateComplement_homogeneous s v)) (closedProduct_coordinate s v hv))) ≫
        Proj.awayι (surfaceGrade 57 1) (coordinateDen 57 1 v.2.succ) (sg _) (by decide) =
      closedAffineMap s hs := by
  rw [Proj.SpecMap_awayMap_awayι]
  exact awayι_degree_congr _ _ ((Nat.add_comm 1 _).trans (productDegree_coordinate s v hv).symm) _ _ _ _

private theorem spec_factor {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {X Y : Scheme} (g : A →+* B) (k : B →+* C) (a : Spec (CommRingCat.of A) ⟶ Y)
    (b : Spec (CommRingCat.of B) ⟶ X) (c : Spec (CommRingCat.of C) ⟶ X) (q : X ⟶ Y)
    (h : b ≫ q = Spec.map (CommRingCat.ofHom g) ≫ a)
    (hk : Spec.map (CommRingCat.ofHom k) ≫ b = c) :
    Spec.map (CommRingCat.ofHom (k.comp g)) ≫ a = c ≫ q := by
  change Spec.map (CommRingCat.ofHom g ≫ CommRingCat.ofHom k) ≫ a = _
  rw [Spec.map_comp, Category.assoc, ← h, ← Category.assoc, hk]

set_option backward.isDefEq.respectTransparency true in
private theorem coordinate_square (i : Fin 4) :
    Proj.awayι (surfaceGrade 57 1) (coordinateDen 57 1 i) (sg i) (by decide) ≫ surfaceToFamily =
      Spec.map (CommRingCat.ofHom (coordinateSpecialization i)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 i.castSucc) (fg i) (by decide) :=
  awayι_comp_map_of_eq (𝒜 := familyGrade 57) (ℬ := surfaceGrade 57 1)
    toSurfaceGraded CycleQ2LiteralAmbientSurface.irrelevant_le (familyCoordinate 57 i.castSucc)
      (coordinateDen 57 1 i) (coordinate_specializes i) (by decide : 0 < 1) (fg i) (sg i)

/-- The restricted ambient chart and the native closed surface immersion
give the same map to the full parameter family. -/
theorem restriction_toFamily (s : Finset Vertex) (hs : s.Nonempty) (v : Vertex) (hv : v ∈ s) :
    Spec.map (CommRingCat.ofHom (restriction s v hv)) ≫
      Proj.awayι (familyGrade 57) (familyCoordinate 57 v.2.succ.castSucc)
        (fg _) (by decide) = closedAffineMap s hs ≫ surfaceToFamily :=
  spec_factor (coordinateSpecialization v.2.succ)
    (awayMap (surfaceGrade 57 1) (reductionGraded.2 (coordinateComplement_homogeneous s v))
      (closedProduct_coordinate s v hv)) _ _ _ surfaceToFamily
    (coordinate_square v.2.succ)
    (restrict_surface s hs v hv)

end CycleQ2LiteralAmbientSurfaceRestriction
end

/-! The reduced point of the threefold surface test is the geometric surface inclusion
on each principal open where the test is evaluated.
-/

noncomputable section

namespace CycleQ2LiteralThreefoldSurfaceChartMap

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
  CycleQ2GeometricIncidenceProj CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily
  CycleQ2SeedFamilyChart CycleQ2SeedFamilyNormalized CycleQ2LiteralAmbientSmooth
  CycleQ2LiteralAmbientCharts CycleQ2LiteralAmbientChartOverlap CycleQ2LiteralAmbientSurface
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralNativeTangentEvaluation CycleQ2LiteralAffineCotangent
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2IncidenceDehomogenizedChart
  CycleQ2LiteralAbelJacobiContraction

attribute [local instance] closedComplexAlgebra closedComplexSMul closedComplexModule

private def specialize (i : Fin 4) : CycleQ2SeedFamilyChart.ChartRing 57 i →+* T i :=
  (chartSpecialization i).comp (chartToNormalized 57 i).toRingHom

private theorem specialize_toFamily (i : Fin 4) :
    chartInclusion i ≫ pullback.snd incidenceParameter (familyToParameters 57) =
      Spec.map (CommRingCat.ofHom (specialize i)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 i.castSucc)
          (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i) (by decide) := by
  rw [chartInclusion_toFamily, normalizedChartToFamily_away, ← Category.assoc, ← Spec.map_comp]
  rfl

private theorem specialize_fixedPoint (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (x : CycleQ2SeedFamilyChart.ChartRing 57 (chartIndex v)) :
    fixedPoint s v hv (specialize (chartIndex v) x) =
      CycleQ2LiteralAmbientSurfaceRestriction.restriction s v hv x := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (familyGrade 57)
    (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 (chartIndex v)) x
  obtain ⟨p, hp, rfl⟩ := ha
  have hp' : p.IsWeightedHomogeneous geometricWeight n := by simpa using hp
  let q := MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p
  have hq : q.IsWeightedHomogeneous geometricWeight n := by
    intro m hm
    apply hp'
    intro hz
    exact hm (by rw [MvPolynomial.coeff_map, hz, map_zero])
  change fixedPoint s v hv (chartSpecialization _ (chartToNormalized 57 _
      (CycleQ2SeedFamilyChart.homogeneousFraction 57 (chartIndex v) n p hp'))) =
    CycleQ2LiteralAmbientSurfaceRestriction.restriction s v hv
      (CycleQ2SeedFamilyChart.homogeneousFraction 57 (chartIndex v) n p hp')
  rw [chartToNormalized_homogeneousFraction, chartSpecialization_polynomial]
  exact (fixedPoint_homogeneous s v hv q hq).trans
    (CycleQ2LiteralAmbientSurfaceRestriction.restriction_fraction s v hv n p hp').symm

private theorem fiber_chart_eq {A T C K : CommRingCat} {X F B : Scheme}
    (b : Spec K ⟶ B) (f : F ⟶ B) (m : Spec A ⟶ X) (u : X ⟶ pullback b f)
    (p : Spec T ⟶ pullback b f) (t : T ⟶ A) (ka : K ⟶ A) (kt : K ⟶ T)
    (a : C ⟶ T) (d : C ⟶ A) (x : Spec C ⟶ F)
    (hkm : m ≫ u ≫ pullback.fst b f = Spec.map ka) (hkp : p ≫ pullback.fst b f = Spec.map kt)
    (hxm : m ≫ u ≫ pullback.snd b f = Spec.map d ≫ x) (hxp : p ≫ pullback.snd b f = Spec.map a ≫ x)
    (hk : kt ≫ t = ka) (hd : a ≫ t = d) : m ≫ u = Spec.map t ≫ p := by
  apply pullback.hom_ext
  · simp only [Category.assoc, hkm, hkp, ← Spec.map_comp, hk]
  · rw [Category.assoc, Category.assoc, hxm, hxp, ← hd, Spec.map_comp, Category.assoc]

/-- Evaluating the test chart at the reduced point gives the restriction of
the closed immersion of the trace surface into the fixed threefold. -/
theorem fixedPoint_over_threefold (s : Finset Vertex) (hs : s.Nonempty) (v : Vertex) (hv : v ∈ s) :
    (nativeChart s hs).inv ≫ (closedOpen s).ι ≫ surfaceToFiber =
      Spec.map (CommRingCat.ofHom (fixedPoint s v hv).toRingHom) ≫ chartInclusion (chartIndex v) := by
  rw [← Category.assoc]
  change closedAffineMap s hs ≫ surfaceToFiber = _
  apply fiber_chart_eq incidenceParameter (familyToParameters 57) (closedAffineMap s hs)
    surfaceToFiber (chartInclusion (chartIndex v)) (CommRingCat.ofHom (fixedPoint s v hv).toRingHom)
    (CommRingCat.ofHom (algebraMap ℂ (ClosedRing s))) (CommRingCat.ofHom (algebraMap ℂ (T (chartIndex v))))
    (CommRingCat.ofHom (specialize (chartIndex v)))
    (CommRingCat.ofHom (CycleQ2LiteralAmbientSurfaceRestriction.restriction s v hv)) _
    _ (chartInclusion_overComplex (chartIndex v)) _ (specialize_toFamily (chartIndex v))
    (CommRingCat.hom_ext (RingHom.ext (fun c => (fixedPoint s v hv).commutes c)))
    (CommRingCat.hom_ext (RingHom.ext (specialize_fixedPoint s v hv)))
  · rw [surfaceToFiber, pullback.lift_fst]
    exact closedCoefficient_scheme s hs
  · rw [surfaceToFiber, pullback.lift_snd]
    exact (CycleQ2LiteralAmbientSurfaceRestriction.restriction_toFamily s hs v hv).symm

private theorem open_le_of_factor {X Y S T : Scheme} {U : X.Opens} {V : Y.Opens}
    (e : U.toScheme ≅ S) (g : T ≅ V.toScheme) (f : X ⟶ Y) (h : S ⟶ T)
    (w : e.inv ≫ U.ι ≫ f = h ≫ g.hom ≫ V.ι) : U ≤ f ⁻¹ᵁ V := by
  intro z hz
  let x : U.toScheme := ⟨z,hz⟩
  have he : e.inv (e.hom x) = x := by
    change (e.hom ≫ e.inv) x = x
    rw [e.hom_inv_id]
    rfl
  have hw := congrArg (fun m : S ⟶ Y => m (e.hom x)) w
  change f (U.ι (e.inv (e.hom x))) = V.ι (g.hom (h (e.hom x))) at hw
  rw [he] at hw
  change f (U.ι x) ∈ V
  rw [hw]
  exact (g.hom (h (e.hom x))).property

theorem closedOpen_le_fixedOpen (s : Finset Vertex) (hs : s.Nonempty) (v : Vertex) (hv : v ∈ s) :
    closedOpen s ≤ surfaceToFiber ⁻¹ᵁ fixedOpen (chartIndex v) :=
  open_le_of_factor (nativeChart s hs) (fixedChart (chartIndex v)) surfaceToFiber
    (Spec.map (CommRingCat.ofHom (fixedPoint s v hv).toRingHom)) (fixedPoint_over_threefold s hs v hv)

end CycleQ2LiteralThreefoldSurfaceChartMap

end
