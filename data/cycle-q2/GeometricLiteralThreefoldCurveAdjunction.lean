import Proposal.GeometricLiteralAmbientSurface
import Proposal.GeometricSurfaceOverlap
import Proposal.GeometricGradedAwaySpecialization
import Proposal.GeometricLiteralThreefoldSurfaceChartMap
import Proposal.GeometricLiteralThreefoldSurfaceNormal
import Proposal.GeometricChartSectionPullback
import Proposal.GeometricLiteralThreefoldMovingVolume
import Proposal.GeometricLiteralAbelJacobiContractedCocycle
import Proposal.GeometricThreefoldMixedWedge
import Proposal.GeometricFiniteCechOrbitPullback
import Proposal.GeometricLiteralThreefoldCurveTestSections
import Proposal.GeometricLiteralMovingResidueCurve
import Proposal.GeometricLiteralThreefoldCurveAdaptedValue
import Proposal.GeometricLiteralThreefoldCurveClassRepresentative
import Proposal.GeometricLiteralThreefoldCurveJacobianCover

/-!
# Signed cubic adjunction on the moving curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Single-coordinate restriction from the ambient cubic family to its surface

The degree-zero localization map preserves each homogeneous fraction after
specializing its coefficients. Its spectrum gives the native restriction of
the graded surface inclusion on the whole weight-one chart.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralAmbientSingleSurfaceRestriction

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
  CycleQ2SeedTrace CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2CartierSurfaceGrading CycleQ2GeometricSurfaceOverlap CycleQ2GradedAwaySpecialization
  CycleQ2SeedProjectiveFamily CycleQ2GeometricIncidenceProj CycleQ2SeedCubicFamily
  CycleQ2LiteralAmbientSurface

local instance familyCommRing (r : ℂ) : CommRing (FamilyRing r) :=
  Ideal.Quotient.commRing (familyIdeal r)

private abbrev sg (i : Fin 4) :=
  CycleQ2GeometricSurfaceDehomogenizedCharts.coordinate_mem_grade 57 1 i
private abbrev fg (i : Fin 4) := CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i

private theorem coordinate_specializes (i : Fin 4) :
    toSurfaceGraded (familyCoordinate 57 i.castSucc) = coordinateDen 57 1 i := by
  change surfaceQuotient 57 1 (MvPolynomial.map _ (X i.castSucc)) = surfaceQuotient 57 1 (X i.castSucc)
  rw [MvPolynomial.map_X]

def coordinateSpecialization (i : Fin 4) :=
  awayMapOfEq toSurfaceGraded (familyCoordinate 57 i.castSucc) (coordinateDen 57 1 i)
    (coordinate_specializes i)

theorem mapped_homogeneous {n : ℕ} (p : FamilyPolynomial)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p).IsWeightedHomogeneous weight n := by
  intro e he
  apply hp
  intro hz
  exact he (by rw [coeff_map, hz, map_zero])

set_option backward.isDefEq.respectTransparency true in
theorem coordinate_square (i : Fin 4) :
    Proj.awayι (surfaceGrade 57 1) (coordinateDen 57 1 i) (sg i) (by decide) ≫ surfaceToFamily =
      Spec.map (CommRingCat.ofHom (coordinateSpecialization i)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 i.castSucc) (fg i) (by decide) :=
  awayι_comp_map_of_eq (𝒜 := familyGrade 57) (ℬ := surfaceGrade 57 1)
    toSurfaceGraded CycleQ2LiteralAmbientSurface.irrelevant_le (familyCoordinate 57 i.castSucc)
      (coordinateDen 57 1 i) (coordinate_specializes i) (by decide : 0 < 1) (fg i) (sg i)

/-- Fraction specialization on the given axis, before passing to any smaller open. -/
theorem coordinate_fraction (i : Fin 4) (n : ℕ) (p : FamilyPolynomial)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    coordinateSpecialization i (CycleQ2SeedFamilyChart.homogeneousFraction 57 i n p hp) =
      CycleQ2GeometricSurfaceDehomogenizedCharts.homogeneousFraction 57 1 i n
        (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p)
        (mapped_homogeneous p hp) := by
  unfold coordinateSpecialization CycleQ2SeedFamilyChart.homogeneousFraction
    CycleQ2GeometricSurfaceDehomogenizedCharts.homogeneousFraction
  rw [awayMapOfEq_mk _ _ _ _ (fg i) (sg i)]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk] <;> rfl

end CycleQ2LiteralAmbientSingleSurfaceRestriction
end

end

/-! The restriction to the Jacobian chart is the actual map from the
trace surface to the fixed threefold; its sections agree on native subopens.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralThreefoldJacobianChartMap

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
  CycleQ2GeometricIncidenceProj CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily
  CycleQ2SeedFamilyChart CycleQ2SeedFamilyNormalized CycleQ2LiteralAmbientSmooth
  CycleQ2LiteralAmbientCharts CycleQ2LiteralAmbientChartOverlap CycleQ2LiteralAmbientSurface
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralNativeTangentEvaluation CycleQ2LiteralThreefoldSurfaceTestLifts
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2GeometricSurfaceJacobianCharts
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2GeometricSurfaceAdjunction
  CycleQ2CartierProjectiveCover CycleQ2CartierSurfaceGrading CycleQ2GeometricSurfaceCoefficients
  CycleQ2LiteralAmbientSingleSurfaceRestriction CycleQ2GeometricAffineChartSections
  CycleQ2LiteralNativeDifferentialSections CycleQ2ChartSectionPullback
  CycleQ2LiteralThreefoldSurfaceChartMap

attribute [local instance] closedComplexAlgebra closedComplexSMul closedComplexModule

private abbrev nativeMap (i : Fin 4) : CycleQ2SeedFamilyChart.ChartRing 57 i →+* DehomogenizedRing 57 1 i :=
  (coordinateChartEquiv 57 1 i).toRingHom.comp (coordinateSpecialization i)

private abbrev ambientMap (i : Fin 4) : CycleQ2SeedFamilyChart.ChartRing 57 i →+* T i :=
  (chartSpecialization i).comp (chartToNormalized 57 i).toRingHom

private theorem restrict_value (i : Fin 4) (n a : P) (x : CycleQ2SeedFamilyChart.ChartRing 57 i) :
    algebraMap (DehomogenizedRing 57 1 i) (Patch i n a) (nativeMap i x) =
      toSurface i n a (ambientMap i x) := by
  obtain ⟨d, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (familyGrade 57)
    (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i) x
  obtain ⟨p, hp, rfl⟩ := hb
  have hp' : p.IsWeightedHomogeneous geometricWeight d := by simpa using hp
  let u := CycleQ2SeedFamilyChart.homogeneousFraction 57 i d p hp'
  change algebraMap _ (Patch i n a) (coordinateChartEquiv 57 1 i (coordinateSpecialization i u)) =
    toSurface i n a (chartSpecialization i (chartToNormalized 57 i u))
  dsimp only [u]
  rw [coordinate_fraction, coordinateChartEquiv_homogeneousFraction,
    chartToNormalized_homogeneousFraction, chartSpecialization_polynomial]
  rfl

private theorem native_toFamily (i : Fin 4) :
    (coordinateAffineChart 57 1 i).inv ≫ (coordinatePatch 57 1 i.castSucc).ι ≫ surfaceToFamily =
      Spec.map (CommRingCat.ofHom (nativeMap i)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 i.castSucc)
          (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i) (by decide) := by
  change (Spec.map (CommRingCat.ofHom (coordinateChartEquiv 57 1 i).toRingHom) ≫
      (Proj.basicOpenIsoSpec (surfaceGrade 57 1) _ (coordinate_mem_grade 57 1 i) (by decide)).inv) ≫
    (Proj.basicOpen (surfaceGrade 57 1) _).ι ≫ surfaceToFamily = _
  rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc, coordinate_square, ← Category.assoc,
    ← Spec.map_comp]
  rfl

private theorem ambient_toFamily (i : Fin 4) :
    chartInclusion i ≫ pullback.snd incidenceParameter (familyToParameters 57) =
      Spec.map (CommRingCat.ofHom (ambientMap i)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 i.castSucc)
          (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i) (by decide) := by
  rw [chartInclusion_toFamily, normalizedChartToFamily_away, ← Category.assoc, ← Spec.map_comp]
  rfl

abbrev jacobianOpen (i : Fin 4) (n a : P) :=
  principalOpen (coordinateAffineChart 57 1 i) (augmentedJacobian (E i) n a)

abbrev jacobianChart (i : Fin 4) (n a : P) :=
  principalChart (coordinateAffineChart 57 1 i) (augmentedJacobian (E i) n a)

theorem toSurface_over_threefold (i : Fin 4) (n a : P) :
    (jacobianChart i n a).inv ≫ (jacobianOpen i n a).ι ≫ surfaceToFiber =
      Spec.map (CommRingCat.ofHom (toSurface i n a).toRingHom) ≫ chartInclusion i := by
  let l := CommRingCat.ofHom (algebraMap (DehomogenizedRing 57 1 i) (Patch i n a))
  let t := CommRingCat.ofHom (toSurface i n a).toRingHom
  have hc : CommRingCat.ofHom (algebraMap ℂ (T i)) ≫ t =
      CommRingCat.ofHom (algebraMap ℂ (Patch i n a)) :=
    CommRingCat.hom_ext (RingHom.ext (fun c => (toSurface i n a).commutes c))
  have hr : CommRingCat.ofHom (nativeMap i) ≫ l = CommRingCat.ofHom (ambientMap i) ≫ t :=
    CommRingCat.hom_ext (RingHom.ext (restrict_value i n a))
  apply pullback.hom_ext
  · simp only [Category.assoc]
    change _ ≫ _ ≫ surfaceToFiber ≫ incidenceFiberToComplex 57 = Spec.map t ≫ chartInclusion i ≫ incidenceFiberToComplex 57
    rw [surfaceToFiber_overComplex, chartInclusion_overComplex, ← Spec.map_comp, hc]
    exact principalChart_overComplex _ _ _ (coordinateAffineChart_overComplex 57 1 i)
  · simp only [Category.assoc, surfaceToFiber, pullback.lift_snd, ambient_toFamily]
    rw [← Category.assoc, principalChart_inv_ι]
    change (Spec.map l ≫ (coordinateAffineChart 57 1 i).inv ≫ (coordinatePatch 57 1 i.castSucc).ι) ≫
      surfaceToFamily = _
    rw [Category.assoc, Category.assoc, native_toFamily, ← Category.assoc, ← Spec.map_comp,
      ← Category.assoc, ← Spec.map_comp, hr]

private theorem subopen_of_chart_square {X Y S T : Scheme} {U : X.Opens} {V : Y.Opens}
    (e : U.toScheme ≅ S) (g : T ≅ V.toScheme) (f : X ⟶ Y) (h : S ⟶ T)
    (w : e.inv ≫ U.ι ≫ f = h ≫ g.hom ≫ V.ι) : U ≤ f ⁻¹ᵁ V := by
  intro z hz
  let x : U.toScheme := ⟨z,hz⟩
  have q := congrArg (fun m : S ⟶ Y => (e.hom ≫ m) x) w
  simp only [Iso.hom_inv_id_assoc] at q
  change f (U.ι x) = V.ι (g.hom (h (e.hom x))) at q
  change f (U.ι x) ∈ V
  rw [q]
  exact (g.hom (h (e.hom x))).property

theorem jacobianOpen_le_fixedOpen (i : Fin 4) (n a : P) :
    jacobianOpen i n a ≤ surfaceToFiber ⁻¹ᵁ fixedOpen i :=
  subopen_of_chart_square (jacobianChart i n a) (fixedChart i) surfaceToFiber
    (Spec.map (CommRingCat.ofHom (toSurface i n a).toRingHom)) (toSurface_over_threefold i n a)

/-- Native and Jacobian descriptions restrict every threefold function to
the same section on each common surface open. -/
theorem surface_sections_equal (s : Finset Vertex) (hs : s.Nonempty) (v : Vertex) (hv : v ∈ s)
    (n a : P) (W : Surface.Opens) (hJ : W ≤ jacobianOpen (chartIndex v) n a)
    (hW : W ≤ closedOpen s) (z : T (chartIndex v)) :
    chartSection (jacobianChart (chartIndex v) n a) (Over.mk (homOfLE hJ))
        (toSurface (chartIndex v) n a z) =
      Surface.presheaf.map (homOfLE hW).op (nativeSectionsAlgEquiv s hs (fixedPoint s v hv z)) := by
  let i := chartIndex v
  let hP := hW.trans (closedOpen_le_fixedOpen s hs v hv)
  have h₁ := chartSection_pullback surfaceToFiber (fixedChart i).symm (jacobianChart i n a)
    (toSurface i n a).toRingHom (jacobianOpen_le_fixedOpen i n a) (toSurface_over_threefold i n a)
    (fixedOpen i) le_rfl W hJ hP z
  have h₂ := chartSection_pullback surfaceToFiber (fixedChart i).symm (nativeChart s hs)
    (fixedPoint s v hv).toRingHom (closedOpen_le_fixedOpen s hs v hv) (fixedPoint_over_threefold s hs v hv)
    (fixedOpen i) le_rfl W hW hP z
  rw [← nativeChart_section]
  exact h₁.symm.trans (h₂.trans (chartSection_naturality (nativeChart s hs)
    (Over.homMk (homOfLE hW) : Over.mk (homOfLE hW) ⟶ Over.mk (𝟙 (closedOpen s))) _).symm)

end CycleQ2LiteralThreefoldJacobianChartMap

end

end

/-!
## The actual cubic in the affine Jacobian frames

On each augmented Jacobian chart the actual global cubic is the
sheafification of its oriented residue two-form. Contracting on a native
pair intersection uses the original Kodaira–Spencer section on the actual surface.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldCubicPullback

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldSurfaceAdjunction
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2LiteralThreefoldMovingVolume
  CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricSurfaceCoefficients
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2GeometricSurfaceJacobianCharts
  CycleQ2GeometricAffineChartSections CycleQ2GeometricPrincipalChartSections
  CycleQ2GeometricExteriorLocalFrames CycleQ2GeometricSurfaceExteriorSections
  CycleQ2GeometricExteriorSheaf CycleQ2GeometricDifferentialSheaf
  CycleQ2LiteralAbelJacobiContractedCocycle CycleQ2LiteralAbelJacobiSheafContraction
  CycleQ2LiteralAbelJacobiSurfaceWedge CycleQ2LiteralNativeTangentEvaluation
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeKodairaSpencerCocycle
  CycleQ2LiteralNativeChernCocycle CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralProjectiveIntersections CycleQ2FiniteCechDescent
  CycleQ2GeometricSectionDifferentials CycleQ2GeometricAffineOverlap

abbrev chart (j : Fin 3) := coordinateAffineChart 57 1 j.succ
abbrev jac (n a : SurfacePoly) (j : Fin 3) := augmentedJacobian (E j.succ) n a
abbrev patch (n a : SurfacePoly) (j : Fin 3) := principalOpen (chart j) (jac n a j)
abbrev frameChart (n a : SurfacePoly) (j : Fin 3) := principalChart (chart j) (jac n a j)
abbrev frameComplex (n a : SurfacePoly) (j : Fin 3) :=
  principalChart_overComplex (chart j) (jac n a j) (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1)
    (coordinateAffineChart_overComplex 57 1 j.succ)

variable (n a : SurfacePoly) (j : Fin 3) (V : Over (patch n a j))

abbrev exteriorOn := chartExteriorSection (frameChart n a j) (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1)
  (frameComplex n a j) (localSurfaceKaehlerBasis (E j.succ) n a) V

abbrev ordinaryOn := chartKaehlerSection (frameChart n a j) (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1)
  (frameComplex n a j) V

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open CycleQ2CartierProjectiveCover CycleQ2CartierSurfaceGrading MvPolynomial

private def changedChart (j : Fin 3) (w : Fin 2 → SurfacePoly) (h : E j.succ = w) :
    (coordinatePatch 57 1 j.succ.castSucc).toScheme ≅ Spec (CommRingCat.of (SurfaceChartRing w)) :=
  Proj.basicOpenIsoSpec (surfaceGrade 57 1) (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (X j.succ.castSucc))
    (coordinate_mem_grade 57 1 j.succ) (by decide) ≪≫
    Scheme.Spec.mapIso ((coordinateChartEquiv 57 1 j.succ).trans
      (Ideal.quotientEquivAlgOfEq ℂ (congrArg surfaceChartIdeal h)).toRingEquiv).toCommRingCatIso.symm.op

private theorem changedChart_refl : changedChart j (E j.succ) rfl = chart j := by
  have h : (coordinateChartEquiv 57 1 j.succ).trans
      (Ideal.quotientEquivAlgOfEq ℂ (congrArg surfaceChartIdeal (rfl : E j.succ = E j.succ))).toRingEquiv =
        coordinateChartEquiv 57 1 j.succ := by
    apply RingEquiv.ext
    intro z
    change Ideal.quotientEquivAlgOfEq ℂ (rfl : surfaceChartIdeal (E j.succ) = _)
      (coordinateChartEquiv 57 1 j.succ z) = coordinateChartEquiv 57 1 j.succ z
    have he (b : SurfaceChartRing (E j.succ)) :
        Ideal.quotientEquivAlgOfEq ℂ (rfl : surfaceChartIdeal (E j.succ) = _) b = b := by
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
      rfl
    exact he _
  unfold changedChart chart coordinateAffineChart
  rw [h]

private theorem changed_frame (w : Fin 2 → SurfacePoly) (h : E j.succ = w)
    (e : (coordinatePatch 57 1 j.succ.castSucc).toScheme ≅ Spec (CommRingCat.of (SurfaceChartRing w)))
    (he : changedChart j w h = e) (x : TwoForms.val.obj (op V.left)) :
    ∃ hW : V.left ≤ principalOpen e (augmentedJacobian w n a),
      ∀ hw, (chartResidueLocalFrame (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) w n a
        (principalChart e (augmentedJacobian w n a)) hw).app V.left hW x =
      (chartResidueLocalFrame (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) (E j.succ) n a
        (frameChart n a j) (frameComplex n a j)).app V.left V.hom.le x := by
  subst e
  subst w
  rw [changedChart_refl]
  exact ⟨V.hom.le, fun _ => rfl⟩

private def ChartAgreement (n a : SurfacePoly) (j : Fin 3) : Prop :=
  ∀ (V : Over (patch n a j)) (x : TwoForms.val.obj (op V.left)),
    (CycleQ2SurfaceCoordinateFrames.coordinateExteriorFrame j).app V.left
      (V.hom.le.trans (principalOpen_le _ _)) x =
    (chartResidueLocalFrame (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) (E j.succ) n a
      (frameChart n a j) (frameComplex n a j)).app V.left V.hom.le x

private theorem first_agreement : ChartAgreement n a 0 := by
  intro V x
  obtain ⟨hW,h⟩ := changed_frame n a 0 V (firstEquations 57 1) (dehomogenizedEquations_one 57 1)
    (firstAffineChart 57 1) rfl x
  exact (CycleQ2SurfaceCoordinateFrames.coordinateExteriorFrame_app 0 n a V.left hW x).trans
    (h (CycleQ2SurfaceResidueSheafOverlap.firstPatchChart_overComplex 57 1 n a))

private theorem second_agreement : ChartAgreement n a 1 := by
  intro V x
  obtain ⟨hW,h⟩ := changed_frame n a 1 V (secondEquations 57 1) (dehomogenizedEquations_two 57 1)
    (secondAffineChart 57 1) rfl x
  exact (CycleQ2SurfaceCoordinateFrames.coordinateExteriorFrame_app 1 n a V.left hW x).trans
    (h (CycleQ2SurfaceResidueSheafOverlap.secondPatchChart_overComplex 57 1 n a))

private theorem third_agreement : ChartAgreement n a 2 := by
  intro V x
  exact CycleQ2SurfaceCoordinateFrames.coordinateExteriorFrame_app 2 n a V.left V.hom.le x

private theorem coordinateFrame_chart : ∀ j, ChartAgreement n a j :=
  Fin.cases (first_agreement n a) (Fin.cases (second_agreement n a)
    (Fin.cases (third_agreement n a) (fun i => Fin.elim0 i)))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Equality inside the exterior sheaf on every subopen of the Jacobian chart. -/
theorem restricted_global_cubic :
    TwoForms.val.map V.left.leTop.op tangentCubicForm =
      exteriorSection Surface.sheaf DifferentialSheaf.val 2 V.left
        (exteriorOn n a j V (orientedCubic n a j)) := by
  apply ((CycleQ2SurfaceCoordinateFrames.coordinateExteriorFrame j).app V.left
    (V.hom.le.trans (principalOpen_le _ _))).injective
  refine (global_cubic_coordinate n a j V).trans ?_
  symm
  let f := CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1
  let ω := orientedCubic n a j
  have hr := chartResidueLocalFrame_exteriorSection f (E j.succ) n a (frameChart n a j)
    (frameComplex n a j) V.left V.hom.le (exteriorOn n a j V ω)
  have hc := chartResidueCoordinate_exteriorSection f (E j.succ) n a (frameChart n a j)
    (frameComplex n a j) V ω
  exact (coordinateFrame_chart n a j V _).trans (hr.trans hc)

/-- On simultaneous native and Jacobian opens the original contracted cocycle is
the interior product of the genuine native tangent with the chart cubic. -/
theorem contractedValue_jacobian (s : Finset Vertex) (hs : s.Nonempty) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hW : V.left ≤ closedOpen s)
    (hU : V.left ≤ cover u) (hV : V.left ≤ cover v) :
    contractedValue u v V.left hU hV = contract (evaluateTangent V.left
      (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW (nativeKodairaSpencerSection s hs u v hu hv)))
      (exteriorOn n a j V (orientedCubic n a j)) := by
  change interior V.left (kodairaSpencerValue u v V.left hU hV)
    (TwoForms.val.map V.left.leTop.op tangentCubicForm) = _
  rw [restricted_global_cubic n a j V, interior_exterior,
    kodairaSpencerValue_common s hs u v hu hv V.left hW hU hV]

end CycleQ2LiteralThreefoldCubicPullback
end

end

/-!
## The mixed one-form of an ambient conormal wedge

Multiplication by the surface Jacobian expresses the threefold volume as
a wedge whose first factor is the equation of the cubic. Inserting a
surface tangent and a transverse ambient vector gives an identity of ordinary
one-forms over any coefficient algebra of the surface patch.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2ThreefoldMixedConormal
open CycleQ2ThreefoldMixedWedge CycleQ2ThreefoldMixedCurveForm CycleQ2LiteralAbelJacobiContraction
  CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricSurfaceDeterminantNaturality CycleQ2LiteralThreefoldSurfaceNormal
  CycleQ2LiteralThreefoldSurfaceAdjunction CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralThreefoldChartVolume

section Exterior
variable {Q C : Type} [CommRing Q] [CommRing C] [Algebra ℂ Q] [Algebra ℂ C]
  [Algebra Q C] [IsScalarTower ℂ Q C]

/-- The exterior identity of ordinary differentials, with arbitrary coefficients. -/
theorem mixed_conormal_wedge (x v : Derivation ℂ Q C) (h n a : Q)
    (hx : x h = 0) (hf : algebraMap Q C h = 0) :
    mixed x v (exteriorPower.ιMulti Q 3 ![KaehlerDifferential.D ℂ Q h,
      KaehlerDifferential.D ℂ Q n, KaehlerDifferential.D ℂ Q a]) =
      -(v h • (x n • KaehlerDifferential.D ℂ C (algebraMap Q C a) -
        x a • KaehlerDifferential.D ℂ C (algebraMap Q C n))) := by
  let d := KaehlerDifferential.D ℂ Q
  let m := KaehlerDifferential.map ℂ ℂ Q C
  let l := v.liftKaehlerDifferential
  let k := x.liftKaehlerDifferential
  rw [mixed_wedge, Fin.sum_univ_three]
  change (-1 : ℤ)^0 • (k (d h) • (l (d n) • m (d a) - l (d a) • m (d n))) +
    (-1 : ℤ)^1 • (k (d n) • (l (d h) • m (d a) - l (d a) • m (d h))) +
    (-1 : ℤ)^2 • (k (d a) • (l (d h) • m (d n) - l (d n) • m (d h))) = _
  simp only [k, l, d, m, Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D,
    hx, hf, map_zero, smul_zero, sub_zero, zero_smul, pow_zero, pow_one, neg_one_sq,
    one_zsmul, neg_one_zsmul, zero_add, smul_sub]
  rw [smul_comm (v h) (x n), smul_comm (v h) (x a)]
  abel

end Exterior

attribute [local instance] CycleQ2LiteralAbelJacobiContraction.fixedCommRing
  CycleQ2LiteralAbelJacobiContraction.fixedAlgebra CycleQ2LiteralAbelJacobiContraction.fixedTower
  CycleQ2LiteralThreefoldSurfaceNormal.patchAlgebra CycleQ2LiteralThreefoldSurfaceNormal.patchTower

variable (i : Fin 4) (n a : P)
private abbrev patchJac := algebraMap (SurfaceChartRing (E i)) (Patch i n a) (augmentedJacobian (E i) n a)
private abbrev mk := Ideal.Quotient.mkₐ ℂ (fixedIdeal i)
private abbrev coord := algebraMap P (Patch i n a)

private theorem cubic_vanish : algebraMap (T i) (Patch i n a) (cubicOnT i) = 0 := by
  change coord i n a (seedH i) = 0
  rw [← native_cubic, IsScalarTower.algebraMap_apply P (SurfaceChartRing (E i)) (Patch i n a)]
  have hz : algebraMap P (SurfaceChartRing (E i)) (E i 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
  rw [hz, map_zero]

private theorem surface_residue : patchJac i n a • localSurfaceResidueForm (E i) n a =
    exteriorPower.ιMulti (Patch i n a) 2 ![KaehlerDifferential.D ℂ (Patch i n a) (coord i n a n),
      KaehlerDifferential.D ℂ (Patch i n a) (coord i n a a)] := by
  apply (localSurfaceDeterminantEquiv (E i) n a).injective
  rw [map_smul, localSurfaceResidueForm_normalization, smul_eq_mul, mul_one, localSurfaceDeterminantEquiv_pair]

variable {C : Type} [CommRing C] [Algebra ℂ C] [Algebra (T i) C] [Algebra (Patch i n a) C]
  [IsScalarTower ℂ (T i) C] [IsScalarTower ℂ (Patch i n a) C] [IsScalarTower (T i) (Patch i n a) C]

/-- Evaluation as an equality in the module of ordinary differentials on C. -/
theorem mixed_on_surface (x : Derivation ℂ (Patch i n a) C) (v : Derivation ℂ (T i) C) :
    mixed (x.compAlgebraMap (T i)) v (chartVolume i) =
      -(v (cubicOnT i) • contractRestrict x (localSurfaceResidueForm (E i) n a)) := by
  let k := x.compAlgebraMap (T i)
  have hx : k (cubicOnT i) = 0 := by change x (algebraMap (T i) (Patch i n a) (cubicOnT i)) = 0; rw [cubic_vanish, map_zero]
  have hf : algebraMap (T i) C (cubicOnT i) = 0 := by
    rw [IsScalarTower.algebraMap_apply (T i) (Patch i n a) C, cubic_vanish, map_zero]
  have hj : IsUnit (algebraMap (Patch i n a) C (patchJac i n a)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Patch i n a) _).map _
  apply (IsUnit.smul_left_cancel hj).mp
  have h := congrArg (mixed k v) (jacobian_smul_chartVolume i n a)
  rw [map_smulₛₗ, mixed_conormal_wedge k v _ _ _ hx hf,
    IsScalarTower.algebraMap_apply (T i) (Patch i n a) C, toSurface_jacobian] at h
  have hr := congrArg (contractRestrict x) (surface_residue i n a)
  rw [map_smul, contractRestrict_wedge] at hr
  simp only [Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D] at hr
  rw [← IsScalarTower.algebraMap_smul C (patchJac i n a)] at hr
  rw [smul_neg, smul_comm _ (v (cubicOnT i)), hr, h]
  simp only [IsScalarTower.algebraMap_apply (T i) (Patch i n a) C]
  rfl

section Orientation
variable (j : Fin 3) {S : Type} [CommRing S] [Algebra ℂ S] [Algebra (T j.succ) S]
  [Algebra (Patch j.succ n a) S] [IsScalarTower ℂ (T j.succ) S]
  [IsScalarTower ℂ (Patch j.succ n a) S] [IsScalarTower (T j.succ) (Patch j.succ n a) S]

/-- The signed cubic identity itself requires no projectivity on the coefficient algebra. -/
theorem oriented_double_form (x : Derivation ℂ (Patch j.succ n a) S) (v : Derivation ℂ (T j.succ) S)
    (hv : v (cubicOnT j.succ) = -(algebraMap (Patch j.succ n a) S (coord j.succ n a (tangentL j.succ)))) :
    mixed (x.compAlgebraMap (T j.succ)) v (orientedVolume j.succ) =
      -(contractRestrict x (orientedCubic n a j)) := by
  have hsign : (CycleQ2SurfaceCoordinateCubicFrames.orientation j : S) = -(-1 : S)^j.succ.val := by
    fin_cases j <;> norm_num [CycleQ2SurfaceCoordinateCubicFrames.orientation]
  rw [orientedVolume, orientedCubic, map_smulₛₗ, map_pow, map_neg, map_one,
    mixed_on_surface, hv, neg_smul, neg_neg, map_smul, map_smul,
    ← IsScalarTower.algebraMap_smul S (CycleQ2SurfaceCoordinateCubicFrames.orientation j : Patch j.succ n a),
    ← IsScalarTower.algebraMap_smul S (coord j.succ n a (tangentL j.succ)), map_intCast, hsign,
    neg_smul, neg_neg]

end Orientation

end CycleQ2ThreefoldMixedConormal
end

end

/-!
## The signed cubic form on the original curve

The tangent of a Jacobian-chart function is computed by the genuine native
Kodaira–Spencer derivation. The signed mixed differential on the original
curve equals the pullback of the contracted Čech edge on every common open.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldCubicPullback

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldSurfaceAdjunction
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2LiteralThreefoldMovingVolume
  CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricSurfaceCoefficients
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2GeometricSurfaceJacobianCharts
  CycleQ2GeometricAffineChartSections CycleQ2GeometricPrincipalChartSections
  CycleQ2GeometricExteriorLocalFrames CycleQ2GeometricSurfaceExteriorSections
  CycleQ2GeometricExteriorSheaf CycleQ2GeometricDifferentialSheaf
  CycleQ2LiteralAbelJacobiContractedCocycle CycleQ2LiteralAbelJacobiSheafContraction
  CycleQ2LiteralAbelJacobiSurfaceWedge CycleQ2LiteralNativeTangentEvaluation
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeKodairaSpencerCocycle
  CycleQ2LiteralNativeChernCocycle CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralProjectiveIntersections CycleQ2FiniteCechDescent
  CycleQ2SeedSectionSheafCurveBinding CycleQ2LiteralMovingResidueCurve
  CycleQ2LiteralMovingResidueAdjunction CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2GeometricSectionDifferentials CycleQ2GeometricAffineOverlap

variable (n a : SurfacePoly) (j : Fin 3) (V : Over (patch n a j))

open CycleQ2GeometricDifferentialChartTransport CycleQ2GeometricSheafKaehlerMap
  CycleQ2GeometricSchemeDifferentialMap CycleQ2ThreefoldMixedCurveForm
  CycleQ2ThreefoldCurveEvaluation CycleQ2LiteralAbelJacobiEquations

attribute [local instance] AffineFrame.surfaceAlgebra AffineFrame.curveAlgebra
  CycleQ2LiteralNativeDifferentialSections.sectionComplexAlgebra

abbrev patchToSections : Patch j.succ n a →ₐ[ℂ] Γ(Surface,V.left) where
  toRingHom := chartSection (frameChart n a j) V
  commutes' := chartSection_complex (frameChart n a j) (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) (frameComplex n a j) V

variable (t : Fin 3 → ℂ)

abbrev patchToCurve := (curveAppHom t V.left).comp (patchToSections n a j V)

local instance patchCurveAlgebra : Algebra (Patch j.succ n a) (CurveRing t V.left) :=
  (patchToCurve n a j V t).toRingHom.toAlgebra
local instance patchCurveTower : IsScalarTower ℂ (Patch j.succ n a) (CurveRing t V.left) :=
  IsScalarTower.of_algHom (patchToCurve n a j V t)

private abbrev pullOn (t : Fin 3 → ℂ) (O : Surface.Opens) :
    DifferentialSheaf.val.obj (op O) →+ (curveDifferentials t).val.obj (op ((curveToSurface t) ⁻¹ᵁ O)) :=
  ((schemeDifferentialMap (curveToSurface t) (curveCoefficient t) globalCoefficient
    (fun _ c => curveMap_constants t c)).val.app (op O)).hom.toAddMonoidHom

private theorem pull_smul (r : Γ(Surface,V.left)) (x : DifferentialSheaf.val.obj (op V.left)) :
    pullOn t V.left (r • x) = (curveAppHom t V.left r : SectionRing (Curve t).sheaf _) • pullOn t V.left x :=
  ((schemeDifferentialMap (curveToSurface t) (curveCoefficient t) globalCoefficient
    (fun _ c => curveMap_constants t c)).val.app (op V.left)).hom.map_smul r x

private theorem pull_ordinary (α : KaehlerDifferential ℂ (Patch j.succ n a)) :
    pullOn t V.left (ordinaryOn n a j V α) =
      toSheaf (Curve t).sheaf (curveCoefficient t) ((curveToSurface t) ⁻¹ᵁ V.left)
        (KaehlerDifferential.map ℂ ℂ (Patch j.succ n a) (CurveRing t V.left) α) := by
  have h := CycleQ2ActualCubicAdjunctionBinding.sectionLift_eq_toSheaf Surface.sheaf globalCoefficient
    V.left (patchToSections n a j V) α
  change ordinaryOn n a j V α = _ at h
  exact (congrArg (pullOn t V.left) h).trans ((pullbackForms_toSheaf t V.left _).trans
    (congrArg (toSheaf (Curve t).sheaf (curveCoefficient t) _)
      ((differentialMap_comp (patchToSections n a j V) (curveAppHom t V.left) α).trans
        (CycleQ2EtaleExteriorMapBinding.differentialMap_algebraMap α))))

/-- Restrict a genuine tangent section to the patch ring with coefficients
on the image of the original curve. -/
def tangentFunctional (δ : tangentSheaf.val.obj (op V.left)) :
    KaehlerDifferential ℂ (Patch j.succ n a) →ₗ[Patch j.succ n a] CurveRing t V.left where
  toFun α := curveAppHom t V.left (evaluateTangent V.left δ (ordinaryOn n a j V α))
  map_add' α β := by simp only [map_add]
  map_smul' r α := by
    have h : ordinaryOn n a j V (r • α) = patchToSections n a j V r • ordinaryOn n a j V α :=
      sectionLift_smul _ _ _ _ _ _ _ r α
    rw [h, map_smul, smul_eq_mul, map_mul]
    rfl

def tangentAlong (δ : tangentSheaf.val.obj (op V.left)) :
    Derivation ℂ (Patch j.succ n a) (CurveRing t V.left) :=
  KaehlerDifferential.linearMapEquivDerivation ℂ (Patch j.succ n a)
    (tangentFunctional n a j V t δ)

theorem tangentAlong_lift (δ : tangentSheaf.val.obj (op V.left))
    (α : KaehlerDifferential ℂ (Patch j.succ n a)) :
    (tangentAlong n a j V t δ).liftKaehlerDifferential α =
      curveAppHom t V.left (evaluateTangent V.left δ (ordinaryOn n a j V α)) :=
  LinearMap.congr_fun ((KaehlerDifferential.linearMapEquivDerivation ℂ (Patch j.succ n a)).symm_apply_apply
    (tangentFunctional n a j V t δ)) α

/-- Pullback of the sheaf interior is the sheafification of the ordinary
one-form obtained by inserting the same tangent along the curve. -/
theorem pull_contract (δ : tangentSheaf.val.obj (op V.left))
    (ω : ⋀[Patch j.succ n a]^2 (KaehlerDifferential ℂ (Patch j.succ n a))) :
    pullOn t V.left (contract (evaluateTangent V.left δ) (exteriorOn n a j V ω)) =
      toSheaf (Curve t).sheaf (curveCoefficient t) ((curveToSurface t) ⁻¹ᵁ V.left)
        (contractRestrict (tangentAlong n a j V t δ) ω) := by
  have hw : ω ∈ Submodule.span (Patch j.succ n a) (Set.range (exteriorPower.ιMulti (Patch j.succ n a) 2)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,rfl⟩ := hz
    have hm : m = ![m 0,m 1] := by funext i; fin_cases i <;> rfl
    rw [hm, chartExteriorSection_wedge]
    erw [contract_wedge (evaluateTangent V.left δ) (ordinaryOn n a j V (m 0)) (ordinaryOn n a j V (m 1)), contractRestrict_wedge,
      map_sub, map_sub]
    simp only [pull_smul n a j V t, pull_ordinary n a j V t, map_smul, tangentAlong_lift]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx =>
    have hs := IsScalarTower.algebraMap_smul (CurveRing t V.left) r
      (contractRestrict (tangentAlong n a j V t δ) x)
    have ht := (toSheaf (Curve t).sheaf (curveCoefficient t) ((curveToSurface t) ⁻¹ᵁ V.left)).map_smul
      (show SectionRing (Curve t).sheaf _ from algebraMap (Patch j.succ n a) (CurveRing t V.left) r)
      (contractRestrict (tangentAlong n a j V t δ) x)
    rw [LinearMap.map_smulₛₗ, map_smul, pull_smul n a j V t, hx,
      (contractRestrict (tangentAlong n a j V t δ)).map_smul, ← hs]
    exact ht.symm

/-- The one-form of the original surface Čech edge, on its actual curve
intersection and in the same oriented residue used by double contraction. -/
theorem pull_contractedValue (s : Finset Vertex) (hs : s.Nonempty) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hW : V.left ≤ closedOpen s)
    (hU : V.left ≤ cover u) (hV : V.left ≤ cover v) :
    (pullbackForms t).hom.app (op V.left) (contractedValue u v V.left hU hV) =
      toSheaf (Curve t).sheaf (curveCoefficient t) ((curveToSurface t) ⁻¹ᵁ V.left)
        (contractRestrict (tangentAlong n a j V t
          (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW (nativeKodairaSpencerSection s hs u v hu hv)))
          (orientedCubic n a j)) := by
  exact (congrArg (pullOn t V.left) (contractedValue_jacobian n a j V s hs u v hu hv hW hU hV)).trans
    (pull_contract n a j V t _ _)

open CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralNativeKodairaSpencer
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2GeometricIntrinsicNormal
  CycleQ2GeometricSurfaceResidueSections

attribute [local instance] closedComplexAlgebra curveComplexOn curveSectionComplexOn

/-- The actual pullback cocycle on a smaller open of the curve is obtained
by restricting its ordinary Jacobian one-form. -/
theorem pull_contractedValue_subopen (s : Finset Vertex) (hs : s.Nonempty) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hW : V.left ≤ closedOpen s)
    (hU : V.left ≤ cover u) (hV : V.left ≤ cover v)
    (W : (Curve t).Opens) (h : W ≤ (curveToSurface t) ⁻¹ᵁ V.left) :
    CycleQ2FiniteCechOrbitPullback.pullTo (curveToSurface t).base (pullbackForms t) h
      (contractedValue u v V.left hU hV) =
    toSheaf (Curve t).sheaf (curveCoefficient t) W
      (differentialMap (curveRestriction t h) (contractRestrict (tangentAlong n a j V t
        (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW (nativeKodairaSpencerSection s hs u v hu hv)))
        (orientedCubic n a j))) :=
  (congrArg (CycleQ2GeometricSheafLocalIso.res (curveForms t) h)
    (pull_contractedValue n a j V t s hs u v hu hv hW hU hV)).trans
    (toSheaf_restrict (Curve t).sheaf (curveCoefficient t) h _)

/-- The tangent of any Jacobian-coordinate function that comes from a
homogeneous native function is the native Kodaira–Spencer coefficient
pulled back along the original closed immersion. -/
theorem tangentAlong_native (s : Finset Vertex) (hs : s.Nonempty) (u w : Vertex)
    (hu : u ∈ s) (hw : w ∈ s) (hW : V.left ≤ closedOpen s)
    (z : Patch j.succ n a) (b : ClosedRing s)
    (hb : patchToSections n a j V z = Surface.presheaf.map (homOfLE hW).op (nativeSectionsAlgEquiv s hs b)) :
    tangentAlong n a j V t (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW
        (nativeKodairaSpencerSection s hs u w hu hw)) z =
      nativeToCurve t s hs ((curveToSurface t) ⁻¹ᵁ V.left)
        (((Opens.map (curveToSurface t).base).map (homOfLE hW)).le)
        (vertexKodairaSpencer s u w hu hw b) := by
  let κ := vertexKodairaSpencer s u w hu hw
  let δ := nativeKodairaSpencerSection s hs u w hu hw
  let r := Surface.presheaf.map (homOfLE hW).op
  let p := curveAppHom t V.left
  let D := KaehlerDifferential.D ℂ (ClosedRing s)
  have hf : ordinaryOn n a j V (KaehlerDifferential.D ℂ (Patch j.succ n a) z) =
      DifferentialSheaf.val.map (homOfLE hW).op (nativeFormToSheaf s hs (D b)) := by
    refine (chartKaehlerSection_D _ _ _ _ z).trans ?_
    rw [show chartSection (frameChart n a j) V z = _ from hb, nativeFormToSheaf_D]
    exact (universalDifferential Surface.sheaf globalCoefficient).d_map (homOfLE hW).op _
  have he : evaluateTangent V.left (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW δ)
      (DifferentialSheaf.val.map (homOfLE hW).op (nativeFormToSheaf s hs (D b))) =
      r (evaluateTangent (closedOpen s) δ (nativeFormToSheaf s hs (D b))) :=
    localLinearHomEvaluate_restrict Surface.sheaf DifferentialSheaf structureModule (homOfLE hW) δ _
  change p (evaluateTangent V.left (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW δ)
    (ordinaryOn n a j V (KaehlerDifferential.D ℂ (Patch j.succ n a) z))) = _
  have hκ : evaluateTangent (closedOpen s) δ (nativeFormToSheaf s hs (D b)) = nativeSectionsAlgEquiv s hs (κ b) :=
    (nativeTangent_on_form s hs κ (D b)).trans (congrArg (nativeSectionsAlgEquiv s hs)
      (Derivation.liftKaehlerDifferential_comp_D κ b))
  rw [hf, he, hκ, nativeToCurve_apply]
  have hm := (curveToSurface t).map_appLE (V := (curveToSurface t) ⁻¹ᵁ V.left) le_rfl (homOfLE hW).op
  rw [Scheme.Hom.appLE_eq_app] at hm
  exact ConcreteCategory.congr_hom hm (nativeSectionsAlgEquiv s hs (κ b))

attribute [local instance] CycleQ2LiteralAbelJacobiContraction.fixedCommRing
  CycleQ2LiteralAbelJacobiContraction.fixedAlgebra CycleQ2LiteralAbelJacobiContraction.fixedTower
  CycleQ2LiteralThreefoldSurfaceNormal.patchAlgebra CycleQ2LiteralThreefoldSurfaceNormal.patchTower

local instance ambientCurveAlgebra : Algebra (T j.succ) (CurveRing t V.left) :=
  ((patchToCurve n a j V t).comp (toSurface j.succ n a)).toRingHom.toAlgebra
local instance ambientCurveComplexTower : IsScalarTower ℂ (T j.succ) (CurveRing t V.left) :=
  IsScalarTower.of_algHom ((patchToCurve n a j V t).comp (toSurface j.succ n a))
local instance ambientCurvePatchTower : IsScalarTower (T j.succ) (Patch j.succ n a) (CurveRing t V.left) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Signed adjunction for the pulled-back edge on the original curve. -/
theorem signed_pullback
    (s : Finset Vertex) (hs : s.Nonempty) (u w : Vertex) (hu : u ∈ s) (hw : w ∈ s)
    (hW : V.left ≤ closedOpen s) (hU : V.left ≤ cover u) (hV : V.left ≤ cover w)
    (v : Derivation ℂ (T j.succ) (CurveRing t V.left))
    (hv : v (cubicOnT j.succ) = -(patchToCurve n a j V t
      (algebraMap _ (Patch j.succ n a) (tangentL j.succ)))) :
    let x := tangentAlong n a j V t (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW
      (nativeKodairaSpencerSection s hs u w hu hw))
    toSheaf (Curve t).sheaf (curveCoefficient t) ((curveToSurface t) ⁻¹ᵁ V.left)
      (mixed (x.compAlgebraMap (T j.succ)) v (orientedVolume j.succ)) =
        -((pullbackForms t).hom.app (op V.left) (contractedValue u w V.left hU hV)) := by
  intro x
  have he : mixed (x.compAlgebraMap (T j.succ)) v (orientedVolume j.succ) =
      -(contractRestrict x (orientedCubic n a j)) := by
    exact CycleQ2ThreefoldMixedConormal.oriented_double_form n a j x v hv
  rw [he, map_neg, pull_contractedValue n a j V t s hs u w hu hw hW hU hV]

/-- The original signed mixed form on any further curve subopen. Both
ambient vectors are compared on functions before the contraction. -/
theorem signed_pullback_subopen (s : Finset Vertex) (hs : s.Nonempty) (u w : Vertex) (hu : u ∈ s) (hw : w ∈ s)
    (hW : V.left ≤ closedOpen s) (hU : V.left ≤ cover u) (hV : V.left ≤ cover w)
    (v : Derivation ℂ (T j.succ) (CurveRing t V.left))
    (hv : v (cubicOnT j.succ) = -(patchToCurve n a j V t (algebraMap _ (Patch j.succ n a) (tangentL j.succ))))
    (W : (Curve t).Opens) (h : W ≤ (curveToSurface t) ⁻¹ᵁ V.left) :
    let r := curveRestriction t h
    let φ := r.comp ((patchToCurve n a j V t).comp (toSurface j.succ n a))
    letI := φ.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom φ
    let k := (tangentAlong n a j V t (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW
      (nativeKodairaSpencerSection s hs u w hu hw))).compAlgebraMap (T j.succ)
    ∀ (k' v' : Derivation ℂ (T j.succ) (CurveRingOn t W)),
      (∀ z, r (k z) = k' z) → (∀ z, r (v z) = v' z) →
      toSheaf (Curve t).sheaf (curveCoefficient t) W (mixed k' v' (orientedVolume j.succ)) =
        -(CycleQ2FiniteCechOrbitPullback.pullTo (curveToSurface t).base (pullbackForms t) h
          (contractedValue u w V.left hU hV)) := by
  let r := curveRestriction t h
  let φ := r.comp ((patchToCurve n a j V t).comp (toSurface j.succ n a))
  let := φ.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom φ
  let k := (tangentAlong n a j V t (CycleQ2GeometricSheafLocalIso.res tangentAddSheaf hW
    (nativeKodairaSpencerSection s hs u w hu hw))).compAlgebraMap (T j.succ)
  intro _ _ _ k' v' hk hv'
  have hmix := mixed_natural r (fun _ => rfl) k v k' v' hk hv' (orientedVolume j.succ)
  have hres := toSheaf_restrict (Curve t).sheaf (curveCoefficient t) h (mixed k v (orientedVolume j.succ))
  have hsign := signed_pullback n a j V t s hs u w hu hw hW hU hV v hv
  exact (congrArg (toSheaf (Curve t).sheaf (curveCoefficient t) W) hmix.symm).trans (hres.symm.trans
    ((congrArg (CycleQ2GeometricSheafLocalIso.res (curveForms t) h) hsign).trans (map_neg _ _)))

end CycleQ2LiteralThreefoldCubicPullback
end

end

/-!
## Signed cubic adjunction for the actual adapted edge

The native surface splittings define the same derivation as the Jacobian
chart tangent on every fixed threefold function. The genuine moving
velocity differentiates the cubic to its prescribed negative coefficient.
These two identifications give signed adjunction for the actual corrected
edge on the original curve cover.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralThreefoldCurveAdjunction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
  CycleQ2LiteralThreefoldCurveAdaptedValue CycleQ2LiteralThreefoldCubicPullback
  CycleQ2LiteralThreefoldCurveClassRepresentative CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldVertexMotion CycleQ2LiteralThreefoldVertexPointBinding
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralThreefoldSurfaceAdjunction
  CycleQ2LiteralThreefoldMovingVolume CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralMovingResidueAdjunction CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionComplex CycleQ2SeedSectionSheafCurveBinding
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeKodairaSpencerCocycle
  CycleQ2LiteralNativeTangentEvaluation CycleQ2GeometricSurfaceAdjunction
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralThreefoldCurveVertexLifts CycleQ2LiteralThreefoldCurveVertexCochain
  CycleQ2GeometricSchemeDifferentialMap CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent
  CycleQ2ThreefoldMixedCurveForm CycleQ2LiteralThreefoldSurfaceNormal CycleQ2GeometricSectionDifferentials
  CycleQ2GeometricSurfaceJacobianCharts CycleQ2FullSurfaceJacobianCover
  CycleQ2LiteralAbelJacobiContractedCocycle

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower CycleQ2LiteralAbelJacobiContraction.fixedAlgebra
  CycleQ2LiteralAbelJacobiContraction.fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  AffineFrame.surfaceAlgebra AffineFrame.curveAlgebra curveComplexOn curveSectionComplexOn closedComplexAlgebra patchAlgebra patchTower
  CycleQ2LiteralThreefoldCubicPullback.patchCurveAlgebra CycleQ2LiteralThreefoldCubicPullback.patchCurveTower
  CycleQ2LiteralThreefoldCubicPullback.ambientCurveAlgebra CycleQ2LiteralThreefoldCubicPullback.ambientCurveComplexTower
  CycleQ2LiteralThreefoldCubicPullback.ambientCurvePatchTower

section Transport
variable {C : Type} [CommRing C] [Algebra ℂ C] {i : Fin 4}

private abbrev Vel (f : T i →ₐ[ℂ] C) := letI := f.toRingHom.toAlgebra; Derivation ℂ (T i) C

private def move {f g : T i →ₐ[ℂ] C} (h : f = g) (v : Vel f) : Vel g := by
  let vl : T i →ₗ[ℂ] C := by
    letI := f.toRingHom.toAlgebra
    exact v.toLinearMap
  have ho : vl 1 = 0 := by
    letI := f.toRingHom.toAlgebra
    exact v.map_one_eq_zero
  have hl (a b : T i) : vl (a*b) = f a * vl b + f b * vl a := by
    letI := f.toRingHom.toAlgebra
    exact v.leibniz a b
  letI := g.toRingHom.toAlgebra
  refine { toLinearMap := vl, map_one_eq_zero' := ho, leibniz' := ?_ }
  intro a b
  change vl (a*b) = g a * vl b + g b * vl a
  rw [← AlgHom.congr_fun h a, ← AlgHom.congr_fun h b]
  exact hl a b

private theorem move_apply {f g : T i →ₐ[ℂ] C} (h : f = g) (v : Vel f) (r : T i) :
    move h v r = v r := rfl

private def contraction (f : T i →ₐ[ℂ] C) (k v : Vel f) : KaehlerDifferential ℂ C := by
  letI := f.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  exact mixed k v (orientedVolume i)

private theorem contraction_move {f g : T i →ₐ[ℂ] C} (h : f = g) (k v : Vel f) (z : Vel g)
    (hk : ∀ r, k r = z r) : contraction f k v = contraction g z (move h v) := by
  subst g
  letI := f.toRingHom.toAlgebra
  exact congrArg (fun x => contraction f x v) (Derivation.ext hk)
end Transport

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (s : Finset Vertex)
  (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) (n a : SurfacePoly)
  (V : Over (patch n a v.2)) (hs : V.left ≤ closedOpen s)

private abbrev W := (curveToSurface t) ⁻¹ᵁ V.left
private abbrev hW : W t v n a V ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s := (curveToSurface t).preimage_mono hs
private abbrev basePoint := ambientPoint t v (W t v n a V) (withinVertex t s v hv _ (hW t s v n a V hs))
private abbrev patchPoint := (patchToCurve n a v.2 V t).comp (toSurface (chartIndex v) n a)

private theorem sections_eq (r : T (chartIndex v)) : patchToSections n a v.2 V (toSurface (chartIndex v) n a r) =
    Surface.presheaf.map (homOfLE hs).op (nativeSectionsAlgEquiv s ⟨v,hv⟩ (fixedPoint s v hv r)) :=
  CycleQ2LiteralThreefoldJacobianChartMap.surface_sections_equal s ⟨v,hv⟩ v hv n a V.left V.hom.le hs r

private theorem point_eq : basePoint t s v hv n a V hs = patchPoint t v n a V := by
  refine (ambientPoint_eq_native t s ⟨v,hv⟩ v hv _ (hW t s v n a V hs)).symm.trans ?_
  apply AlgHom.ext
  intro r
  let b := nativeSectionsAlgEquiv s ⟨v,hv⟩ (fixedPoint s v hv r)
  have eq := congrArg (curveAppHom t V.left) (sections_eq s v hv n a V hs r)
  have hm := (curveToSurface t).map_appLE (V := W t v n a V) le_rfl (homOfLE hs).op
  rw [Scheme.Hom.appLE_eq_app] at hm
  exact (ConcreteCategory.congr_hom hm b).symm.trans eq.symm

private def nativeVelocity : Vel (basePoint t s v hv n a V hs) :=
  ambientMotion t v (W t v n a V) (withinVertex t s v hv _ (hW t s v n a V hs))
    (normalizedVelocity t (chartIndex v) ht)

private def nativeTangent : Vel (basePoint t s v hv n a V hs) :=
  ksVector t s u v hu hv _ (hW t s v n a V hs)

private def patchTangent : Vel (patchPoint t v n a V) :=
  (tangentAlong n a v.2 V t
    (res tangentAddSheaf hs (nativeKodairaSpencerSection s ⟨v,hv⟩ u v hu hv))).compAlgebraMap
      (T (chartIndex v))

private def patchVelocity : Vel (patchPoint t v n a V) :=
  move (point_eq t s v hv n a V hs) (nativeVelocity t ht s v hv n a V hs)

private theorem tangent_values (r : T (chartIndex v)) :
    nativeTangent t s u v hu hv n a V hs r = patchTangent t s u v hu hv n a V hs r :=
  (ksVector_apply t s u v hu hv _ (hW t s v n a V hs) r).trans
    (tangentAlong_native n a v.2 V t s ⟨v,hv⟩ u v hu hv hs (toSurface (chartIndex v) n a r)
      (fixedPoint s v hv r) (sections_eq s v hv n a V hs r)).symm

private theorem nativePoint_q (r : P) :
    seedSections t v (W t v n a V) (withinVertex t s v hv _ (hW t s v n a V hs))
      (seedChartMap t (chartIndex v) r) = basePoint t s v hv n a V hs (q (chartIndex v) r) := rfl

private theorem patchPoint_q (r : P) :
    patchPoint t v n a V (q (chartIndex v) r) =
      patchToCurve n a v.2 V t (algebraMap P (Patch (chartIndex v) n a) r) := rfl

private theorem point_polynomial (r : P) :
    seedSections t v (W t v n a V) (withinVertex t s v hv _ (hW t s v n a V hs))
      (seedChartMap t (chartIndex v) r) =
      patchToCurve n a v.2 V t (algebraMap P (Patch (chartIndex v) n a) r) :=
  (nativePoint_q t s v hv n a V hs r).trans
    ((AlgHom.congr_fun (point_eq t s v hv n a V hs) (q (chartIndex v) r)).trans
      (patchPoint_q t v n a V r))

private theorem normalized_cubic :
    nativeVelocity t ht s v hv n a V hs (cubicOnT (chartIndex v)) =
      -(seedSections t v (W t v n a V) (withinVertex t s v hv _ (hW t s v n a V hs))
        (seedChartMap t (chartIndex v) (tangentL (chartIndex v)))) :=
  ambientMotion_cubic t v _ (withinVertex t s v hv _ (hW t s v n a V hs))
    (normalizedVelocity t (chartIndex v) ht) (normalizedVelocity_epsilon t (chartIndex v) ht)

private theorem moved_value (r : T (chartIndex v)) :
    patchVelocity t ht s v hv n a V hs r = nativeVelocity t ht s v hv n a V hs r :=
  move_apply (point_eq t s v hv n a V hs) (nativeVelocity t ht s v hv n a V hs) r

private theorem cubic_velocity :
    patchVelocity t ht s v hv n a V hs (cubicOnT (chartIndex v)) =
      -(patchToCurve n a v.2 V t (algebraMap _ (Patch (chartIndex v) n a) (tangentL (chartIndex v)))) :=
  (moved_value t ht s v hv n a V hs (cubicOnT (chartIndex v))).trans
    ((normalized_cubic t ht s v hv n a V hs).trans
      (congrArg Neg.neg (point_polynomial t s v hv n a V hs (tangentL (chartIndex v)))))

private theorem native_contraction :
    adapted t ht s u v hu hv _ (hW t s v n a V hs) =
      contraction (basePoint t s v hv n a V hs) (nativeTangent t s u v hu hv n a V hs)
        (nativeVelocity t ht s v hv n a V hs) := rfl

private theorem contraction_compare :
    contraction (basePoint t s v hv n a V hs) (nativeTangent t s u v hu hv n a V hs)
      (nativeVelocity t ht s v hv n a V hs) =
    contraction (patchPoint t v n a V) (patchTangent t s u v hu hv n a V hs)
      (patchVelocity t ht s v hv n a V hs) :=
  contraction_move (point_eq t s v hv n a V hs) _ _ _ (tangent_values t s u v hu hv n a V hs)

private theorem patch_signed (hU : V.left ≤ cover u) (hV : V.left ≤ cover v) :
    (toSheaf (Curve t).sheaf (curveCoefficient t) (W t v n a V)).toFun
      (contraction (patchPoint t v n a V) (patchTangent t s u v hu hv n a V hs)
        (patchVelocity t ht s v hv n a V hs)) =
      -((pullbackForms t).hom.app (op V.left) (contractedValue u v V.left hU hV)) :=
  signed_pullback n a v.2 V t s ⟨v,hv⟩ u v hu hv hs hU hV
    (patchVelocity t ht s v hv n a V hs) (cubic_velocity t ht s v hv n a V hs)

theorem adapted_on_jacobian (hU : V.left ≤ cover u) (hV : V.left ≤ cover v) :
    (toSheaf (Curve t).sheaf (curveCoefficient t) (W t v n a V)).toFun
      (adapted t ht s u v hu hv _ (hW t s v n a V hs)) =
    -edgeValue (curveForms t) (vertexOpen t) (beta t) u v (W t v n a V)
      ((curveToSurface t).preimage_mono hU) ((curveToSurface t).preimage_mono hV) := by
  refine (congrArg (toSheaf (Curve t).sheaf (curveCoefficient t) (W t v n a V)).toFun
    ((native_contraction t ht s u v hu hv n a V hs).trans
      (contraction_compare t ht s u v hu hv n a V hs))).trans ?_
  refine (patch_signed t ht s u v hu hv n a V hs hU hV).trans ?_
  apply congrArg Neg.neg
  rw [beta_edge t u v V.left hU hV (W t v n a V) le_rfl]
  exact (res_self (curveForms t) (W t v n a V) _).symm

/-- Every curve subopen lying in one of the sixteen Jacobian patches has
the same signed section identity. -/
theorem adapted_below_jacobian (m l : Fin 4) (W : (Curve t).Opens)
    (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s)
    (hJ : W ≤ (curveToSurface t) ⁻¹ᵁ CycleQ2LiteralThreefoldCurveJacobianCover.jacobianOpen v.2 m l) :
    (toSheaf (Curve t).sheaf (curveCoefficient t) W).toFun (adapted t ht s u v hu hv W hW) =
      -edgeValue (curveForms t) (vertexOpen t) (beta t) u v W
        (withinVertex t s u hu W hW) (withinVertex t s v hv W hW) := by
  let n₀ : SurfacePoly := X (variableIndex m)
  let a₀ : SurfacePoly := X (variableIndex l)
  let O := closedOpen s ⊓ patch n₀ a₀ v.2
  have hWO : W ≤ (curveToSurface t) ⁻¹ᵁ O := le_inf hW hJ
  obtain ⟨P,hP,e⟩ := CycleQ2LiteralThreefoldCurveJacobianCover.exists_surface_refinement t O W hWO
  subst W
  let hPs := hP.trans inf_le_left
  let hPj := hP.trans inf_le_right
  have hv' (w : Vertex) (hw : w ∈ s) : P ≤ cover w := hPs.trans (by
    rw [closedOpen_eq]
    exact iInf₂_le w hw)
  exact adapted_on_jacobian t ht s u v hu hv n₀ a₀ (Over.mk (homOfLE hPj)) hPs (hv' u hu) (hv' v hv)

end CycleQ2LiteralThreefoldCurveAdjunction
end

end
