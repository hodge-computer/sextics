import Proposal.GeometricRelativeColumn

/-! The normalized native residue coordinates on the original marked pivot cover.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open CycleQ2LiteralAmbientCylinder (fixedIso nativeToIncidence nativeToUniversal)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso nativeOpen nativeIso_preimage)
open CycleQ2LiteralIncidenceCylinderMap (universalPoint universalAmbientToBase)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2LiteralAmbientCharts (fixedOpen)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem universal_preimage (i : Fin 4) :
    (CycleQ2ThreefoldCoefficientMap.morphism CycleQ2LiteralAmbientCylinder.sexticEval
      universalPoint CycleQ2LiteralAmbientCylinder.point
      CycleQ2LiteralAmbientCylinder.sexticEquation_map) ⁻¹ᵁ nativeOpen universalPoint i =
      nativeOpen CycleQ2LiteralAmbientCylinder.point i := by
  rw [CycleQ2ThreefoldCoefficientMap.morphism, nativeOpen, Proj.map_preimage_basicOpen]
  apply congrArg (Proj.basicOpen _)
  change Ideal.Quotient.mk _ (MvPolynomial.map _ (X i.castSucc)) = _
  rw [MvPolynomial.map_X]

private theorem incidence_preimage (i : Fin 4) :
    nativeToIncidence.hom ⁻¹ᵁ fixedOpen i = nativeOpen CycleQ2LiteralAmbientCylinder.point i := by
  rw [fixedOpen, ← Scheme.Hom.comp_preimage, CycleQ2LiteralAmbientCylinder.nativeToIncidence_snd]
  change Proj.map _ _ ⁻¹ᵁ Proj.basicOpen _ _ = _
  rw [Proj.map_preimage_basicOpen]
  apply congrArg (Proj.basicOpen _)
  change Ideal.Quotient.mk _ (MvPolynomial.map _ (X i.castSucc)) = _
  rw [MvPolynomial.map_X]

private theorem cancel_iso_preimage {X Y : Scheme} (e : X ≅ Y) (U V : Y.Opens)
    (h : e.hom ⁻¹ᵁ U = e.hom ⁻¹ᵁ V) : U = V := by
  simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using
    congrArg (fun W => e.inv ⁻¹ᵁ W) h

/-- The specialization used in the marked trace pulls every projective
weight-one chart back to the corresponding original incidence chart. -/
theorem marked_chart_preimage (i : Fin 4) :
    markedToProjective ⁻¹ᵁ coordinateOpen coefficients i = fixedOpen i := by
  have e := nativeIso_preimage universalPoint i
  change _ ⁻¹ᵁ nativeOpen universalPoint i = coordinateOpen coefficients i at e
  have h : nativeToIncidence.hom ⁻¹ᵁ (markedToProjective ⁻¹ᵁ coordinateOpen coefficients i) =
      nativeToIncidence.hom ⁻¹ᵁ fixedOpen i := by
    rw [incidence_preimage, ← e, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    unfold markedToProjective fixedIso
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id, CycleQ2LiteralAmbientCylinder.nativeToUniversal_snd]
    exact universal_preimage i
  exact cancel_iso_preimage nativeToIncidence _ _ h

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.marked_chart_preimage

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open CycleQ2LiteralAmbientCylinder (fixedIso nativeToIncidence nativeToUniversal)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso)
open CycleQ2LiteralIncidenceCylinderMap (universalPoint universalAmbientToBase)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedChart chartInclusion)
open CycleQ2HodgeEuler (chart chartMap dehom)
open CycleQ2HodgeEulerChartBinding (affineChart)
open CycleQ2LiteralAbelJacobiContraction (T)
open CycleQ2LiteralAbelJacobiQChartSource (sexticInclusion coefficient_inclusion)
open CycleQ2LiteralAbelJacobiQChartTarget (nativeChartInclusion nativeChartInclusion_toIncidence)
open CycleQ2LiteralAbelJacobiQCoordinates (universalToT nativeToT fixedCoefficient)
open CycleQ2NativeSexticChartComparison (toAffine toAffine_inclusion toAffine_fraction)
open CycleQ2LiteralAbelJacobiQCoordinates (sexticFraction coefficientChart_fraction nativeToT_fraction)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceDehomogenizedChart (dehomogenize)
open CycleQ2LiteralAbelJacobiContraction (fixedIdeal)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The map of affine coordinate rings induced by the marked specialization. -/
def markedChartMap (i : Fin 4) : chart coefficients i →+* T i :=
  (Spec.preimage ((fixedChart i).hom ≫
    markedToProjective.resLE _ _ (marked_chart_preimage i).ge ≫ (affineChart coefficients i).hom)).hom

private theorem markedChartMap_inclusion (i : Fin 4) :
    Spec.map (CommRingCat.ofHom (markedChartMap i)) ≫ (affineChart coefficients i).inv ≫
      (coordinateOpen coefficients i).ι = chartInclusion i ≫ markedToProjective := by
  unfold markedChartMap
  rw [show ∀ {R S : CommRingCat} (φ : R ⟶ S), CommRingCat.ofHom φ.hom = φ from fun _ => rfl,
    Spec.map_preimage]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, chartInclusion]

private theorem marked_over_native (i : Fin 4) :
    chartInclusion i ≫ markedToProjective ≫ (nativeIso universalPoint).hom =
      Spec.map (CommRingCat.ofHom (universalToT i)) ≫ sexticInclusion universalPoint i := by
  rw [← nativeChartInclusion_toIncidence]
  unfold markedToProjective fixedIso
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Category.comp_id, CycleQ2LiteralAmbientCylinder.nativeToUniversal_snd]
  change (Spec.map (CommRingCat.ofHom (nativeToT i)) ≫ sexticInclusion _ i) ≫ _ = _
  rw [Category.assoc, coefficient_inclusion, ← Spec.map_comp_assoc]
  rfl

private theorem markedChartMap_comp (i : Fin 4) :
    (markedChartMap i).comp (toAffine universalPoint i) = universalToT i := by
  have h := congrArg (fun f => f ≫ (nativeIso universalPoint).hom) (markedChartMap_inclusion i)
  simp only [Category.assoc, toAffine_inclusion, marked_over_native] at h
  let j := sexticInclusion universalPoint i
  have : Mono j := by dsimp [j, sexticInclusion]; infer_instance
  have e := (cancel_mono j).mp (show
    (Spec.map (CommRingCat.ofHom (markedChartMap i)) ≫ Spec.map (CommRingCat.ofHom (toAffine universalPoint i))) ≫ j =
      Spec.map (CommRingCat.ofHom (universalToT i)) ≫ j from (Category.assoc _ _ _).trans h)
  rw [← Spec.map_comp] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

/-- Every homogeneous numerator pulls back to its specialized, shifted affine polynomial. -/
theorem markedChartMap_homogeneous (i : Fin 4) (n : ℕ)
    (p : MvPolynomial (Fin 5) CycleQ2IncidenceTimeCurve.SexticRing)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    markedChartMap i (chartMap coefficients i (dehom i p)) =
      Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i (MvPolynomial.map fixedCoefficient p)) := by
  have h := RingHom.congr_fun (markedChartMap_comp i) (sexticFraction universalPoint i n p hp)
  simpa only [RingHom.comp_apply,toAffine_fraction,universalToT,coefficientChart_fraction,
    nativeToT_fraction] using h

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.markedChartMap_homogeneous

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open CycleQ2LiteralIncidenceCylinderMap (universalPoint)
open CycleQ2GeometricHodgeThreefold (equation equation_homogeneous coordinateOpen)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedChart chartInclusion)
open CycleQ2HodgeEuler (chart chartMap dehom F conePartial partial_succAbove)
open CycleQ2LiteralAbelJacobiContraction (T fixedIdeal)
open CycleQ2LiteralAbelJacobiQCoordinates (fixedCoefficient fixedCoefficient_equation)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceDehomogenizedChart (dehomogenize)
open CycleQ2IncidenceChartDerivatives (chartIndex)
open CycleQ2MarkedGradientCover (den)
open CycleQ2MarkedPivotAlgebra (derivative_dehomogenize)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem geomWeight_le_six (j : Fin 5) : geometricWeight j ≤ 6 := by
  fin_cases j <;> decide

/-- The native partial used as a denominator on a projective gradient chart
specializes to the original marked pivot, including the shifted weight-two coordinate. -/
theorem markedChartMap_normal (i : Fin 4) (a : Option (Fin 3)) :
    markedChartMap i (conePartial coefficients i (chartIndex i a)) = den i a := by
  let j := chartIndex i a
  let p := equation coefficients
  let n := 6 - geometricWeight j
  have hp : (pderiv j p).IsWeightedHomogeneous geometricWeight n :=
    (equation_homogeneous coefficients).pderiv (Nat.sub_add_cancel (geomWeight_le_six j))
  have hs : MvPolynomial.map fixedCoefficient p =
      CycleQ2GeometricIncidenceProj.pointEquationF CycleQ2LiteralAmbientCylinder.point :=
    (congrArg (MvPolynomial.map fixedCoefficient)
      (CycleQ2GeometricHodgeThreefoldIncidence.equation_eq universalPoint)).trans fixedCoefficient_equation
  have hd : MvPolynomial.map fixedCoefficient (pderiv j p) =
      pderiv j (CycleQ2GeometricIncidenceProj.pointEquationF CycleQ2LiteralAmbientCylinder.point) :=
    pderiv_map.symm.trans (congrArg (pderiv j) hs)
  exact (markedChartMap_homogeneous i n (pderiv j p) hp).trans
    (congrArg (Ideal.Quotient.mk (fixedIdeal i)) ((congrArg (dehomogenize i) hd).trans
      (derivative_dehomogenize i a _).symm))

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.markedChartMap_normal

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2LiteralAmbientCharts (fixedOpen fixedChart chartInclusion)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2HodgeEulerChartBinding (affineChart chartEquiv)
open CycleQ2HodgeEuler (chart chartMap dehom F partial_succAbove)
open CycleQ2WeightedChartTransition (gradientOpen gradientOpen_le onChart affine_chart_basicOpen)
open CycleQ2IncidenceChartDerivatives (chartIndex)
open CycleQ2MarkedGradientCover (den)
open CycleQ2LiteralThreefoldHodgeCech (chartAlgebraMap)
open CycleQ2GeometricAffineChartSections (chartSection)
open CycleQ2LiteralAbelJacobiContraction (fixedIdeal)
open CycleQ2LiteralAbelJacobiQCoordinates (fixedCoefficient)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceDehomogenizedChart (dehomogenize)
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem preimage_square {X Y P Q : Scheme} (j : X ⟶ Y) (f : Y ⟶ P)
    (h : X ⟶ Q) (g : Q ⟶ P) (sq : h ≫ g = j ≫ f) (O : P.Opens) (V : Q.Opens)
    (hv : g ⁻¹ᵁ O = V) : j ⁻¹ᵁ (f ⁻¹ᵁ O) = h ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, ← sq, Scheme.Hom.comp_preimage, hv]

private theorem preimage_principal {A D : Type} [CommRing A] [CommRing D] {P Y : Scheme}
    (j : Spec (CommRingCat.of D) ⟶ P) [IsOpenImmersion j] (f : P ⟶ Y)
    (g : Spec (CommRingCat.of A) ⟶ Y) (m : A →+* D) (O : Y.Opens) (d : A) (b : D)
    (sq : Spec.map (CommRingCat.ofHom m) ≫ g = j ≫ f)
    (hg : g ⁻¹ᵁ O = PrimeSpectrum.basicOpen d) (hu : f ⁻¹ᵁ O ≤ j.opensRange) (hb : m d = b) :
    f ⁻¹ᵁ O = j ''ᵁ PrimeSpectrum.basicOpen b := by
  have e := preimage_square j f (Spec.map (CommRingCat.ofHom m)) g sq O _ hg
  have he : j ⁻¹ᵁ (f ⁻¹ᵁ O) = PrimeSpectrum.basicOpen b := e.trans
    ((SpecMap_preimage_basicOpen (CommRingCat.ofHom m) d).trans (congrArg PrimeSpectrum.basicOpen hb))
  exact ((Scheme.Hom.image_preimage_eq_opensRange_inf j _).trans (inf_eq_right.mpr hu)).symm.trans
    (congrArg (fun W => j ''ᵁ W) he)

private theorem normalized_pivot (i k : Fin 4) (a : Option (Fin 3)) (hk : i.castSucc.succAbove k = chartIndex i a) :
    markedChartMap i (chartMap coefficients i (pderiv k (F coefficients i))) = den i a :=
  (congrArg (markedChartMap i) (partial_succAbove coefficients i k).symm).trans
    ((congrArg (fun m => markedChartMap i (CycleQ2HodgeEuler.conePartial coefficients i m)) hk).trans
      (markedChartMap_normal i a))

private theorem markedRange (i : Fin 4) : (chartInclusion i).opensRange = fixedOpen i :=
  (Scheme.Hom.opensRange_comp_of_isIso (fixedChart i).hom (fixedOpen i).ι).trans (Scheme.Opens.opensRange_ι _)

private theorem gradient_le_range (i k : Fin 4) :
    markedToProjective ⁻¹ᵁ gradientOpen coefficients i k ≤ (chartInclusion i).opensRange :=
  (markedToProjective.preimage_mono (gradientOpen_le coefficients i k)).trans
    ((marked_chart_preimage i).trans (markedRange i).symm).le

theorem marked_gradient_preimage (i k : Fin 4) (a : Option (Fin 3))
    (hk : i.castSucc.succAbove k = chartIndex i a) :
    markedToProjective ⁻¹ᵁ gradientOpen coefficients i k = CycleQ2MarkedGradientCover.patch (i,a) :=
  @preimage_principal (chart coefficients i) (CycleQ2LiteralAbelJacobiContraction.T i) _ _
    CycleQ2LiteralThreefoldHodgeCech.Threefold (CycleQ2GeometricHodgeThreefold.threefold coefficients)
    (chartInclusion i) (inferInstance : IsOpenImmersion (chartInclusion i)) markedToProjective
    ((affineChart coefficients i).inv ≫ (coordinateOpen coefficients i).ι) (markedChartMap i)
    (gradientOpen coefficients i k) (chartMap coefficients i (pderiv k (F coefficients i))) (den i a)
    (markedChartMap_inclusion i)
    (affine_chart_basicOpen coefficients i (chartMap coefficients i (pderiv k (F coefficients i))))
    (gradient_le_range i k) (normalized_pivot i k a hk)

/-- Pullback of every homogeneous chart value along the marked projection,
on arbitrary compatible subopens of the two charts. -/
theorem marked_polynomial_section (i : Fin 4)
    (O : (CycleQ2GeometricHodgeThreefold.threefold coefficients).Opens) (hO : O ≤ coordinateOpen coefficients i)
    (W : CycleQ2LiteralThreefoldHodgeCech.Threefold.Opens) (hW : W ≤ fixedOpen i)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) (n : ℕ)
    (p : MvPolynomial (Fin 5) CycleQ2IncidenceTimeCurve.SexticRing)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    markedToProjective.appLE O W hWO (CycleQ2WeightedChartTransition.evaluate coefficients i O hO p) =
      chartAlgebraMap i W hW (Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i (MvPolynomial.map fixedCoefficient p))) := by
  let a := chartMap coefficients i (dehom i p)
  have h := CycleQ2ChartSectionPullback.chartSection_pullback markedToProjective (affineChart coefficients i)
    (fixedChart i).symm (markedChartMap i) (marked_chart_preimage i).ge
    ((Category.assoc (fixedChart i).hom (fixedOpen i).ι markedToProjective).symm.trans
      (markedChartMap_inclusion i).symm) O hO W hW hWO a
  rw [show markedChartMap i a = _ from markedChartMap_homogeneous i n p hp] at h
  refine (congrArg (markedToProjective.appLE O W hWO) ?_).trans h
  have he := CycleQ2HodgeCubicSectionComparison.affineChartSection coefficients i O hO
    ((chartEquiv coefficients i).symm a)
  rw [AlgEquiv.apply_symm_apply] at he
  exact he.symm

end CycleQ2RelativeColumn

#print axioms CycleQ2RelativeColumn.marked_gradient_preimage
#print axioms CycleQ2RelativeColumn.marked_polynomial_section

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2FiniteCechOrbitPullback CycleQ2FiniteCechHOne CycleQ2FiniteInjectiveCech
  CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech
local instance (Z : Scheme.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

private abbrev movedCover := cover (toThreefold V t).base CycleQ2MarkedGradientCover.patch
abbrev markedSeedCover := cover (seedToTime t V hV).base (movedCover t V)

private abbrev movedEdges := pullOne (toThreefold V t).base (qAdd V t) _
  CycleQ2MarkedColumnSpread.markedCochain
abbrev markedSeedEdges := pullOne (seedToTime t V hV).base (evaluationAdd t ht V hV) _
  (movedEdges t V)

open CycleQ2FiniteCechDescent

/-- There is no primitive for the tangent-contracted edge row on the marked seed curve. -/
theorem markedSeed_no_primitive
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ¬ ∃ p : CycleQ2FiniteCechDescent.Zero (curveForms t) (markedSeedCover t V hV),
      ∀ i j W hi hj, res (curveForms t) hj (p j) - res (curveForms t) hi (p i) =
        edgeValue (curveForms t) (markedSeedCover t V hV) (markedSeedEdges t ht V hV) i j W hi hj := by
  rintro ⟨p, hp⟩
  have hn := (CycleQ2MarkedColumnSpread.marked_trace t ht V hV hreg).2
  change differentialTrace t hreg
    (pullH _ (evaluationAdd t ht V hV) 1 (pullH _ (qAdd V t) 1
      (cechOneClass CycleQ2MarkedGradientCover.patch CycleQ2MarkedGradientCover.cover
        CycleQ2MarkedColumnSpread.markedCochain CycleQ2MarkedColumnSpread.marked_closed))) ≠ 0 at hn
  rw [pullH_cech, pullH_cech] at hn
  exact hn ((congrArg (differentialTrace t hreg)
    (cechOneClass_eq_zero_of_primitive _ _ _ _ p hp)).trans (map_zero _))

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.markedSeed_no_primitive
