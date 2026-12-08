import Proposal.GeometricMarkedProjectiveInclusion
import Proposal.GeometricHodgeAffineChartSections
import Proposal.GeometricHodgeThreefoldIncidence
import Proposal.GeometricLiteralAbelJacobiQChartTarget
import Proposal.GeometricLiteralAbelJacobiQCoordinates
import Proposal.GeometricMarkedGradientOpens
import Proposal.GeometricWeightedChartTransition

/-! The normalized native residue coordinates on the original marked pivot cover.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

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

private def onAffineCharts {X Y : Scheme} {A B : Type} [CommRing A] [CommRing B]
    {U : X.Opens} {V : Y.Opens} (f : X ⟶ Y) (e : Spec (CommRingCat.of A) ≅ U.toScheme)
    (e' : V.toScheme ≅ Spec (CommRingCat.of B)) (h : f ⁻¹ᵁ V = U) : B →+* A :=
  (Spec.preimage (e.hom ≫ f.resLE V U h.ge ≫ e'.hom)).hom

private theorem onAffineCharts_inclusion {X Y : Scheme} {A B : Type} [CommRing A] [CommRing B]
    {U : X.Opens} {V : Y.Opens} (f : X ⟶ Y) (e : Spec (CommRingCat.of A) ≅ U.toScheme)
    (e' : V.toScheme ≅ Spec (CommRingCat.of B)) (h : f ⁻¹ᵁ V = U) :
    Spec.map (CommRingCat.ofHom (onAffineCharts f e e' h)) ≫ e'.inv ≫ V.ι = (e.hom ≫ U.ι) ≫ f := by
  unfold onAffineCharts
  rw [show ∀ {R S : CommRingCat} (φ : R ⟶ S), CommRingCat.ofHom φ.hom = φ from fun _ => rfl,
    Spec.map_preimage]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]

/-- The map of affine coordinate rings induced by the marked specialization. -/
def markedChartMap (i : Fin 4) : chart coefficients i →+* T i :=
  @onAffineCharts CycleQ2LiteralThreefoldHodgeCech.Threefold (CycleQ2GeometricHodgeThreefold.threefold coefficients)
    (T i) (chart coefficients i) _ _ (fixedOpen i) (coordinateOpen coefficients i)
    markedToProjective (fixedChart i) (affineChart coefficients i) (marked_chart_preimage i)

private theorem markedChartMap_inclusion (i : Fin 4) :
    Spec.map (CommRingCat.ofHom (markedChartMap i)) ≫ (affineChart coefficients i).inv ≫
      (coordinateOpen coefficients i).ι = chartInclusion i ≫ markedToProjective :=
  @onAffineCharts_inclusion CycleQ2LiteralThreefoldHodgeCech.Threefold (CycleQ2GeometricHodgeThreefold.threefold coefficients)
    (T i) (chart coefficients i) _ _ (fixedOpen i) (coordinateOpen coefficients i)
    markedToProjective (fixedChart i) (affineChart coefficients i) (marked_chart_preimage i)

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
    (hg : g ⁻¹ᵁ O = PrimeSpectrum.basicOpen d) (U : P.Opens) (V : Y.Opens)
    (hr : j.opensRange = U) (hv : f ⁻¹ᵁ V = U) (hO : O ≤ V) (hb : m d = b) :
    f ⁻¹ᵁ O = j ''ᵁ PrimeSpectrum.basicOpen b := by
  have hu : f ⁻¹ᵁ O ≤ j.opensRange := (f.preimage_mono hO).trans (hv.trans hr.symm).le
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
    (fixedOpen i) (coordinateOpen coefficients i) (markedRange i) (marked_chart_preimage i)
    (gradientOpen_le coefficients i k) (normalized_pivot i k a hk)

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
