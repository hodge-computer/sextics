import Proposal.GeometricMarkedProjectiveChartPullback
import Proposal.GeometricMarkedProjectiveTest
import Proposal.GeometricNativeRowRealization
import Proposal.GeometricMarkedUpperFamily
import Proposal.GeometricLiteralIncidenceNormalizedSlice

/-! The native projective column on the marked fiber, computed from the
homogeneous coordinates and the original gradient gauges.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open MvPolynomial AlgebraicGeometry
open CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2GenericDoublePoleAtlas (indices)
open CycleQ2MarkedGradientCover (Vertex idx)
open CycleQ2IncidenceChartDerivatives (chartIndex_ne_self)
/-- The marked coefficient map on the raw sextic ring. -/
abbrev incidenceSeed := monicSeedEval.comp rawToMonic

private theorem eval_coefficients {ι : Type} (f : MvPolynomial ι ℂ →+* ℂ) (y : ι → ℂ)
    (hc : ∀ c, f (C c) = c) (hx : ∀ i, f (X i) = y i) :
    f.comp (aeval (R := ℂ) (X : ι → MvPolynomial ι ℂ)).toRingHom = (aeval (R := ℂ) y).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, MvPolynomial.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_apply] using hc c
  · intro i
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] using hx i

/-- Every coefficient of the moving projective column takes its original marked value. -/
theorem marked_coefficients :
    (monicSeedEval.comp rawToMonic).comp coefficients = seedCoefficients.toRingHom :=
  (congrArg (fun g => RingHom.comp g coefficients) monicSeedEval_comp).trans
    (eval_coefficients rawSeedEval _ rawSeedEval_C rawSeedEval_X)

/-- The projective gradient index associated to an original marked pivot. -/
def markedIndex (v : Vertex) : Fin 16 := indices.symm (v.1, v.1.predAbove (idx v))

theorem markedIndex_patch (v : Vertex) :
    markedToProjective ⁻¹ᵁ patch coefficients (markedIndex v) = CycleQ2MarkedGradientCover.patch v := by
  change markedToProjective ⁻¹ᵁ CycleQ2WeightedChartTransition.gradientOpen coefficients
    (indices (markedIndex v)).1 (indices (markedIndex v)).2 = _
  simp only [markedIndex, Equiv.apply_symm_apply]
  exact marked_gradient_preimage _ _ _ (Fin.succAbove_predAbove (chartIndex_ne_self v.1 v.2))

end CycleQ2RelativeColumn
end

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2GeometricHodgeThreefold (coordinateOpen threefold)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceChartDerivatives (chartIndex chartIndex_ne_self)
open CycleQ2GenericDoublePoleAtlas (indices normalIndex)
open CycleQ2MarkedHomogeneousLifts (physical)
open CycleQ2MarkedGradientCover (point idx)
open CycleQ2MarkedGradientCover (Vertex)
open CycleQ2LiteralAmbientCharts (fixedOpen)
open CycleQ2LiteralThreefoldHodgeCech (Threefold realize HodgeSheaf)
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTestEdges
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CycleQ2LiteralThreefoldHodgeCech (RingOn)

/-- The five normalized coordinates pulled through the actual marked chart map. -/
def projectiveCoords (v : Vertex) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients v.1) (W : Threefold.Opens)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) : Fin 5 → RingOn W :=
  fun l => markedToProjective.appLE O W hWO (CycleQ2WeightedChartTransition.evaluate coefficients v.1 O hO (X l))

open CycleQ2LiteralThreefoldHodgeCech (chartAlgebraMap)
open CycleQ2LiteralAbelJacobiContraction (fixedIdeal)
open CycleQ2IncidenceDehomogenizedChart (dehomogenize)
open CycleQ2LiteralAbelJacobiQCoordinates (fixedCoefficient)

private abbrev K := CycleQ2IncidenceTimeCurve.SexticRing
private def rawVar (l : Fin 5) : MvPolynomial (Fin 5) K := @MvPolynomial.X K (Fin 5) AddMonoidAlgebra.commSemiring l
private def complexVar (l : Fin 5) : MvPolynomial (Fin 5) ℂ := @MvPolynomial.X ℂ (Fin 5) Complex.instCommSemiring l

private theorem rawVar_eq (l : Fin 5) :
    @MvPolynomial.X K (Fin 5) (@CommRing.toCommSemiring K AddMonoidAlgebra.commRing) l = rawVar l := rfl

private theorem complexVar_eq (l : Fin 5) :
    complexVar l = @MvPolynomial.X ℂ (Fin 5) Complex.commRing.toCommSemiring l := rfl

private theorem scalar_var (l : Fin 5) : MvPolynomial.map fixedCoefficient (rawVar l) = complexVar l :=
  MvPolynomial.map_X fixedCoefficient l

private theorem variable_homogeneous (l : Fin 5) : (rawVar l).IsWeightedHomogeneous geometricWeight (geometricWeight l) :=
  isWeightedHomogeneous_X K geometricWeight l

private abbrev evalRaw (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (W : Threefold.Opens)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) (p : MvPolynomial (Fin 5) K) : RingOn W :=
  markedToProjective.appLE O W hWO (CycleQ2WeightedChartTransition.evaluate coefficients i O hO p)

private abbrev evalFixed (i : Fin 4) (W : Threefold.Opens) (hw : W ≤ fixedOpen i)
    (p : MvPolynomial (Fin 5) ℂ) : RingOn W :=
  chartAlgebraMap i W hw (Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i p))

private theorem eval_pair (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (W : Threefold.Opens) (hw : W ≤ fixedOpen i)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) (l : Fin 5) :
    evalRaw i O hO W hWO (rawVar l) = evalFixed i W hw (complexVar l) :=
  (marked_polynomial_section i O hO W hw hWO (geometricWeight l) (rawVar l) (variable_homogeneous l)).trans
    (congrArg (evalFixed i W hw) (scalar_var l))

private theorem rawSection_x (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (l : Fin 5) :
    CycleQ2WeightedChartTransition.evaluate coefficients i O hO (X l) =
      CycleQ2WeightedChartTransition.evaluate coefficients i O hO (rawVar l) :=
  congrArg (CycleQ2WeightedChartTransition.evaluate coefficients i O hO) (rawVar_eq l)

private theorem markedDehom_x (i : Fin 4) (l : Fin 5) :
    dehomogenize i (complexVar l) = dehomogenize i (X l) :=
  congrArg (dehomogenize (S := ℂ) i) (complexVar_eq l)

private theorem coord_single (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (W : Threefold.Opens) (hw : W ≤ fixedOpen i)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) (l : Fin 5) :
    markedToProjective.appLE O W hWO (CycleQ2WeightedChartTransition.evaluate coefficients i O hO (X l)) =
      chartAlgebraMap i W hw (Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i (X l))) :=
  (congrArg (markedToProjective.appLE O W hWO) (rawSection_x i O hO l)).trans
    ((eval_pair i O hO W hw hWO l).trans (congrArg (chartAlgebraMap i W hw)
      (congrArg (Ideal.Quotient.mk (fixedIdeal i)) (markedDehom_x i l))))

private theorem coord_physical (v : Vertex) (W : Threefold.Opens) (hv : W ≤ CycleQ2MarkedGradientCover.patch v) (l : Fin 5) :
    chartAlgebraMap v.1 W (hv.trans (CycleQ2MarkedGradientCover.patch_le v))
      (Ideal.Quotient.mk (fixedIdeal v.1) (dehomogenize v.1 (X l))) =
    physical (S := RingOn W) v.1 (point v W hv) (X l) := rfl

theorem pulled_coordinates (v : Vertex) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients v.1) (W : Threefold.Opens)
    (hv : W ≤ CycleQ2MarkedGradientCover.patch v) (hWO : W ≤ markedToProjective ⁻¹ᵁ O) :
    projectiveCoords v O hO W hWO =
      (fun l => physical (S := RingOn W) v.1 (point v W hv) (X l)) :=
  funext fun l => (coord_single v.1 O hO W (hv.trans (CycleQ2MarkedGradientCover.patch_le v)) hWO l).trans
    (coord_physical v W hv l)

@[simp] theorem markedIndex_chart (v : Vertex) :
    CycleQ2GenericDoublePoleAtlas.chartIndex (markedIndex v) = v.1 := by
  simp only [CycleQ2GenericDoublePoleAtlas.chartIndex, markedIndex, Equiv.apply_symm_apply]

@[simp] theorem markedIndex_normal (v : Vertex) : normalIndex (markedIndex v) = idx v := by
  simp only [normalIndex, CycleQ2GenericDoublePoleAtlas.chartIndex, markedIndex, Equiv.apply_symm_apply]
  exact Fin.succAbove_predAbove (chartIndex_ne_self v.1 v.2)

private theorem gradient_chart_value {S : Type} [CommRing S] [Algebra ℂ S]
    (i : Fin 4) (f : CycleQ2LiteralAbelJacobiContraction.T i →ₐ[ℂ] S) (a b : Fin 5) :
    CycleQ2MarkedHomogeneousLifts.residueEdge i f (fun l => Ring.inverse (CycleQ2MarkedHomogeneousLifts.physicalPartial i f l)) a b =
      chartEdge seedCoefficients.toRingHom (fun l => physical i f (X l)) 0 a b := by
  let x := fun l => physical i f (X l)
  have h (l : Fin 5) : inverseNormal seedCoefficients.toRingHom x l =
      Ring.inverse (CycleQ2MarkedHomogeneousLifts.physicalPartial i f l) := by
    unfold inverseNormal
    rw [← pderiv_map, CycleQ2MarkedColumnSpread.seed_equation, CycleQ2MarkedHomogeneousLifts.physical_aeval i f]
  change _ = CycleQ2WeightedCechEdges.OverRing.edgeForm ℂ _ x (inverseNormal seedCoefficients.toRingHom x)
    (aeval x (MvPolynomial.map seedCoefficients.toRingHom (CycleQ2MarkedColumnSpread.upperNumerator 0))) a b
  rw [funext h, CycleQ2MarkedColumnSpread.upper_zero, CycleQ2MarkedColumnSpread.seed_numerator,
    CycleQ2MarkedHomogeneousLifts.physical_aeval i f]
  rfl

theorem projective_value_pullback (u v : Vertex)
    (O : (threefold coefficients).Opens) (hO : O ≤ coordinateOpen coefficients v.1)
    (W : Threefold.Opens) (_hu : W ≤ CycleQ2MarkedGradientCover.patch u)
    (hv : W ≤ CycleQ2MarkedGradientCover.patch v) (hWO : W ≤ markedToProjective ⁻¹ᵁ O) :
    CycleQ2MarkedGradientCover.projectiveValue u v W hv = realize W (chartEdge (B := RingOn W) seedCoefficients.toRingHom
      (projectiveCoords v O hO W hWO) 0 (idx u) (idx v)) :=
  (congrArg (realize W) (gradient_chart_value v.1 (point v W hv) (idx u) (idx v))).trans (congrArg
    (fun z : Fin 5 → RingOn W => realize W (chartEdge seedCoefficients.toRingHom z 0 (idx u) (idx v)))
    (pulled_coordinates v O hO W hv hWO).symm)

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.pulled_coordinates
#print axioms CycleQ2RelativeColumn.projective_value_pullback

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso nativeIso_overBase)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase)
open CycleQ2LiteralAmbientCylinder (fixedIso fixedIso_overComplex)
open CycleQ2LiteralThreefoldHodgeCech (Threefold RingOn realize)
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2GeometricSurfaceExteriorSections
open CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
open CycleQ2GeometricSectionDifferentials CycleQ2GeometricExteriorSheaf CycleQ2ExteriorSectionNaturality
open CycleQ2ChartExteriorBinding CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
abbrev markedBase := CycleQ2LiteralThreefoldHodgeCech.structureMap
private theorem seed_spec : Spec.map (CommRingCat.ofHom incidenceSeed) = CycleQ2LiteralIncidenceTimeCurve.seedSextic := by
  change Spec.map (CommRingCat.ofHom (CycleQ2LiteralIncidenceNormalizedSlice.monicSeedEval.comp _)) = _
  rw [CycleQ2LiteralIncidenceNormalizedSlice.monicSeedEval_comp]
  rw [CycleQ2LiteralIncidenceTimeCurve.seedSextic, CycleQ2IncidenceEtaleParameter.seedPointMorphism,
    CycleQ2IncidenceTimeCurve.parameterToSextics, ← Spec.map_comp]
  rfl

theorem markedToProjective_over : markedToProjective ≫ toBase coefficients =
    markedBase ≫ Spec.map (CommRingCat.ofHom incidenceSeed) := by
  rw [seed_spec]
  unfold markedToProjective
  rw [← nativeIso_overBase]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change fixedIso.inv ≫ pullback.snd _ universalAmbientToBase ≫ universalAmbientToBase = _
  rw [← pullback.condition, ← Category.assoc, ← fixedIso_overComplex]
  simp only [Iso.inv_hom_id_assoc]

private def markedSectionEquiv (W : Threefold.Opens) : Sec markedBase W ≃ₐ[ℂ] RingOn W where
  toRingEquiv := RingEquiv.refl _
  commutes' _ := rfl

theorem native_marked_chart (W : Threefold.Opens) (z : Fin 5 → RingOn W) (i j : Fin 5) :
    nativeTwoRealization markedBase W
      (chartEdge (B := Sec markedBase W) seedCoefficients.toRingHom z 0 i j) =
    realize W (chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 i j) := by
  let e := markedSectionEquiv W
  let x := chartEdge (B := Sec markedBase W) seedCoefficients.toRingHom z 0 i j
  have h := exteriorSectionLift_differentialMap Threefold.sheaf (schemeCoefficient markedBase) _
    (universalDifferential Threefold.sheaf (schemeCoefficient markedBase)) W
    (RingHom.id (Sec markedBase W)) (fun _ => rfl) (RingHom.id (RingOn W))
    (fun _ => rfl) e.toAlgHom (fun _ => rfl) 2 x
  have he : exteriorDifferentialMap e.toAlgHom 2 x =
      chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 i j := by
    rw [← CycleQ2MarkedHomogeneousLifts.map_two]
    exact chartEdge_equiv e seedCoefficients.toRingHom z 0 i j
  exact h.symm.trans (congrArg (realize W) he)
end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.markedToProjective_over
#print axioms CycleQ2RelativeColumn.native_marked_chart

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2MarkedGradientCover (Vertex idx)
open CycleQ2LiteralThreefoldHodgeCech (Threefold RingOn realize HodgeSheaf)
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2FiniteCechDescent CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso
open CycleQ2GenericDoublePoleAtlas (normalIndex)
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 120000

local notation "rawFamily" => CycleQ2GeometricHodgeThreefoldIncidence.sexticEval CycleQ2LiteralIncidenceCylinderMap.universalPoint
abbrev markedNativeOpens := fun i => markedToProjective ⁻¹ᵁ patch rawFamily i
private theorem transport_bound {L : Type} [PartialOrder L] (W U T : L)
    (h : W ≤ T) (e : U = T) : W ≤ U := h.trans e.ge

/-- Containment in a fixed gradient chart as a preimage of its native open. -/
theorem markedSubopen (v : Vertex) (W : Threefold.Opens) (h : W ≤ CycleQ2MarkedGradientCover.patch v) :
    W ≤ markedNativeOpens (markedIndex v) :=
  transport_bound W (markedNativeOpens (markedIndex v)) (CycleQ2MarkedGradientCover.patch v) h (markedIndex_patch v)

private abbrev spanOpen (u v : Vertex) := nativePairOpen rawFamily (markedIndex u) (markedIndex v)
private theorem firstFrame (u v : Vertex) : spanOpen u v ≤ coordinateOpen rawFamily u.1 :=
  nativePair_frame rawFamily (markedIndex u) (markedIndex v) 0 u.1 (markedIndex_chart u)
private theorem lastFrame (u v : Vertex) : spanOpen u v ≤ coordinateOpen rawFamily v.1 :=
  nativePair_frame rawFamily (markedIndex u) (markedIndex v) 1 v.1 (markedIndex_chart v)
private theorem inPreimage (u v : Vertex) (W : Threefold.Opens) (hu : W ≤ CycleQ2MarkedGradientCover.patch u)
    (hv : W ≤ CycleQ2MarkedGradientCover.patch v) : W ≤ markedToProjective ⁻¹ᵁ spanOpen u v :=
  nativePairOnCharts rawFamily markedToProjective (markedIndex u) (markedIndex v) W
    (CycleQ2MarkedGradientCover.patch u) (CycleQ2MarkedGradientCover.patch v)
    (markedIndex_patch u) (markedIndex_patch v) hu hv

abbrev markedNativeRow : cechObj markedBase markedNativeOpens 2 1 := fiberRow rawFamily incidenceSeed markedBase markedToProjective markedToProjective_over 0
abbrev markedNativeEdges : One (nativeForms markedBase) markedNativeOpens := realizedRow markedBase markedNativeOpens 2 (nativeForms markedBase) (nativeTwoRealization markedBase) markedNativeRow

private theorem chart_congr {T : Type} [CommRing T] [Algebra ℂ T]
    (p q : CycleQ2GenericSexticGradient.CoeffRing →+* ℂ) (e : p = q) (z : Fin 5 → T)
    (i j i' j' : Fin 5) (ei : i = i') (ej : j = j') :
    chartEdge p z 0 i j = chartEdge q z 0 i' j' := by
  subst q i' j'
  rfl

private theorem projectiveCoords_apply (v : Vertex) (O : (CycleQ2GeometricHodgeThreefold.threefold coefficients).Opens)
    (hb : O ≤ coordinateOpen coefficients v.1) (W : Threefold.Opens) (hW : W ≤ markedToProjective ⁻¹ᵁ O) (l : Fin 5) :
    projectiveCoords v O hb W hW l = markedToProjective.appLE O W hW
      (CycleQ2WeightedChartTransition.evaluate coefficients v.1 O hb (MvPolynomial.X l)) := rfl

private theorem eval_raw_source (i : Fin 4) (O : (CycleQ2GeometricHodgeThreefold.threefold rawFamily).Opens)
    (h : O ≤ coordinateOpen rawFamily i) (l : Fin 5) :
    CycleQ2WeightedChartTransition.evaluate rawFamily i O h
      (@MvPolynomial.X CycleQ2IncidenceTimeCurve.SexticRing (Fin 5)
        (@CommRing.toCommSemiring _ AddMonoidAlgebra.commRing) l) =
    CycleQ2WeightedChartTransition.evaluate coefficients i O h (MvPolynomial.X l) := by
  rfl
private theorem mapped_marked (v : Vertex) (O : (CycleQ2GeometricHodgeThreefold.threefold rawFamily).Opens)
    (hb : O ≤ coordinateOpen rawFamily v.1) (W : Threefold.Opens) (hW : W ≤ markedToProjective ⁻¹ᵁ O) :
    mappedCoords rawFamily markedToProjective v.1 O hb W hW = projectiveCoords v O hb W hW := by
  funext l
  exact (mappedCoords_apply rawFamily markedToProjective v.1 O hb W hW l).trans
    ((congrArg (markedToProjective.appLE O W hW) (eval_raw_source v.1 O hb l)).trans
      (projectiveCoords_apply v O hb W hW l).symm)

private abbrev markedRawEdge (u v b : Vertex) (hb : spanOpen u v ≤ coordinateOpen rawFamily b.1)
    (W : Threefold.Opens) (hu : W ≤ CycleQ2MarkedGradientCover.patch u) (hv : W ≤ CycleQ2MarkedGradientCover.patch v) :=
  fiberEdgeOnChartCoords rawFamily incidenceSeed markedBase markedToProjective markedToProjective_over
    0 (markedIndex u) (markedIndex v) b.1 hb W (CycleQ2MarkedGradientCover.patch u) (CycleQ2MarkedGradientCover.patch v)
    (markedIndex_patch u) (markedIndex_patch v) hu hv
    (projectiveCoords b (spanOpen u v) hb W (inPreimage u v W hu hv))
    (mapped_marked b (spanOpen u v) hb W (inPreimage u v W hu hv))

private theorem markedEdgeRealized (u v : Vertex) (W : Threefold.Opens) (z : Fin 5 → RingOn W) :
    nativeTwoRealization markedBase W (chartEdge (B := Sec markedBase W) (incidenceSeed.comp rawFamily)
      z 0 (normalIndex (markedIndex u)) (normalIndex (markedIndex v))) =
    realize W (chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 (idx u) (idx v)) :=
  (congrArg (nativeTwoRealization markedBase W) (chart_congr (T := Sec markedBase W) _ _ marked_coefficients z
    _ _ _ _ (markedIndex_normal u) (markedIndex_normal v))).trans (native_marked_chart W z (idx u) (idx v))

private abbrev nativeEdgeValue (u v b : Vertex) (hb : spanOpen u v ≤ coordinateOpen rawFamily b.1)
    (W : Threefold.Opens) (hu : W ≤ CycleQ2MarkedGradientCover.patch u) (hv : W ≤ CycleQ2MarkedGradientCover.patch v) :=
  (markedRawEdge u v b hb W hu hv).trans (markedEdgeRealized u v W
    (projectiveCoords b (spanOpen u v) hb W (inPreimage u v W hu hv)))

private theorem realize_reversed {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (L : A →+ B) {x y : A} {p n : B} (hp : p = L x) (hn : n = L y) (h : y = -x) :
    -p = n := by rw [hp, hn, h, map_neg]

private theorem projectiveOne_from_values (u v : Vertex)
    (y : HodgeSheaf.obj.obj (Opposite.op (pairOpenOn CycleQ2MarkedGradientCover.patch u v)))
    (h : -CycleQ2MarkedGradientCover.projectiveValue v u (pairOpenOn CycleQ2MarkedGradientCover.patch u v) inf_le_left = y)
    (k : CycleQ2MarkedGradientCover.projectiveValue u v (pairOpenOn CycleQ2MarkedGradientCover.patch u v) inf_le_right = y) :
    CycleQ2MarkedGradientCover.projectiveOne u v = y := by
  unfold CycleQ2MarkedGradientCover.projectiveOne CycleQ2MarkedGradientCover.orderedValue
  split <;> assumption

private theorem chart_reverse (W : Threefold.Opens) (z : Fin 5 → RingOn W) (u v : Vertex) :
    chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 (idx u) (idx v) =
      -chartEdge seedCoefficients.toRingHom z 0 (idx v) (idx u) :=
  CycleQ2WeightedCechEdges.OverRing.edgeForm_swap ℂ _ _ _ _ _ _

/-- On each ordered overlap, the original projective gauge is the native fiber column. -/
abbrev fixed_projective_column (u v : Vertex) :=
  let W := pairOpenOn CycleQ2MarkedGradientCover.patch u v
  projectiveOne_from_values u v _
    (realize_reversed (realize W)
      (projective_value_pullback v u _ (firstFrame u v) W inf_le_right inf_le_left (inPreimage u v W inf_le_left inf_le_right))
      (nativeEdgeValue u v u (firstFrame u v) W inf_le_left inf_le_right)
      (chart_reverse W (projectiveCoords u _ (firstFrame u v) W (inPreimage u v W inf_le_left inf_le_right)) u v))
    ((projective_value_pullback u v _ (lastFrame u v) W inf_le_left inf_le_right (inPreimage u v W inf_le_left inf_le_right)).trans
      (nativeEdgeValue u v v (lastFrame u v) W inf_le_left inf_le_right).symm)

/-- The projective one-cochain equals the original column refined to the marked gradient opens. -/
abbrev fixed_projective_cochain :=
  funext fun u => funext fun v => fixed_projective_column u v
end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.fixed_projective_column

#print axioms CycleQ2RelativeColumn.fixed_projective_cochain
