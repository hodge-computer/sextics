import Proposal.QcrGysinBTRegularNumeratorSeal

/-!
# Gluing the regular numerator and its finite-trace identity

The chart determinant numerators have the prescribed split values, so they agree
on overlaps and glue over the regular Laurent coefficient ring. Their top monic
coefficient therefore recovers the finite curve trace.
-/

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTMonicCover QcrGysinBTRegularNumerator
open QcrGysinBTRegularNumeratorClose QcrGysinClassClosing QcrGysinBTFourNormal
open QcrGysinBTFourNormalClose QcrGysinBTFiberGeometry QcrGysinBTCoherentGysin
open QcrGysinBTCoherentGysinClose
open QcrGysinBTRegularNumeratorSeal

namespace QcrGysinBTRegularNumeratorEnd

private def overlapEquiv : curveOverlapRing ≃+* Sec curveToK (curveOpen0 ⊓ curveOpen1) :=
  @AlgEquiv.toRingEquiv GenericField curveOverlapRing
    (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _ curveOverlapSecEquiv

theorem chartCurvePoint_restriction (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    (chartCurvePoint a p hp hd).comp (chartCurveRestriction a) =
      ((splitPointEmbedding p hp).restrictScalars GenericField).comp
        (curveTraceDataOfPrime (splitPointPrime p hp).1
          ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)).generic := by
  have h : (chartCurvePoint a p hp hd).toRingHom.comp (chartCurveOverlapMap a) =
      (((splitPointEmbedding p hp).restrictScalars GenericField).comp
        (curveTraceDataOfPrime (splitPointPrime p hp).1
          ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)).generic).toRingHom.comp
        overlapEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (R := curveAffineRing0) (S := curveOverlapRing)
      (Submonoid.powers curveAffineCoordinate0)
    apply RingHom.ext
    intro z
    change chartCurvePoint a p hp hd (chartCurveOverlapMap a (curveOverlapMap0 z)) =
      componentPointMap _ (splitPointEmbedding p hp) z
    rw [show chartCurveOverlapMap a (curveOverlapMap0 z) = chartCurveAffineMap a z from
      IsLocalization.Away.lift_eq curveAffineCoordinate0
        (chartCurveAffineMap_parameter_isUnit a) z, componentPointMap_splitPointEmbedding]
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change chartPoint a p hd (algebraMap S (SmoothIncidenceRing a)
      (overlapPolynomialMap z)) = _
    exact chartPoint_algebraMap a p hd _
  apply AlgHom.toRingHom_injective
  apply RingHom.ext
  intro z
  have hz := RingHom.congr_fun h (overlapEquiv.symm z)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at hz
  exact hz

theorem chartLocalNumerator_split_value_on_curve (a : SmoothIncidenceChart)
    (p : RegularSplitPoint) (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    principalPointEval _ (regularSplitPointEval p).toRingHom hd (chartLocalNumerator a θ) =
      regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩) := by
  obtain ⟨ω, hω⟩ := deRhamMap_quotient_surjective (K := GenericField)
    (Ideal.span (Set.range (chartNormals a))) 3
    (deRhamMap (chartCurveRestriction a) 3 θ)
  simp only [chartLocalNumerator, LinearMap.comp_apply, chartQuotientNumerator,
    ← hω, matrixNumeratorOnQuotient_map, ambientMatrixNumerator_apply]
  change ((principalPointEval _ (regularSplitPointEval p).toRingHom hd).comp
    (chartMonicLocalizationMap a).toRingHom)
    ((chartMatrix a).det * chartTopCoord a
      (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 ω (normalWedge (chartNormals a)))) = _
  rw [principalPointEval_chartMonicLocalizationMap]
  change chartPoint a p hd ((chartMatrix a).det * chartTopCoord a
    (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 ω (normalWedge (chartNormals a)))) = _
  rw [map_mul,
    ambient_split_wedge (chartKaehlerBasis a) (chartTopCoord a) (chartTopCoord_volume a)
      (chartPoint a p hd) (chartPoint_base a p hd) (chartNormals a)
      (chartPoint_normal_zero a p hp hd), ← mul_assoc, chartPoint_determinantJacobian a p hp hd]
  have hv := congrArg (deRhamMap (chartCurvePoint a p hp hd) 3) hω
  simp only [← LinearMap.comp_apply, ← deRhamMap_comp, chartCurvePoint_restriction] at hv
  exact congrArg (fun η ↦ regularSplitJacobian p * ratFuncTopCoord_split η) hv

/-- Values prescribed on the split grid, including the complement of the curve. -/
def splitNumeratorValue
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) : RegularSplitField := by
  classical
  exact if hp : OnCurve p then
    regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩)
  else 0

theorem chartLocalNumerator_split_value (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    principalPointEval _ (regularSplitPointEval p).toRingHom hd (chartLocalNumerator a θ) =
      splitNumeratorValue θ p :=
  (Classical.em (OnCurve p)).elim
    (fun hp ↦ (chartLocalNumerator_split_value_on_curve a p hp hd θ).trans
      (show splitNumeratorValue θ p =
        regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩) from
          dite_eq_left hp).symm)
    (fun hp ↦ (chartLocalNumerator_split_value_off_curve a θ p hd hp).trans
      (show splitNumeratorValue θ p = 0 from dite_eq_right hp).symm)

private theorem exists_quotientChartPiece (d : quotientChartCover) :
    ∃ f : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField]
        Localization.Away d.1,
      (∀ p hd θ, principalPointEval d.1 (regularSplitPointEval p).toRingHom hd (f θ) =
        splitNumeratorValue θ p) ∧
      (∀ g ∈ overlapCurveIdeal, ∀ θ,
        algebraMap B (Localization.Away d.1) (monicQuotient m_R g) * f θ = 0) := by
  rcases d with ⟨d, (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)⟩
  · refine ⟨chartLocalNumerator a, ?_, fun g hg θ ↦ chartLocalNumerator_annihilated a g hg θ⟩
    exact fun p hd θ ↦ chartLocalNumerator_split_value a θ p hd
  · refine ⟨0, ?_, by simp⟩
    exact fun p hd θ ↦ (map_zero (principalPointEval _ (regularSplitPointEval p).toRingHom hd)).trans
      (show splitNumeratorValue θ p = 0 from
        dite_eq_right (fun hp : OnCurve p ↦ hd (hp g hg))).symm

/-- The local linear numerator on each member of the unit-ideal cover. -/
def quotientChartPiece (d : quotientChartCover) :
    deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField]
      Localization.Away d.1 :=
  Classical.choose (exists_quotientChartPiece d)

theorem quotientChartPiece_split_value (d : quotientChartCover) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p d.1 ≠ 0)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    principalPointEval d.1 (regularSplitPointEval p).toRingHom hd (quotientChartPiece d θ) =
      splitNumeratorValue θ p :=
  (Classical.choose_spec (exists_quotientChartPiece d)).1 p hd θ

private theorem principalPointEval_comp {d e : B} (p : RegularSplitPoint)
    (hd : regularSplitPointEval p d ≠ 0) (he : regularSplitPointEval p e ≠ 0)
    (f : Localization.Away d →+* Localization.Away e)
    (hf : ∀ x, f (algebraMap B (Localization.Away d) x) =
      algebraMap B (Localization.Away e) x) :
    (principalPointEval e (regularSplitPointEval p).toRingHom he).comp f =
      principalPointEval d (regularSplitPointEval p).toRingHom hd :=
  IsLocalization.ringHom_ext (Submonoid.powers d) (RingHom.ext fun x ↦ by
    simp only [RingHom.comp_apply, hf, principalPointEval_algebraMap])

theorem quotientChartPiece_compatible :
    PrincipalCompatible quotientChartCover quotientChartPiece := by
  refine fun θ a b ↦ regularPrincipalSplit_ext _ _ _ (fun p hp ↦ ?_)
  have hab : regularSplitPointEval p a.1 ≠ 0 ∧ regularSplitPointEval p b.1 ≠ 0 :=
    mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)
  exact calc
    _ = principalPointEval a.1 (regularSplitPointEval p).toRingHom hab.1
        (quotientChartPiece a θ) :=
      RingHom.congr_fun (principalPointEval_comp p hab.1 hp _
        (IsLocalization.Away.awayToAwayRight_eq a.1 b.1)) _
    _ = splitNumeratorValue θ p := quotientChartPiece_split_value a p hab.1 θ
    _ = principalPointEval b.1 (regularSplitPointEval p).toRingHom hab.2
        (quotientChartPiece b θ) := (quotientChartPiece_split_value b p hab.2 θ).symm
    _ = _ := (RingHom.congr_fun (principalPointEval_comp p hab.2 hp _
      (IsLocalization.Away.awayToAwayLeft_eq b.1 a.1)) _).symm

/-- The regular determinant numerator, glued over the Laurent coefficient ring. -/
def regularNumerator :
    deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField] B :=
  gluePrincipalLinear quotientChartCover quotientChartCover_span quotientChartPiece
    quotientChartPiece_compatible

theorem regularNumerator_cover_formula
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (d : quotientChartCover) :
    algebraMap B (Localization.Away d.1) (regularNumerator θ) = quotientChartPiece d θ :=
  gluePrincipalLinear_local quotientChartCover quotientChartCover_span quotientChartPiece
    quotientChartPiece_compatible θ d

theorem regularNumerator_annihilated (g : S) (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    monicQuotient m_R g * regularNumerator θ = 0 :=
  gluePrincipalLinear_annihilated quotientChartCover quotientChartCover_span quotientChartPiece
    quotientChartPiece_compatible (monicQuotient m_R g)
    (fun θ d ↦ (Classical.choose_spec (exists_quotientChartPiece d)).2 g hg θ) θ

private theorem exists_quotientChartCover_eval (p : RegularSplitPoint) :
    ∃ d : quotientChartCover, regularSplitPointEval p d.1 ≠ 0 := by
  by_contra! h
  have hker : Ideal.span quotientChartCover ≤ RingHom.ker (regularSplitPointEval p).toRingHom :=
    Ideal.span_le.mpr (fun d hd ↦ h ⟨d, hd⟩)
  exact one_ne_zero ((regularSplitPointEval p).map_one.symm.trans
    (hker (quotientChartCover_span.symm ▸ (show (1 : B) ∈ (⊤ : Ideal B) from trivial))))

theorem regularNumerator_split_value
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) :
    regularSplitPointEval p (regularNumerator θ) = splitNumeratorValue θ p :=
  (exists_quotientChartCover_eval p).elim fun d hd ↦
    (principalPointEval_algebraMap d.1 (regularSplitPointEval p).toRingHom hd _).symm.trans
      ((congrArg (principalPointEval d.1 (regularSplitPointEval p).toRingHom hd)
        (regularNumerator_cover_formula θ d)).trans (quotientChartPiece_split_value d p hd θ))

theorem regularNumerator_off_curve
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) (hp : ¬ OnCurve p) :
    regularSplitPointEval p (regularNumerator θ) = 0 :=
  (regularNumerator_split_value θ p).trans
    (show splitNumeratorValue θ p = 0 from dite_eq_right hp)

theorem regularNumerator_on_curve
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) (hp : OnCurve p) :
    regularSplitPointEval p (regularNumerator θ) =
      regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩) :=
  (regularNumerator_split_value θ p).trans
    (show splitNumeratorValue θ p = _ from dite_eq_left hp)

theorem regularNumerator_local_formula (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap B (ChartNumeratorRing a) (regularNumerator θ) = chartLocalNumerator a θ :=
  regularPrincipalSplit_ext _ _ _ fun p hd ↦
    (principalPointEval_algebraMap _ (regularSplitPointEval p).toRingHom hd _).trans
      ((regularNumerator_split_value θ p).trans (chartLocalNumerator_split_value a θ p hd).symm)

/-- The top regular monic coefficient is the finite curve trace. -/
theorem topMonicCoeff_regularNumerator_eq_finiteCurveTrace
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    regularToGeneric (regularTopCoeff (regularNumerator θ)) • canonicalRatFuncTopForm =
      QcrGysinBTFourNormal.finiteCurveTrace θ := by
  refine topMonicCoeff_eq_finiteCurveTrace_of_split_values θ (regularNumerator θ)
    (regularNumerator_off_curve θ) (fun x ↦ ?_)
  have hx : curveSplitPointToComponent (componentToCurveSplitPoint x) = x :=
    componentToCurveSplitPoint_injective
      (componentToCurveSplitPoint_rightInverse (componentToCurveSplitPoint x))
  exact (div_eq_iff (regularSplitJacobian_ne_zero _)).2 (by
    rw [regularNumerator_on_curve θ _ (componentToCurveSplitPoint x).2, hx, mul_comm])

end QcrGysinBTRegularNumeratorEnd
