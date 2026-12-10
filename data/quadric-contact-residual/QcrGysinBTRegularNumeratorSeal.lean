import Proposal.QcrGysinBTRegularNumeratorClose

/-!
# Regular numerator on the projection overlap

The ordered ambient cotangent coordinates are the three frozen base coordinates
followed by the four normal affine coordinates.

This module constructs the chart numerator maps, proves their curve-ideal support
and vanishing off the curve, identifies the on-curve root grid with component
embeddings, and proves finite-trace descent from prescribed split values. It also
establishes the ambient wedge and chart Jacobian identities. The quotient
numerator value formula, compatibility, and the global numerator remain open;
`regularNumerator` and the final regular-numerator trace theorem are not exported.
-/

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTMonicCover QcrGysinBTRegularNumerator
open QcrGysinBTRegularNumeratorClose QcrGysinClassClosing QcrGysinBTFourNormal
open QcrGysinBTFourNormalClose QcrGysinBTFiberGeometry
open QcrGysinBTCoherentGysin
open scoped TensorProduct

namespace QcrGysinBTRegularNumeratorSeal

/-- The frozen three base differentials, extended to the Laurent coefficient ring. -/
def regularKaehlerBasis : Module.Basis (Fin 3) R (KaehlerDifferential GenericField R) := by
  letI : Algebra.FormallyEtale (Polynomial PfaffianField) R :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers Polynomial.X)
  exact (polyKaehlerBasis.baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
      (Polynomial PfaffianField) R)

/-- Base coordinates first, then `y₀,y₁,y₂,y₃`. -/
def overlapKaehlerBasis : Module.Basis (Fin 7) S (KaehlerDifferential GenericField S) :=
  (polynomialCotangentBasis (σ := Fin 4) regularKaehlerBasis).reindex finSumFinEquiv

/-- The same ordered basis on each smooth incidence chart. -/
def chartKaehlerBasis (a : SmoothIncidenceChart) :
    Module.Basis (Fin 7) (SmoothIncidenceRing a)
      (KaehlerDifferential GenericField (SmoothIncidenceRing a)) := by
  letI : Algebra.FormallyEtale S (SmoothIncidenceRing a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (chartDenominator a))
  exact (overlapKaehlerBasis.baseChange (SmoothIncidenceRing a)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField S
      (SmoothIncidenceRing a))

def chartTopIdx : Set.powersetCard (Fin 7) 7 := ⟨Finset.univ, by simp⟩

/-- Coefficient of `β ∧ dt ∧ dy₀ ∧ dy₁ ∧ dy₂ ∧ dy₃`. -/
def chartTopCoord (a : SmoothIncidenceChart) :
    deRhamModule GenericField (SmoothIncidenceRing a) 7 →ₗ[SmoothIncidenceRing a]
      SmoothIncidenceRing a :=
  ((chartKaehlerBasis a).exteriorPower 7).coord chartTopIdx

theorem chartTopCoord_volume (a : SmoothIncidenceChart) :
    chartTopCoord a (exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a)) =
      1 := by
  have he : Set.powersetCard.ofFinEmbEquiv.symm chartTopIdx = OrderEmbedding.id (Fin 7) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  have hb : (chartKaehlerBasis a).exteriorPower 7 chartTopIdx =
      exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, he]
    rfl
  rw [chartTopCoord, ← hb]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

abbrev ChartCurveRing (a : SmoothIncidenceChart) :=
  SmoothIncidenceRing a ⧸ Ideal.span (Set.range (chartNormals a))

abbrev ChartMonicRing (a : SmoothIncidenceChart) :=
  SmoothIncidenceRing a ⧸ Ideal.span (Set.range (chartMonics a))

abbrev ChartNumeratorRing (a : SmoothIncidenceChart) :=
  Localization.Away (monicQuotient m_R (chartDenominator a))

/-- Scalar determinant descent on the localized four-normal quotient. -/
def chartQuotientNumerator (a : SmoothIncidenceChart) :
    deRhamModule GenericField (ChartCurveRing a) 3 →ₗ[GenericField] ChartMonicRing a :=
  matrixNumeratorOnQuotient (chartMatrix a) (chartMatrix_mulVec a) (chartTopCoord a)

def overlapPolynomialAlgMap : SpatialPolynomial →ₐ[GenericField] S where
  __ := overlapPolynomialMap
  commutes' k := by
    change overlapPolynomialMap (MvPolynomial.C (algebraMap GenericField PfaffianField k)) = _
    simp only [overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rfl

def chartCurvePolynomialMap (a : SmoothIncidenceChart) :
    SpatialPolynomial →ₐ[GenericField] ChartCurveRing a :=
  (Ideal.Quotient.mkₐ GenericField _).comp
    ((IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)).comp
      overlapPolynomialAlgMap)

theorem chartCurvePolynomialMap_ker (a : SmoothIncidenceChart) :
    curveAffineIdeal 0 ≤ RingHom.ker (chartCurvePolynomialMap a).toRingHom := by
  intro p hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (chartCurvePolynomial_mem a p hp)

def chartCurveAffineMap (a : SmoothIncidenceChart) :
    curveAffineRing0 →ₐ[GenericField] ChartCurveRing a :=
  Ideal.Quotient.liftₐ (curveAffineIdeal 0) (chartCurvePolynomialMap a)
    (chartCurvePolynomialMap_ker a)

theorem chartCurveAffineMap_parameter (a : SmoothIncidenceChart) :
    chartCurveAffineMap a curveAffineCoordinate0 =
      algebraMap R (ChartCurveRing a) overlapParameter := by
  change Ideal.Quotient.mk _ (algebraMap S (SmoothIncidenceRing a)
    (overlapPolynomialMap (projectionForms 1))) = _
  rw [overlapPolynomialMap_projection]
  rfl

theorem chartCurveAffineMap_parameter_isUnit (a : SmoothIncidenceChart) :
    IsUnit (chartCurveAffineMap a curveAffineCoordinate0) := by
  rw [chartCurveAffineMap_parameter]
  exact (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial PfaffianField)).map
    (algebraMap R (ChartCurveRing a))

def chartCurveOverlapMap (a : SmoothIncidenceChart) :
    curveOverlapRing →+* ChartCurveRing a :=
  IsLocalization.Away.lift curveAffineCoordinate0
    (g := (chartCurveAffineMap a).toRingHom) (chartCurveAffineMap_parameter_isUnit a)

private def overlapSectionRingEquiv :
    curveOverlapRing ≃+* Sec curveToK (curveOpen0 ⊓ curveOpen1) :=
  @AlgEquiv.toRingEquiv GenericField curveOverlapRing
    (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _ curveOverlapSecEquiv

/-- Restriction of actual overlap sections to the four-normal quotient chart. -/
def chartCurveRestriction (a : SmoothIncidenceChart) :
    Sec curveToK (curveOpen0 ⊓ curveOpen1) →ₐ[GenericField] ChartCurveRing a where
  toRingHom := (chartCurveOverlapMap a).comp overlapSectionRingEquiv.symm.toRingHom
  commutes' k := by
    have hcomm : overlapSectionRingEquiv.symm
        (algebraMap GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) k) =
        curveOverlapStrHom (genericToPfaffian k) := by
      apply overlapSectionRingEquiv.injective
      rw [RingEquiv.apply_symm_apply]
      exact (@AlgEquiv.commutes GenericField curveOverlapRing
        (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _
        curveOverlapSecEquiv k).symm
    change chartCurveOverlapMap a (overlapSectionRingEquiv.symm
      (algebraMap GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) k)) = _
    rw [hcomm]
    exact (IsLocalization.Away.lift_eq curveAffineCoordinate0
      (chartCurveAffineMap_parameter_isUnit a) _).trans ((chartCurveAffineMap a).commutes k)

def chartMonicPolynomialMap (a : SmoothIncidenceChart) :
    S →ₐ[GenericField] ChartNumeratorRing a :=
  (IsScalarTower.toAlgHom GenericField B (ChartNumeratorRing a)).comp
    ((monicQuotient m_R).restrictScalars GenericField)

def chartMonicLocalizationMap (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a →ₐ[GenericField] ChartNumeratorRing a :=
  IsLocalization.Away.liftAlgHom (chartDenominator a)
    (f := chartMonicPolynomialMap a)
    (IsLocalization.Away.algebraMap_isUnit (monicQuotient m_R (chartDenominator a)))

theorem chartMonicLocalizationMap_algebraMap (a : SmoothIncidenceChart) (q : S) :
    chartMonicLocalizationMap a (algebraMap S (SmoothIncidenceRing a) q) =
      algebraMap B (ChartNumeratorRing a) (monicQuotient m_R q) :=
  IsLocalization.Away.lift_eq (chartDenominator a)
    (IsLocalization.Away.algebraMap_isUnit (monicQuotient m_R (chartDenominator a))) q

theorem chartMonicLocalizationMap_monic (a : SmoothIncidenceChart) (k : Fin 4) :
    chartMonicLocalizationMap a (chartMonics a k) = 0 := by
  change chartMonicLocalizationMap a
    (algebraMap S (SmoothIncidenceRing a) (mPoly m_R k)) = 0
  rw [chartMonicLocalizationMap_algebraMap]
  rw [show monicQuotient m_R (mPoly m_R k) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩), map_zero]

def chartMonicQuotientMap (a : SmoothIncidenceChart) :
    ChartMonicRing a →ₐ[GenericField] ChartNumeratorRing a :=
  Ideal.Quotient.liftₐ _ (chartMonicLocalizationMap a) (by
    change Ideal.span (Set.range (chartMonics a)) ≤
      RingHom.ker (chartMonicLocalizationMap a).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact chartMonicLocalizationMap_monic a k)

/-- The local determinant numerator of an actual overlap three-form. -/
def chartLocalNumerator (a : SmoothIncidenceChart) :
    deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField]
      ChartNumeratorRing a :=
  (chartMonicQuotientMap a).toLinearMap.comp
    ((chartQuotientNumerator a).comp (deRhamMap (chartCurveRestriction a) 3))

theorem chartLocalNumerator_annihilated (a : SmoothIncidenceChart) (g : S)
    (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap B (ChartNumeratorRing a) (monicQuotient m_R g) *
      chartLocalNumerator a θ = 0 := by
  have h := matrixNumeratorOnQuotient_annihilated (chartMatrix a)
    (chartMatrix_mulVec a) (chartTopCoord a)
    (algebraMap S (SmoothIncidenceRing a) g)
    ((chartNormals_curveIdeal a) ▸
      Ideal.mem_map_of_mem (algebraMap S (SmoothIncidenceRing a)) hg)
    (deRhamMap (chartCurveRestriction a) 3 θ)
  have hm := congrArg (chartMonicQuotientMap a) h
  change chartMonicQuotientMap a
    (Ideal.Quotient.mk _ (algebraMap S (SmoothIncidenceRing a) g) *
      chartQuotientNumerator a (deRhamMap (chartCurveRestriction a) 3 θ)) =
    chartMonicQuotientMap a 0 at hm
  rw [map_mul, map_zero] at hm
  change chartMonicLocalizationMap a (algebraMap S (SmoothIncidenceRing a) g) *
    chartLocalNumerator a θ = 0 at hm
  rwa [chartMonicLocalizationMap_algebraMap] at hm

/-- The scheme-theoretic condition defining the original curve inside the root grid. -/
def OnCurve (p : RegularSplitPoint) : Prop :=
  ∀ g ∈ overlapCurveIdeal, regularSplitPointEval p (monicQuotient m_R g) = 0

theorem chartLocalNumerator_split_value_off_curve (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0)
    (hp : ¬ OnCurve p) :
    principalPointEval _ (regularSplitPointEval p).toRingHom hd
      (chartLocalNumerator a θ) = 0 := by
  classical
  simp only [OnCurve, not_forall] at hp
  obtain ⟨g, hg, hgp⟩ := hp
  have h := congrArg (principalPointEval _ (regularSplitPointEval p).toRingHom hd)
    (chartLocalNumerator_annihilated a g hg θ)
  rw [map_mul, map_zero, principalPointEval_algebraMap] at h
  exact (mul_eq_zero.mp h).resolve_left hgp

theorem componentSplitCoordinate_mem_roots (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField)
    (k : Fin 4) :
    componentSplitCoordinates (curveTraceDataOfPrime P hP) σ k ∈ regularSplitRoots k := by
  classical
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots ((m_R_monic k).map (algebraMap R RegularSplitField)).ne_zero).mpr
  rw [m_R_map_split]
  simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def] using
    component_minpoly_root P hP σ k

def componentRegularSplitPoint (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    RegularSplitPoint :=
  fun k ↦ ⟨componentSplitCoordinates (curveTraceDataOfPrime P hP) σ k,
    componentSplitCoordinate_mem_roots P hP σ k⟩

theorem regularSplitPointEval_mk (p : RegularSplitPoint) (q : S) :
    regularSplitPointEval p (monicQuotient m_R q) =
      MvPolynomial.aeval (fun k ↦ (p k).1) q := rfl

theorem componentPointMap_regular_parameter (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    componentPointMap (curveTraceDataOfPrime P hP) σ curveAffineCoordinate0 =
      algebraMap R RegularSplitField overlapParameter := by
  have h := congrArg σ (concrete_generic_polynomial P hP Polynomial.X)
  rw [show algebraMap (Polynomial PfaffianField) curveAffineRing0 Polynomial.X =
    curveAffineCoordinate0 from Polynomial.aeval_X _] at h
  change componentPointMap (curveTraceDataOfPrime P hP) σ curveAffineCoordinate0 =
    σ (algebraMap (RatFunc PfaffianField) (curveTraceDataOfPrime P hP).E
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)) at h
  rw [σ.commutes] at h
  exact h.trans (congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (regularToGeneric_algebraMap Polynomial.X)).symm

theorem componentPointMap_regular_coefficients
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    QcrGysinBTFourNormalSeal.curvePointCoefficients
        (componentPointMap (curveTraceDataOfPrime P hP) σ) =
      (algebraMap R RegularSplitField).comp (algebraMap PfaffianField R) := by
  ext c
  have h := congrArg σ (concrete_generic_polynomial P hP (Polynomial.C c))
  rw [show algebraMap (Polynomial PfaffianField) curveAffineRing0 (Polynomial.C c) =
    curveAffineQuotient 0 (MvPolynomial.C c) from Polynomial.aeval_C _ _] at h
  change componentPointMap (curveTraceDataOfPrime P hP) σ
    (curveAffineQuotient 0 (MvPolynomial.C c)) =
    σ (algebraMap (RatFunc PfaffianField) (curveTraceDataOfPrime P hP).E
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.C c))) at h
  rw [σ.commutes] at h
  exact h.trans (congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (regularToGeneric_algebraMap (Polynomial.C c))).symm

theorem regularSplitPointEval_overlap (p : RegularSplitPoint) :
    ((regularSplitPointEval p).toRingHom.comp (monicQuotient m_R).toRingHom).comp
        overlapPolynomialMap =
      (MvPolynomial.eval (fun k ↦ (p k).1)).comp
        (splitProjectionPolynomialMap
          ((algebraMap R RegularSplitField).comp (algebraMap PfaffianField R))
          (algebraMap R RegularSplitField overlapParameter)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, overlapPolynomialMap,
      splitProjectionPolynomialMap, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
    change regularSplitPointEval p
      (monicQuotient m_R (MvPolynomial.C (algebraMap PfaffianField R c))) = _
    rw [regularSplitPointEval_mk, MvPolynomial.aeval_C]
  · intro k
    fin_cases k <;>
      simp [RingHom.comp_apply, regularSplitPointEval_mk, overlapPolynomialMap,
        splitProjectionPolynomialMap, splitProjectionCoordinates]

theorem componentRegularSplitPoint_eval_overlap
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    ((regularSplitPointEval (componentRegularSplitPoint P hP σ)).toRingHom.comp
        (monicQuotient m_R).toRingHom).comp overlapPolynomialMap =
      (componentPointMap (curveTraceDataOfPrime P hP) σ).comp
        (curveAffineQuotient 0).toRingHom := by
  rw [regularSplitPointEval_overlap,
    ← componentPointMap_regular_coefficients P hP σ,
    ← componentPointMap_regular_parameter P hP σ]
  exact QcrGysinBTFourNormalSeal.splitProjectionPolynomialMap_eval_componentPoint _ σ

theorem componentRegularSplitPoint_onCurve
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    OnCurve (componentRegularSplitPoint P hP σ) := by
  change overlapCurveIdeal ≤ RingHom.ker
    ((regularSplitPointEval (componentRegularSplitPoint P hP σ)).toRingHom.comp
      (monicQuotient m_R).toRingHom)
  apply Ideal.map_le_iff_le_comap.mpr
  intro q hq
  have h := RingHom.congr_fun (componentRegularSplitPoint_eval_overlap P hP σ) q
  exact h.trans (by
    change componentPointMap (curveTraceDataOfPrime P hP) σ (curveAffineQuotient 0 q) = 0
    rw [show curveAffineQuotient 0 q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hq,
      map_zero])

/-- An on-curve grid point evaluates the actual affine curve quotient. -/
def curveAffinePointOfSplit (p : RegularSplitPoint) (hp : OnCurve p) :
    curveAffineRing0 →+* RegularSplitField :=
  Ideal.Quotient.lift (curveAffineIdeal 0)
    (((regularSplitPointEval p).toRingHom.comp (monicQuotient m_R).toRingHom).comp
      overlapPolynomialMap)
    (fun q hq ↦ hp (overlapPolynomialMap q) (Ideal.mem_map_of_mem overlapPolynomialMap hq))

theorem curveAffinePointOfSplit_mk (p : RegularSplitPoint) (hp : OnCurve p)
    (q : SpatialPolynomial) :
    curveAffinePointOfSplit p hp (curveAffineQuotient 0 q) =
      regularSplitPointEval p (monicQuotient m_R (overlapPolynomialMap q)) := rfl

theorem overlapPolynomialMap_C (c : PfaffianField) :
    overlapPolynomialMap (MvPolynomial.C c) = MvPolynomial.C (algebraMap PfaffianField R c) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem curveAffinePointOfSplit_parameter (p : RegularSplitPoint) (hp : OnCurve p) :
    curveAffinePointOfSplit p hp curveAffineCoordinate0 =
      algebraMap R RegularSplitField overlapParameter := by
  change regularSplitPointEval p
    (monicQuotient m_R (overlapPolynomialMap (projectionForms 1))) = _
  rw [overlapPolynomialMap_projection, regularSplitPointEval_mk, MvPolynomial.aeval_C]

theorem curveAffinePointOfSplit_polynomial (p : RegularSplitPoint) (hp : OnCurve p) :
    (curveAffinePointOfSplit p hp).comp
        (algebraMap (Polynomial PfaffianField) curveAffineRing0) =
      (algebraMap (RatFunc PfaffianField) RegularSplitField).comp
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)) := by
  apply Polynomial.ringHom_ext
  · intro c
    change curveAffinePointOfSplit p hp
      (Polynomial.aeval curveAffineCoordinate0 (Polynomial.C c)) = _
    rw [Polynomial.aeval_C]
    change curveAffinePointOfSplit p hp (curveAffineQuotient 0 (MvPolynomial.C c)) = _
    rw [curveAffinePointOfSplit_mk, overlapPolynomialMap_C,
      regularSplitPointEval_mk, MvPolynomial.aeval_C]
    exact congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
      (regularToGeneric_algebraMap (Polynomial.C c))
  · change curveAffinePointOfSplit p hp
      (Polynomial.aeval curveAffineCoordinate0 Polynomial.X) = _
    rw [Polynomial.aeval_X, curveAffinePointOfSplit_parameter]
    exact congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
      (regularToGeneric_algebraMap Polynomial.X)

theorem curveAffinePointOfSplit_fiber_isUnit (p : RegularSplitPoint) (hp : OnCurve p)
    (s : curveFiberSubmonoid) : IsUnit (curveAffinePointOfSplit p hp s.1) := by
  have : IsSimpleRing (RatFunc PfaffianField) :=
    DivisionRing.isSimpleRing (RatFunc PfaffianField)
  obtain ⟨f, hf, hfs⟩ := s.2
  apply isUnit_iff_ne_zero.mpr
  rw [← hfs]
  have h := RingHom.congr_fun (curveAffinePointOfSplit_polynomial p hp) f
  change curveAffinePointOfSplit p hp
    (algebraMap (Polynomial PfaffianField) curveAffineRing0 f) = _ at h
  rw [h]
  exact (map_ne_zero_iff (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (RingHom.injective _)).mpr (RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero hf))

/-- Extension to the actual generic fibre, before taking its residue field. -/
def curveFiberPointOfSplitRing (p : RegularSplitPoint) (hp : OnCurve p) :
    curveFiberAlgebra →+* RegularSplitField :=
  IsLocalization.lift (R := curveAffineRing0) (S := curveFiberAlgebra)
    (M := curveFiberSubmonoid) (g := curveAffinePointOfSplit p hp)
    (curveAffinePointOfSplit_fiber_isUnit p hp)

theorem curveFiberPointOfSplitRing_affine (p : RegularSplitPoint) (hp : OnCurve p)
    (a : curveAffineRing0) :
    curveFiberPointOfSplitRing p hp (curveAffine0ToFiber a) =
      curveAffinePointOfSplit p hp a :=
  IsLocalization.lift_eq (curveAffinePointOfSplit_fiber_isUnit p hp) a

theorem curveFiberPointOfSplitRing_polynomial (p : RegularSplitPoint) (hp : OnCurve p)
    (f : Polynomial PfaffianField) :
    curveFiberPointOfSplitRing p hp (algebraMap (Polynomial PfaffianField) curveFiberAlgebra f) =
      algebraMap (RatFunc PfaffianField) RegularSplitField
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) f) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial PfaffianField) curveAffineRing0 curveFiberAlgebra]
  exact (curveFiberPointOfSplitRing_affine p hp _).trans
    (RingHom.congr_fun (curveAffinePointOfSplit_polynomial p hp) f)

/-- The point of the generic fibre is linear over the full rational function field. -/
def curveFiberPointOfSplit (p : RegularSplitPoint) (hp : OnCurve p) :
    curveFiberAlgebra →ₐ[RatFunc PfaffianField] RegularSplitField where
  toRingHom := curveFiberPointOfSplitRing p hp
  commutes' z := by
    have h : (curveFiberPointOfSplitRing p hp).comp
        (algebraMap (RatFunc PfaffianField) curveFiberAlgebra) =
        algebraMap (RatFunc PfaffianField) RegularSplitField := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial PfaffianField))
      apply RingHom.ext
      intro f
      change curveFiberPointOfSplitRing p hp
        (algebraMap (RatFunc PfaffianField) curveFiberAlgebra
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) f)) = _
      rw [← IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
        (RatFunc PfaffianField) curveFiberAlgebra]
      exact curveFiberPointOfSplitRing_polynomial p hp f
    exact RingHom.congr_fun h z

theorem curveFiberPointOfSplit_ker_isMaximal (p : RegularSplitPoint) (hp : OnCurve p) :
    (RingHom.ker (curveFiberPointOfSplit p hp).toRingHom).IsMaximal :=
  (IsArtinianRing.isPrime_iff_isMaximal _).mp (RingHom.ker_isPrime _)

def splitPointPrime (p : RegularSplitPoint) (hp : OnCurve p) : curveMaximalIdeals :=
  ⟨RingHom.ker (curveFiberPointOfSplit p hp).toRingHom,
    (mem_curveMaximalIdeals _).mpr (curveFiberPointOfSplit_ker_isMaximal p hp)⟩

def splitPointEmbedding (p : RegularSplitPoint) (hp : OnCurve p) :
    (curveTraceDataOfPrime (splitPointPrime p hp).1
      ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)).E →ₐ[RatFunc PfaffianField]
        RegularSplitField :=
  Ideal.kerLiftAlg (curveFiberPointOfSplit p hp)

theorem componentPointMap_quotient (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField)
    (a : curveAffineRing0) :
    componentPointMap (curveTraceDataOfPrime P hP) σ a =
      σ (Ideal.Quotient.mk P (curveAffine0ToFiber a)) := by
  change σ (Ideal.Quotient.mk P (curveOverlapToFiberRing
    (overlapSectionRingEquiv.symm (overlapSectionRingEquiv (curveOverlapMap0 a))))) = _
  rw [RingEquiv.symm_apply_apply, curveOverlapToFiberRing_map0]

theorem componentPointMap_splitPointEmbedding (p : RegularSplitPoint) (hp : OnCurve p)
    (a : curveAffineRing0) :
    componentPointMap
        (curveTraceDataOfPrime (splitPointPrime p hp).1
          ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2))
        (splitPointEmbedding p hp) a = curveAffinePointOfSplit p hp a := by
  rw [componentPointMap_quotient]
  exact curveFiberPointOfSplitRing_affine p hp a

theorem componentRegularSplitPoint_splitPointEmbedding (p : RegularSplitPoint)
    (hp : OnCurve p) :
    componentRegularSplitPoint (splitPointPrime p hp).1
        ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)
        (splitPointEmbedding p hp) = p := by
  funext k
  apply Subtype.ext
  change componentSplitCoordinates _ (splitPointEmbedding p hp) k = (p k).1
  rw [← componentPointMap_coordinates, componentPointMap_splitPointEmbedding,
    curveAffinePointOfSplit_mk, overlapPolynomialMap_normalCoordinate,
    regularSplitPointEval_mk, MvPolynomial.aeval_X]

abbrev SplitComponent := Σ P : curveMaximalIdeals,
  (curveTraceDataOfPrime P.1 ((mem_curveMaximalIdeals _).mp P.2)).E →ₐ[RatFunc PfaffianField]
    RegularSplitField

def componentToCurveSplitPoint (x : SplitComponent) : {p : RegularSplitPoint // OnCurve p} :=
  ⟨componentRegularSplitPoint x.1.1 ((mem_curveMaximalIdeals _).mp x.1.2) x.2,
    componentRegularSplitPoint_onCurve x.1.1 ((mem_curveMaximalIdeals _).mp x.1.2) x.2⟩

def curveSplitPointToComponent (p : {p : RegularSplitPoint // OnCurve p}) : SplitComponent :=
  ⟨splitPointPrime p.1 p.2, splitPointEmbedding p.1 p.2⟩

theorem componentToCurveSplitPoint_rightInverse :
    Function.RightInverse curveSplitPointToComponent componentToCurveSplitPoint := by
  intro p
  apply Subtype.ext
  exact componentRegularSplitPoint_splitPointEmbedding p.1 p.2

theorem componentToCurveSplitPoint_surjective : Function.Surjective componentToCurveSplitPoint :=
  componentToCurveSplitPoint_rightInverse.surjective

def componentFiberPoint (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    curveFiberAlgebra →ₐ[RatFunc PfaffianField] RegularSplitField where
  toRingHom := σ.toRingHom.comp (Ideal.Quotient.mk P)
  commutes' z := σ.commutes z

theorem curveFiberPointOfSplit_component (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    curveFiberPointOfSplit (componentRegularSplitPoint P hP σ)
        (componentRegularSplitPoint_onCurve P hP σ) = componentFiberPoint P hP σ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (R := curveAffineRing0) (S := curveFiberAlgebra)
    curveFiberSubmonoid
  apply RingHom.ext
  intro a
  change curveFiberPointOfSplitRing _ _ (curveAffine0ToFiber a) =
    σ (Ideal.Quotient.mk P (curveAffine0ToFiber a))
  rw [curveFiberPointOfSplitRing_affine, ← componentPointMap_quotient]
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun (componentRegularSplitPoint_eval_overlap P hP σ) q

theorem componentFiberPoint_ker (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    RingHom.ker (componentFiberPoint P hP σ).toRingHom = P := by
  have : IsSimpleRing (curveTraceDataOfPrime P hP).E :=
    DivisionRing.isSimpleRing (curveTraceDataOfPrime P hP).E
  have hσ : Function.Injective σ := RingHom.injective σ.toRingHom
  ext b
  change σ (Ideal.Quotient.mk P b) = 0 ↔ b ∈ P
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hσ (h.trans (map_zero σ).symm))
  · intro h
    have hz : (Ideal.Quotient.mk P b : (curveTraceDataOfPrime P hP).E) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr h
    exact (congrArg σ hz).trans (map_zero σ)

theorem componentToCurveSplitPoint_injective : Function.Injective componentToCurveSplitPoint := by
  rintro ⟨P, σ⟩ ⟨Q, τ⟩ h
  have hp : componentRegularSplitPoint P.1 ((mem_curveMaximalIdeals _).mp P.2) σ =
      componentRegularSplitPoint Q.1 ((mem_curveMaximalIdeals _).mp Q.2) τ :=
    congrArg Subtype.val h
  have hφ : componentFiberPoint P.1 ((mem_curveMaximalIdeals _).mp P.2) σ =
      componentFiberPoint Q.1 ((mem_curveMaximalIdeals _).mp Q.2) τ := by
    rw [← curveFiberPointOfSplit_component, ← curveFiberPointOfSplit_component]
    congr 1
  have hPQ : P = Q := by
    apply Subtype.ext
    have hk := congrArg (fun f : curveFiberAlgebra →ₐ[RatFunc PfaffianField] RegularSplitField ↦
      RingHom.ker f.toRingHom) hφ
    simpa only [componentFiberPoint_ker] using hk
  cases hPQ
  suffices σ = τ by cases this; rfl
  apply AlgHom.ext
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.congr_fun hφ b

theorem componentToCurveSplitPoint_bijective : Function.Bijective componentToCurveSplitPoint :=
  ⟨componentToCurveSplitPoint_injective, componentToCurveSplitPoint_surjective⟩

def componentCurveSplitEquiv : SplitComponent ≃ {p : RegularSplitPoint // OnCurve p} :=
  Equiv.ofBijective componentToCurveSplitPoint componentToCurveSplitPoint_bijective

/-- The frozen base-volume coordinate after extension to the common splitting field. -/
def ratFuncTopCoord_split : deRhamModule GenericField RegularSplitField 3 →ₗ[RegularSplitField]
    RegularSplitField :=
  finiteDiffTraceCoord GenericField (RatFunc PfaffianField) RegularSplitField 3
    ratFuncDeRhamBasis3 polyTopIdx

theorem ratFuncTopCoord_split_map
    (ω : deRhamModule GenericField (RatFunc PfaffianField) 3) :
    ratFuncTopCoord_split
        (deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField)
          RegularSplitField) 3 ω) =
      algebraMap (RatFunc PfaffianField) RegularSplitField (ratFuncTopCoord ω) := by
  have h := finiteDiffTraceCoord_smul_map GenericField (RatFunc PfaffianField)
    RegularSplitField 3 ratFuncDeRhamBasis3 polyTopIdx 1 ω
  simpa only [ratFuncTopCoord_split, one_smul, one_mul, ratFuncDeRhamBasis3_coord_top] using h

theorem ratFuncTopCoord_split_canonicalRatFuncTopForm :
    ratFuncTopCoord_split
        (deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField)
          RegularSplitField) 3 canonicalRatFuncTopForm) = 1 := by
  rw [ratFuncTopCoord_split_map, ratFuncTopCoord_canonicalRatFuncTopForm, map_one]

def splitComponentValue
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (x : SplitComponent) : RegularSplitField :=
  ratFuncTopCoord_split (deRhamMap
    ((x.2.restrictScalars GenericField).comp
      (curveTraceDataOfPrime x.1.1 ((mem_curveMaximalIdeals _).mp x.1.2)).generic) 3 θ)

instance : Fintype SplitComponent := by
  classical
  infer_instance

theorem componentTrace_split_topCoord (D : CurveTraceData)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap (RatFunc PfaffianField) RegularSplitField
        (ratFuncTopCoord (finiteDiffTrace GenericField (RatFunc PfaffianField) D.E 3
          (deRhamMap D.generic 3 θ))) =
      ∑ σ : D.E →ₐ[RatFunc PfaffianField] RegularSplitField,
        ratFuncTopCoord_split
          (deRhamMap ((σ.restrictScalars GenericField).comp D.generic) 3 θ) := by
  classical
  rw [← ratFuncTopCoord_split_map]
  rw [finiteDiffTrace_eq_sum_of_embeddings GenericField (RatFunc PfaffianField)
    D.E RegularSplitField (fun σ ↦ σ)
    (fun _ ↦ _root_.trace_eq_sum_embeddings RegularSplitField) 3]
  simp only [map_sum, deRhamMap_comp, LinearMap.comp_apply]

theorem finiteCurveTrace_split_topCoord
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap (RatFunc PfaffianField) RegularSplitField
        (ratFuncTopCoord (finiteCurveTrace θ)) =
      ∑ x : SplitComponent, splitComponentValue θ x := by
  classical
  simp only [finiteCurveTrace, map_sum, componentTrace_split_topCoord,
    Fintype.sum_sigma, splitComponentValue]
  rfl

theorem ratFuncTopCoord_injective : Function.Injective ratFuncTopCoord := by
  intro ω η h
  apply ratFuncDeRhamBasis3.repr.injective
  apply Finsupp.ext
  intro s
  rw [polyTopIdx_eq s]
  change ratFuncDeRhamBasis3.coord polyTopIdx ω = ratFuncDeRhamBasis3.coord polyTopIdx η
  rwa [ratFuncDeRhamBasis3_coord_top, ratFuncDeRhamBasis3_coord_top]

/-- Split values suffice for the exact coefficient/finite-trace identity.
This isolates the chart calculation from the finite sum and field descent. -/
theorem topMonicCoeff_eq_finiteCurveTrace_of_split_values
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (n : B)
    (hoff : ∀ p : RegularSplitPoint, ¬ OnCurve p → regularSplitPointEval p n = 0)
    (hon : ∀ x : SplitComponent,
      regularSplitPointEval (componentToCurveSplitPoint x).1 n /
          regularSplitJacobian (componentToCurveSplitPoint x).1 = splitComponentValue θ x) :
    regularToGeneric (regularTopCoeff n) • canonicalRatFuncTopForm = finiteCurveTrace θ := by
  classical
  apply ratFuncTopCoord_injective
  rw [map_smul, ratFuncTopCoord_canonicalRatFuncTopForm, smul_eq_mul, mul_one]
  have : IsSimpleRing (RatFunc PfaffianField) :=
    DivisionRing.isSimpleRing (RatFunc PfaffianField)
  apply (algebraMap (RatFunc PfaffianField) RegularSplitField).injective
  change algebraMap R RegularSplitField (regularTopCoeff n) = _
  rw [regularTopCoeff_eq_splitResidue, finiteCurveTrace_split_topCoord]
  have hzero : (∑ p : {p : RegularSplitPoint // ¬ OnCurve p},
      regularSplitPointEval p.1 n / regularSplitJacobian p.1) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hoff p.1 p.2, zero_div]
  have hsum := Fintype.sum_subtype_add_sum_subtype OnCurve
    (fun p : RegularSplitPoint ↦ regularSplitPointEval p n / regularSplitJacobian p)
  rw [hzero, add_zero] at hsum
  rw [← hsum, ← Equiv.sum_comp componentCurveSplitEquiv]
  exact Finset.sum_congr rfl fun x _ ↦ hon x

/-- The determinant calculation for evaluation of a top wedge along a fibre.
The last four rows map to zero in the three-dimensional target cotangent space. -/
theorem residueBlock_det {N : Type*} [CommRing N]
    (U : Matrix (Fin 3) (Fin 3) N) (V : Matrix (Fin 3) (Fin 4) N)
    (H : Matrix (Fin 4) (Fin 3) N) (J : Matrix (Fin 4) (Fin 4) N)
    (X : Matrix (Fin 4) (Fin 3) N) (h : H + J * X = 0) :
    (Matrix.fromBlocks U V H J).det = (U + V * X).det * J.det := by
  have hm : Matrix.fromBlocks U V H J * Matrix.fromBlocks 1 0 X 1 =
      Matrix.fromBlocks (U + V * X) V 0 J := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, h]
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    mul_one, Matrix.det_fromBlocks_zero₂₁] using hd

theorem volumeCoord_iota {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Module.Basis (Fin n) A M)
    (coord : (⋀[A]^n M) →ₗ[A] A)
    (hcoord : coord (exteriorPower.ιMulti A n b) = 1) (v : Fin n → M) :
    coord (exteriorPower.ιMulti A n v) = Matrix.det (Matrix.of (fun i j ↦ b.repr (v i) j)) := by
  let C : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ b.repr (v i) j
  have hv : (fun i ↦ (Pi.basisFun A (Fin n)).constr A b (C i)) = v := by
    funext i
    rw [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun]
    exact b.sum_repr (v i)
  have hw := QcrGysinBTCoherentGysin.wedge_linearCombination b C
  rw [hv] at hw
  rw [hw, map_smul, hcoord, smul_eq_mul, mul_one]

theorem volumeCoord_normal_rows {A N M : Type*} [CommRing A] [CommRing N]
    [AddCommGroup M] [Module A M] (b : Module.Basis (Fin 7) A M)
    (coord : (⋀[A]^7 M) →ₗ[A] A)
    (hcoord : coord (exteriorPower.ιMulti A 7 b) = 1)
    (q : A →+* N) (L : M →ₛₗ[q] (Fin 3 → N))
    (hb : ∀ i : Fin 3, L (b (Fin.castAdd 4 i)) = Pi.single i 1)
    (w : Fin 4 → M) (hw : ∀ i, L (w i) = 0) (v : Fin 3 → M) :
    q (coord (exteriorPower.ιMulti A 7 (Fin.append v w))) =
      Matrix.det (Matrix.of (fun i j ↦ L (v i) j)) *
        Matrix.det (Matrix.of (fun i j ↦ q (b.repr (w i) (Fin.natAdd 3 j)))) := by
  let U : Matrix (Fin 3) (Fin 3) N := Matrix.of fun i j ↦ q (b.repr (v i) (Fin.castAdd 4 j))
  let V : Matrix (Fin 3) (Fin 4) N := Matrix.of fun i j ↦ q (b.repr (v i) (Fin.natAdd 3 j))
  let H : Matrix (Fin 4) (Fin 3) N := Matrix.of fun i j ↦ q (b.repr (w i) (Fin.castAdd 4 j))
  let J : Matrix (Fin 4) (Fin 4) N := Matrix.of fun i j ↦ q (b.repr (w i) (Fin.natAdd 3 j))
  let X : Matrix (Fin 4) (Fin 3) N := Matrix.of fun i j ↦ L (b (Fin.natAdd 3 i)) j
  have hL (z : M) (j : Fin 3) : L z j =
      q (b.repr z (Fin.castAdd 4 j)) +
        ∑ i : Fin 4, q (b.repr z (Fin.natAdd 3 i)) * X i j := by
    have hz := congrArg (fun z : M ↦ L z j) (b.sum_repr z)
    simp only [map_sum, Finset.sum_apply, map_smulₛₗ, Pi.smul_apply, smul_eq_mul] at hz
    rw [Fin.sum_univ_add (a := 3) (b := 4)] at hz
    simp only [hb, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hz
    exact hz.symm
  have hH : H + J * X = 0 := by
    ext i j
    change q (b.repr (w i) (Fin.castAdd 4 j)) +
      ∑ k : Fin 4, q (b.repr (w i) (Fin.natAdd 3 k)) * X k j = 0
    rw [← hL, hw]
    rfl
  have hU : U + V * X = Matrix.of (fun i j ↦ L (v i) j) := by
    ext i j
    exact (hL (v i) j).symm
  let C : Matrix (Fin 7) (Fin 7) N := Matrix.of fun i j ↦ q (b.repr (Fin.append v w i) j)
  have hC : C.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks U V H J := by
    ext i j
    cases i <;> cases j <;> simp only [C, Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right,
      Fin.append_left, Fin.append_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, U, V, H, J]
  rw [volumeCoord_iota b coord hcoord, q.map_det]
  change C.det = _
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 3 ⊕ Fin 4 ≃ Fin 7) C, hC,
    residueBlock_det U V H J X hH, hU]

theorem deRhamMap_iota {K A T : Type} [CommRing K] [CommRing A] [CommRing T]
    [Algebra K A] [Algebra K T] (f : A →ₐ[K] T) (n : ℕ)
    (v : Fin n → KaehlerDifferential K A) :
    deRhamMap f n (exteriorPower.ιMulti A n v) =
      exteriorPower.ιMulti T n (fun i ↦ kaehlerMap f (v i)) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A n v) = _
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1

def splitKaehlerBasis : Module.Basis (Fin 3) RegularSplitField
    (KaehlerDifferential GenericField RegularSplitField) := by
  have : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
  have : Algebra.FormallyEtale (RatFunc PfaffianField) RegularSplitField :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc PfaffianField) RegularSplitField
  have : Algebra.FormallyEtale (Polynomial PfaffianField) RegularSplitField :=
    Algebra.FormallyEtale.comp (Polynomial PfaffianField) (RatFunc PfaffianField) RegularSplitField
  exact (polyKaehlerBasis.baseChange RegularSplitField).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
      (Polynomial PfaffianField) RegularSplitField)

theorem polyKaehlerBasis_exact (i : Fin 3) :
    ∃ z : Polynomial PfaffianField,
      polyKaehlerBasis i = KaehlerDifferential.D GenericField (Polynomial PfaffianField) z := by
  simp only [polyKaehlerBasis, Module.Basis.coe_mk]
  fin_cases i
  · refine ⟨Polynomial.C (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X 40)), ?_⟩
    change KaehlerDifferential.map GenericField GenericField PfaffianField
      (Polynomial PfaffianField) (pfaffianKaehlerBasis 0) = _
    rw [pfaffianKaehlerBasis_apply, KaehlerDifferential.map_D]
    rfl
  · refine ⟨Polynomial.C (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X 41)), ?_⟩
    change KaehlerDifferential.map GenericField GenericField PfaffianField
      (Polynomial PfaffianField) (pfaffianKaehlerBasis 1) = _
    rw [pfaffianKaehlerBasis_apply, KaehlerDifferential.map_D]
    rfl
  · exact ⟨Polynomial.X, rfl⟩

theorem splitKaehlerBasis_apply (i : Fin 3) :
    splitKaehlerBasis i =
      kaehlerMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField)
        RegularSplitField) (polyKaehlerBasis i) := by
  simp only [splitKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  obtain ⟨z, hz⟩ := polyKaehlerBasis_exact i
  rw [hz, KaehlerDifferential.map_D, kaehlerMap_D]
  rfl

theorem splitKaehlerBasis_volume :
    ratFuncTopCoord_split (exteriorPower.ιMulti RegularSplitField 3 splitKaehlerBasis) = 1 := by
  have he : Set.powersetCard.ofFinEmbEquiv.symm polyTopIdx = OrderEmbedding.id (Fin 3) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  have hp : polyDeRhamBasis3 polyTopIdx =
      exteriorPower.ιMulti (Polynomial PfaffianField) 3 polyKaehlerBasis := by
    rw [polyDeRhamBasis3, exteriorPower.basis_apply, exteriorPower.ιMulti_family, he]
    rfl
  have hi : deRhamMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField)
      RegularSplitField) 3 (polyDeRhamBasis3 polyTopIdx) =
      exteriorPower.ιMulti RegularSplitField 3 splitKaehlerBasis := by
    rw [hp, deRhamMap_iota]
    congr 1
    exact funext fun i ↦ (splitKaehlerBasis_apply i).symm
  have hc : (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) RegularSplitField).comp
      (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) (RatFunc PfaffianField)) =
      IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) RegularSplitField := by
    apply AlgHom.ext
    intro x
    exact (IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
      (RatFunc PfaffianField) RegularSplitField x).symm
  rw [← hi, ← hc, deRhamMap_comp, LinearMap.comp_apply]
  exact ratFuncTopCoord_split_canonicalRatFuncTopForm

theorem deRhamWedge_iota {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (v : Fin 3 → KaehlerDifferential K A) (w : Fin 4 → KaehlerDifferential K A) :
    deRhamWedge K A 3 4 (exteriorPower.ιMulti A 3 v) (exteriorPower.ιMulti A 4 w) =
      exteriorPower.ιMulti A 7 (Fin.append v w) := by
  apply Subtype.ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti v w

theorem ambient_split_wedge {A : Type} [CommRing A] [Algebra GenericField A]
    (b : Module.Basis (Fin 7) A (KaehlerDifferential GenericField A))
    (coord : deRhamModule GenericField A 7 →ₗ[A] A)
    (hcoord : coord (exteriorPower.ιMulti A 7 b) = 1)
    (q : A →ₐ[GenericField] RegularSplitField)
    (hb : ∀ i : Fin 3, kaehlerMap q (b (Fin.castAdd 4 i)) = splitKaehlerBasis i)
    (f : Fin 4 → A) (hf : ∀ i, q (f i) = 0)
    (θ : deRhamModule GenericField A 3) :
    q (coord (deRhamWedge GenericField A 3 4 θ (normalWedge f))) =
      Matrix.det (Matrix.of (fun i j ↦
        q (b.repr (KaehlerDifferential.D GenericField A (f i)) (Fin.natAdd 3 j)))) *
        ratFuncTopCoord_split (deRhamMap q 3 θ) := by
  let L : KaehlerDifferential GenericField A →ₛₗ[q.toRingHom] (Fin 3 → RegularSplitField) :=
    { toFun := fun z ↦ splitKaehlerBasis.equivFun (kaehlerMap q z)
      map_add' := fun z w ↦ by rw [map_add, map_add]
      map_smul' := fun a z ↦ by rw [kaehlerMap_smul, map_smul]; rfl }
  have hL (i : Fin 3) : L (b (Fin.castAdd 4 i)) = Pi.single i 1 := by
    funext j
    change splitKaehlerBasis.repr (kaehlerMap q (b (Fin.castAdd 4 i))) j = _
    rw [hb, Module.Basis.repr_self]
    simp only [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hLf (i : Fin 4) : L (KaehlerDifferential.D GenericField A (f i)) = 0 := by
    change splitKaehlerBasis.equivFun (kaehlerMap q (KaehlerDifferential.D GenericField A (f i))) = _
    rw [kaehlerMap_D, hf, map_zero, map_zero]
  have ht : θ ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 3)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    rw [normalWedge, deRhamWedge_iota]
    change q.toRingHom (coord (exteriorPower.ιMulti A 7
      (Fin.append v (fun i ↦ KaehlerDifferential.D GenericField A (f i))))) = _
    rw [volumeCoord_normal_rows b coord hcoord q.toRingHom L hL _ hLf v]
    rw [deRhamMap_iota, volumeCoord_iota splitKaehlerBasis ratFuncTopCoord_split
      splitKaehlerBasis_volume]
    exact mul_comm _ _
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | add z w _ _ hz hw =>
    simp only [map_add, LinearMap.add_apply, hz, hw, mul_add]
  | smul a z _ hz =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      deRhamMap_smul, hz]
    exact mul_left_comm _ _ _

def regularSplitPolynomialPoint (p : RegularSplitPoint) : S →ₐ[GenericField] RegularSplitField where
  toRingHom := (regularSplitPointEval p).toRingHom.comp (monicQuotient m_R).toRingHom
  commutes' k := by
    change regularSplitPointEval p
      (monicQuotient m_R (MvPolynomial.C (algebraMap GenericField R k))) = _
    rw [regularSplitPointEval_mk, MvPolynomial.aeval_C]
    change algebraMap (RatFunc PfaffianField) RegularSplitField
      (regularToGeneric (algebraMap PfaffianField R (genericToPfaffian k))) = _
    rw [regularToGeneric.commutes]
    rfl

def chartPoint (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    SmoothIncidenceRing a →ₐ[GenericField] RegularSplitField :=
  IsLocalization.Away.liftAlgHom (chartDenominator a) (f := regularSplitPolynomialPoint p)
    (isUnit_iff_ne_zero.mpr hd)

theorem chartPoint_algebraMap (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (g : S) :
    chartPoint a p hd (algebraMap S (SmoothIncidenceRing a) g) =
      regularSplitPointEval p (monicQuotient m_R g) :=
  IsLocalization.Away.lift_eq (chartDenominator a) (isUnit_iff_ne_zero.mpr hd) g

theorem chartKaehlerBasis_spatial_repr_D (a : SmoothIncidenceChart) (g : S) (k : Fin 4) :
    (chartKaehlerBasis a).repr (KaehlerDifferential.D GenericField (SmoothIncidenceRing a)
        (algebraMap S (SmoothIncidenceRing a) g)) (Fin.natAdd 3 k) =
      algebraMap S (SmoothIncidenceRing a) (MvPolynomial.pderiv k g) := by
  have : Algebra.FormallyEtale S (SmoothIncidenceRing a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (chartDenominator a))
  change (overlapKaehlerBasis.baseChange (SmoothIncidenceRing a)).repr
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField S
      (SmoothIncidenceRing a)).symm _) (Fin.natAdd 3 k) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul]
  change ((polynomialCotangentBasis regularKaehlerBasis).reindex finSumFinEquiv).repr
    (KaehlerDifferential.D GenericField S g) (Fin.natAdd 3 k) •
      (1 : SmoothIncidenceRing a) = _
  rw [Module.Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_natAdd,
    polynomialCotangentBasis_spatial_repr_D, Algebra.smul_def, mul_one]

theorem chartKaehlerBasis_base (a : SmoothIncidenceChart) (i : Fin 3) :
    chartKaehlerBasis a (Fin.castAdd 4 i) =
      KaehlerDifferential.map GenericField GenericField S (SmoothIncidenceRing a)
        (KaehlerDifferential.map GenericField GenericField R S
          (KaehlerDifferential.map GenericField GenericField (Polynomial PfaffianField) R
            (polyKaehlerBasis i))) := by
  simp only [chartKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, overlapKaehlerBasis,
    Module.Basis.reindex_apply, polynomialCotangentBasis_apply, polynomialCotangentVectors,
    regularKaehlerBasis]
  rw [show (finSumFinEquiv.symm (Fin.castAdd 4 i) : Fin 3 ⊕ Fin 4) = Sum.inl i from
    finSumFinEquiv_symm_apply_castAdd i]
  rfl

theorem chartPoint_polynomial (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0)
    (z : Polynomial PfaffianField) :
    chartPoint a p hd (algebraMap (Polynomial PfaffianField) (SmoothIncidenceRing a) z) =
      algebraMap (Polynomial PfaffianField) RegularSplitField z := by
  rw [IsScalarTower.algebraMap_apply (Polynomial PfaffianField) S (SmoothIncidenceRing a),
    chartPoint_algebraMap]
  change regularSplitPointEval p (monicQuotient m_R
    (MvPolynomial.C (algebraMap (Polynomial PfaffianField) R z))) = _
  rw [regularSplitPointEval_mk, MvPolynomial.aeval_C]
  exact congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (regularToGeneric_algebraMap z)

theorem chartPoint_base (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (i : Fin 3) :
    kaehlerMap (chartPoint a p hd) (chartKaehlerBasis a (Fin.castAdd 4 i)) =
      splitKaehlerBasis i := by
  rw [chartKaehlerBasis_base, splitKaehlerBasis_apply]
  obtain ⟨z, hz⟩ := polyKaehlerBasis_exact i
  rw [hz, KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
    kaehlerMap_D, kaehlerMap_D,
    ← IsScalarTower.algebraMap_apply (Polynomial PfaffianField) R S,
    ← IsScalarTower.algebraMap_apply (Polynomial PfaffianField) S (SmoothIncidenceRing a),
    chartPoint_polynomial]
  rfl

theorem chartPoint_monic_zero (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (k : Fin 4) :
    chartPoint a p hd (chartMonics a k) = 0 := by
  rw [chartMonics, chartPoint_algebraMap, regularSplitPointEval_mk, mPoly,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  exact regularSplitRoots_aeval k (p k).1 (p k).2

theorem chartPoint_normal_zero (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (k : Fin 4) :
    chartPoint a p hd (chartNormals a k) = 0 := by
  rw [chartNormals, chartPoint_algebraMap]
  apply hp
  exact Ideal.mem_map_of_mem overlapPolynomialMap
    (ambientJacobianEquations_mem_curveAffineIdeal 0 a.i a.j a.hij a.r a.hr (fourNormalIndex k))

theorem chartPoint_monicJacobian (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    Matrix.det (Matrix.of (fun i j ↦ chartPoint a p hd
        ((chartKaehlerBasis a).repr
          (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartMonics a i))
          (Fin.natAdd 3 j)))) = regularSplitJacobian p := by
  have hm : Matrix.of (fun i j ↦ chartPoint a p hd
        ((chartKaehlerBasis a).repr
          (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartMonics a i))
          (Fin.natAdd 3 j))) =
      Matrix.diagonal (fun k ↦
        ((m_R k).map (algebraMap R RegularSplitField)).derivative.eval (p k).1) := by
    ext i j
    rw [Matrix.of_apply, chartMonics, chartKaehlerBasis_spatial_repr_D, chartPoint_algebraMap,
      regularSplitPointEval_mk]
    simp only [mPoly, Derivation.map_aeval, MvPolynomial.pderiv_X, Pi.single_apply,
      smul_eq_mul, map_mul, apply_ite, map_one, map_zero, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp only [ite_true, mul_one, Polynomial.derivative_map, Polynomial.eval_map]
      simpa only [MvPolynomial.aeval_X, Polynomial.aeval_def] using
        (Polynomial.aeval_algHom_apply
          (MvPolynomial.aeval (fun k ↦ (p k).1) : S →ₐ[R] RegularSplitField)
          (MvPolynomial.X i) (m_R i).derivative).symm
    · simp only [h, ite_false, mul_zero]
  rw [hm, Matrix.det_diagonal]
  rfl

theorem pointDifferential_matrix_relation {A N : Type} [CommRing A] [CommRing N]
    [Algebra GenericField A] (q : A →+* N)
    (b : Module.Basis (Fin 7) A (KaehlerDifferential GenericField A))
    (f m : Fin 4 → A) (M : Matrix (Fin 4) (Fin 4) A)
    (hM : M.mulVec f = m) (hf : ∀ i, q (f i) = 0) :
    Matrix.of (fun (i j : Fin 4) ↦ q (b.repr (KaehlerDifferential.D GenericField A (m i))
        (Fin.natAdd 3 j))) =
      M.map q * Matrix.of (fun (i j : Fin 4) ↦ q
        (b.repr (KaehlerDifferential.D GenericField A (f i)) (Fin.natAdd 3 j))) := by
  ext i j
  have hd := congrArg (fun z : A ↦ q (b.coord (Fin.natAdd 3 j)
    (KaehlerDifferential.D GenericField A z))) (congrFun hM i)
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, map_add, map_smul,
    smul_eq_mul, map_mul, hf, zero_mul, add_zero] at hd
  simpa only [Module.Basis.coord_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply] using hd.symm

theorem chartPoint_determinantJacobian (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    chartPoint a p hd (chartMatrix a).det *
        Matrix.det (Matrix.of (fun i j ↦ chartPoint a p hd
          ((chartKaehlerBasis a).repr
            (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartNormals a i))
            (Fin.natAdd 3 j)))) = regularSplitJacobian p := by
  have h := congrArg Matrix.det (pointDifferential_matrix_relation
    (chartPoint a p hd).toRingHom (chartKaehlerBasis a) (chartNormals a) (chartMonics a)
    (chartMatrix a) (chartMatrix_mulVec a) (chartPoint_normal_zero a p hp hd))
  change Matrix.det (Matrix.of (fun i j ↦ chartPoint a p hd
    ((chartKaehlerBasis a).repr
      (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartMonics a i))
      (Fin.natAdd 3 j)))) = _ at h
  rw [chartPoint_monicJacobian, Matrix.det_mul] at h
  have hdet : ((chartMatrix a).map (chartPoint a p hd).toRingHom).det =
      chartPoint a p hd (chartMatrix a).det :=
    ((chartPoint a p hd).map_det (chartMatrix a)).symm
  rw [hdet] at h
  exact h.symm

def chartCurvePoint (a : SmoothIncidenceChart) (p : RegularSplitPoint) (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    ChartCurveRing a →ₐ[GenericField] RegularSplitField :=
  Ideal.Quotient.liftₐ _ (chartPoint a p hd) (by
    change Ideal.span (Set.range (chartNormals a)) ≤ RingHom.ker (chartPoint a p hd).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact chartPoint_normal_zero a p hp hd k)

theorem principalPointEval_chartMonicLocalizationMap (a : SmoothIncidenceChart)
    (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    (principalPointEval _ (regularSplitPointEval p).toRingHom hd).comp
        (chartMonicLocalizationMap a).toRingHom = (chartPoint a p hd).toRingHom := by
  apply IsLocalization.ringHom_ext (R := S) (S := SmoothIncidenceRing a)
    (Submonoid.powers (chartDenominator a))
  apply RingHom.ext
  intro g
  change principalPointEval _ (regularSplitPointEval p).toRingHom hd
    (chartMonicLocalizationMap a (algebraMap S (SmoothIncidenceRing a) g)) =
    chartPoint a p hd (algebraMap S (SmoothIncidenceRing a) g)
  rw [chartMonicLocalizationMap_algebraMap, principalPointEval_algebraMap,
    chartPoint_algebraMap]
  rfl

end QcrGysinBTRegularNumeratorSeal
