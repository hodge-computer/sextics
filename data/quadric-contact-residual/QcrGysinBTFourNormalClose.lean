import Proposal.QcrGysinBTFourNormal

/-!
# Determinant neighbourhoods for four point equations

This module constructs the projection-fibre substitution for the frozen lifted
incidence equations and proves their vanishing at every split component point.
It also constructs the coefficient matrix and its determinant localization.
That localization contains the point under the explicit relative-Jacobian
hypothesis in `fourPointNeighborhoodPoint`; this hypothesis is not proved here
for the incidence equations.

The final section retains both entries of the logarithmic double-fiber
projection. It does not construct the compatible four-normal logarithmic
representative of the actual supported cup. Consequently this module does not
prove `OverlapGeometry`.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

namespace QcrGysinBTFourNormalClose

section SplitProjection

variable {N : Type} [CommRing N]

/-- Affine coordinates after fixing the projection forms to `1` and `t`. -/
def splitProjectionCoordinates (t : N) : Fin 6 → MvPolynomial (Fin 4) N :=
  ![1 - MvPolynomial.X 0 - MvPolynomial.X 2,
    MvPolynomial.C t - MvPolynomial.X 1 - MvPolynomial.X 3,
    MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]

def splitProjectionPolynomialMap (c : PfaffianField →+* N) (t : N) :
    SpatialPolynomial →+* MvPolynomial (Fin 4) N :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp c) (splitProjectionCoordinates t)

theorem splitProjectionPolynomialMap_normalization (c : PfaffianField →+* N) (t : N) :
    splitProjectionPolynomialMap c t (projectionForms 0 - 1) = 0 := by
  simp [splitProjectionPolynomialMap, splitProjectionCoordinates, projectionForms]
  ring

variable (c : PfaffianField →+* N) (t : N)
variable (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
  (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)

/-- The frozen smooth-chart denominator after fixing the projection coordinate. -/
abbrev SplitNormalizedRing :=
  Localization.Away (splitProjectionPolynomialMap c t
    (formalRefinementDenominator 0 i j hij r hr v))

private def splitFormalPolynomialMap :
    FormalPolynomialLocalization 0 i j hij r hr v →+* SplitNormalizedRing c t i j hij r hr v :=
  IsLocalization.Away.lift (formalRefinementDenominator 0 i j hij r hr v)
    (g := (algebraMap (MvPolynomial (Fin 4) N) (SplitNormalizedRing c t i j hij r hr v)).comp
      (splitProjectionPolynomialMap c t))
    (IsLocalization.Away.algebraMap_isUnit
      (splitProjectionPolynomialMap c t (formalRefinementDenominator 0 i j hij r hr v)))

private theorem splitFormalPolynomialMap_algebraMap (p : SpatialPolynomial) :
    splitFormalPolynomialMap c t i j hij r hr v
        (algebraMap SpatialPolynomial (FormalPolynomialLocalization 0 i j hij r hr v) p) =
      algebraMap (MvPolynomial (Fin 4) N) (SplitNormalizedRing c t i j hij r hr v)
        (splitProjectionPolynomialMap c t p) :=
  IsLocalization.Away.lift_eq _ _ p

private theorem splitFormalPolynomialMap_ker :
    (formalNormalizationBaseIdeal 0).map
        (algebraMap SpatialPolynomial (FormalPolynomialLocalization 0 i j hij r hr v)) ≤
      RingHom.ker (splitFormalPolynomialMap c t i j hij r hr v) := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ rfl
  change splitFormalPolynomialMap c t i j hij r hr v
    (algebraMap SpatialPolynomial (FormalPolynomialLocalization 0 i j hij r hr v)
      (projectionForms 0 - 1)) = 0
  rw [splitFormalPolynomialMap_algebraMap, splitProjectionPolynomialMap_normalization, map_zero]

/-- Base change of the frozen normalized smooth chart to the projection fibre. -/
def fourNormalSplitMap :
    NormalizedPolynomialLocalization 0 i j hij r hr v →+* SplitNormalizedRing c t i j hij r hr v :=
  Ideal.Quotient.lift _ (splitFormalPolynomialMap c t i j hij r hr v)
    (splitFormalPolynomialMap_ker c t i j hij r hr v)

/-- Polynomial numerators of the lifted four equations on the projection fibre. -/
def splitFourNormalGenerators : Fin 4 → MvPolynomial (Fin 4) N :=
  fun k ↦ splitProjectionPolynomialMap c t
    (ambientJacobianEquations 0 i j hij r hr (fourNormalIndex k))

theorem fourNormalSplitMap_generators (k : Fin 4) :
    fourNormalSplitMap c t i j hij r hr v (fourNormalGenerators 0 i j hij r hr v k) =
      algebraMap (MvPolynomial (Fin 4) N) (SplitNormalizedRing c t i j hij r hr v)
        (splitFourNormalGenerators c t i j hij r hr k) :=
  splitFormalPolynomialMap_algebraMap c t i j hij r hr v _

end SplitProjection

section CurvePoint

variable {N : Type} [CommRing N]

private def curvePointCoefficients (q : curveAffineRing0 →+* N) : PfaffianField →+* N :=
  q.comp ((curveAffineQuotient 0).toRingHom.comp MvPolynomial.C)

private def curvePointCoordinates (q : curveAffineRing0 →+* N) : Fin 4 → N :=
  fun k ↦ q (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))

private theorem splitProjectionPolynomialMap_eval_curvePoint (q : curveAffineRing0 →+* N) :
    (MvPolynomial.eval (curvePointCoordinates q)).comp
        (splitProjectionPolynomialMap (curvePointCoefficients q) (q curveAffineCoordinate0)) =
      q.comp (curveAffineQuotient 0).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [splitProjectionPolynomialMap, curvePointCoefficients]
  · intro k
    have hn := congrArg q (curveAffineQuotient_normalization 0)
    simp only [projectionForms, Fin.isValue, Matrix.cons_val_zero, map_add, map_one] at hn
    fin_cases k <;>
      simp [splitProjectionPolynomialMap, splitProjectionCoordinates, curvePointCoordinates,
        curveAffineCoordinate0, projectionForms]
    · linear_combination -hn
    · ring

private theorem splitFourNormalGenerators_eval_curvePoint (q : curveAffineRing0 →+* N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (k : Fin 4) :
    MvPolynomial.eval (curvePointCoordinates q)
      (splitFourNormalGenerators (curvePointCoefficients q) (q curveAffineCoordinate0)
        i j hij r hr k) = 0 := by
  have he := RingHom.congr_fun (splitProjectionPolynomialMap_eval_curvePoint q)
    (ambientJacobianEquations 0 i j hij r hr (fourNormalIndex k))
  exact he.trans (by
    change q (curveAffineQuotient 0 _) = 0
    rw [show curveAffineQuotient 0
      (ambientJacobianEquations 0 i j hij r hr (fourNormalIndex k)) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (ambientJacobianEquations_mem_curveAffineIdeal 0 i j hij r hr _), map_zero])

/-- The actual split component point, before choosing a smooth incidence chart. -/
def componentPointMap (D : CurveTraceData) [Algebra (RatFunc PfaffianField) N]
    (sigma : D.E →ₐ[RatFunc PfaffianField] N) : curveAffineRing0 →+* N :=
  sigma.toRingHom.comp (D.generic.toRingHom.comp
    ((@AlgEquiv.toRingEquiv GenericField curveOverlapRing
      (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _
        curveOverlapSecEquiv).toRingHom.comp curveOverlapMap0))

theorem componentPointMap_coordinates (D : CurveTraceData) [Algebra (RatFunc PfaffianField) N]
    (sigma : D.E →ₐ[RatFunc PfaffianField] N) (k : Fin 4) :
    componentPointMap D sigma (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k))) =
      componentSplitCoordinates D sigma k := rfl

/-- The lifted equations on the actual split point's projection fibre. -/
def componentFourNormalGenerators (D : CurveTraceData) [Algebra (RatFunc PfaffianField) N]
    (sigma : D.E →ₐ[RatFunc PfaffianField] N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) :
    Fin 4 → MvPolynomial (Fin 4) N :=
  splitFourNormalGenerators (curvePointCoefficients (componentPointMap D sigma))
    (componentPointMap D sigma curveAffineCoordinate0) i j hij r hr

theorem componentFourNormalGenerators_eval (D : CurveTraceData)
    [Algebra (RatFunc PfaffianField) N] (sigma : D.E →ₐ[RatFunc PfaffianField] N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (k : Fin 4) :
    MvPolynomial.eval (componentSplitCoordinates D sigma)
      (componentFourNormalGenerators D sigma i j hij r hr k) = 0 :=
  splitFourNormalGenerators_eval_curvePoint (componentPointMap D sigma) i j hij r hr k

end CurvePoint

section PointMatrix

variable {N : Type} [CommRing N]

/-- The relative Jacobian, with the same row order as the four equations. -/
def fourPointJacobian (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N) :
    Matrix (Fin 4) (Fin 4) N :=
  fun i j ↦ MvPolynomial.eval a (MvPolynomial.pderiv j (f i))

private theorem exists_fourPointMatrix (a : Fin 4 → N)
    (f : Fin 4 → MvPolynomial (Fin 4) N) (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) N),
      M.mulVec (fourTranslatedCoordinate a) = f := by
  have hrow (i : Fin 4) : f i ∈ Ideal.span (Set.range (fourTranslatedCoordinate a)) := by
    rw [fourTranslatedPointIdeal_eq_ker]
    exact hf i
  choose M hM using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hrow i)
  exact ⟨M, funext hM⟩

/-- Coefficients expressing the equations in the translated point coordinates. -/
def fourPointMatrix (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) N) :=
  (exists_fourPointMatrix a f hf).choose

theorem fourPointMatrix_mulVec (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    (fourPointMatrix a f hf).mulVec (fourTranslatedCoordinate a) = f :=
  (exists_fourPointMatrix a f hf).choose_spec

/-- At the point, every such coefficient matrix is the relative Jacobian. -/
theorem fourPointMatrix_eval (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    (fourPointMatrix a f hf).map (MvPolynomial.eval a) = fourPointJacobian a f := by
  ext i j
  have h := congrArg (fun p ↦ MvPolynomial.eval a (MvPolynomial.pderiv j p))
    (congrFun (fourPointMatrix_mulVec a f hf) i)
  simpa [Matrix.mulVec, dotProduct, Derivation.leibniz, fourTranslatedCoordinate,
    MvPolynomial.pderiv_C, Pi.single_apply, apply_ite, fourPointJacobian] using h

/-- The principal neighbourhood on which the coefficient matrix is invertible. -/
abbrev FourPointNeighborhood (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :=
  Localization.Away (fourPointMatrix a f hf).det

/-- The coefficient matrix on its explicit determinant neighbourhood. -/
def fourPointLocalizedMatrix (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    Matrix (Fin 4) (Fin 4) (FourPointNeighborhood a f hf) :=
  (fourPointMatrix a f hf).map
    (algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf))

theorem fourPointLocalizedMatrix_det_isUnit
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    IsUnit (fourPointLocalizedMatrix a f hf).det := by
  change IsUnit (((algebraMap (MvPolynomial (Fin 4) N)
    (FourPointNeighborhood a f hf)).mapMatrix (fourPointMatrix a f hf)).det)
  rw [← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (fourPointMatrix a f hf).det

theorem fourPointLocalizedMatrix_mulVec
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    (fourPointLocalizedMatrix a f hf).mulVec
        (algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf) ∘
          fourTranslatedCoordinate a) =
      algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf) ∘ f := by
  exact (funext ((algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf)).map_mulVec
    (fourPointMatrix a f hf) (fourTranslatedCoordinate a))).symm.trans
      (congrArg (fun t ↦ algebraMap (MvPolynomial (Fin 4) N)
        (FourPointNeighborhood a f hf) ∘ t) (fourPointMatrix_mulVec a f hf))

theorem fourPointNeighborhood_span_eq
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    Ideal.span (Set.range
        (algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf) ∘ f)) =
      Ideal.span (Set.range
        (algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf) ∘
          fourTranslatedCoordinate a)) := by
  rw [← fourPointLocalizedMatrix_mulVec a f hf]
  exact span_range_mulVec_eq_of_isUnit_det _ (fourPointLocalizedMatrix_det_isUnit a f hf) _

end PointMatrix

section NonsingularPoint

variable {N : Type} [Field N]

theorem fourPointMatrix_det_eval
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0) :
    MvPolynomial.eval a (fourPointMatrix a f hf).det = (fourPointJacobian a f).det :=
  ((MvPolynomial.eval a).map_det _).trans
    (congrArg Matrix.det (fourPointMatrix_eval a f hf))

/-- A nonsingular point survives the determinant localization. -/
def fourPointNeighborhoodPoint
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0)
    (hJ : (fourPointJacobian a f).det ≠ 0) : FourPointNeighborhood a f hf →+* N :=
  IsLocalization.Away.lift (fourPointMatrix a f hf).det
    (IsUnit.mk0 _ ((fourPointMatrix_det_eval a f hf).symm ▸ hJ))

theorem fourPointNeighborhoodPoint_algebraMap
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0)
    (hJ : (fourPointJacobian a f).det ≠ 0) (p : MvPolynomial (Fin 4) N) :
    fourPointNeighborhoodPoint a f hf hJ
        (algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf) p) =
      MvPolynomial.eval a p :=
  IsLocalization.Away.lift_eq _ _ p

end NonsingularPoint

section PointClass

variable {K N : Type} [Field K] [CharZero K] [CommRing N]
variable {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
variable {s : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X} [IsOpenImmersion j]

/-- The constructed matrix compares the ordered four-normal classes on its
determinant neighbourhood, with a fixed complementary immersion. -/
theorem fourPoint_localRegularImmersionClass_eq
    (hj : j ≫ s = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0)
    (r : FourPointNeighborhood a f hf →+* Sec s ⊤)
    (t u : Fin 4 → Sec s ⊤)
    (htuple : t = r ∘ algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf) ∘
      fourTranslatedCoordinate a)
    (huple : u = r ∘ algebraMap (MvPolynomial (Fin 4) N) (FourPointNeighborhood a f hf) ∘ f)
    (ht : basicOpenSup s t = j.opensRange) (hu : basicOpenSup s u = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity s j.opensRange 8) :
    localRegularImmersionClassOn hj hTop u hu hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  have hM : IsUnit ((fourPointLocalizedMatrix a f hf).map r).det := by
    change IsUnit ((r.mapMatrix (fourPointLocalizedMatrix a f hf)).det)
    rw [← RingHom.map_det]
    exact (fourPointLocalizedMatrix_det_isUnit a f hf).map r
  have htrans : ((fourPointLocalizedMatrix a f hf).map r).mulVec t = u := by
    rw [htuple, huple]
    exact (funext (r.map_mulVec _ _)).symm.trans
      (congrArg (fun v ↦ r ∘ v) (fourPointLocalizedMatrix_mulVec a f hf))
  have ht' : basicOpenSup s (((fourPointLocalizedMatrix a f hf).map r).mulVec t) =
      j.opensRange := htrans.symm ▸ hu
  exact (localRegularImmersionClassOn_congr hj hTop _ _ hu ht' hX hY htrans.symm).trans
    (localRegularImmersionClass_eq_of_matrix hj hTop t ht _ hM ht' hX hY hp)

end PointClass

section ActualSupportedCocycle

abbrev incidenceGysinComplex : KComplex GenericField :=
  KComplex.fib (ambientRestriction projectiveDivisorRestrictionHom)

private def incidenceLogProjection : KChainMap incidenceLogComplex incidenceGysinComplex :=
  doubleFiberProjection projectiveHypersurfaceDivisorData.incl1
    projectiveRestrictedDivisorData.incl1 (ambientRestriction projectiveDivisorRestrictionHom)
    projectiveDivisorRestrictionHom.logPullback projectiveDivisorRestrictionHom.incl1_natural

/-- Both the ambient entry and the support-complement primitive are retained. -/
def incidenceGysinCocycle (w : incidenceLogComplex.obj 12) : incidenceGysinComplex.obj 12 :=
  incidenceLogProjection.f 12 w

theorem incidenceGysinCocycle_entries (w : incidenceLogComplex.obj 12) :
    incidenceGysinCocycle w = (w.1.1, w.2.1) := rfl

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

theorem incidenceGysinCocycle_closed (w : incidenceLogComplex.obj 12)
    (hw : incidenceLogComplex.d 12 w = 0) :
    incidenceGysinComplex.d 12 (incidenceGysinCocycle w) = 0 := by
  change incidenceGysinComplex.d 12 (incidenceLogProjection.f 12 w) = 0
  rw [KChainMap.comm_apply, hw, map_zero]

end ActualSupportedCocycle

end QcrGysinBTFourNormalClose
