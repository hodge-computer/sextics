import Proposal.QcrGysinBTFourNormalClose

/-!
# Smooth-chart coverage and the two-entry logarithmic projection

Every split component point belongs to one of the frozen smooth incidence charts.
The projection of a closed logarithmic double-fiber cocycle is identified on
cohomology, retaining its support-complement primitive.

The relative Jacobian assertion for arbitrary `CurveTraceData` is not established:
`CurveTraceData.generic` is a `GenericField` algebra map, with no stated compatibility
with the generic projection fiber or the separate rational-function algebra structure.
The compatible ordered four-normal representative of the actual supported cup also
remains to be constructed. The projection identities below prescribe no such
coordinate representative.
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

open QcrGysinBTFourNormalClose
open QcrHypersurfaceResidue (SmoothDivisorData SmoothDivisorHom)

namespace QcrGysinBTFourNormalSeal

/-- Coefficients induced by a point of the affine curve chart. -/
def curvePointCoefficients {N : Type} [CommRing N]
    (q : curveAffineRing0 →+* N) : PfaffianField →+* N :=
  q.comp ((curveAffineQuotient 0).toRingHom.comp MvPolynomial.C)

/-- Split projection evaluation agrees with evaluation on the actual curve. -/
theorem splitProjectionPolynomialMap_eval_componentPoint
    (D : CurveTraceData) {N : Type} [CommRing N]
    [Algebra (RatFunc PfaffianField) N] (sigma : D.E →ₐ[RatFunc PfaffianField] N) :
    (MvPolynomial.eval (componentSplitCoordinates D sigma)).comp
      (splitProjectionPolynomialMap (curvePointCoefficients (componentPointMap D sigma))
        (componentPointMap D sigma curveAffineCoordinate0)) =
      (componentPointMap D sigma).comp (curveAffineQuotient 0).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [splitProjectionPolynomialMap, curvePointCoefficients]
  · intro k
    have hn := congrArg (componentPointMap D sigma) (curveAffineQuotient_normalization 0)
    simp only [projectionForms, Fin.isValue, Matrix.cons_val_zero, map_add, map_one] at hn
    fin_cases k <;>
      simp [splitProjectionPolynomialMap, splitProjectionCoordinates,
        ← componentPointMap_coordinates, curveAffineCoordinate0, projectionForms]
    · linear_combination -hn
    · ring

/-- Every component point lies in one of the frozen smooth incidence charts. -/
theorem exists_smoothChart_denominator_ne_zero
    (D : CurveTraceData) {N : Type} [Field N]
    [Algebra (RatFunc PfaffianField) N] (sigma : D.E →ₐ[RatFunc PfaffianField] N) :
    ∃ i j : Fin 5, ∃ hij : i ≠ j, ∃ r : Fin 6,
      ∃ hr : r ∈ pivotCurveIndices i j, ∃ v : Fin 6,
        MvPolynomial.eval (componentSplitCoordinates D sigma)
          (splitProjectionPolynomialMap (curvePointCoefficients (componentPointMap D sigma))
            (componentPointMap D sigma curveAffineCoordinate0)
            (formalRefinementDenominator 0 i j hij r hr v)) ≠ 0 := by
  let q := componentPointMap D sigma
  let z : curveAffineScheme 0 := ⟨RingHom.ker q, RingHom.ker_isPrime q⟩
  obtain ⟨i, j, hij, r, hr, v, hv⟩ := exists_smoothDenominator_notMem 0 z
  refine ⟨i, j, hij, r, hr, v, ?_⟩
  exact (RingHom.congr_fun (splitProjectionPolynomialMap_eval_componentPoint D sigma)
    (formalRefinementDenominator 0 i j hij r hr v)).symm ▸ hv

attribute [local irreducible] SmoothDivisorData.logComplex SmoothDivisorData.incl1
attribute [local irreducible] SmoothDivisorData.shift2Z SmoothDivisorData.fibResMap
attribute [local irreducible] SmoothDivisorHom.logPullback SmoothDivisorHom.shift2ZPullback
attribute [local irreducible] doubleFiberProjection KComplex.fibSwap
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

/-- Canonical-cover transport of the projected double-fiber class. -/
def incidenceProjectedClass (w : incidenceGysinComplex.H 12) :
    H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
      hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 :=
  H_dR_support_equiv rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement)
    projectiveHypersurfaceDivisorData.covM projectiveRestrictedDivisorData.covM
    projectiveDivisorRestrictionHom.ρ projectiveDivisorRestrictionHom.hρM 12 w

/-- Projection from the logarithmic double fiber to the ambient support fiber. -/
def incidenceLogProjection : KChainMap incidenceLogComplex incidenceGysinComplex :=
  doubleFiberProjection projectiveHypersurfaceDivisorData.incl1
    projectiveRestrictedDivisorData.incl1 (ambientRestriction projectiveDivisorRestrictionHom)
    projectiveDivisorRestrictionHom.logPullback projectiveDivisorRestrictionHom.incl1_natural

/-- The cover-level projection agrees with the frozen two-entry cocycle. -/
theorem incidenceLogProjection_f (w : incidenceLogComplex.obj 12) :
    incidenceLogProjection.f 12 w = incidenceGysinCocycle w := rfl

/-- Projection on cohomology preserves both entries of a closed double fiber. -/
theorem incidenceLogProjection_mkH (w : incidenceLogComplex.obj 12)
    (hw : incidenceLogComplex.d 12 w = 0) :
    incidenceLogProjection.mapH 12 (incidenceLogComplex.mkH 12 w hw) =
      incidenceGysinComplex.mkH 12 (incidenceGysinCocycle w)
        (incidenceGysinCocycle_closed w hw) := by
  rw [KChainMap.mapH_mkH]
  rfl

end QcrGysinBTFourNormalSeal
