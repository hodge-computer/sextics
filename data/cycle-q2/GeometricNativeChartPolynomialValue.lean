import Proposal.GeometricMonicGenericSupport

/-! # Polynomial evaluation on the spatially normalized generic chart -/
noncomputable section
namespace CycleQ2NativeChartPolynomialValue

open MvPolynomial CycleQ2GeometricHodgeThreefold CycleQ2HodgeEuler
open CycleQ2LiteralIncidenceNormalizedSlice (rawToMonic MonicRing universal_equation)
open CycleQ2MonicGenericAmbientChart (rawPoint K genericCoeff)
open CycleQ2MonicGenericAmbientChartBaseChange (tensorChartEquiv_tmul)
open CycleQ2MonicGenericAmbientDomain (integralChartEquiv integralToGeneric)
open CycleQ2NormalWeightedCotangent (Cubic A cubicIso)
open CycleQ2NativeFrameResidue (polynomialValue patchPolynomial spatialNormal)
open CycleQ2NativeNormalResidue (Patch)
open CycleQ2MonicWeightedAffineEquation (Coeff separate universalEquation)
open CycleQ2WeightedPoleThree (PolynomialRing)
open CycleQ2GenericWeightedSpatialDenominator (universalAffine)
open CycleQ2UniversalWeightedTransfer (separate_universal)
open CycleQ2MonicWeightedPrimitiveSpecialization (projection)

open CycleQ2IncidenceNormalForm (normalizedFullSextic FullSexticTailIndex)

/-- The generic model uses the coefficientwise specialization of the literal monic sextic. -/
theorem generic_equation : equation (genericCoeff.comp rawPoint) =
    MvPolynomial.map (algebraMap Coeff K)
      (normalizedFullSextic (fun e : FullSexticTailIndex => (X e : Coeff))) := by
  calc
    _ = MvPolynomial.map (algebraMap Coeff K) (MvPolynomial.map rawToMonic (equation rawPoint)) := by
      simp only [equation, map_map]; rfl
    _ = _ := by rw [CycleQ2GeometricHodgeThreefoldIncidence.equation_eq, universal_equation]

/-- Separating the last coordinate sends the dehomogenized polynomial class to
the defining projection on the native monic cubic. -/
theorem polynomial_class (p : PolynomialRing) :
    (AdjoinRoot.algEquivOfEq MonicRing _ _ separate_universal.symm)
      (integralChartEquiv (chartMap (rawToMonic.comp rawPoint) 0 p)) = projection universalAffine p := by
  change (AdjoinRoot.algEquivOfEq MonicRing _ _ separate_universal.symm)
    (AdjoinRoot.mk universalEquation (separate p)) = AdjoinRoot.mk (separate universalAffine) (separate p)
  rw [AdjoinRoot.coe_algEquivOfEq, AdjoinRoot.coe_algHomOfDvd]
  exact AdjoinRoot.aeval_eq _

/-- Taking the class in the generic chart quotient, separating the cubic
coordinate and then localizing gives the native value of every polynomial. -/
theorem polynomialValue_eq (p : PolynomialRing) :
    algebraMap Cubic A (cubicIso (chartMap (genericCoeff.comp rawPoint) 0
      (MvPolynomial.map (algebraMap Coeff K) p))) = polynomialValue p := by
  let e := integralChartEquiv.trans
    (AdjoinRoot.algEquivOfEq MonicRing _ _ separate_universal.symm)
  let z := chartMap (rawToMonic.comp rawPoint) 0 p
  have hz : e z = projection universalAffine p := polynomial_class p
  change _ = algebraMap Cubic A (cubicIso (integralToGeneric (e.symm (projection universalAffine p))))
  rw [← hz, e.symm_apply_apply]
  exact congrArg (fun v => algebraMap Cubic A (cubicIso v))
    (tensorChartEquiv_tmul (S := K) (rawToMonic.comp rawPoint) 0 p).symm

/-- Evaluation of arbitrary polynomials with generic coefficients agrees with
restriction along the native chart and both localizations. -/
theorem spatial_evaluation (g : A) (p : MvPolynomial (Fin 4) K) :
    algebraMap A (Patch (g * spatialNormal)) (algebraMap Cubic A
      (cubicIso (chartMap (genericCoeff.comp rawPoint) 0 p))) =
        aeval (fun i : Fin 4 => patchPolynomial g (X i)) p := by
  let e := (IsScalarTower.toAlgHom K A (Patch (g * spatialNormal))).comp
    ((IsScalarTower.toAlgHom K Cubic A).comp
      (cubicIso.toAlgHom.comp (chartMap (genericCoeff.comp rawPoint) 0)))
  have h : e = aeval (fun i : Fin 4 => patchPolynomial g (X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    change algebraMap A (Patch (g * spatialNormal)) (algebraMap Cubic A
      (cubicIso (chartMap (genericCoeff.comp rawPoint) 0 (X i)))) =
      algebraMap A (Patch (g * spatialNormal)) (polynomialValue (X i))
    apply congrArg (algebraMap A (Patch (g * spatialNormal)))
    simpa only [map_X] using polynomialValue_eq (X i)
  exact DFunLike.congr_fun h p

/-- Homogeneous evaluation on the native chart sends `x₀` to one and each
successor coordinate to its native dehomogenized value. -/
theorem homogeneous_evaluation (g : A) (p : MvPolynomial (Fin 5) Coeff) :
    aeval (Fin.cases (1 : Patch (g * spatialNormal)) (fun i : Fin 4 => patchPolynomial g (X i)))
      (MvPolynomial.map (algebraMap Coeff K) p) =
        patchPolynomial g (CycleQ2MonicWeightedAffineEquation.chart p) := by
  let y := fun i : Fin 4 => patchPolynomial g (X i)
  calc
    _ = aeval y (CycleQ2MonicWeightedAffineEquation.chart (MvPolynomial.map (algebraMap Coeff K) p)) :=
      (CycleQ2WeightedAffineChartJets.eval_chart (algebraMap K (Patch (g * spatialNormal))) y _).symm
    _ = _ := by
      rw [← CycleQ2WeightedAffineChartJets.map_chart, ← spatial_evaluation, polynomialValue_eq]
      rfl

/-- The normal defining the first spatial gradient open restricts to its
already-inverted value in the native chart. -/
theorem spatial_normal_eq (g : A) :
    algebraMap A (Patch (g * spatialNormal)) (algebraMap Cubic A
      (cubicIso (chartMap (genericCoeff.comp rawPoint) 0 (pderiv 0 (F (genericCoeff.comp rawPoint) 0))))) =
        algebraMap A (Patch (g * spatialNormal)) spatialNormal := by
  have h : F (genericCoeff.comp rawPoint) 0 =
      MvPolynomial.map (algebraMap Coeff K) universalAffine := by
    change dehom 0 (equation (genericCoeff.comp rawPoint)) = _
    rw [generic_equation, ← CycleQ2MonicWeightedAffineEquation.chart_eq_dehom]
    exact (CycleQ2WeightedAffineChartJets.map_chart _ _).symm
  have hd : pderiv 0 (F (genericCoeff.comp rawPoint) 0) =
      MvPolynomial.map (algebraMap Coeff K) (pderiv 0 universalAffine) :=
    (congrArg (pderiv (0 : Fin 4)) h).trans pderiv_map
  rw [hd, polynomialValue_eq]
  rfl

end CycleQ2NativeChartPolynomialValue

#print axioms CycleQ2NativeChartPolynomialValue.polynomialValue_eq

#print axioms CycleQ2NativeChartPolynomialValue.spatial_evaluation

#print axioms CycleQ2NativeChartPolynomialValue.spatial_normal_eq

#print axioms CycleQ2NativeChartPolynomialValue.homogeneous_evaluation
