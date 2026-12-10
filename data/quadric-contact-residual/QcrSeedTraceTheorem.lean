import Proposal.QcrSeedTraceSealed

/-!
# Scalar residues of the concrete Griffiths trace

The actual two-open lift is compared with the multiplication trace of its integral
differential coordinate, retaining the reciprocal-coordinate differential factor.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceTheorem

open CategoryTheory AlgebraicGeometry TopologicalSpace
open QcrMonomials QcrSymbols QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence
open QcrEtaleCharts QcrHodgeFrame QcrTraceForm QcrTraceFormInstance
open QcrSeedBindingConcrete QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete QcrSeedTraceSealed HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

attribute [local instance] curveOverlapAlgK curveAffineAlgK

abbrev ConcretePrime := { P : Ideal curveFiberAlgebra // P ∈ curveMaximalIdeals }

def componentData (m : ConcretePrime) : CurveTraceData :=
  curveTraceDataOfPrime m.val ((mem_curveMaximalIdeals m.val).mp m.property)

abbrev Component (m : ConcretePrime) := (componentData m).E

instance componentFieldAlgebra (m : ConcretePrime) : Algebra PfaffianField (Component m) :=
  ((algebraMap (RatFunc PfaffianField) (Component m)).comp
    (algebraMap PfaffianField (RatFunc PfaffianField))).toAlgebra

instance componentPolynomialAlgebra (m : ConcretePrime) :
    Algebra (Polynomial PfaffianField) (Component m) :=
  ((algebraMap (RatFunc PfaffianField) (Component m)).comp
    (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField))).toAlgebra

instance componentFieldTower (m : ConcretePrime) :
    IsScalarTower PfaffianField (RatFunc PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq (R := PfaffianField) (S := RatFunc PfaffianField)
    (A := Component m) fun _ ↦ rfl

instance componentPolynomialTower (m : ConcretePrime) :
    IsScalarTower (Polynomial PfaffianField) (RatFunc PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial PfaffianField) (S := RatFunc PfaffianField)
    (A := Component m) fun _ ↦ rfl

instance componentBaseFieldTower (m : ConcretePrime) :
    IsScalarTower GenericField PfaffianField (Component m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance componentBasePolynomialTower (m : ConcretePrime) :
    IsScalarTower GenericField (Polynomial PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance componentFieldPolynomialTower (m : ConcretePrime) :
    IsScalarTower PfaffianField (Polynomial PfaffianField) (Component m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

def componentQuotient (m : ConcretePrime) : curveFiberAlgebra →+* Component m :=
  Ideal.Quotient.mk m.val

def componentBaseMap (m : ConcretePrime) :
    RatFunc PfaffianField →ₐ[GenericField] Component m :=
  IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) (Component m)

def componentFromGeneric (m : ConcretePrime) :
    GenericProjectionFiber →ₐ[GenericField] Component m where
  toRingHom := (componentQuotient m).comp genericProjectionFiberEquiv.toRingHom
  commutes' k := by
    change componentQuotient m (genericProjectionFiberEquiv
      (algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap GenericField GenericFunctionField k))) = _
    rw [genericProjectionFiberEquiv.commutes]
    change componentQuotient m (algebraMap (RatFunc PfaffianField) curveFiberAlgebra
      (ratFuncInv (algebraMap GenericField (RatFunc PfaffianField) k))) = _
    have he : ratFuncInv (algebraMap GenericField (RatFunc PfaffianField) k) =
        algebraMap GenericField (RatFunc PfaffianField) k :=
      (ratFuncInv.restrictScalars GenericField).commutes k
    rw [he]
    rfl

theorem componentFromGeneric_base (m : ConcretePrime) :
    (componentFromGeneric m).comp
        (IsScalarTower.toAlgHom GenericField GenericFunctionField GenericProjectionFiber) =
      (componentBaseMap m).comp (ratFuncInv.restrictScalars GenericField).toAlgHom := by
  ext r
  change componentQuotient m (genericProjectionFiberEquiv
    (algebraMap GenericFunctionField GenericProjectionFiber r)) = _
  rw [genericProjectionFiberEquiv.commutes]
  rfl

theorem componentFromGeneric_overlap (m : ConcretePrime) :
    (componentFromGeneric m).comp genericOverlapSecHom = (componentData m).generic := by
  ext x
  have he := RingHom.congr_fun genericFiberToReciprocal_overlap
    (curveOverlapEquiv (curveOverlapSecEquiv.symm x))
  change genericFiberToReciprocal (genericOverlap1Map (curveOverlapEquiv (curveOverlapSecEquiv.symm x))) =
    curveOverlapToFiberRing (curveOverlapEquiv.symm (curveOverlapEquiv (curveOverlapSecEquiv.symm x))) at he
  rw [AlgEquiv.symm_apply_apply] at he
  exact congrArg (componentQuotient m) he

theorem componentFromGeneric_topForm (m : ConcretePrime) :
    deRhamMap (componentFromGeneric m) 3 genericFiberTopForm =
      deRhamMap (componentBaseMap m) 3
        (deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3 ratFuncTopForm) := by
  rw [genericFiberTopForm, ← LinearMap.comp_apply, ← deRhamMap_comp,
    componentFromGeneric_base]
  exact LinearMap.congr_fun (deRhamMap_comp (componentBaseMap m)
    (ratFuncInv.restrictScalars GenericField).toAlgHom 3) ratFuncTopForm

/-- The individual differential traces have the same reciprocal coordinate factor. -/
theorem component_pullback_trace (m : ConcretePrime) (a : Fin 33) :
    finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
        (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf) =
      Algebra.trace (RatFunc PfaffianField) (Component m)
          (componentFromGeneric m (integralToGeneric (integralGriffithsRatio a))) •
        deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3 ratFuncTopForm := by
  rw [← componentFromGeneric_overlap, deRhamMap_comp, LinearMap.comp_apply,
    pullbackGammaTwoOpenLift_generic, deRhamMap_smul, componentFromGeneric_topForm]
  exact finiteDiffTrace_smul_map GenericField (RatFunc PfaffianField) (Component m) 3 _ _

def concretePrimeEquiv : ConcretePrime ≃ MaximalSpectrum curveFiberAlgebra where
  toFun m := ⟨m.val, (mem_curveMaximalIdeals m.val).mp m.property⟩
  invFun m := ⟨m.asIdeal, (mem_curveMaximalIdeals m.asIdeal).mpr m.isMaximal⟩
  left_inv _ := rfl
  right_inv _ := rfl

def componentAlgEquiv (m : ConcretePrime) :
    (curveFiberAlgebra ⧸ m.val) ≃ₐ[RatFunc PfaffianField] Component m where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem component_trace_sum (x : curveFiberAlgebra) :
    (∑ m : ConcretePrime, Algebra.trace (RatFunc PfaffianField) (Component m)
      (componentQuotient m x)) = Algebra.trace (RatFunc PfaffianField) curveFiberAlgebra x := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum curveFiberAlgebra)
  rw [curveFiberAlgebra_trace_eq_sum_of_isReduced curveFiberAlgebra_isReduced]
  apply Fintype.sum_equiv concretePrimeEquiv
  intro m
  exact Algebra.trace_eq_of_algEquiv (componentAlgEquiv m) (Ideal.Quotient.mk m.val x)

theorem concrete_differential_trace (a : Fin 33) :
    (∑ m : ConcretePrime, finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
      (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf)) =
      deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3
        ((show RatFunc PfaffianField from Algebra.trace GenericFunctionField GenericProjectionFiber
          (integralToGeneric (integralGriffithsRatio a))) • ratFuncTopForm) := by
  simp only [component_pullback_trace, ← Finset.sum_smul]
  have he := component_trace_sum (genericProjectionFiberEquiv
    (integralToGeneric (integralGriffithsRatio a)))
  change (∑ m : ConcretePrime, Algebra.trace (RatFunc PfaffianField) (Component m)
    (componentQuotient m (genericProjectionFiberEquiv (integralToGeneric (integralGriffithsRatio a))))) • _ = _
  rw [he, genericProjectionFiber_trace]
  exact (deRhamMap_smul (ratFuncInv.restrictScalars GenericField).toAlgHom 3 _ ratFuncTopForm).symm

theorem concreteCurveResidue_eq_trace_sum
    (θ : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    concreteCurveResidue.residue θ =
      (ratFuncExpand (∑ m : ConcretePrime,
        finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
          (deRhamMap (componentData m).generic 3 θ))).coeff (-1) := by
  simp only [concreteCurveResidue, twoOpenResidueSum, LinearMap.sum_apply]
  change (∑ m ∈ curveMaximalIdeals.attach,
    (ratFuncExpand (finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
      (deRhamMap (componentData m).generic 3 θ))).coeff (-1)) = _
  simp only [map_sum, HahnSeries.coeff_sum]
  rfl

/-- Concrete scalar coefficients are residues of the reciprocal multiplication trace. -/
theorem concreteTraceCoeff_eq_reciprocal_residue (a : Fin 33) :
    concreteTraceCoeff a =
      (ratFuncToLaurent
        (ratFuncInv (Algebra.trace GenericFunctionField GenericProjectionFiber
            (integralToGeneric (integralGriffithsRatio a))) *
          -((algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)⁻¹ ^ 2))).coeff (-1) := by
  have he : concreteTraceForm a =
      (ratFuncExpand (deRhamMap (ratFuncInv.restrictScalars GenericField).toAlgHom 3
        ((show RatFunc PfaffianField from Algebra.trace GenericFunctionField GenericProjectionFiber
          (integralToGeneric (integralGriffithsRatio a))) • ratFuncTopForm))).coeff (-1) := by
    rw [concreteTraceForm_eq_chartOverlap, concreteCurveResidue_eq_trace_sum]
    exact congrArg (fun ω ↦ (ratFuncExpand ω).coeff (-1)) (concrete_differential_trace a)
  have ht : ratFuncTopCoord ratFuncTopForm = 1 := by
    rw [← ratFuncDeRhamBasis3_coord_top]
    simp only [ratFuncTopForm, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have hc (r : RatFunc PfaffianField) :
      pfaffianTopCoord ((ratFuncExpand (r • ratFuncTopForm)).coeff (-1)) =
        (ratFuncToLaurent r).coeff (-1) := by
    simp only [ratFuncExpand_coeff, map_smul, ht, smul_eq_mul, mul_one, pfaffianTopCoord_topForm]
  change pfaffianTopCoord (concreteTraceForm a) = _
  rw [he, reciprocal_deRham_smul_topForm]
  exact hc _

/-- A differential regular on the first affine chart has polynomial trace coordinate. -/
theorem component_chart0_trace_polynomial (m : ConcretePrime)
    (θ : deRhamSec curveToK curveOpen0 3) :
    ∃ P : Polynomial PfaffianField,
      ratFuncTopCoord (finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
        (deRhamMap (componentData m).generic 3 (deRhamSecRes curveToK inf_le_left 3 θ))) =
        algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P := by
  let e₀ := (curveChartSecEquiv 0).toRingEquiv
  let : Algebra (Polynomial PfaffianField) (Sec curveToK curveOpen0) :=
    (e₀.toRingHom.comp (algebraMap (Polynomial PfaffianField) curveAffineRing0)).toAlgebra
  have : Module.Finite (Polynomial PfaffianField) (Sec curveToK curveOpen0) := by
    let f : curveAffineRing0 →ₗ[Polynomial PfaffianField] Sec curveToK curveOpen0 :=
      { toFun := e₀
        map_add' := map_add _
        map_smul' := fun c x ↦ by
          change e₀ (algebraMap (Polynomial PfaffianField) curveAffineRing0 c * x) =
            e₀ (algebraMap (Polynomial PfaffianField) curveAffineRing0 c) * e₀ x
          exact map_mul _ _ _ }
    exact Module.Finite.of_surjective f e₀.surjective
  let φ := (componentData m).generic.comp (secRes curveToK
    (inf_le_left : curveOpen0 ⊓ curveOpen1 ≤ curveOpen0))
  have hp (P : Polynomial PfaffianField) :
      φ (algebraMap (Polynomial PfaffianField) (Sec curveToK curveOpen0) P) =
        algebraMap (Polynomial PfaffianField) (Component m) P := by
    change componentQuotient m (curveOverlapToFiberRing (curveOverlapSecEquiv.symm
      (secRes curveToK inf_le_left (curveChartSecEquiv 0
        (algebraMap (Polynomial PfaffianField) curveAffineRing0 P))))) = _
    rw [curveOverlapSecEquiv_res0, AlgEquiv.symm_apply_apply, curveOverlapToFiberRing_map0,
      curveAffine0ToFiber, ← IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
        curveAffineRing0 curveFiberAlgebra,
      IsScalarTower.algebraMap_apply (Polynomial PfaffianField) (RatFunc PfaffianField) curveFiberAlgebra]
    rfl
  have hθ : deRhamMap (componentData m).generic 3 (deRhamSecRes curveToK inf_le_left 3 θ) =
      deRhamMap φ 3 θ := by
    rw [deRhamSecRes, ← LinearMap.comp_apply, ← deRhamMap_comp]
  rw [hθ]
  exact ratFuncTopCoord_finiteDiffTrace_mem_polynomial_of_finite φ hp θ

def projectionParameter : RatFunc PfaffianField :=
  algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X

def genericTraceScalar (a : Fin 33) : RatFunc PfaffianField :=
  Algebra.trace GenericFunctionField GenericProjectionFiber (integralToGeneric (integralGriffithsRatio a))

def reciprocalTraceScalar (a : Fin 33) : RatFunc PfaffianField :=
  ratFuncInv (genericTraceScalar a) * -(projectionParameter⁻¹ ^ 2)

def chart0RegularForm (a : Fin 33) : deRhamSec curveToK curveOpen0 3 :=
  weightedCocycleOverlap (chartHyperplaneCoefficient 0 0 le_rfl)
    (chartHyperplaneCoefficient 0 1 le_rfl)
    (chartCocycle (orbitPoly GenericField (B6 a)) 0 le_rfl)

theorem pullbackGammaTwoOpenLift_chart0 (a : Fin 33) :
    (pullbackGammaTwoOpenLift a).θ₀inf =
      (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
        Sec curveToK (curveOpen0 ⊓ curveOpen1)) ^ 25 •
        deRhamSecRes curveToK inf_le_left 3 (chart0RegularForm a) := by
  change chartOverlap (orbitPoly GenericField (B6 a)) le_rfl = _
  simp only [chartOverlap, chart0RegularForm, weightedCocycleOverlap, map_sum,
    deRhamSecRes_smul, map_mul, chartHyperplaneCoefficient_res, chartCocycle_res]

theorem component_projection (m : ConcretePrime) :
    (componentData m).generic (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) =
      algebraMap (RatFunc PfaffianField) (Component m) projectionParameter⁻¹ := by
  rw [← componentFromGeneric_overlap]
  change componentFromGeneric m (genericOverlapSecHom _) = _
  rw [genericOverlapSecHom_projection, integralToGeneric_projection]
  have he := AlgHom.congr_fun (componentFromGeneric_base m)
    (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X)
  change componentFromGeneric m (algebraMap GenericFunctionField GenericProjectionFiber _) =
    componentBaseMap m (ratFuncInv projectionParameter) at he
  rw [he]
  exact congrArg (componentBaseMap m) ratFuncInv_X

theorem component_trace_clear_denominator (m : ConcretePrime) (a : Fin 33) :
    finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
      (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf) =
      projectionParameter⁻¹ ^ 25 •
        finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
          (deRhamMap (componentData m).generic 3
            (deRhamSecRes curveToK inf_le_left 3 (chart0RegularForm a))) := by
  rw [pullbackGammaTwoOpenLift_chart0, deRhamMap_smul, map_pow, component_projection, ← map_pow]
  rw [IsScalarTower.algebraMap_smul (Component m), map_smul]

theorem reciprocalTraceScalar_eq_sum (a : Fin 33) :
    reciprocalTraceScalar a =
      ∑ m : ConcretePrime, ratFuncTopCoord
        (finiteDiffTrace GenericField (RatFunc PfaffianField) (Component m) 3
          (deRhamMap (componentData m).generic 3 (pullbackGammaTwoOpenLift a).θ₀inf)) := by
  have ht : ratFuncTopCoord ratFuncTopForm = 1 := by
    rw [← ratFuncDeRhamBasis3_coord_top]
    simp only [ratFuncTopForm, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have he := congrArg ratFuncTopCoord (concrete_differential_trace a)
  rw [map_sum, reciprocal_deRham_smul_topForm] at he
  change _ = ratFuncTopCoord (reciprocalTraceScalar a • ratFuncTopForm) at he
  rw [map_smul, ht, smul_eq_mul, mul_one] at he
  exact he.symm

/-- Clearing the explicit order-25 chart denominator makes the total trace polynomial. -/
theorem reciprocalTraceScalar_polynomial (a : Fin 33) :
    ∃ P : Polynomial PfaffianField, reciprocalTraceScalar a =
      projectionParameter⁻¹ ^ 25 * algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P := by
  classical
  choose P hP using fun m : ConcretePrime ↦ component_chart0_trace_polynomial m (chart0RegularForm a)
  refine ⟨∑ m, P m, ?_⟩
  rw [reciprocalTraceScalar_eq_sum]
  simp only [component_trace_clear_denominator, map_smul, hP, smul_eq_mul,
    map_sum, Finset.mul_sum]

theorem projectionParameter_ne_zero : projectionParameter ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial PfaffianField)
    (RatFunc PfaffianField)) (h.trans (map_zero _).symm))

theorem ratFuncInv_projectionParameter : ratFuncInv projectionParameter = projectionParameter⁻¹ :=
  ratFuncInv_X

def reversedNumerator (P : Polynomial PfaffianField) : Polynomial PfaffianField :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (P.natDegree - i)

theorem reversedNumerator_spec (P : Polynomial PfaffianField) :
    algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (reversedNumerator P) =
      projectionParameter ^ P.natDegree *
        ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) := by
  have hs : ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap PfaffianField (RatFunc PfaffianField) (P.coeff i) * (projectionParameter⁻¹) ^ i := by
    rw [ratFuncInv_poly]
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [hs, Finset.mul_sum]
  simp only [reversedNumerator, map_sum, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hp : projectionParameter ^ P.natDegree * (projectionParameter⁻¹) ^ i =
      projectionParameter ^ (P.natDegree - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (G₀ := RatFunc PfaffianField) projectionParameter_ne_zero, one_pow, mul_one]
  change algebraMap PfaffianField (RatFunc PfaffianField) (P.coeff i) *
    projectionParameter ^ (P.natDegree - i) = _
  rw [← mul_assoc, mul_comm (projectionParameter ^ P.natDegree), mul_assoc, hp]

/-- A positive power of the chart-one coordinate clears the rational trace denominator. -/
theorem genericTraceScalar_polynomial (a : Fin 33) :
    ∃ (N : ℕ) (H : Polynomial PfaffianField), 0 < N ∧
      projectionParameter ^ N * genericTraceScalar a =
        algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) H := by
  obtain ⟨P, hP⟩ := reciprocalTraceScalar_polynomial a
  have he := congrArg ratFuncInv hP
  have hi : ratFuncInv projectionParameter⁻¹ = projectionParameter := by
    rw [← ratFuncInv_projectionParameter, ratFuncInv_involutive]
  simp only [reciprocalTraceScalar, map_mul, ratFuncInv_involutive, map_neg, map_pow,
    hi] at he
  have hf : genericTraceScalar a = -projectionParameter ^ 23 *
      ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) := by
    let : Field (RatFunc PfaffianField) := RatFunc.instField PfaffianField
    apply mul_right_cancel₀ (M₀ := RatFunc PfaffianField)
      (b := -(projectionParameter ^ 2))
      (neg_ne_zero.mpr (pow_ne_zero 2 projectionParameter_ne_zero))
    rw [he]
    ring
  refine ⟨P.natDegree + 1, -(Polynomial.X ^ 24 * reversedNumerator P), Nat.zero_lt_succ _, ?_⟩
  rw [hf, map_neg, map_mul, map_pow, reversedNumerator_spec]
  change projectionParameter ^ (P.natDegree + 1) * (-projectionParameter ^ 23 * _) =
    -(projectionParameter ^ 24 * (projectionParameter ^ P.natDegree * _))
  ring

def scaledIntegralRatio (N : ℕ) (a : Fin 33) : SeedRationalCurve :=
  (algebraMap (Polynomial SeedLocalRing) SeedRationalRing Polynomial.X) ^ N •
    (show SeedRationalCurve from integralGriffithsRatio a)

theorem scaledIntegralRatio_generic_trace (N : ℕ) (a : Fin 33) :
    Algebra.trace GenericFunctionField GenericProjectionFiber
      (seedRationalCurveToGenericFiber (scaledIntegralRatio N a)) =
      (show GenericFunctionField from projectionParameter ^ N * genericTraceScalar a) := by
  have hm : seedRationalCurveToGenericFiber (scaledIntegralRatio N a) =
      (show GenericFunctionField from projectionParameter ^ N) •
        integralToGeneric (integralGriffithsRatio a) := by
    rw [scaledIntegralRatio, map_smul]
    change algebraMap GenericFunctionField GenericProjectionFiber
      (seedRationalToGeneric ((algebraMap (Polynomial SeedLocalRing) SeedRationalRing Polynomial.X) ^ N)) *
        integralToGeneric (integralGriffithsRatio a) = _
    rw [map_pow, seedRationalToGeneric_algebraMap]
    change algebraMap GenericFunctionField GenericProjectionFiber
      ((algebraMap (Polynomial PfaffianField) GenericFunctionField
        (Polynomial.map seedLocalToField Polynomial.X)) ^ N) * _ = _
    rw [Polynomial.map_X]
    exact (Algebra.smul_def (show GenericFunctionField from projectionParameter ^ N)
      (integralToGeneric (integralGriffithsRatio a))).symm
  rw [hm, map_smul]
  rfl

/-- The trace of every integral Griffiths ratio admits an integral polynomial numerator. -/
theorem integralTraceNumerator_exists (a : Fin 33) :
    ∃ (N : ℕ) (H : Polynomial SeedLocalRing), 0 < N ∧
      projectionParameter ^ N * genericTraceScalar a =
        algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H) ∧
      Algebra.trace SeedFunctionField SeedGenericCurve
          (seedRationalCurveToSeedGeneric (scaledIntegralRatio N a)) =
        algebraMap (Polynomial SeedField) SeedFunctionField (Polynomial.map seedLocalEval H) := by
  obtain ⟨N, H, hN, hH⟩ := genericTraceScalar_polynomial a
  have he : Algebra.trace GenericFunctionField GenericProjectionFiber
      (seedRationalCurveToGenericFiber (scaledIntegralRatio N a)) =
      algebraMap (Polynomial PfaffianField) GenericFunctionField H :=
    (scaledIntegralRatio_generic_trace N a).trans hH
  obtain ⟨H₀, hH₀, hs⟩ := rationalCurve_trace_polynomial_specialization (scaledIntegralRatio N a) H he
  exact ⟨N, H₀, hN, hH₀ ▸ hH, hs⟩

theorem projectionParameter_laurent :
    ratFuncToLaurent projectionParameter = HahnSeries.single (1 : ℤ) (1 : PfaffianField) := by
  rw [projectionParameter, ratFuncToLaurent_poly, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

theorem projectionParameter_inv_laurent :
    ratFuncToLaurent projectionParameter⁻¹ = HahnSeries.single (-1 : ℤ) (1 : PfaffianField) := by
  have hm : ratFuncToLaurent projectionParameter * ratFuncToLaurent projectionParameter⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (G₀ := RatFunc PfaffianField) projectionParameter_ne_zero, map_one]
  have he := congrArg (HahnSeries.single (-1 : ℤ) (1 : PfaffianField) * ·) hm
  rw [mul_one, ← mul_assoc, projectionParameter_laurent, HahnSeries.single_mul_single,
    neg_add_cancel, mul_one, HahnSeries.single_zero_one, one_mul] at he
  exact he

/-- The reciprocal differential contributes a minus sign to the coefficient of `t⁻¹`. -/
theorem reciprocal_polynomial_residue (N : ℕ) (hN : 0 < N) (P : Polynomial PfaffianField) :
    (ratFuncToLaurent (ratFuncInv (projectionParameter⁻¹ ^ N *
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) *
        -(projectionParameter⁻¹ ^ 2))).coeff (-1) = -P.coeff (N - 1) := by
  classical
  have hi : ratFuncInv projectionParameter⁻¹ = projectionParameter := by
    rw [← ratFuncInv_projectionParameter, ratFuncInv_involutive]
  have hs : ratFuncInv (projectionParameter⁻¹ ^ N *
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) *
        -(projectionParameter⁻¹ ^ 2) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap PfaffianField (RatFunc PfaffianField) (-P.coeff i) *
          (projectionParameter ^ N * projectionParameter⁻¹ ^ (i + 2)) := by
    rw [map_mul, map_pow, hi, ratFuncInv_poly]
    have hp : Polynomial.aeval projectionParameter⁻¹ P =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          algebraMap PfaffianField (RatFunc PfaffianField) (P.coeff i) * projectionParameter⁻¹ ^ i := by
      simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    change projectionParameter ^ N * Polynomial.aeval projectionParameter⁻¹ P *
      -(projectionParameter⁻¹ ^ 2) = _
    rw [hp, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_neg]
    ring
  rw [hs, map_sum, HahnSeries.coeff_sum]
  have hc (i : ℕ) :
      (ratFuncToLaurent (algebraMap PfaffianField (RatFunc PfaffianField) (-P.coeff i) *
        (projectionParameter ^ N * projectionParameter⁻¹ ^ (i + 2)))).coeff (-1) =
        if i = N - 1 then -P.coeff i else 0 := by
    rw [map_mul, ratFuncToLaurent_pfaffian, map_mul, map_pow, map_pow,
      projectionParameter_laurent, projectionParameter_inv_laurent,
      HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.single_mul_single,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
    have he : (-1 : ℤ) = N • (1 : ℤ) + (i + 2) • (-1 : ℤ) ↔ i = N - 1 := by
      simp only [nsmul_eq_mul, mul_one, mul_neg_one, Nat.cast_add, Nat.cast_ofNat]
      omega
    simp only [he, one_pow, mul_one]
    split_ifs <;> simp
  simp_rw [hc]
  rw [Finset.sum_eq_single (N - 1)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hn
    have hd : P.natDegree < N - 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd]

theorem concreteTraceCoeff_eq_integralNumerator (a : Fin 33) (N : ℕ) (hN : 0 < N)
    (H : Polynomial SeedLocalRing)
    (hH : projectionParameter ^ N * genericTraceScalar a =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H)) :
    concreteTraceCoeff a = seedLocalToField (-H.coeff (N - 1)) := by
  have hf : genericTraceScalar a = projectionParameter⁻¹ ^ N *
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H) := by
    rw [← hH, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (G₀ := RatFunc PfaffianField) projectionParameter_ne_zero, one_pow, one_mul]
  rw [concreteTraceCoeff_eq_reciprocal_residue]
  change (ratFuncToLaurent (ratFuncInv (genericTraceScalar a) * -(projectionParameter⁻¹ ^ 2))).coeff (-1) = _
  rw [hf, reciprocal_polynomial_residue N hN, Polynomial.coeff_map, map_neg]

theorem concreteTraceCoeff_seedLocal (a : Fin 33) :
    ∃ c : SeedLocalRing, seedLocalToField c = concreteTraceCoeff a := by
  obtain ⟨N, H, hN, hH, _⟩ := integralTraceNumerator_exists a
  exact ⟨-H.coeff (N - 1), (concreteTraceCoeff_eq_integralNumerator a N hN H hH).symm⟩

/-- The unique seed-local lift of the actual trace coefficient. -/
def integralTraceCoefficient (a : Fin 33) : SeedLocalRing :=
  Classical.choose (concreteTraceCoeff_seedLocal a)

theorem integralTraceCoefficient_generic (a : Fin 33) :
    seedLocalToField (integralTraceCoefficient a) = concreteTraceCoeff a :=
  Classical.choose_spec (concreteTraceCoeff_seedLocal a)

theorem integralTraceCoefficient_eq (a : Fin 33) (N : ℕ) (hN : 0 < N)
    (H : Polynomial SeedLocalRing)
    (hH : projectionParameter ^ N * genericTraceScalar a =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.map seedLocalToField H)) :
    integralTraceCoefficient a = -H.coeff (N - 1) := by
  apply seedLocalToField_injective
  exact (integralTraceCoefficient_generic a).trans (concreteTraceCoeff_eq_integralNumerator a N hN H hH)

/-- All thirty-three concrete coefficients spread out over one denominator avoiding the seed. -/
def concreteSpreadModelWithSeed : { M : ConcreteSpreadModel // seedBaseEval M.Δ ≠ 0 } := by
  classical
  choose f hf using fun a : Fin 33 ↦
    IsLocalization.mk'_surjective seedPrime.primeCompl (integralTraceCoefficient a)
  dsimp only at hf
  apply ConcreteSpreadModel.ofSeedLocalFractions (fun a ↦ (f a).1) (fun a ↦ (f a).2.val)
  · intro a
    exact (f a).2.property
  · intro a
    have he := IsLocalization.mk'_spec SeedLocalRing (f a).1 (f a).2
    rw [hf a] at he
    have hm := congrArg seedLocalToField he
    simpa only [map_mul, integralTraceCoefficient_generic, seedLocalToField_algebraMap,
      seedBaseToField, RingHom.comp_apply] using hm

def concreteSpreadModel : ConcreteSpreadModel := concreteSpreadModelWithSeed.val

theorem concreteSpreadModel_seed : seedBaseEval concreteSpreadModel.Δ ≠ 0 :=
  concreteSpreadModelWithSeed.property

def spreadToSeedLocal (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0) :
    SpreadTraceRing Δ →+* SeedLocalRing :=
  IsLocalization.Away.lift (jacDet40 ℤ * Δ)
    (g := algebraMap SeedBase SeedLocalRing)
    (IsLocalization.map_units SeedLocalRing
      ⟨jacDet40 ℤ * Δ, seedPrime.primeCompl.mul_mem seedJacobianDenominator_mem hΔ⟩)

theorem spreadToSeedLocal_base (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0) (p : SeedBase) :
    spreadToSeedLocal Δ hΔ (algebraMap SeedBase (SpreadTraceRing Δ) p) =
      algebraMap SeedBase SeedLocalRing p :=
  IsLocalization.Away.lift_eq _ _ p

theorem spreadToSeedLocal_generic (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0)
    (hn : Δ ≠ 0) (x : SpreadTraceRing Δ) :
    seedLocalToField (spreadToSeedLocal Δ hΔ x) = spreadTraceToField Δ hn x := by
  have he : seedLocalToField.comp (spreadToSeedLocal Δ hΔ) = spreadTraceToField Δ hn := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ * Δ))
    apply RingHom.ext
    intro p
    change seedLocalToField (spreadToSeedLocal Δ hΔ
      (algebraMap SeedBase (SpreadTraceRing Δ) p)) =
        spreadTraceToField Δ hn (algebraMap SeedBase (SpreadTraceRing Δ) p)
    rw [spreadToSeedLocal_base, seedLocalToField_algebraMap,
      spreadTraceToField, IsLocalization.Away.lift_eq]
    rfl
  exact RingHom.congr_fun he x

theorem spreadToSeedLocal_specialize (Δ : SeedBase) (hΔ : seedBaseEval Δ ≠ 0)
    (x : SpreadTraceRing Δ) :
    seedLocalEval (spreadToSeedLocal Δ hΔ x) = seedEvalTrace109 Δ hΔ x := by
  have he : seedLocalEval.comp (spreadToSeedLocal Δ hΔ) = seedEvalTrace109 Δ hΔ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ * Δ))
    apply RingHom.ext
    intro p
    change seedLocalEval (spreadToSeedLocal Δ hΔ
      (algebraMap SeedBase (SpreadTraceRing Δ) p)) =
        seedEvalTrace109 Δ hΔ (algebraMap SeedBase (SpreadTraceRing Δ) p)
    rw [spreadToSeedLocal_base, seedLocalEval_algebraMap]
    exact (IsLocalization.Away.lift_eq (jacDet40 ℤ * Δ) _ p).symm
  exact RingHom.congr_fun he x

theorem concreteSpreadModel_local (a : Fin 33) :
    spreadToSeedLocal concreteSpreadModel.Δ concreteSpreadModel_seed
      (concreteSpreadModel.integralCoeff a) = integralTraceCoefficient a := by
  apply seedLocalToField_injective
  rw [spreadToSeedLocal_generic _ _ concreteSpreadModel.Δ_ne_zero,
    concreteSpreadModel.compat, integralTraceCoefficient_generic]

theorem concreteSpreadModel_specialize (a : Fin 33) :
    seedEvalTrace109 concreteSpreadModel.Δ concreteSpreadModel_seed
      (concreteSpreadModel.integralCoeff a) = seedLocalEval (integralTraceCoefficient a) := by
  rw [← spreadToSeedLocal_specialize, concreteSpreadModel_local]

def seedProjectionParameter : SeedFunctionField :=
  algebraMap (Polynomial SeedField) SeedFunctionField Polynomial.X

theorem seedProjectionParameter_ne_zero : seedProjectionParameter ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial SeedField)
    SeedFunctionField) (h.trans (map_zero _).symm))

def seedTraceScalar (a : Fin 33) : SeedFunctionField :=
  Algebra.trace SeedFunctionField SeedGenericCurve (integralToSeed (integralGriffithsRatio a))

theorem scaledIntegralRatio_seed_trace (N : ℕ) (a : Fin 33) :
    Algebra.trace SeedFunctionField SeedGenericCurve
      (seedRationalCurveToSeedGeneric (scaledIntegralRatio N a)) =
      seedProjectionParameter ^ N * seedTraceScalar a := by
  have hm : seedRationalCurveToSeedGeneric (scaledIntegralRatio N a) =
      seedProjectionParameter ^ N • integralToSeed (integralGriffithsRatio a) := by
    rw [scaledIntegralRatio, map_smul]
    change algebraMap SeedFunctionField SeedGenericCurve
      (seedRationalToSeed ((algebraMap (Polynomial SeedLocalRing) SeedRationalRing Polynomial.X) ^ N)) *
        integralToSeed (integralGriffithsRatio a) = _
    rw [map_pow, seedRationalToSeed_algebraMap]
    change algebraMap SeedFunctionField SeedGenericCurve
      ((algebraMap (Polynomial SeedField) SeedFunctionField
        (Polynomial.map seedLocalEval Polynomial.X)) ^ N) * _ = _
    rw [Polynomial.map_X]
    exact (Algebra.smul_def (seedProjectionParameter ^ N)
      (integralToSeed (integralGriffithsRatio a))).symm
  rw [hm, map_smul]
  rfl

/-- One polynomial numerator serves both the generic trace and its seed specialization. -/
structure IntegralTraceNumerator (a : Fin 33) where
  order : ℕ
  positive : 0 < order
  polynomial : Polynomial SeedLocalRing
  generic_eq : projectionParameter ^ order * genericTraceScalar a =
    algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)
      (Polynomial.map seedLocalToField polynomial)
  seed_eq : seedProjectionParameter ^ order * seedTraceScalar a =
    algebraMap (Polynomial SeedField) SeedFunctionField (Polynomial.map seedLocalEval polynomial)

def integralTraceNumerator (a : Fin 33) : IntegralTraceNumerator a :=
  Classical.choice (by
    obtain ⟨N, H, hN, hg, hs⟩ := integralTraceNumerator_exists a
    rw [scaledIntegralRatio_seed_trace] at hs
    exact ⟨⟨N, hN, H, hg, hs⟩⟩)

def laurentQuotient {R : Type*} [CommRing R] (N : ℕ) (P : Polynomial R) : LaurentPolynomial R :=
  P.toLaurent * LaurentPolynomial.T (-(N : ℤ))

theorem laurentQuotient_residue {R : Type*} [CommRing R] (N : ℕ) (hN : 0 < N)
    (P : Polynomial R) : laurentPolyRes R (laurentQuotient N P) = P.coeff (N - 1) := by
  change (P.toLaurent * LaurentPolynomial.T (-(N : ℤ))).coeff (-1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    LaurentPolynomial.coeff_toLaurent]
  have he : (-1 : ℤ) + - -(N : ℤ) = ((N - 1 : ℕ) : ℤ) := by omega
  rw [he]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

def seedTraceLaurent (a : Fin 33) : LaurentPolynomial SeedField :=
  laurentQuotient (integralTraceNumerator a).order
    (Polynomial.map seedLocalEval (integralTraceNumerator a).polynomial)

def seedLaurentToRational : LaurentPolynomial SeedField →+* SeedFunctionField :=
  LaurentPolynomial.eval₂
    ((algebraMap (Polynomial SeedField) SeedFunctionField).comp Polynomial.C)
    (Units.mk0 seedProjectionParameter seedProjectionParameter_ne_zero)

theorem seedLaurentToRational_quotient (N : ℕ) (P : Polynomial SeedField) :
    seedLaurentToRational (laurentQuotient N P) =
      algebraMap (Polynomial SeedField) SeedFunctionField P * seedProjectionParameter⁻¹ ^ N := by
  have hp : Polynomial.eval₂
      ((algebraMap (Polynomial SeedField) SeedFunctionField).comp Polynomial.C)
      seedProjectionParameter P = algebraMap (Polynomial SeedField) SeedFunctionField P := by
    have he : Polynomial.eval₂RingHom
        ((algebraMap (Polynomial SeedField) SeedFunctionField).comp Polynomial.C)
        seedProjectionParameter = algebraMap (Polynomial SeedField) SeedFunctionField := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
      · exact Polynomial.eval₂_X _ _
    exact RingHom.congr_fun he P
  rw [laurentQuotient, map_mul, seedLaurentToRational,
    LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T_neg_n]
  change Polynomial.eval₂ _ seedProjectionParameter P * seedProjectionParameter⁻¹ ^ N = _
  rw [hp]

theorem seedLaurentToRational_polynomial (P : Polynomial SeedField) :
    seedLaurentToRational P.toLaurent = algebraMap (Polynomial SeedField) SeedFunctionField P := by
  simpa only [laurentQuotient, Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero,
    mul_one, pow_zero] using seedLaurentToRational_quotient 0 P

theorem seedLaurentToRational_injective : Function.Injective seedLaurentToRational := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (Polynomial.X : Polynomial SeedField)) seedLaurentToRational).mpr
  intro P Q
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent,
    seedLaurentToRational_polynomial, seedLaurentToRational_polynomial]
  constructor
  · intro h
    exact congrArg (algebraMap (Polynomial SeedField) SeedFunctionField)
      (Polynomial.toLaurent_injective h)
  · intro h
    exact congrArg Polynomial.toLaurent ((IsFractionRing.injective (Polynomial SeedField)
      SeedFunctionField) h)

/-- This Laurent polynomial represents the trace of the specialized differential ratio. -/
theorem seedTraceLaurent_represents (a : Fin 33) :
    seedLaurentToRational (seedTraceLaurent a) = seedTraceScalar a := by
  rw [seedTraceLaurent, seedLaurentToRational_quotient, ← (integralTraceNumerator a).seed_eq]
  rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero, one_pow, one_mul]

/-- The concrete seed value is the negative residue in the reciprocal chart. -/
theorem concreteSpreadModel_seed_residue (a : Fin 33) :
    seedEvalTrace109 concreteSpreadModel.Δ concreteSpreadModel_seed
      (concreteSpreadModel.integralCoeff a) = -laurentPolyRes SeedField (seedTraceLaurent a) := by
  rw [concreteSpreadModel_specialize, integralTraceCoefficient_eq a
    (integralTraceNumerator a).order (integralTraceNumerator a).positive
    (integralTraceNumerator a).polynomial (integralTraceNumerator a).generic_eq]
  rw [map_neg, seedTraceLaurent, laurentQuotient_residue _ (integralTraceNumerator a).positive,
    Polynomial.coeff_map]

theorem concreteSeedBinding_iff_seed_residue :
    (∃ B : ConcreteSeedBinding concreteSpreadModel, B.seedTraceValue = 58) ↔
      laurentPolyRes SeedField (seedTraceLaurent ⟨28, by decide⟩) ≠ 0 := by
  rw [concreteSeedBinding_exists_iff]
  constructor
  · rintro ⟨hΔ, hv⟩
    rw [concreteSpreadModel_seed_residue, neg_ne_zero] at hv
    exact hv
  · intro h
    refine ⟨concreteSpreadModel_seed, ?_⟩
    rw [concreteSpreadModel_seed_residue, neg_ne_zero]
    exact h

/-- An explicit trace certificate can replace the classically chosen Laurent numerator. -/
theorem concreteSeedBinding_of_trace_certificate (P : LaurentPolynomial SeedField)
    (hP : seedLaurentToRational P = seedTraceScalar ⟨28, by decide⟩)
    (hres : laurentPolyRes SeedField P ≠ 0) :
    ∃ B : ConcreteSeedBinding concreteSpreadModel, B.seedTraceValue = 58 := by
  apply concreteSeedBinding_iff_seed_residue.mpr
  have he : P = seedTraceLaurent ⟨28, by decide⟩ :=
    seedLaurentToRational_injective (hP.trans (seedTraceLaurent_represents _).symm)
  exact he ▸ hres

/-- Candidate numerator obtained by Taylor expansion in the separable degree-eighty fiber.
Its identification with the differential trace is a separate certificate obligation. -/
def seedTraceCandidateNumerator : Polynomial SeedField :=
  densePoly [106, 53, 108, 82, 1, 67, 40, 4, 69, 20, 47, 27, 101, 18, 33, 46, 28]

def seedTraceCandidate : LaurentPolynomial SeedField :=
  laurentQuotient 9 seedTraceCandidateNumerator

theorem densePoly_coeff (c : Dense) (n : ℕ) :
    (densePoly c).coeff n = ((c[n]?.getD 0 : ℕ) : ZMod 109) := by
  induction c generalizing n with
  | nil => simp [densePoly]
  | cons a c ih =>
    cases n with
    | zero => simp [densePoly]
    | succ n => simp [densePoly, Polynomial.coeff_X_mul, ih]

/-- Kernel-checked residue of the explicit candidate, without expanding its polynomial terms. -/
theorem seedTraceCandidate_residue : laurentPolyRes SeedField seedTraceCandidate = 69 := by
  rw [seedTraceCandidate, laurentQuotient_residue 9 (by decide), seedTraceCandidateNumerator,
    densePoly_coeff]
  decide +kernel

theorem seedTraceCandidate_residue_ne_zero : laurentPolyRes SeedField seedTraceCandidate ≠ 0 := by
  rw [seedTraceCandidate_residue]
  decide +kernel

/-- The candidate represents the actual trace exactly when its cleared numerator agrees. -/
theorem seedTraceCandidate_represents_iff :
    seedLaurentToRational seedTraceCandidate = seedTraceScalar ⟨28, by decide⟩ ↔
      algebraMap (Polynomial SeedField) SeedFunctionField seedTraceCandidateNumerator =
        seedProjectionParameter ^ 9 * seedTraceScalar ⟨28, by decide⟩ := by
  rw [seedTraceCandidate, seedLaurentToRational_quotient]
  constructor
  · intro h
    rw [← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero,
      one_pow, mul_one]
  · intro h
    rw [h, mul_right_comm, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero,
      one_pow, one_mul]

/-- The explicit numerator identity suffices for the binding to the certified value `58`. -/
theorem concreteSeedBinding_of_candidate_identity
    (h : algebraMap (Polynomial SeedField) SeedFunctionField seedTraceCandidateNumerator =
      seedProjectionParameter ^ 9 * seedTraceScalar ⟨28, by decide⟩) :
    ∃ B : ConcreteSeedBinding concreteSpreadModel, B.seedTraceValue = 58 :=
  concreteSeedBinding_of_trace_certificate seedTraceCandidate
    (seedTraceCandidate_represents_iff.mpr h) seedTraceCandidate_residue_ne_zero

/-- The seed numerator retains the actual differential contraction in every summand. -/
def seedDifferentialNumerator (a : Fin 33) : SeedGenericCurve :=
  seedRationalPolynomialMap (orbitPoly SeedField (B6 a)) *
    ∑ i : Fin 6, ∑ j : Fin 6,
      (seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift0 i) *
        seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift1 j)) *
      integralToSeed (integralThreeFormEvaluation
        (evaluatedEulerTwo ℤ integralSpatialCoordinate i j))

theorem integralProjectionUnit_specialize :
    integralToSeed (integralProjectionUnit : IntegralRationalCurve) =
      algebraMap SeedFunctionField SeedGenericCurve seedProjectionParameter := by
  rw [integralProjectionUnit_val, ← integralCurveMap_ell0, integralToSeed_curveMap,
    localCurveToSeed_ell0, ← seedAffine_algebraMap_X, seedAffineToGeneric.commutes]
  exact IsScalarTower.algebraMap_apply (Polynomial SeedField) SeedFunctionField
    SeedGenericCurve Polynomial.X

theorem integralProjectionUnit_inv_specialize :
    integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) =
      algebraMap SeedFunctionField SeedGenericCurve seedProjectionParameter⁻¹ := by
  have hu : integralToSeed (integralProjectionUnit : IntegralRationalCurve) *
      integralToSeed (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [integralProjectionUnit_specialize] at hu
  have he := congrArg (algebraMap SeedFunctionField SeedGenericCurve seedProjectionParameter⁻¹ * ·) hu
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ seedProjectionParameter_ne_zero,
    map_one, one_mul, mul_one] at he
  exact he

/-- At the seed the certified degree-nine identities clear the differential trace denominator. -/
theorem seedTraceScalar_clear_ninth_power (a : Fin 33) :
    seedProjectionParameter ^ 9 * seedTraceScalar a =
      Algebra.trace SeedFunctionField SeedGenericCurve (seedDifferentialNumerator a) := by
  have he : integralToSeed (integralGriffithsRatio a) =
      seedProjectionParameter⁻¹ ^ 9 • seedDifferentialNumerator a := by
    rw [integralGriffithsRatio_specialize, integralProjectionUnit_inv_specialize]
    rw [← map_pow, seedDifferentialNumerator, Algebra.smul_def, mul_assoc]
  have ht : seedTraceScalar a = seedProjectionParameter⁻¹ ^ 9 *
      Algebra.trace SeedFunctionField SeedGenericCurve (seedDifferentialNumerator a) := by
    rw [seedTraceScalar, he, map_smul, smul_eq_mul]
  rw [ht, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ seedProjectionParameter_ne_zero,
    one_pow, one_mul]

/-- The last spatial coordinate is the primitive element in the certified fiber at zero. -/
def seedAffinePrimitive : SeedCurveAffine0 :=
  seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.X 5))

/-- The integral affine basis with its cardinality made explicit. -/
def seedAffineBasis80 : Module.Basis (Fin 80) (Polynomial SeedField) SeedCurveAffine0 :=
  seedAffineBasis.reindex (Fintype.equivFinOfCardEq artinianBasisIndex_card)

/-- The certified monogenic fiber basis, indexed by `Fin 80`. -/
def seedRootPowerBasis : Module.Basis (Fin 80) SeedPointField FiberRoot :=
  (AdjoinRoot.powerBasis' fiberPolynomial_monic).basis.reindex
    (finCongr fiberPolynomial_natDegree)

theorem seedRootPowerBasis_apply (i : Fin 80) :
    seedRootPowerBasis i = fiberPrimitive ^ (i : ℕ) := by
  change ((AdjoinRoot.powerBasis' fiberPolynomial_monic).basis.reindex
    (finCongr fiberPolynomial_natDegree)) i = _
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Powers of the primitive element are already a basis in the fiber at zero. -/
def seedPointPowerBasis : Module.Basis (Fin 80) SeedPointField SeedPointCurve :=
  seedRootPowerBasis.map seedPointEquiv.symm.toLinearEquiv

theorem seedPointPowerBasis_apply (i : Fin 80) :
    seedPointPowerBasis i = seedPointMap seedAffinePrimitive ^ (i : ℕ) := by
  apply seedPointEquiv.injective
  rw [seedPointPowerBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply, seedRootPowerBasis_apply, map_pow]
  change fiberPrimitive ^ (i : ℕ) = seedPointToRoot (seedPointMap seedAffinePrimitive) ^ (i : ℕ)
  rw [seedPointToRoot_map, seedAffinePrimitive, seedAffineToRoot_X5]

/-- Polynomial coordinates of the eighty powers; no rational inverses are used here. -/
def seedPowerTransition : Matrix (Fin 80) (Fin 80) (Polynomial SeedField) :=
  seedAffineBasis80.toMatrix (fun j : Fin 80 ↦ seedAffinePrimitive ^ (j : ℕ))

def seedPointBasis80 : Module.Basis (Fin 80) SeedPointField SeedPointCurve :=
  seedAffineBasis80.baseChange SeedPointField

theorem seedPointBasis80_repr (z : SeedCurveAffine0) (i : Fin 80) :
    seedPointBasis80.repr (seedPointMap z) i = seedPointEval (seedAffineBasis80.repr z i) := by
  change (seedAffineBasis80.baseChange SeedPointField).repr
    ((1 : SeedPointField) ⊗ₜ[Polynomial SeedField] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem seedPowerTransition_point :
    seedPowerTransition.map seedPointEval = seedPointBasis80.toMatrix seedPointPowerBasis := by
  ext i j
  change seedPointEval (seedAffineBasis80.repr (seedAffinePrimitive ^ (j : ℕ)) i) =
    seedPointBasis80.repr (seedPointPowerBasis j) i
  rw [seedPointPowerBasis_apply, ← map_pow, seedPointBasis80_repr]

private theorem seedPointEval_map_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial SeedField)) :
    seedPointEval M.det = (M.map seedPointEval).det :=
  seedPointEval.map_det M

private theorem seedGenericEval_map_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial SeedField)) :
    algebraMap (Polynomial SeedField) SeedFunctionField M.det =
      (M.map (algebraMap (Polynomial SeedField) SeedFunctionField)).det :=
  (algebraMap (Polynomial SeedField) SeedFunctionField).map_det M

theorem seedPowerTransition_det_at_zero_ne_zero :
    seedPointEval seedPowerTransition.det ≠ 0 := by
  have h := seedPointBasis80.isUnit_det seedPointPowerBasis
  rw [Module.Basis.det_apply, ← seedPowerTransition_point, ← seedPointEval_map_det] at h
  exact h.ne_zero

theorem seedPowerTransition_det_ne_zero : seedPowerTransition.det ≠ 0 := by
  intro h
  apply seedPowerTransition_det_at_zero_ne_zero
  rw [h, map_zero]

/-- The same primitive element on the generic seed curve. -/
def seedGenericPrimitive : SeedGenericCurve := seedAffineToGeneric seedAffinePrimitive

def seedGenericBasis80 : Module.Basis (Fin 80) SeedFunctionField SeedGenericCurve :=
  seedAffineBasis80.baseChange SeedFunctionField

theorem seedGenericBasis80_repr (z : SeedCurveAffine0) (i : Fin 80) :
    seedGenericBasis80.repr (seedAffineToGeneric z) i =
      algebraMap (Polynomial SeedField) SeedFunctionField (seedAffineBasis80.repr z i) := by
  change (seedAffineBasis80.baseChange SeedFunctionField).repr
    ((1 : SeedFunctionField) ⊗ₜ[Polynomial SeedField] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

theorem seedPowerTransition_generic :
    seedPowerTransition.map (algebraMap (Polynomial SeedField) SeedFunctionField) =
      seedGenericBasis80.toMatrix (fun j : Fin 80 ↦ seedGenericPrimitive ^ (j : ℕ)) := by
  ext i j
  change algebraMap (Polynomial SeedField) SeedFunctionField
      (seedAffineBasis80.repr (seedAffinePrimitive ^ (j : ℕ)) i) =
    seedGenericBasis80.repr (seedAffineToGeneric seedAffinePrimitive ^ (j : ℕ)) i
  rw [← map_pow, seedGenericBasis80_repr]

theorem seedGenericPowers_isBasis :
    LinearIndependent SeedFunctionField (fun i : Fin 80 ↦ seedGenericPrimitive ^ (i : ℕ)) ∧
      Submodule.span SeedFunctionField
        (Set.range (fun i : Fin 80 ↦ seedGenericPrimitive ^ (i : ℕ))) = ⊤ := by
  apply seedGenericBasis80.is_basis_iff_det.mpr
  rw [Module.Basis.det_apply, ← seedPowerTransition_generic, ← seedGenericEval_map_det]
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact seedPowerTransition_det_ne_zero
    ((IsFractionRing.injective (Polynomial SeedField) SeedFunctionField)
      (h.trans (map_zero (algebraMap (Polynomial SeedField) SeedFunctionField)).symm))

/-- An explicit power basis of the generic curve, replacing the chosen homogeneous lifts. -/
def seedGenericPowerBasis : PowerBasis SeedFunctionField SeedGenericCurve where
  gen := seedGenericPrimitive
  dim := 80
  basis := Module.Basis.mk seedGenericPowers_isBasis.1 seedGenericPowers_isBasis.2.ge
  basis_eq_pow i := Module.Basis.mk_apply _ _ i

def seedPointPivotInverse : Dense :=
  [108, 52, 77, 42, 61, 75, 83, 4, 18, 32, 67, 81, 18, 93, 85, 57, 54, 33, 102, 91,
    37, 16, 23, 73, 34, 28, 30, 27, 67, 11, 57, 3, 76, 102, 4, 30, 84, 95, 47, 83,
    0, 20, 57, 72, 59, 71, 70, 64, 93, 88, 29, 51, 89, 65, 100, 19, 97, 16, 105, 59,
    29, 101, 84, 58, 5, 16, 89, 14, 37, 45, 23, 80, 8, 76, 87, 57, 51, 12, 94, 26]

def seedPointPivotQuotient : Dense :=
  [46, 95, 15, 68, 27, 57, 33, 23, 107, 75, 50, 89, 4, 85, 20, 68, 92, 108, 34, 5,
    79, 37, 104, 19, 73, 70, 16, 70, 36, 68, 10, 72, 68, 19, 77, 12, 12, 104, 62, 3,
    62, 101, 13, 0, 34, 58, 94, 72, 41, 21, 103, 18, 77, 44, 13, 86, 2, 64, 6, 11,
    21, 49, 99, 108, 37, 52, 94, 99, 46, 97, 95, 105, 36, 93, 51, 97, 8, 5, 55, 53,
    104, 100, 67, 39, 89, 14, 34, 16, 43, 59, 1, 52, 95, 8, 78, 64, 97, 28, 16, 20,
    34, 21, 0, 31, 91, 31, 93, 47, 3, 55, 92, 43, 44, 0, 10, 85, 64, 4, 54, 58,
    25, 45, 96, 97, 30, 74, 64, 104, 76, 79, 43, 102, 12, 16, 74, 25, 67, 53, 41, 35,
    9, 19, 46, 42, 58, 18, 11, 99, 41, 52, 28, 84, 67, 54, 3, 51, 32, 24]

theorem seedPointPivotInverse_check :
    denseCheckZero (denseAdd (denseMulFast 6 fiberB01 seedPointPivotInverse)
      (denseNeg (denseAdd [1] (denseMulFast 6 fiberPolynomialCoeffs
        seedPointPivotQuotient)))) = true := by
  decide +kernel

/-- The chosen Pfaffian pivot is invertible in the certified fiber. -/
theorem seedPointPivot_isUnit : IsUnit (fiberRootMk (densePoly fiberB01)) := by
  have h := denseCheckZero_sound _ seedPointPivotInverse_check
  rw [densePoly_add, densePoly_neg, densePoly_add, densePoly_mulFast,
    densePoly_mulFast] at h
  have hp : densePoly fiberB01 * densePoly seedPointPivotInverse =
      1 + fiberPolynomial * densePoly seedPointPivotQuotient := by
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, densePoly_single, Nat.cast_one, map_one, fiberPolynomial] using h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨fiberRootMk (densePoly seedPointPivotInverse), ?_⟩
  rw [← map_mul, hp, map_add, map_mul, map_one]
  have hf : fiberRootMk fiberPolynomial = 0 := AdjoinRoot.mk_self
  rw [hf, zero_mul, add_zero]

/-- The pivot used for the three-equation Pfaffian chart, in the actual affine ring. -/
def seedAffinePfaffianPivot : SeedCurveAffine0 :=
  seedAffineMap (QcrSeedTraceST.curveMap
    (MvPolynomial.map (Int.castRingHom SeedField) (seedB 0 1)))

theorem seedAffineToRoot_pivot :
    seedAffineToRoot seedAffinePfaffianPivot = fiberRootMk (densePoly fiberB01) := by
  rw [seedAffinePfaffianPivot, seedAffineToRoot_mk, seedCurveToRoot_mk]
  change fiberRootMk (fiberPolyEval109 (MvPolynomial.map (Int.castRingHom SeedField)
    (seedB 0 1))) = _
  rw [fiberPolyEval109_map, ← fiberBComputed_sound 0 1 (by decide)]
  rfl

theorem seedPointMap_pivot_isUnit : IsUnit (seedPointMap seedAffinePfaffianPivot) := by
  apply (isUnit_map_iff seedPointEquiv _).mp
  change IsUnit (seedPointToRoot (seedPointMap seedAffinePfaffianPivot))
  rw [seedPointToRoot_map, seedAffineToRoot_pivot]
  exact seedPointPivot_isUnit

/-- Multiplication matrices specialize entry by entry in the base-changed basis. -/
theorem leftMulMatrix_baseChange {R S A ι : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (z : A) :
    (algebraMap R S).mapMatrix (Algebra.leftMulMatrix b z) =
      Algebra.leftMulMatrix (b.baseChange S) ((1 : S) ⊗ₜ[R] z) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

/-- A unit in the fiber at zero is a unit after passing to the generic seed fiber. -/
theorem seedGeneric_isUnit_of_point (z : SeedCurveAffine0)
    (hz : IsUnit (seedPointMap z)) : IsUnit (seedAffineToGeneric z) := by
  let M := Algebra.leftMulMatrix seedAffineBasis80 z
  have hp : M.map seedPointEval = Algebra.leftMulMatrix seedPointBasis80
      (seedPointMap z) := by
    ext i j
    change seedPointEval ((Algebra.leftMulMatrix seedAffineBasis80 z) i j) =
      (Algebra.leftMulMatrix seedPointBasis80 (seedPointMap z)) i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      ← seedPointBasis80_repr, map_mul]
    exact congrArg (fun x ↦ seedPointBasis80.repr (seedPointMap z * x) i)
      (Module.Basis.baseChange_apply SeedPointField seedAffineBasis80 j).symm
  have hg : M.map (algebraMap (Polynomial SeedField) SeedFunctionField) =
      Algebra.leftMulMatrix seedGenericBasis80 (seedAffineToGeneric z) := by
    ext i j
    change algebraMap (Polynomial SeedField) SeedFunctionField
        ((Algebra.leftMulMatrix seedAffineBasis80 z) i j) =
      (Algebra.leftMulMatrix seedGenericBasis80 (seedAffineToGeneric z)) i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      ← seedGenericBasis80_repr, map_mul]
    exact congrArg (fun x ↦ seedGenericBasis80.repr (seedAffineToGeneric z * x) i)
      (Module.Basis.baseChange_apply SeedFunctionField seedAffineBasis80 j).symm
  have hpu := hz.map (Algebra.leftMulMatrix seedPointBasis80)
  have hd : M.det ≠ 0 := by
    intro h
    have hz' : (Algebra.leftMulMatrix seedPointBasis80 (seedPointMap z)).det = 0 := by
      rw [← hp, ← seedPointEval_map_det, h, map_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hpu).ne_zero hz'
  have hgu : IsUnit (Algebra.leftMulMatrix seedGenericBasis80 (seedAffineToGeneric z)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← hg, ← seedGenericEval_map_det]
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hd ((IsFractionRing.injective (Polynomial SeedField) SeedFunctionField)
      (h.trans (map_zero (algebraMap (Polynomial SeedField) SeedFunctionField)).symm))
  apply (Algebra.lmul_isUnit_iff (R := SeedFunctionField)).mp
  exact (LinearMap.isUnit_toMatrix_iff seedGenericBasis80).mp hgu

/-- The Pfaffian pivot can be cancelled in the actual generic seed algebra. -/
theorem seedGenericPfaffianPivot_isUnit :
    IsUnit (seedAffineToGeneric seedAffinePfaffianPivot) :=
  seedGeneric_isUnit_of_point seedAffinePfaffianPivot seedPointMap_pivot_isUnit

end QcrSeedTraceTheorem
