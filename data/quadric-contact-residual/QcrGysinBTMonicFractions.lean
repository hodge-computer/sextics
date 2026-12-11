import Proposal.QcrGysinBTFourNormal
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.LinearAlgebra.Lagrange

/-!
# QcrGysinBTMonicFractions

Consolidated module combining: `QcrGysinBTFiberGeometry`, `QcrGysinBTMonicFractions`.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
namespace QcrGysinBTFiberGeometry

theorem concrete_generic_factors (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal) :
    ∃ q : curveFiberAlgebra →ₐ[RatFunc PfaffianField] (curveTraceDataOfPrime P hP).E,
      ∀ a : curveAffineRing0,
        (curveTraceDataOfPrime P hP).generic
          (curveOverlapSecEquiv (curveOverlapMap0 a)) = q (curveAffine0ToFiber a) := by
  let : P.IsMaximal := hP
  refine ⟨{ toRingHom := Ideal.Quotient.mk P, commutes' := fun _ ↦ rfl }, ?_⟩
  intro a
  let e : curveOverlapRing ≃+* Sec curveToK (curveOpen0 ⊓ curveOpen1) :=
    @AlgEquiv.toRingEquiv GenericField _ _ _ _ _ curveOverlapAlgK _ curveOverlapSecEquiv
  change Ideal.Quotient.mk P (curveOverlapToFiberRing (e.symm (e (curveOverlapMap0 a)))) = _
  rw [RingEquiv.symm_apply_apply, curveOverlapToFiberRing_map0]
  rfl
open QcrGysinBTFourNormalClose
theorem componentPointMap_factors (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    {N : Type} [CommRing N] [Algebra (RatFunc PfaffianField) N]
    (sigma : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] N) :
    ∃ q : curveFiberAlgebra →ₐ[RatFunc PfaffianField] N,
      componentPointMap (curveTraceDataOfPrime P hP) sigma = q.toRingHom.comp curveAffine0ToFiber := by
  obtain ⟨q, hq⟩ := concrete_generic_factors P hP
  refine ⟨sigma.comp q, ?_⟩
  apply RingHom.ext
  intro a
  exact congrArg sigma (hq a)
theorem concrete_generic_polynomial (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (f : Polynomial PfaffianField) :
    (curveTraceDataOfPrime P hP).generic
      (curveOverlapSecEquiv (curveOverlapMap0 (algebraMap (Polynomial PfaffianField) curveAffineRing0 f))) =
        algebraMap (RatFunc PfaffianField) (curveTraceDataOfPrime P hP).E
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) f) := by
  obtain ⟨q, hq⟩ := concrete_generic_factors P hP
  rw [hq]
  change q (algebraMap curveAffineRing0 curveFiberAlgebra
    (algebraMap (Polynomial PfaffianField) curveAffineRing0 f)) = _
  rw [← IsScalarTower.algebraMap_apply (Polynomial PfaffianField) curveAffineRing0 curveFiberAlgebra,
    IsScalarTower.algebraMap_apply (Polynomial PfaffianField) (RatFunc PfaffianField) curveFiberAlgebra,
    q.commutes]
theorem fiber_minpoly_separable (x : curveFiberAlgebra) :
    (minpoly (RatFunc PfaffianField) x).Separable := by
  let : IsReduced curveFiberAlgebra := QcrGysinBTFourNormal.curveFiberAlgebra_isReduced
  exact PerfectField.separable_iff_squarefree.mpr
    ((minpoly.isRadical (RatFunc PfaffianField) x).squarefree
      (minpoly.ne_zero (IsIntegral.of_finite (RatFunc PfaffianField) x)))

open QcrGysinBTFourNormal
def fiberCoordinate (k : Fin 4) : curveFiberAlgebra :=
  curveAffine0ToFiber (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
theorem component_minpoly_root (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    {N : Type} [CommRing N] [Algebra (RatFunc PfaffianField) N]
    (sigma : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] N) (k : Fin 4) :
    Polynomial.aeval (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma k)
      (minpoly (RatFunc PfaffianField) (fiberCoordinate k)) = 0 := by
  obtain ⟨q, hq⟩ := componentPointMap_factors P hP sigma
  have hx : q (fiberCoordinate k) =
      componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma k :=
    (RingHom.congr_fun hq (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))).symm.trans
      (componentPointMap_coordinates (curveTraceDataOfPrime P hP) sigma k)
  rw [← hx, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

theorem coordinate_eval {N : Type} [CommRing N] (a : Fin 4 → N)
    (p : Polynomial N) (k : Fin 4) :
    MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X k) p) = Polynomial.aeval (a k) p := by
  simpa only [MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval] using
    (Polynomial.aeval_algHom_apply
      (MvPolynomial.aeval a : MvPolynomial (Fin 4) N →ₐ[N] N)
      (MvPolynomial.X k) p).symm
theorem coordinate_deriv {N : Type} [CommRing N] (a : Fin 4 → N)
    (p : Polynomial N) (k l : Fin 4) :
    MvPolynomial.eval a (MvPolynomial.pderiv l (Polynomial.aeval (MvPolynomial.X k) p)) =
      Polynomial.aeval (a k) p.derivative * (if l = k then 1 else 0) := by
  rw [Derivation.map_aeval]
  simp only [smul_eq_mul, map_mul, coordinate_eval, MvPolynomial.pderiv_X,
    Pi.single_apply, apply_ite, map_one, map_zero]
  split_ifs <;> simp_all

theorem fourPointJacobian_det_ne_zero_of_relations {N : Type} [Field N]
    (a : Fin 4 → N) (f : Fin 4 → MvPolynomial (Fin 4) N)
    (hf : ∀ i, MvPolynomial.eval a (f i) = 0)
    (d : MvPolynomial (Fin 4) N) (hd : MvPolynomial.eval a d ≠ 0)
    (p : Fin 4 → Polynomial N) (hp : ∀ k, (p k).Separable)
    (hpa : ∀ k, Polynomial.aeval (a k) (p k) = 0)
    (hrel : ∀ k, ∃ n : ℕ, d ^ n * Polynomial.aeval (MvPolynomial.X k) (p k) ∈
      Ideal.span (Set.range f)) : (fourPointJacobian a f).det ≠ 0 := by
  have hc (k : Fin 4) : ∃ n : ℕ, ∃ c : Fin 4 → MvPolynomial (Fin 4) N,
      d ^ n * Polynomial.aeval (MvPolynomial.X k) (p k) = ∑ i, c i * f i := by
    obtain ⟨n, hn⟩ := hrel k
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
    exact ⟨n, c, hc.symm⟩
  choose n c hc using hc
  let M : Matrix (Fin 4) (Fin 4) N := fun i j ↦ MvPolynomial.eval a (c i j)
  have hderiv (i j : Fin 4) :
      (MvPolynomial.eval a d) ^ n i *
          (Polynomial.aeval (a i) (p i).derivative * (if j = i then 1 else 0)) =
        ∑ k, M i k * MvPolynomial.eval a (MvPolynomial.pderiv j (f k)) := by
    have h := congrArg (fun g ↦ MvPolynomial.eval a (MvPolynomial.pderiv j g)) (hc i)
    simpa only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sum, map_pow,
      coordinate_eval, coordinate_deriv, hpa, hf, zero_mul, add_zero, M] using h
  have hmat : Matrix.diagonal (fun i ↦ (MvPolynomial.eval a d) ^ n i *
        Polynomial.aeval (a i) (p i).derivative) = M * fourPointJacobian a f := by
    ext i j
    simpa only [Matrix.diagonal_apply, Matrix.mul_apply, fourPointJacobian,
      mul_ite, mul_one, mul_zero, eq_comm] using hderiv i j
  intro hzero
  have h := congrArg Matrix.det hmat
  rw [Matrix.det_diagonal, Matrix.det_mul, hzero, mul_zero] at h
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ ↦
    mul_ne_zero (pow_ne_zero (n i) hd) ((hp i).aeval_derivative_ne_zero (hpa i)))) h

def componentMinpoly {N : Type} [CommRing N] [Algebra (RatFunc PfaffianField) N]
    (k : Fin 4) : Polynomial N :=
  (minpoly (RatFunc PfaffianField) (fiberCoordinate k)).map (algebraMap (RatFunc PfaffianField) N)

theorem component_jacobian_of_saturation (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    {N : Type} [Field N] [Algebra (RatFunc PfaffianField) N]
    (sigma : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j)
    (d : MvPolynomial (Fin 4) N)
    (hd : MvPolynomial.eval (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma) d ≠ 0)
    (hrel : ∀ k : Fin 4, ∃ n : ℕ,
      d ^ n * Polynomial.aeval (MvPolynomial.X k) (componentMinpoly (N := N) k) ∈
        Ideal.span (Set.range (componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr))) :
    (fourPointJacobian (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma)
      (componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr)).det ≠ 0 := by
  apply fourPointJacobian_det_ne_zero_of_relations _ _
    (componentFourNormalGenerators_eval (curveTraceDataOfPrime P hP) sigma i j hij r hr)
    d hd (componentMinpoly (N := N)) (fun k ↦ (fiber_minpoly_separable (fiberCoordinate k)).map) _ hrel
  intro k
  simpa only [componentMinpoly, Polynomial.aeval_map_algebraMap] using
    component_minpoly_root P hP sigma k

open QcrGysinClassFinal QcrGysinClassClosing
theorem split_curveIdeal_saturation {N : Type} [CommRing N]
    (c : PfaffianField →+* N) (t : N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j)
    (p : SpatialPolynomial) (hp : p ∈ curveAffineIdeal 0) :
    ∃ n : ℕ, (splitProjectionPolynomialMap c t
      (familyB genericParameters i j * refinementCoefficientPolynomial i j r)) ^ n *
        splitProjectionPolynomialMap c t p ∈
      Ideal.span (Set.range (splitFourNormalGenerators c t i j hij r hr)) := by
  let D := familyB genericParameters i j * refinementCoefficientPolynomial i j r
  let A := CoefficientPolynomialLocalization i j r
  let g := algebraMap SpatialPolynomial A
  have hmem := curveAffineIdeal_map_le_fiveEquations 0 i j hij r hr
    (Ideal.mem_map_of_mem g hp)
  have hmem' : g p ∈ (Ideal.span (Set.range (ambientJacobianEquations 0 i j hij r hr))).map g := by
    simpa only [Ideal.map_span, ← Set.range_comp] using hmem
  obtain ⟨s, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers D) A
      (Ideal.span (Set.range (ambientJacobianEquations 0 i j hij r hr))) p).mp hmem'
  let φ := splitProjectionPolynomialMap c t
  have hle : (Ideal.span (Set.range (ambientJacobianEquations 0 i j hij r hr))).map φ ≤
      Ideal.span (Set.range (splitFourNormalGenerators c t i j hij r hr)) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change φ (ambientJacobianEquations 0 i j hij r hr k) ∈
      Ideal.span (Set.range (splitFourNormalGenerators c t i j hij r hr))
    fin_cases k
    · exact Ideal.subset_span ⟨0, rfl⟩
    · change splitProjectionPolynomialMap c t (projectionForms 0 - 1) ∈
        Ideal.span (Set.range (splitFourNormalGenerators c t i j hij r hr))
      rw [splitProjectionPolynomialMap_normalization]
      exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨1, rfl⟩
    · exact Ideal.subset_span ⟨2, rfl⟩
    · exact Ideal.subset_span ⟨3, rfl⟩
  refine ⟨n, ?_⟩
  simpa only [φ, D, map_mul, map_pow] using hle (Ideal.mem_map_of_mem φ hn)

def ComponentJacobianGoal : Prop :=
  ∀ (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    {N : Type} [Field N] [Algebra (RatFunc PfaffianField) N]
    (sigma : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6),
      MvPolynomial.eval (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma)
        (splitProjectionPolynomialMap
          (QcrGysinBTFourNormalSeal.curvePointCoefficients
            (componentPointMap (curveTraceDataOfPrime P hP) sigma))
          (componentPointMap (curveTraceDataOfPrime P hP) sigma curveAffineCoordinate0)
          (formalRefinementDenominator 0 i j hij r hr v)) ≠ 0 →
      (fourPointJacobian (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma)
        (componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr)).det ≠ 0

theorem component_jacobian_on_chart_of_saturation
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    {N : Type} [Field N] [Algebra (RatFunc PfaffianField) N]
    (sigma : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)
    (hd : MvPolynomial.eval (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma)
      (splitProjectionPolynomialMap
        (QcrGysinBTFourNormalSeal.curvePointCoefficients
          (componentPointMap (curveTraceDataOfPrime P hP) sigma))
        (componentPointMap (curveTraceDataOfPrime P hP) sigma curveAffineCoordinate0)
        (formalRefinementDenominator 0 i j hij r hr v)) ≠ 0)
    (hrel : ∀ k : Fin 4, ∃ n : ℕ,
      (splitProjectionPolynomialMap
        (QcrGysinBTFourNormalSeal.curvePointCoefficients
          (componentPointMap (curveTraceDataOfPrime P hP) sigma))
        (componentPointMap (curveTraceDataOfPrime P hP) sigma curveAffineCoordinate0)
        (familyB genericParameters i j * refinementCoefficientPolynomial i j r)) ^ n *
        Polynomial.aeval (MvPolynomial.X k) (componentMinpoly (N := N) k) ∈
          Ideal.span (Set.range
            (componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr))) :
    (fourPointJacobian (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma)
      (componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr)).det ≠ 0 := by
  apply component_jacobian_of_saturation P hP sigma i j hij r hr _ _ hrel
  rw [formalRefinementDenominator, map_mul, map_mul] at hd
  exact (mul_ne_zero_iff.mp hd).1

/-- The fiber minimal-polynomial relations hold after clearing the chart denominator. -/
theorem component_minpoly_saturation
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    {N : Type} [Field N] [Algebra (RatFunc PfaffianField) N]
    (sigma : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] N)
    (i j : Fin 5) (hij : i ≠ j) (r : Fin 6) (hr : r ∈ pivotCurveIndices i j)
    : ∀ k : Fin 4, ∃ n : ℕ,
      (splitProjectionPolynomialMap
        (QcrGysinBTFourNormalSeal.curvePointCoefficients
          (componentPointMap (curveTraceDataOfPrime P hP) sigma))
        (componentPointMap (curveTraceDataOfPrime P hP) sigma curveAffineCoordinate0)
        (familyB genericParameters i j * refinementCoefficientPolynomial i j r)) ^ n *
        Polynomial.aeval (MvPolynomial.X k) (componentMinpoly (N := N) k) ∈
          Ideal.span (Set.range
            (componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr)) := by
  let c := QcrGysinBTFourNormalSeal.curvePointCoefficients
    (componentPointMap (curveTraceDataOfPrime P hP) sigma)
  let t := componentPointMap (curveTraceDataOfPrime P hP) sigma curveAffineCoordinate0
  let φ := splitProjectionPolynomialMap c t
  let d := φ (familyB genericParameters i j * refinementCoefficientPolynomial i j r)
  let f := componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr
  let A := Localization.Away d
  let J : Ideal A := Ideal.span (Set.range (algebraMap (MvPolynomial (Fin 4) N) A ∘ f))
  let R := A ⧸ J
  let : Algebra (RatFunc PfaffianField) (MvPolynomial (Fin 4) N) :=
    Algebra.compHom _ (algebraMap (RatFunc PfaffianField) N)
  let : IsScalarTower (RatFunc PfaffianField) N (MvPolynomial (Fin 4) N) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let : Algebra (RatFunc PfaffianField) A :=
    Algebra.compHom _ (algebraMap (RatFunc PfaffianField) (MvPolynomial (Fin 4) N))
  let g : MvPolynomial (Fin 4) N →+* R :=
    (Ideal.Quotient.mk J).comp (algebraMap (MvPolynomial (Fin 4) N) A)
  -- Clearing the coefficient denominator kills every affine curve relation in R.
  have hkill : curveAffineIdeal 0 ≤ RingHom.ker (g.comp φ) := by
    intro p hp
    obtain ⟨n, hn⟩ := split_curveIdeal_saturation c t i j hij r hr p hp
    have hz : g (d ^ n * φ p) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (show (Ideal.span (Set.range f)).map (algebraMap _ A) ≤ J by
        rw [Ideal.map_span, ← Set.range_comp]) (Ideal.mem_map_of_mem (algebraMap _ A) hn)
    change g (φ p) = 0
    rw [map_mul, map_pow] at hz
    exact ((IsLocalization.Away.algebraMap_isUnit d).map (Ideal.Quotient.mk J)).pow n |>.mul_left_cancel
      (hz.trans (mul_zero _).symm)
  let ψ₀ : curveAffineRing0 →+* R := Ideal.Quotient.lift (curveAffineIdeal 0) (g.comp φ) hkill
  -- Compare the projection polynomial action with the given rational-function action.
  obtain ⟨q, hq⟩ := componentPointMap_factors P hP sigma
  have hbase (p : Polynomial PfaffianField) :
      componentPointMap (curveTraceDataOfPrime P hP) sigma
          (algebraMap (Polynomial PfaffianField) curveAffineRing0 p) =
        algebraMap (RatFunc PfaffianField) N
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) p) := by
    rw [hq]
    change q (algebraMap curveAffineRing0 curveFiberAlgebra
      (algebraMap (Polynomial PfaffianField) curveAffineRing0 p)) = _
    rw [← IsScalarTower.algebraMap_apply (Polynomial PfaffianField) curveAffineRing0 curveFiberAlgebra,
      IsScalarTower.algebraMap_apply (Polynomial PfaffianField) (RatFunc PfaffianField) curveFiberAlgebra,
      q.commutes]
  have hsplitpoly : ψ₀.comp (algebraMap (Polynomial PfaffianField) curveAffineRing0) =
      (g.comp MvPolynomial.C).comp
        ((componentPointMap (curveTraceDataOfPrime P hP) sigma).comp
          (algebraMap (Polynomial PfaffianField) curveAffineRing0)) := by
    apply Polynomial.ringHom_ext
    · intro x
      change ψ₀ (Polynomial.aeval curveAffineCoordinate0 (Polynomial.C x)) =
        g (MvPolynomial.C (componentPointMap (curveTraceDataOfPrime P hP) sigma
          (Polynomial.aeval curveAffineCoordinate0 (Polynomial.C x))))
      rw [Polynomial.aeval_C]
      change g (φ (MvPolynomial.C x)) = g (MvPolynomial.C (c x))
      simp [φ, splitProjectionPolynomialMap]
    · change ψ₀ (Polynomial.aeval curveAffineCoordinate0 Polynomial.X) =
        g (MvPolynomial.C (componentPointMap (curveTraceDataOfPrime P hP) sigma
          (Polynomial.aeval curveAffineCoordinate0 Polynomial.X)))
      rw [Polynomial.aeval_X]
      change g (φ (projectionForms 1)) = g (MvPolynomial.C t)
      congr 1
      simp [φ, splitProjectionPolynomialMap, splitProjectionCoordinates, projectionForms]
      ring
  have hpoly (p : Polynomial PfaffianField) :
      ψ₀ (algebraMap (Polynomial PfaffianField) curveAffineRing0 p) =
        algebraMap (RatFunc PfaffianField) R
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) p) := by
    change ψ₀ (algebraMap (Polynomial PfaffianField) curveAffineRing0 p) =
      g (MvPolynomial.C (algebraMap (RatFunc PfaffianField) N
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) p)))
    exact (RingHom.congr_fun hsplitpoly p).trans (congrArg (g ∘ MvPolynomial.C) (hbase p))
  -- The projection denominators are units, so the map extends to the entire fiber.
  have hunits (s : curveFiberSubmonoid) : IsUnit (ψ₀ s) := by
    obtain ⟨p, hp, heq⟩ := s.property
    change algebraMap (Polynomial PfaffianField) curveAffineRing0 p = s.val at heq
    rw [← heq, hpoly]
    exact (IsLocalization.map_units (RatFunc PfaffianField) ⟨p, hp⟩).map
      (algebraMap (RatFunc PfaffianField) R)
  let ψ : curveFiberAlgebra →+* R :=
    IsLocalization.lift (R := curveAffineRing0) (S := curveFiberAlgebra)
      (M := curveFiberSubmonoid) (g := ψ₀) (fun s ↦ hunits s)
  have hψ : ψ.comp (algebraMap (RatFunc PfaffianField) curveFiberAlgebra) =
      algebraMap (RatFunc PfaffianField) R := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial PfaffianField))
    apply RingHom.ext
    intro p
    change ψ (algebraMap (RatFunc PfaffianField) curveFiberAlgebra
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) p)) = _
    rw [← IsScalarTower.algebraMap_apply (Polynomial PfaffianField) (RatFunc PfaffianField)
      curveFiberAlgebra,
      IsScalarTower.algebraMap_apply (Polynomial PfaffianField) curveAffineRing0 curveFiberAlgebra]
    exact (IsLocalization.lift_eq (fun s ↦ hunits s) _).trans (hpoly p)
  let Ψ : curveFiberAlgebra →ₐ[RatFunc PfaffianField] R :=
    { toRingHom := ψ, commutes' := RingHom.congr_fun hψ }
  have hcoords (k : Fin 4) : Ψ (fiberCoordinate k) = g (MvPolynomial.X k) := by
    change ψ (algebraMap curveAffineRing0 curveFiberAlgebra
      (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))) = _
    rw [show ψ (algebraMap curveAffineRing0 curveFiberAlgebra
      (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))) =
        ψ₀ (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k))) from
      IsLocalization.lift_eq (fun s ↦ hunits s) _]
    change g (φ (MvPolynomial.X (Fin.natAdd 2 k))) = g (MvPolynomial.X k)
    fin_cases k <;> simp [φ, splitProjectionPolynomialMap, splitProjectionCoordinates]
  -- Transport the whole-fiber minimal-polynomial identity to the localized quotient.
  let G : MvPolynomial (Fin 4) N →ₐ[RatFunc PfaffianField] R :=
    { toRingHom := g, commutes' := fun _ ↦ rfl }
  intro k
  have hz : g (Polynomial.aeval (MvPolynomial.X k) (componentMinpoly (N := N) k)) = 0 := by
    change G (Polynomial.aeval (MvPolynomial.X k)
      ((minpoly (RatFunc PfaffianField) (fiberCoordinate k)).map
        (algebraMap (RatFunc PfaffianField) N))) = 0
    rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (g (MvPolynomial.X k))
      (minpoly (RatFunc PfaffianField) (fiberCoordinate k)) = 0
    rw [← hcoords, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  -- Quotient vanishing is localized ideal membership; clear one final power of d.
  have hmem : algebraMap (MvPolynomial (Fin 4) N) A
      (Polynomial.aeval (MvPolynomial.X k) (componentMinpoly (N := N) k)) ∈
        (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial (Fin 4) N) A) := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  obtain ⟨s, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers d) A
      (Ideal.span (Set.range f)) _).mp hmem
  exact ⟨n, hn⟩

/-- The relative four-normal Jacobian is nonzero on every concrete component chart. -/
theorem componentJacobian : ComponentJacobianGoal := by
  intro P hP N _ _ sigma i j hij r hr v hd
  exact component_jacobian_on_chart_of_saturation P hP sigma i j hij r hr v hd
    (component_minpoly_saturation P hP sigma i j hij r hr)

/-- Every concrete component has a smooth chart with nonzero four-normal Jacobian. -/
theorem exists_component_smoothChart_jacobian
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    {N : Type} [Field N] [Algebra (RatFunc PfaffianField) N]
    (sigma : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] N) :
    ∃ i j : Fin 5, ∃ hij : i ≠ j, ∃ r : Fin 6,
      ∃ hr : r ∈ pivotCurveIndices i j, ∃ v : Fin 6,
        MvPolynomial.eval (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma)
          (splitProjectionPolynomialMap
            (QcrGysinBTFourNormalSeal.curvePointCoefficients
              (componentPointMap (curveTraceDataOfPrime P hP) sigma))
            (componentPointMap (curveTraceDataOfPrime P hP) sigma curveAffineCoordinate0)
            (formalRefinementDenominator 0 i j hij r hr v)) ≠ 0 ∧
        (fourPointJacobian (componentSplitCoordinates (curveTraceDataOfPrime P hP) sigma)
          (componentFourNormalGenerators (curveTraceDataOfPrime P hP) sigma i j hij r hr)).det ≠ 0 := by
  obtain ⟨i, j, hij, r, hr, v, hv⟩ :=
    QcrGysinBTFourNormalSeal.exists_smoothChart_denominator_ne_zero (curveTraceDataOfPrime P hP) sigma
  exact ⟨i, j, hij, r, hr, v, hv, componentJacobian P hP sigma i j hij r hr v hv⟩

end QcrGysinBTFiberGeometry

end

end

section

/-!
# Monic models and principal generalized fractions

The algebraic lemmas from the verified blueprint appendices A–D, F and G
are combined with chosen integral monic models, module-valued principal
fractions, vanishing for the denominator ideal, positive-power denominator
raising, diagonal transformations, and functoriality in the coefficient module.
Ring-valued fractions are identified with the existing local-cohomology model
and the top cohomology of the actual augmented principal Čech complex.
First-denominator injectivity is proved for a supplied permutably regular
sequence.

The concrete second-chart degree bounds, positive degrees and affine-chart
injectivity, homogeneous cover, arbitrary-matrix transformation law,
four-variable bounded basis and global regular numerator remain to be proved.
No declaration in this file assumes those conclusions.
-/

noncomputable section
open Polynomial
namespace QcrGysinBTMonicFractions

open Polynomial
theorem minpoly_coeff_descends {R F B : Type*}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra F B] [IsScalarTower R F B]
    (x : B) (hx : IsIntegral R x) (i : ℕ) :
    ∃ a : R, algebraMap R F a = (minpoly F x).coeff i := by
  have hxF : IsIntegral F x := hx.tower_top
  obtain ⟨p, hp, hpx⟩ := hx
  have hdiv : minpoly F x ∣ p.map (algebraMap R F) :=
    minpoly.dvd F x ((aeval_map_algebraMap F x p).trans hpx)
  exact IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_coeff_of_dvd p (minpoly F x) hp (minpoly.monic hxF) hdiv i)
theorem minpoly_polynomial_descends {R F B : Type*}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra F B] [IsScalarTower R F B]
    (x : B) (hx : IsIntegral R x) :
    ∃ p : R[X], p.map (algebraMap R F) = minpoly F x := by
  exact (lifts_iff_set_range (minpoly F x)).mp
    ((lifts_iff_coeff_lifts (minpoly F x)).mpr (minpoly_coeff_descends x hx))
theorem monic_minpoly_descends {R F B : Type*}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra F B] [IsScalarTower R F B]
    (x : B) (hx : IsIntegral R x) :
    ∃ p : R[X], p.map (algebraMap R F) = minpoly F x ∧
      p.degree = (minpoly F x).degree ∧ p.Monic :=
  lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (minpoly F x)).mpr (minpoly_coeff_descends x hx))
    (minpoly.monic hx.tower_top)
open QcrPfaffianFamily QcrCurveIncidence QcrTraceFormInstance QcrGysinBTFiberGeometry
theorem fiber_coordinate_integral (k : Fin 4) :
    IsIntegral (Polynomial PfaffianField) (fiberCoordinate k) :=
by
  let a : curveAffineRing0 := curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k))
  have ha : IsIntegral (Polynomial PfaffianField) a :=
    IsIntegral.of_finite (Polynomial PfaffianField) (B := curveAffineRing0) a
  exact IsIntegral.algebraMap (R := Polynomial PfaffianField) (A := curveAffineRing0)
    (B := curveFiberAlgebra) ha

theorem fiber_minpoly_integral_model (k : Fin 4) :
    ∃ p : (Polynomial PfaffianField)[X],
      p.map (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)) =
        minpoly (RatFunc PfaffianField) (fiberCoordinate k) ∧
      p.degree = (minpoly (RatFunc PfaffianField) (fiberCoordinate k)).degree ∧ p.Monic :=
  monic_minpoly_descends (fiberCoordinate k) (fiber_coordinate_integral k)

open Polynomial
theorem monic_division {R : Type*} [CommRing R] (h m : R[X]) :
    h * derivative m = (h * derivative m /ₘ m) * m + (h * derivative m %ₘ m) := by
  simpa [add_comm, mul_comm] using (modByMonic_add_div (h * derivative m) m).symm

theorem det_zero_off_support {F : Type*} [Field F] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n F) (v : n → F)
    (hv : v ≠ 0) (hAv : A.mulVec v = 0) : A.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hAv⟩

theorem division_fraction {F : Type*} [Field F]
    (H M Q R C y : F) (hy : y ≠ 0) (hm : M ≠ 0) (heq : H = Q * M + R) :
    H / M - C / y = Q + (R * y - C * M) / (y * M) := by
  field_simp [hy, hm]
  linear_combination y * heq

open Polynomial
theorem delta_numerator_degree {R : Type*} [CommRing R]
    (r m : R[X]) (d : ℕ) (hm : m.Monic) (hd : m.natDegree = d + 1)
    (hr : r.natDegree ≤ d) :
    (r * X - C (r.coeff d) * m).degree < ((d + 1 : ℕ) : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).2
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [coeff_sub, coeff_mul_X, coeff_C_mul]
  by_cases hk : k = d
  · subst k
    simp [← hd, hm.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < k.succ), mul_zero, sub_self]

open Polynomial
theorem remainder_at_root {F : Type*} [Field F] (p m : F[X]) (a : F)
    (ha : m.eval a = 0) : (p %ₘ m).eval a = p.eval a := by
  simp [modByMonic_eq_sub_mul_div, ha]

theorem split_residue_coefficient {F : Type*} [Field F] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (v : ι → F) (hv : Set.InjOn v s)
    (p : F[X]) :
    (p %ₘ Lagrange.nodal s v).coeff (s.card - 1) =
      ∑ i ∈ s, p.eval (v i) / (Lagrange.nodal s v).derivative.eval (v i) := by
  have hr : (p %ₘ Lagrange.nodal s v).degree < (s.card : WithBot ℕ) := by
    simpa only [Lagrange.degree_nodal] using degree_modByMonic_lt p Lagrange.nodal_monic
  rw [Lagrange.coeff_eq_sum hv hr]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [remainder_at_root p _ _ (Lagrange.eval_nodal_at_node hi),
    Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal]
theorem split_derivative_ne_zero {F : Type*} [Field F] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (v : ι → F) (hv : Set.InjOn v s)
    (i : ι) (hi : i ∈ s) :
    (Lagrange.nodal s v).derivative.eval (v i) ≠ 0 := by
  simpa only [Lagrange.nodalWeight_eq_eval_derivative_nodal hi, ne_eq, inv_eq_zero]
    using Lagrange.nodalWeight_ne_zero hv hi

theorem split_trace_coefficient {F : Type*} [Field F] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (v : ι → F) (hv : Set.InjOn v s)
    (h : F[X]) :
    (h * (Lagrange.nodal s v).derivative %ₘ Lagrange.nodal s v).coeff (s.card - 1) =
      ∑ i ∈ s, h.eval (v i) := by
  rw [split_residue_coefficient s v hv]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  simp only [eval_mul, mul_div_cancel_right₀ _ (split_derivative_ne_zero s v hv i hi)]

theorem adjugate_relation {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (f g : n → R)
    (h : A.mulVec f = g) : A.adjugate.mulVec g = A.det • f := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem determinant_annihilates_quotient {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (I : Ideal R) (A : Matrix n n R)
    (f g : n → R) (h : A.mulVec f = g) (hg : ∀ j, g j ∈ I) (i : n) :
    A.det * f i ∈ I := by
  have hi := congrFun (adjugate_relation A f g h) i
  change A.adjugate.mulVec g i = A.det * f i at hi
  rw [← hi]
  exact I.sum_mem (fun j _ ↦ I.mul_mem_left _ (hg j))

open HodgeComputer.CechDeRham
theorem base_top_kills_base_one {K F A : Type} [CommRing K]
    [CommRing F] [CommRing A] [Algebra K F] [Algebra K A]
    [Subsingleton (deRhamModule K F 4)] (f : F →ₐ[K] A)
    (a : deRhamModule K F 1) (theta : deRhamModule K F 3) :
    deRhamWedge K A 1 3 (deRhamMap f 1 a) (deRhamMap f 3 theta) = 0 := by
  rw [← deRhamMap_wedge, Subsingleton.elim
    (deRhamWedge K F 1 3 a theta) (0 : deRhamModule K F 4), map_zero]
open QcrSymbols QcrPfaffianFamily QcrTraceForm
theorem ratFunc_four_subsingleton :
    Subsingleton (deRhamModule GenericField (RatFunc PfaffianField) 4) := by
  let R := Polynomial PfaffianField
  let F := RatFunc PfaffianField
  have : Algebra.FormallyEtale R F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Subsingleton (deRhamModule GenericField R 4) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      polyKaehlerBasis polyKaehlerBasis.span_eq 4 (by simp)
  exact Function.Injective.subsingleton
    (deRhamModuleBaseChange GenericField R F 4).symm.injective

/-- A fixed integral monic model, chosen for the whole generic fiber algebra. -/
def fiberMonicModel (k : Fin 4) : (Polynomial PfaffianField)[X] :=
  (fiber_minpoly_integral_model k).choose

theorem fiberMonicModel_map (k : Fin 4) :
    (fiberMonicModel k).map
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)) =
      minpoly (RatFunc PfaffianField) (fiberCoordinate k) :=
  (fiber_minpoly_integral_model k).choose_spec.1

theorem fiberMonicModel_monic (k : Fin 4) : (fiberMonicModel k).Monic :=
  (fiber_minpoly_integral_model k).choose_spec.2.2

/-- The normal degree; positivity requires nontriviality of the fiber algebra. -/
def fiberMonicDegree (k : Fin 4) : ℕ := (fiberMonicModel k).natDegree

theorem fiberMonicModel_natDegree (k : Fin 4) :
    fiberMonicDegree k =
      (minpoly (RatFunc PfaffianField) (fiberCoordinate k)).natDegree :=
  congrArg (fun d : WithBot ℕ ↦ d.unbotD 0) (fiber_minpoly_integral_model k).choose_spec.2.1

theorem fiberMonicModel_aeval (k : Fin 4) :
    aeval (fiberCoordinate k) (fiberMonicModel k) = 0 := by
  rw [← aeval_map_algebraMap (RatFunc PfaffianField), fiberMonicModel_map, minpoly.aeval]

section PrincipalFractions

variable {A : Type*} [CommRing A] {T : Type*} [AddCommGroup T] [Module A T]
  {n : ℕ}

open scoped TensorProduct

/-- Product of all ordered denominators except the indicated face. -/
def faceProduct (f : Fin n → A) (i : Fin n) : A :=
  ∏ j ∈ Finset.univ.erase i, f j

theorem faceProduct_mul (f : Fin n → A) (i : Fin n) :
    faceProduct f i * f i = ∏ j, f j :=
  Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)

/-- The restriction from a codimension-one principal intersection to the full one. -/
def faceLocalization (f : Fin n → A) (i : Fin n) :
    Localization.Away (faceProduct f i) →ₐ[A] Localization.Away (∏ j, f j) :=
  IsLocalization.Away.liftAlgHom (faceProduct f i)
    (f := Algebra.ofId A (Localization.Away (∏ j, f j)))
    (IsLocalization.Away.isUnit_of_dvd (∏ j, f j)
      ⟨f i, (faceProduct_mul f i).symm⟩)

/-- The face restriction with arbitrary module coefficients. -/
def dropFace (f : Fin n → A) (i : Fin n) :
    Localization.Away (faceProduct f i) ⊗[A] T →ₗ[A]
      Localization.Away (∏ j, f j) ⊗[A] T :=
  TensorProduct.map (faceLocalization f i).toLinearMap LinearMap.id

/-- The submodule of principal Čech boundaries in the top intersection. -/
def fractionBoundaries (T : Type*) [AddCommGroup T] [Module A T] (f : Fin n → A) :
    Submodule A (Localization.Away (∏ j, f j) ⊗[A] T) :=
  ⨆ i : Fin n, LinearMap.range (dropFace (T := T) f i)

/-- Principal generalized fractions, with the ordered denominator list retained. -/
abbrev GenFrac (T : Type*) [AddCommGroup T] [Module A T] (f : Fin n → A) : Type _ :=
  (Localization.Away (∏ j, f j) ⊗[A] T) ⧸ fractionBoundaries T f

instance genFracAddCommGroup (f : Fin n → A) : AddCommGroup (GenFrac T f) :=
  inferInstanceAs (AddCommGroup (_ ⧸ fractionBoundaries T f))

instance genFracModule (f : Fin n → A) : Module A (GenFrac T f) :=
  inferInstanceAs (Module A (_ ⧸ fractionBoundaries T f))

/-- The class with first powers of the listed denominators. -/
def genFrac (ω : T) (f : Fin n → A) : GenFrac T f :=
  (fractionBoundaries T f).mkQ
    (IsLocalization.Away.invSelf (∏ j, f j) ⊗ₜ[A] ω)

theorem faceLocalization_invSelf (f : Fin n → A) (i : Fin n) :
    faceLocalization f i (IsLocalization.Away.invSelf (faceProduct f i)) =
      algebraMap A (Localization.Away (∏ j, f j)) (f i) *
        IsLocalization.Away.invSelf (∏ j, f j) := by
  apply (IsLocalization.Away.algebraMap_isUnit (∏ j, f j)
    (S := Localization.Away (∏ j, f j))).mul_left_cancel
  have h := congrArg (faceLocalization f i)
    (IsLocalization.Away.mul_invSelf (faceProduct f i)
      (S := Localization.Away (faceProduct f i)))
  simp only [map_mul, AlgHom.commutes, map_one] at h
  rw [mul_left_comm _ _ (IsLocalization.Away.invSelf (∏ j, f j)),
    IsLocalization.Away.mul_invSelf, mul_one]
  have hprod := congrArg (algebraMap A (Localization.Away (∏ j, f j)))
    (faceProduct_mul f i)
  rw [map_mul] at hprod
  rw [← hprod, mul_right_comm, h, one_mul]

/-- The first-denominator construction is linear in its numerator. -/
def genFracLinear (f : Fin n → A) : T →ₗ[A] GenFrac T f :=
  (fractionBoundaries T f).mkQ.comp
    ((TensorProduct.mk A (Localization.Away (∏ j, f j)) T)
      (IsLocalization.Away.invSelf (∏ j, f j)))

theorem genFracLinear_apply (f : Fin n → A) (ω : T) :
    genFracLinear f ω = genFrac ω f := rfl

/-- Every numerator divisible by a listed denominator is a face boundary. -/
theorem genFrac_smul_denominator (f : Fin n → A) (i : Fin n) (ω : T) :
    genFrac (f i • ω) f = 0 := by
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  apply (le_iSup (fun j : Fin n ↦ LinearMap.range (dropFace (T := T) f j)) i)
  refine ⟨IsLocalization.Away.invSelf (faceProduct f i) ⊗ₜ[A] ω, ?_⟩
  simp only [dropFace, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    faceLocalization_invSelf]
  rw [← Algebra.smul_def, TensorProduct.smul_tmul]

/-- Localization restriction when every new denominator is a multiple of the old one. -/
def denominatorLocalization {f g : Fin n → A} (h : ∀ i, f i ∣ g i)
    (s : Finset (Fin n)) :
    Localization.Away (∏ i ∈ s, f i) →ₐ[A] Localization.Away (∏ i ∈ s, g i) :=
  IsLocalization.Away.liftAlgHom (∏ i ∈ s, f i)
    (f := Algebra.ofId A (Localization.Away (∏ i ∈ s, g i)))
    (IsLocalization.Away.isUnit_of_dvd (∏ i ∈ s, g i)
      (Finset.prod_dvd_prod_of_dvd f g (fun i _ ↦ h i)))

theorem denominatorLocalization_face {f g : Fin n → A} (h : ∀ i, f i ∣ g i)
    (i : Fin n) :
    (denominatorLocalization h Finset.univ).comp (faceLocalization f i) =
      (faceLocalization g i).comp (denominatorLocalization h (Finset.univ.erase i)) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (faceProduct f i))
  ext

/-- Restriction of the full-intersection module under componentwise divisibility. -/
def denominatorTensor {f g : Fin n → A} (h : ∀ i, f i ∣ g i)
    (s : Finset (Fin n)) :
    Localization.Away (∏ i ∈ s, f i) ⊗[A] T →ₗ[A]
      Localization.Away (∏ i ∈ s, g i) ⊗[A] T :=
  TensorProduct.map (denominatorLocalization h s).toLinearMap LinearMap.id

theorem denominatorTensor_face {f g : Fin n → A} (h : ∀ i, f i ∣ g i)
    (i : Fin n) :
    (denominatorTensor (T := T) h Finset.univ).comp (dropFace f i) =
      (dropFace g i).comp (denominatorTensor h (Finset.univ.erase i)) := by
  ext a ω
  exact congrArg (fun b ↦ b ⊗ₜ[A] ω)
    (AlgHom.congr_fun (denominatorLocalization_face h i) a)

/-- Principal localization restriction descends through the face boundaries. -/
def denominatorMap {f g : Fin n → A} (h : ∀ i, f i ∣ g i) :
    GenFrac T f →ₗ[A] GenFrac T g :=
  (fractionBoundaries T f).mapQ (fractionBoundaries T g)
    (denominatorTensor h Finset.univ) (by
      apply iSup_le
      intro i x hx
      obtain ⟨y, rfl⟩ := hx
      change denominatorTensor h Finset.univ (dropFace f i y) ∈ fractionBoundaries T g
      rw [← LinearMap.comp_apply, denominatorTensor_face]
      exact (le_iSup (fun j : Fin n ↦ LinearMap.range (dropFace (T := T) g j)) i)
        ⟨denominatorTensor h (Finset.univ.erase i) y, rfl⟩)

/-- Inverses transform by the multiplier, without any domain hypothesis. -/
theorem localization_invSelf_of_mul (x y a : A) (h : y = a * x)
    (φ : Localization.Away x →ₐ[A] Localization.Away y) :
    φ (IsLocalization.Away.invSelf x) =
      algebraMap A (Localization.Away y) a * IsLocalization.Away.invSelf y := by
  have hx : IsUnit (algebraMap A (Localization.Away y) x) :=
    IsLocalization.Away.isUnit_of_dvd y ⟨a, by rw [h, mul_comm]⟩
  apply hx.mul_left_cancel
  have hinv := congrArg φ
    (IsLocalization.Away.mul_invSelf x (S := Localization.Away x))
  simp only [map_mul, AlgHom.commutes, map_one] at hinv
  rw [hinv]
  have hmap := congrArg (algebraMap A (Localization.Away y)) h
  rw [map_mul] at hmap
  rw [← mul_assoc, mul_comm (algebraMap A (Localization.Away y) x),
    ← hmap, IsLocalization.Away.mul_invSelf]

/-- The fraction map for a diagonal relation matrix. -/
def diagonalMap (f a : Fin n → A) : GenFrac T f →ₗ[A] GenFrac T (fun i ↦ a i * f i) :=
  denominatorMap (fun i ↦ dvd_mul_left (f i) (a i))

theorem diagonalMap_genFrac (f a : Fin n → A) (ω : T) :
    diagonalMap f a (genFrac ω f) = genFrac ((∏ i, a i) • ω) (fun i ↦ a i * f i) := by
  change (fractionBoundaries T (fun i ↦ a i * f i)).mkQ
    ((denominatorLocalization (fun i ↦ dvd_mul_left (f i) (a i)) Finset.univ)
      (IsLocalization.Away.invSelf (∏ i, f i)) ⊗ₜ[A] ω) = _
  rw [localization_invSelf_of_mul _ _ (∏ i, a i) (Finset.prod_mul_distrib)]
  rw [← Algebra.smul_def, TensorProduct.smul_tmul]
  rfl

/-- The specified positive powers give a restriction of principal fractions. -/
def denominatorRaisingMap (f : Fin n → A) (e : Fin n → ℕ) (he : ∀ i, 0 < e i) :
    GenFrac T f →ₗ[A] GenFrac T (fun i ↦ f i ^ e i) :=
  denominatorMap (fun i ↦ ⟨f i ^ (e i - 1), by
    rw [← pow_succ', Nat.sub_add_cancel (he i)]⟩)

/-- Denominator raising, stated using the map between the two fraction modules. -/
theorem denominator_raising (f : Fin n → A) (e : Fin n → ℕ)
    (he : ∀ i, 0 < e i) (ω : T) :
    denominatorRaisingMap f e he (genFrac ω f) =
      genFrac ((∏ i, f i ^ (e i - 1)) • ω) (fun i ↦ f i ^ e i) := by
  change (fractionBoundaries T (fun i ↦ f i ^ e i)).mkQ
    ((denominatorLocalization (fun i ↦ ⟨f i ^ (e i - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (he i)]⟩) Finset.univ)
      (IsLocalization.Away.invSelf (∏ i, f i)) ⊗ₜ[A] ω) = _
  have hp : (∏ i, f i ^ e i) = (∏ i, f i ^ (e i - 1)) * ∏ i, f i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ ↦ by
      rw [← pow_succ, Nat.sub_add_cancel (he i)])
  rw [localization_invSelf_of_mul _ _ _ hp]
  rw [← Algebra.smul_def, TensorProduct.smul_tmul]
  rfl

section ModuleFunctor

variable {U V : Type*} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]

theorem numeratorTensor_face (f : Fin n → A) (u : T →ₗ[A] U) (i : Fin n) :
    (u.lTensor (Localization.Away (∏ j, f j))).comp (dropFace f i) =
      (dropFace f i).comp (u.lTensor (Localization.Away (faceProduct f i))) := by
  ext a ω
  rfl

/-- Functoriality in the coefficient module. -/
def mapNumerator (f : Fin n → A) (u : T →ₗ[A] U) : GenFrac T f →ₗ[A] GenFrac U f :=
  (fractionBoundaries T f).mapQ (fractionBoundaries U f)
    (u.lTensor (Localization.Away (∏ j, f j))) (by
      apply iSup_le
      intro i x hx
      obtain ⟨y, rfl⟩ := hx
      change (u.lTensor (Localization.Away (∏ j, f j))) (dropFace f i y) ∈
        fractionBoundaries U f
      rw [← LinearMap.comp_apply, numeratorTensor_face]
      exact (le_iSup (fun j : Fin n ↦ LinearMap.range (dropFace (T := U) f j)) i)
        ⟨(u.lTensor (Localization.Away (faceProduct f i))) y, rfl⟩)

theorem mapNumerator_genFrac (f : Fin n → A) (u : T →ₗ[A] U) (ω : T) :
    mapNumerator f u (genFrac ω f) = genFrac (u ω) f := rfl

theorem mapNumerator_id (f : Fin n → A) :
    mapNumerator f (LinearMap.id : T →ₗ[A] T) = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext a ω
  rfl

theorem mapNumerator_comp (f : Fin n → A) (u : T →ₗ[A] U) (v : U →ₗ[A] V) :
    mapNumerator f (v.comp u) = (mapNumerator f v).comp (mapNumerator f u) := by
  apply Submodule.linearMap_qext
  ext a ω
  rfl

end ModuleFunctor

/-- Tensoring ring coefficients has the expected compatibility with face restriction. -/
theorem rid_dropFace (f : Fin n → A) (i : Fin n) :
    (TensorProduct.rid A (Localization.Away (∏ j, f j))).toLinearMap.comp (dropFace f i) =
      (faceLocalization f i).toLinearMap.comp
        (TensorProduct.rid A (Localization.Away (faceProduct f i))).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  exact ((faceLocalization f i).toLinearMap.map_smul b a).symm

theorem fractionBoundaries_rid (f : Fin n → A) :
    (fractionBoundaries A f).map
      (TensorProduct.rid A (Localization.Away (∏ j, f j))).toLinearMap =
        localCohomSub A f := by
  unfold fractionBoundaries localCohomSub
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [← LinearMap.range_comp, rid_dropFace, LinearMap.range_comp]
  simp only [LinearEquiv.range, Submodule.map_top]
  rfl

/-- The ring-valued fractions agree with the existing principal local-cohomology model. -/
def ringFractionEquiv (f : Fin n → A) : GenFrac A f ≃ₗ[A] localCohomMod A f :=
  Submodule.Quotient.equiv (fractionBoundaries A f) (localCohomSub A f)
    (TensorProduct.rid A (Localization.Away (∏ j, f j))) (fractionBoundaries_rid f)

theorem ringFractionEquiv_genFrac (f : Fin n → A) (a : A) :
    ringFractionEquiv f (genFrac a f) = mkMod f a 0 := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  change TensorProduct.rid A (Localization.Away (∏ j, f j))
    (IsLocalization.Away.invSelf (∏ j, f j) ⊗ₜ[A] a) = mkFrac f a 0
  rw [TensorProduct.rid_tmul]
  simp only [mkFrac, Pi.zero_apply, zero_add, pow_one, prod_invT_eq_invSelf,
    Algebra.smul_def]
  rfl

/-- Ordered top Čech cochains give principal fractions. This uses the augmented complex. -/
def augmentedTopFraction (f : Fin (n + 1) → A) :
    algAugCechObj f (n + 1) →ₗ[A] GenFrac A f :=
  (ringFractionEquiv f).symm.toLinearMap.comp
    ((localCohomSub A f).mkQ.comp (algAugCechTopEval f))

theorem augmentedTopFraction_eq_zero_iff (f : Fin (n + 1) → A)
    (c : algAugCechObj f (n + 1)) :
    augmentedTopFraction f c = 0 ↔ ∃ b : algAugCechObj f n, algAugCechD f n b = c := by
  change (ringFractionEquiv f).symm (Submodule.Quotient.mk _) = 0 ↔ _
  rw [(ringFractionEquiv f).symm.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero,
    algAugCechTopEval_mem_localCohomSub_iff]

private theorem univ_subset_ordFinset_self (α : Fin n ↪o Fin n) :
    Finset.univ ⊆ ordFinset α := by
  rw [ordEmb_fin_self_eq_refl α, ordFinset_refl]

/-- A section of top evaluation, using the unique ordered full intersection. -/
def augmentedTopLift (f : Fin n → A) : LocFull A f →ₗ[A] algAugCechObj f n where
  toFun a α := locSubMap f (univ_subset_ordFinset_self α) a
  map_add' a b := by funext α; exact map_add _ _ _
  map_smul' r a := by
    funext α
    exact (locSubMap f (univ_subset_ordFinset_self α)).toLinearMap.map_smul r a

theorem augmentedTopLift_eval (f : Fin n → A) (a : LocFull A f) :
    algAugCechTopEval f (augmentedTopLift f a) = a := by
  change locSubMap f (Finset.subset_univ _)
    (locSubMap f (univ_subset_ordFinset_self (ordRefl n)) a) = a
  rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id]
  rfl

theorem augmentedTopFraction_surjective (f : Fin (n + 1) → A) :
    Function.Surjective (augmentedTopFraction f) := by
  intro c
  obtain ⟨a, ha⟩ := (localCohomSub A f).mkQ_surjective (ringFractionEquiv f c)
  refine ⟨augmentedTopLift f a, ?_⟩
  change (ringFractionEquiv f).symm
    ((localCohomSub A f).mkQ (algAugCechTopEval f (augmentedTopLift f a))) = c
  rw [augmentedTopLift_eval, ha, LinearEquiv.symm_apply_apply]

/-- The kernel description gives the top Čech cokernel without any regularity assumption. -/
def augmentedTopCokerEquiv (f : Fin (n + 1) → A) :
    (algAugCechObj f (n + 1) ⧸ LinearMap.range (algAugCechD f n)) ≃ₗ[A] GenFrac A f := by
  have hker : LinearMap.ker (augmentedTopFraction f) =
      LinearMap.range (algAugCechD f n) := by
    ext c
    exact augmentedTopFraction_eq_zero_iff f c
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((augmentedTopFraction f).quotKerEquivOfSurjective (augmentedTopFraction_surjective f))

/-- The top-cycle realization uses the actual repository Čech complex. -/
def topCycleFraction (f : Fin (n + 1) → A) :
    (algAugCech A f).cycles ((n : ℤ) + 1) →ₗ[A] GenFrac A f :=
  (augmentedTopFraction f).comp ((algAugCech A f).cycles ((n : ℤ) + 1)).subtype

theorem topCycleFraction_ker (f : Fin (n + 1) → A) :
    LinearMap.ker (topCycleFraction f) =
      (algAugCech A f).boundariesInCycles ((n : ℤ) + 1) := by
  ext c
  change augmentedTopFraction f c.val = 0 ↔
    c.val ∈ (algAugCech A f).boundaries ((n : ℤ) + 1)
  exact (augmentedTopFraction_eq_zero_iff f c.val).trans
    (KComplex.mem_boundaries_succ_iff (algAugCech A f) (n : ℤ) c.val).symm

theorem topCycleFraction_surjective (f : Fin (n + 1) → A) :
    Function.Surjective (topCycleFraction f) := by
  intro c
  obtain ⟨b, hb⟩ := augmentedTopFraction_surjective f c
  have hz : algAugCechD f (n + 1) b = 0 := by
    let := isEmpty_ordEmb_of_lt (Nat.lt_succ_self (n + 1))
    exact Subsingleton.elim _ _
  exact ⟨⟨b, hz⟩, hb⟩

/-- Top augmented principal Čech cohomology is the ring-valued fraction module. -/
def augmentedCechTopEquiv (f : Fin (n + 1) → A) :
    (algAugCech A f).H ((n : ℤ) + 1) ≃ₗ[A] GenFrac A f :=
  (Submodule.quotEquivOfEq _ _ (topCycleFraction_ker f).symm).trans
    ((topCycleFraction f).quotKerEquivOfSurjective (topCycleFraction_surjective f))

/-- First-denominator injection for an explicitly supplied regular sequence. -/
def regularFirstDenominator {f : Fin n → A} (hreg : IsPermRegular A f) :
    (A ⧸ Ideal.span (Set.range f)) →ₗ[A] GenFrac A f :=
  (ringFractionEquiv f).symm.toLinearMap.comp
    ((poleFilt A f 0).subtype.comp (degZeroEquiv hreg).toLinearMap)

theorem regularFirstDenominator_injective {f : Fin n → A} (hreg : IsPermRegular A f) :
    Function.Injective (regularFirstDenominator hreg) :=
  (ringFractionEquiv f).symm.injective.comp
    (Subtype.val_injective.comp (degZeroEquiv hreg).injective)

theorem regularFirstDenominator_mk {f : Fin n → A} (hreg : IsPermRegular A f) (a : A) :
    regularFirstDenominator hreg (Ideal.Quotient.mk _ a) = genFrac a f := by
  apply (ringFractionEquiv f).injective
  change ringFractionEquiv f ((ringFractionEquiv f).symm (mkMod f a 0)) = _
  rw [LinearEquiv.apply_symm_apply, ringFractionEquiv_genFrac]

/-- Every element of the denominator ideal acts trivially on a first-denominator class. -/
theorem genFrac_smul_mem_ideal (f : Fin n → A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) (ω : T) : genFrac (a • ω) f = 0 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  change genFracLinear f (a • ω) = 0
  rw [← hc, Finset.sum_smul, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_smul, map_smul]
  change c i • genFrac (f i • ω) f = 0
  rw [genFrac_smul_denominator, smul_zero]

end PrincipalFractions

end QcrGysinBTMonicFractions

end

end
