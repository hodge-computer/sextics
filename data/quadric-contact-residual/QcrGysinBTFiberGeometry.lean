import Proposal.QcrGysinBTFourNormalSeal
set_option autoImplicit false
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
