import Proposal.QcrCurveSmooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Smooth charts, reduced/étale generic fiber, and 3-equation regular-sequence charts

Companion module to `QcrCurveSmooth.lean` completing:
- Smoothness / étaleness of the 84 smooth affine charts of `C_L` and `Ω⁴_{C_L/K} = 0` on all
  finite intersections (`genericCurveSmoothCover_inter_deRham_four_eq_zero`),
- Reducedness of `C_L` (`curveAffineRing_isReduced`) and reduced/étale generic fiber differential
  trace exports (`curveGenericFiberEquivProd`, `curveGenericFiber_etale`,
  `curveGenericFiberDiffTrace`),
- Projective hypersurface `X_L`, explicit 3-equation regular-sequence charts of `C_L ↪ X_L`,
  explicit `3 × 3` transition matrices, overlap compatibility, and glued fundamental class.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCurveSmooth

open QcrCurveIncidence QcrPfaffianFamily QcrPfaffianSeed QcrSymbols MvPolynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open scoped TensorProduct Matrix

section CurveSmoothChartsFiber

private theorem naive_jacobian_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (eqs : Fin 5 → MvPolynomial (Fin 5) R)
    (f : MvPolynomial (Fin 5) R ⧸ Ideal.span (Set.range eqs) →ₐ[R] S) :
    f ((Algebra.PreSubmersivePresentation.naive (R := R) (v := eqs) id
        Function.injective_id).jacobian) =
      (Matrix.of fun i j : Fin 5 ↦
        f (Ideal.Quotient.mk _ (MvPolynomial.pderiv i (eqs j)))).det := by
  let I := Ideal.span (Set.range eqs)
  let P := Algebra.PreSubmersivePresentation.naive (R := R) (v := eqs) id Function.injective_id
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have halg : ∀ p : MvPolynomial (Fin 5) R,
      algebraMap P.Ring (MvPolynomial (Fin 5) R ⧸ I) p = Ideal.Quotient.mk I p := by
    intro p
    rw [P.toGenerators.algebraMap_apply]
    have h : MvPolynomial.aeval (R := R) P.val = Ideal.Quotient.mkₐ R I := by
      ext i; rw [MvPolynomial.aeval_X]; rfl
    exact AlgHom.congr_fun h p
  rw [halg]
  let g : MvPolynomial (Fin 5) R →+* S := f.toRingHom.comp (Ideal.Quotient.mk I)
  change g P.jacobiMatrix.det = _
  rw [RingHom.map_det g P.jacobiMatrix]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, g, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P,
    Algebra.PreSubmersivePresentation.jacobiMatrix_naive, id_eq]
  rfl

private theorem naive_jacobian_eq_mk_det {R : Type*} [CommRing R]
    (eqs : Fin 5 → MvPolynomial (Fin 5) R) :
    (Algebra.PreSubmersivePresentation.naive (R := R) (v := eqs) id
        Function.injective_id).jacobian =
      Ideal.Quotient.mk _ (Matrix.of fun i j : Fin 5 ↦ MvPolynomial.pderiv i (eqs j)).det := by
  have h := naive_jacobian_map eqs
    (AlgHom.id R (MvPolynomial (Fin 5) R ⧸ Ideal.span (Set.range eqs)))
  simp only [AlgHom.id_apply] at h
  rw [h, RingHom.map_det (Ideal.Quotient.mk _)]
  rfl

private theorem chartSplitToSmooth_mk (a : Fin 2) (e : Fin 7) (v : Fin 6)
    (p : MvPolynomial (Fin 5) CurveParameterPolynomial) :
    chartSplitToSmooth a e v (Ideal.Quotient.mk _ p) =
      curveSmoothPolyMap a e v (splitVarInv v p) := rfl

private theorem chartSplit_jacobian_eq_det (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    chartSplitToSmooth a e v (chartSplitPrePres a e v).jacobian =
      (Matrix.of fun i j : Fin 5 ↦
        chartSplitToSmooth a e v (Ideal.Quotient.mk _
          (MvPolynomial.pderiv i (splitVarTo v (chartEqs a e j))))).det :=
  naive_jacobian_map (R := CurveParameterPolynomial) (S := CurveSmoothChartRing a e v)
    (fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i)) (chartSplitToSmooth a e v)

private theorem map_det_of_hom {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R → S) (h1 : f 1 = 1) (hm : ∀ x y, f (x * y) = f x * f y)
    (h0 : f 0 = 0) (ha : ∀ x y, f (x + y) = f x + f y) (M : Matrix n n R) :
    f M.det = (M.map f).det := by
  let φ : R →+* S := ⟨⟨⟨f, h1⟩, hm⟩, h0, ha⟩
  exact RingHom.map_det φ M

theorem chartSplitToSmooth_jacobian (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    chartSplitToSmooth a e v (chartSplitPrePres a e v).jacobian =
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
        (curveAffineToBase a (chartJacDet a e v)) := by
  rw [chartSplit_jacobian_eq_det]
  let f : curveAffineRing a → CurveSmoothChartRing a e v :=
    fun x ↦ algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v) (curveAffineToBase a x)
  have hmat : (Matrix.of fun i j : Fin 5 ↦
      chartSplitToSmooth a e v (Ideal.Quotient.mk _
        (MvPolynomial.pderiv i (splitVarTo v (chartEqs a e j))))) =
      ((Matrix.of fun i j : Fin 5 ↦ chartJacMat a e i (v.succAbove j)).map f)ᵀ := by
    ext i j
    change chartSplitToSmooth a e v (Ideal.Quotient.mk _
        (MvPolynomial.pderiv i (splitVarTo v (chartEqs a e j)))) =
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
        (curveAffineToBase a (curveAffineQuotient a (pderiv (v.succAbove i) (chartEqs a e j))))
    rw [pderiv_splitVarTo, chartSplitToSmooth_mk, splitVarInv_comp_to]
    rfl
  rw [hmat, Matrix.det_transpose]
  exact (map_det_of_hom f (by simp [f]) (fun x y ↦ by simp [f]) (by simp [f])
    (fun x y ↦ by simp [f]) (Matrix.of fun i j : Fin 5 ↦ chartJacMat a e i (v.succAbove j))).symm

private theorem curveAffineToBase_mul (a : Fin 2) (x y : curveAffineRing a) :
    curveAffineToBase a (x * y) = curveAffineToBase a x * curveAffineToBase a y :=
  map_mul (curveAffineToBase a) x y

private theorem curveAffineToBase_pow (a : Fin 2) (x : curveAffineRing a) (n : ℕ) :
    curveAffineToBase a (x ^ n) = (curveAffineToBase a x) ^ n :=
  map_pow (curveAffineToBase a) x n

private theorem chartSplitToSmooth_mul (a : Fin 2) (e : Fin 7) (v : Fin 6)
    (x y : ChartSplitQuot a e v) :
    chartSplitToSmooth a e v (x * y) =
      chartSplitToSmooth a e v x * chartSplitToSmooth a e v y :=
  map_mul (chartSplitToSmooth a e v) x y

theorem chartSplitToSmooth_locElem (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    chartSplitToSmooth a e v (chartSplitLocElem a e v) =
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v) (chartElemBase a e v) := by
  have hL : chartSplitLocElem a e v =
      Ideal.Quotient.mk _ (splitVarTo v (pivotB e)) * (chartSplitPrePres a e v).jacobian := rfl
  have hR : chartElemBase a e v =
      curveAffineToBase a (curveAffineQuotient a (pivotB e)) *
        curveAffineToBase a (chartJacDet a e v) :=
    curveAffineToBase_mul a (curveAffineQuotient a (pivotB e)) (chartJacDet a e v)
  rw [hL, hR, chartSplitToSmooth_mul, map_mul, chartSplitToSmooth_jacobian, chartSplitToSmooth_mk,
    splitVarInv_comp_to]
  rfl

private theorem pivot_mul_curveIdeal_mem_five {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (q a_eq : R) (e : Fin 7) (eqs : Fin 5 → R)
    (h0 : eqs 0 = pf5 B (pivotOther3 e 0))
    (h1 : eqs 1 = pf5 B (pivotOther3 e 1))
    (h2 : eqs 2 = pf5 B (pivotOther3 e 2))
    (h3 : eqs 3 = q)
    (h4 : eqs 4 = a_eq)
    (r : R) (hr : r ∈ curveIdeal B q ⊔ Ideal.span {a_eq}) :
    B (B7Pairs e).1 (B7Pairs e).2 * r ∈ Ideal.span (Set.range eqs) := by
  let I : Ideal R := Ideal.span (Set.range eqs)
  have hpiv : pivotIdeal B (B7Pairs e).1 (B7Pairs e).2 ≤ I := by
    rw [pivotIdeal, Ideal.span_le]
    rintro _ ⟨k, ⟨hki, hkj⟩, rfl⟩
    obtain ⟨m, rfl⟩ := pivotOther3_complete e k hki hkj
    fin_cases m
    · exact Ideal.subset_span ⟨0, h0⟩
    · exact Ideal.subset_span ⟨1, h1⟩
    · exact Ideal.subset_span ⟨2, h2⟩
  let J : Ideal R :=
    { carrier := {x | B (B7Pairs e).1 (B7Pairs e).2 * x ∈ I}
      add_mem' := fun {x y} hx hy ↦ by
        change B (B7Pairs e).1 (B7Pairs e).2 * (x + y) ∈ I
        rw [mul_add]; exact I.add_mem hx hy
      zero_mem' := by
        change B (B7Pairs e).1 (B7Pairs e).2 * 0 ∈ I
        rw [mul_zero]; exact I.zero_mem
      smul_mem' := fun c {x} hx ↦ by
        change B (B7Pairs e).1 (B7Pairs e).2 * (c * x) ∈ I
        rw [mul_left_comm]; exact I.mul_mem_left c hx }
  have hle : curveIdeal B q ⊔ Ideal.span {a_eq} ≤ J := by
    rw [sup_le_iff]
    refine ⟨?_, ?_⟩
    · rw [curveIdeal, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [surfaceIdeal, Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        change B (B7Pairs e).1 (B7Pairs e).2 * pf5 B k ∈ I
        by_cases hkj : k = (B7Pairs e).2
        · subst hkj
          exact hpiv (pivot_mul_pf_mem B hd hs (B7Pairs e).1 (B7Pairs e).2)
        · by_cases hki : k = (B7Pairs e).1
          · subst hki
            have hm := pivot_mul_pf_mem B hd hs (B7Pairs e).2 (B7Pairs e).1
            have heq : pivotIdeal B (B7Pairs e).2 (B7Pairs e).1 =
                pivotIdeal B (B7Pairs e).1 (B7Pairs e).2 := by
              unfold pivotIdeal; congr 1; apply congrArg (Set.image (pf5 B)); ext l; exact and_comm
            rw [heq, hs (B7Pairs e).1 (B7Pairs e).2, neg_mul] at hm
            simpa only [neg_neg] using I.neg_mem (hpiv hm)
          · exact I.mul_mem_left _ (hpiv (Ideal.subset_span ⟨k, ⟨hki, hkj⟩, rfl⟩))
      · rw [Ideal.span_le]
        intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        exact I.mul_mem_left _ (Ideal.subset_span ⟨3, h3⟩)
    · rw [Ideal.span_le]
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      exact I.mul_mem_left _ (Ideal.subset_span ⟨4, h4⟩)
  exact hle hr

private theorem pivotB_mul_curveAffineIdeal_mem_split (a : Fin 2) (e : Fin 7) (v : Fin 6)
    (r : MvPolynomial (Fin 6) PfaffianField) (hr : r ∈ curveAffineIdeal a) :
    splitVarTo v (pivotB e * r) ∈
      Ideal.span (Set.range fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i)) := by
  have hmem : pivotB e * r ∈ Ideal.span (Set.range (chartEqs a e)) :=
    pivot_mul_curveIdeal_mem_five
      (familyB genericParameters) (familyB_diag genericParameters) (familyB_skew genericParameters)
      (familyQ genericParameters) (projectionForms a - 1) e (chartEqs a e)
      rfl rfl rfl rfl rfl r hr
  have hmap := Ideal.mem_map_of_mem (splitVarTo v).toRingHom hmem
  rw [Ideal.map_span, ← Set.range_comp] at hmap
  exact hmap

private def splitJacMat (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) CurveParameterPolynomial) :=
  Matrix.of fun i j : Fin 5 ↦ MvPolynomial.pderiv i (splitVarTo v (chartEqs a e j))

private theorem curveAffineQuotient_splitJacDet (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    curveAffineQuotient a (splitVarInv v (splitJacMat a e v).det) =
      chartJacDet a e v := by
  let f : MvPolynomial (Fin 5) CurveParameterPolynomial → curveAffineRing a :=
    fun p ↦ curveAffineQuotient a (splitVarInv v p)
  change f (splitJacMat a e v).det = chartJacDet a e v
  rw [map_det_of_hom f (by simp [f]) (fun x y ↦ by simp [f]) (by simp [f])
    (fun x y ↦ by simp [f]) (splitJacMat a e v)]
  have hmat : (splitJacMat a e v).map f =
      (Matrix.of fun i j : Fin 5 ↦ chartJacMat a e i (v.succAbove j))ᵀ := by
    ext i j
    change curveAffineQuotient a (splitVarInv v (pderiv i (splitVarTo v (chartEqs a e j)))) =
      curveAffineQuotient a (pderiv (v.succAbove i) (chartEqs a e j))
    rw [pderiv_splitVarTo, splitVarInv_comp_to]
  rw [hmat, Matrix.det_transpose]
  rfl

/-- Opaque wrapper around `ChartSplitQuot a e v` carrying a single canonical `CommRing` instance,
eliminating the `Ideal.Quotient.semiring` vs `CommRing.toCommSemiring` diamond in localizations. -/
private def ChartSplitBase (a : Fin 2) (e : Fin 7) (v : Fin 6) : Type := ChartSplitQuot a e v

private instance (a : Fin 2) (e : Fin 7) (v : Fin 6) : CommRing (ChartSplitBase a e v) :=
  inferInstanceAs (CommRing (ChartSplitQuot a e v))

private instance (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra CurveParameterPolynomial (ChartSplitBase a e v) :=
  inferInstanceAs (Algebra CurveParameterPolynomial (ChartSplitQuot a e v))

private def commAlgIdEquiv (K : Type*) {R : Type*} [CommRing K] [CommRing R] [Algebra K R] :
    R ≃ₐ[K] R := AlgEquiv.refl

private def chartSplitToBase (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    ChartSplitQuot a e v ≃ₐ[CurveParameterPolynomial] ChartSplitBase a e v :=
  commAlgIdEquiv CurveParameterPolynomial (R := ChartSplitQuot a e v)

private def chartSplitBasePrePres (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra.PreSubmersivePresentation CurveParameterPolynomial (ChartSplitBase a e v)
      (Fin 5) (Fin 5) :=
  (chartSplitPrePres a e v).ofAlgEquiv (chartSplitToBase a e v)

private def chartSplitBaseMk (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    MvPolynomial (Fin 5) CurveParameterPolynomial →+* ChartSplitBase a e v where
  toFun p := chartSplitToBase a e v (Ideal.Quotient.mk _ p)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]

private def chartSplitLocElemBase (a : Fin 2) (e : Fin 7) (v : Fin 6) : ChartSplitBase a e v :=
  chartSplitBaseMk a e v (splitVarTo v (pivotB e)) *
    chartSplitToBase a e v (chartSplitPrePres a e v).jacobian

private def chartSplitBaseToSmooth (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    ChartSplitBase a e v →ₐ[CurveParameterPolynomial] CurveSmoothChartRing a e v :=
  (chartSplitToSmooth a e v).comp (chartSplitToBase a e v).symm.toAlgHom

private theorem chartSplitBaseToSmooth_locElem (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    chartSplitBaseToSmooth a e v (chartSplitLocElemBase a e v) =
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v) (chartElemBase a e v) := by
  unfold chartSplitLocElemBase
  rw [map_mul]
  have h1 : chartSplitBaseToSmooth a e v (chartSplitBaseMk a e v (splitVarTo v (pivotB e))) =
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
        (curveAffineToBase a (curveAffineQuotient a (pivotB e))) := by
    change chartSplitToSmooth a e v (Ideal.Quotient.mk _ (splitVarTo v (pivotB e))) = _
    rw [chartSplitToSmooth_mk, splitVarInv_comp_to]
    rfl
  have h2 : chartSplitBaseToSmooth a e v (chartSplitToBase a e v (chartSplitPrePres a e v).jacobian) =
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
        (curveAffineToBase a (chartJacDet a e v)) := by
    change chartSplitToSmooth a e v (chartSplitPrePres a e v).jacobian = _
    exact chartSplitToSmooth_jacobian a e v
  rw [h1, h2, ← map_mul, ← curveAffineToBase_mul]
  rfl

private instance curveSmoothChartSplitAlgebra (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra (ChartSplitBase a e v) (CurveSmoothChartRing a e v) :=
  (chartSplitBaseToSmooth a e v).toRingHom.toAlgebra

private instance curveSmoothChartSplitTower (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsScalarTower CurveParameterPolynomial (ChartSplitBase a e v) (CurveSmoothChartRing a e v) :=
  IsScalarTower.of_algebraMap_eq fun q ↦ ((chartSplitBaseToSmooth a e v).commutes q).symm

private theorem chartSplitBaseMk_eq_zero {a : Fin 2} {e : Fin 7} {v : Fin 6}
    {p : MvPolynomial (Fin 5) CurveParameterPolynomial}
    (hp : p ∈ Ideal.span (Set.range fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i))) :
    chartSplitBaseMk a e v p = 0 := by
  change chartSplitToBase a e v (Ideal.Quotient.mk _ p) = 0
  rw [@Ideal.Quotient.eq_zero_iff_mem _ _
    (Ideal.span (Set.range fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i))) p |>.mpr hp, map_zero]

private theorem chartSplitBaseMk_locElem (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    chartSplitBaseMk a e v (splitVarTo v (pivotB e * splitVarInv v (splitJacMat a e v).det)) =
      chartSplitLocElemBase a e v := by
  unfold chartSplitLocElemBase
  rw [map_mul, map_mul]
  congr 1
  change chartSplitToBase a e v (Ideal.Quotient.mk _ (splitVarTo v (splitVarInv v (splitJacMat a e v).det))) = _
  rw [splitVarTo_comp_inv]
  exact congrArg (chartSplitToBase a e v)
    (naive_jacobian_eq_mk_det (fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i))).symm

private theorem curveAffineQuotient_mul (a : Fin 2) (x y : MvPolynomial (Fin 6) PfaffianField) :
    curveAffineQuotient a (x * y) = curveAffineQuotient a x * curveAffineQuotient a y :=
  map_mul (curveAffineQuotient a) x y

private theorem curveAffineQuotient_pow (a : Fin 2) (x : MvPolynomial (Fin 6) PfaffianField) (n : ℕ) :
    curveAffineQuotient a (x ^ n) = (curveAffineQuotient a x) ^ n :=
  map_pow (curveAffineQuotient a) x n

private theorem curveAffineQuotient_eq_zero_iff {a : Fin 2}
    {x : MvPolynomial (Fin 6) PfaffianField} :
    curveAffineQuotient a x = 0 ↔ x ∈ curveAffineIdeal a :=
  Ideal.Quotient.eq_zero_iff_mem

private theorem chartSplitBaseToSmooth_mk (a : Fin 2) (e : Fin 7) (v : Fin 6)
    (p : MvPolynomial (Fin 5) CurveParameterPolynomial) :
    chartSplitBaseToSmooth a e v (chartSplitBaseMk a e v p) =
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
        (curveAffineBaseQuot a (splitVarInv v p)) := by
  change chartSplitToSmooth a e v (Ideal.Quotient.mk _ p) = _
  rw [chartSplitToSmooth_mk]
  rfl

/-- `CurveSmoothChartRing a e v` is directly the localization of `ChartSplitBase a e v` away from
`chartSplitLocElemBase a e v`. -/
private instance curveSmooth_isLocalizationAway (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsLocalization.Away (chartSplitLocElemBase a e v) (CurveSmoothChartRing a e v) where
  map_units := by
    rintro ⟨_, k, rfl⟩
    change IsUnit (chartSplitBaseToSmooth a e v (chartSplitLocElemBase a e v ^ k))
    rw [map_pow, chartSplitBaseToSmooth_locElem]
    exact (IsLocalization.Away.algebraMap_isUnit (chartElemBase a e v)).pow k
  surj := fun z ↦ by
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hz⟩ :=
      IsLocalization.surj (Submonoid.powers (chartElemBase a e v)) z
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((curveAffineToBase a).symm b)
    have hb : b = curveAffineBaseQuot a p := by
      apply (curveAffineToBase a).symm.injective
      exact hp.symm
    refine ⟨⟨chartSplitBaseMk a e v (splitVarTo v p),
        ⟨(chartSplitLocElemBase a e v) ^ k, k, rfl⟩⟩, ?_⟩
    change z * chartSplitBaseToSmooth a e v ((chartSplitLocElemBase a e v) ^ k) =
      chartSplitBaseToSmooth a e v (chartSplitBaseMk a e v (splitVarTo v p))
    rw [map_pow, chartSplitBaseToSmooth_locElem, ← map_pow, chartSplitBaseToSmooth_mk,
      splitVarInv_comp_to, ← hb]
    exact hz
  exists_of_eq := fun {x₁ x₂} h ↦ by
    have hsub0 : chartSplitBaseToSmooth a e v (x₁ - x₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((chartSplitToBase a e v).symm (x₁ - x₂))
    have hsub_eq : x₁ - x₂ = chartSplitBaseMk a e v p := by
      apply (chartSplitToBase a e v).symm.injective
      change (chartSplitToBase a e v).symm (x₁ - x₂) =
        (chartSplitToBase a e v).symm (chartSplitToBase a e v (Ideal.Quotient.mk _ p))
      rw [AlgEquiv.symm_apply_apply]
      exact hp.symm
    rw [hsub_eq, chartSplitBaseToSmooth_mk] at hsub0
    let q : MvPolynomial (Fin 6) PfaffianField := splitVarInv v p
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (chartElemBase a e v)) (CurveSmoothChartRing a e v) _).mp hsub0
    have hk_aff : (chartElem a e v) ^ k * curveAffineQuotient a q = 0 := by
      apply (curveAffineToBase a).injective
      rw [map_zero, curveAffineToBase_mul, curveAffineToBase_pow]
      exact hk
    let Jpoly : MvPolynomial (Fin 6) PfaffianField :=
      splitVarInv v (splitJacMat a e v).det
    have hJ : curveAffineQuotient a Jpoly = chartJacDet a e v :=
      curveAffineQuotient_splitJacDet a e v
    have hmem : (pivotB e * Jpoly) ^ k * q ∈ curveAffineIdeal a := by
      apply curveAffineQuotient_eq_zero_iff.mp
      rw [curveAffineQuotient_mul, curveAffineQuotient_pow, curveAffineQuotient_mul, hJ]
      exact hk_aff
    have hsplit := pivotB_mul_curveAffineIdeal_mem_split a e v _ hmem
    have hsplitJ : splitVarTo v (Jpoly * (pivotB e * ((pivotB e * Jpoly) ^ k * q))) ∈
        Ideal.span (Set.range fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i)) := by
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ hsplit
    have hprod : Jpoly * (pivotB e * ((pivotB e * Jpoly) ^ k * q)) =
        (pivotB e * Jpoly) ^ (k + 1) * q := by
      rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_comm Jpoly (pivotB e)]
    rw [hprod] at hsplitJ
    have hbase0 : (chartSplitLocElemBase a e v) ^ (k + 1) * (x₁ - x₂) = 0 := by
      have h0 : chartSplitBaseMk a e v (splitVarTo v ((pivotB e * Jpoly) ^ (k + 1) * q)) = 0 :=
        chartSplitBaseMk_eq_zero hsplitJ
      have hq_eq : chartSplitBaseMk a e v (splitVarTo v q) = x₁ - x₂ :=
        (congrArg (chartSplitBaseMk a e v) (splitVarTo_comp_inv v p)).trans hsub_eq.symm
      rw [map_mul, map_pow, map_mul, map_pow, chartSplitBaseMk_locElem, hq_eq] at h0
      exact h0
    refine ⟨⟨(chartSplitLocElemBase a e v) ^ (k + 1), k + 1, rfl⟩, ?_⟩
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hbase0)

/-- Every smooth chart ring `CurveSmoothChartRing a e v` is standard smooth of relative
dimension `0` over `CurveParameterPolynomial` (hence étale and formally étale!). -/
def curveSmoothPresentation (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra.SubmersivePresentation CurveParameterPolynomial
      (CurveSmoothChartRing a e v) (Unit ⊕ Fin 5) (Unit ⊕ Fin 5) where
  toPreSubmersivePresentation :=
    (Algebra.PreSubmersivePresentation.localizationAway
      (CurveSmoothChartRing a e v)
      (chartSplitLocElemBase a e v)).comp (chartSplitBasePrePres a e v)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have hlocU : IsUnit (chartSplitBaseToSmooth a e v (chartSplitLocElemBase a e v)) := by
      rw [chartSplitBaseToSmooth_locElem]
      exact IsLocalization.Away.algebraMap_isUnit (chartElemBase a e v)
    have hjac_eq : (chartSplitBasePrePres a e v).jacobian =
        chartSplitToBase a e v (chartSplitPrePres a e v).jacobian :=
      Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv _ _
    have hjacU : IsUnit (chartSplitBaseToSmooth a e v (chartSplitBasePrePres a e v).jacobian) := by
      rw [hjac_eq]
      change IsUnit (chartSplitToSmooth a e v (chartSplitPrePres a e v).jacobian)
      rw [chartSplitToSmooth_jacobian]
      have hlocU' : IsUnit (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
          (chartElemBase a e v)) :=
        IsLocalization.Away.algebraMap_isUnit (chartElemBase a e v)
      have hR : chartElemBase a e v =
          curveAffineToBase a (curveAffineQuotient a (pivotB e)) *
            curveAffineToBase a (chartJacDet a e v) :=
        curveAffineToBase_mul a (curveAffineQuotient a (pivotB e)) (chartJacDet a e v)
      rw [hR, map_mul] at hlocU'
      exact isUnit_of_mul_isUnit_right hlocU'
    exact hjacU.mul hlocU

theorem curveSmoothPresentation_dimension (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    (curveSmoothPresentation a e v).dimension = 0 := by
  simp [Algebra.Presentation.dimension, Nat.card_eq_fintype_card]

instance curveSmoothChart_etale (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra.Etale CurveParameterPolynomial (CurveSmoothChartRing a e v) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 CurveParameterPolynomial
      (CurveSmoothChartRing a e v) :=
    (curveSmoothPresentation a e v).isStandardSmoothOfRelativeDimension
      (curveSmoothPresentation_dimension a e v)
  infer_instance

instance curveSmoothChart_formallyEtale (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra.FormallyEtale CurveParameterPolynomial (CurveSmoothChartRing a e v) :=
  inferInstance

/-- Four-forms over the generic coefficient field `K` vanish on every smooth chart ring of `C_L`. -/
theorem curveSmoothChart_deRham_four_eq_zero (a : Fin 2) (e : Fin 7) (v : Fin 6)
    (ω : deRhamModule GenericField (CurveSmoothChartRing a e v) 4) : ω = 0 :=
  QcrCurveIncidence.curveChart_deRham_four_eq_zero (CurveSmoothChartRing a e v) ω

private def commRingCatIsoOfEquiv {R S : Type} [CommRing R] [CommRing S]
    (f : R → S) (g : S → R)
    (h1 : f 1 = 1) (hm : ∀ x y, f (x * y) = f x * f y)
    (h0 : f 0 = 0) (ha : ∀ x y, f (x + y) = f x + f y)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) :
    CommRingCat.of R ≅ CommRingCat.of S where
  hom := CommRingCat.ofHom ⟨⟨⟨f, h1⟩, hm⟩, h0, ha⟩
  inv := CommRingCat.ofHom
    ⟨⟨⟨g, (congrArg g h1.symm).trans (hgf 1)⟩, fun x y ↦ by
        have h : f (g (x * y)) = f (g x * g y) := by rw [hm, hfg, hfg, hfg]
        exact (hgf _).symm.trans ((congrArg g h).trans (hgf _))⟩,
      (congrArg g h0.symm).trans (hgf 0), fun x y ↦ by
        have h : f (g (x + y)) = f (g x + g y) := by rw [ha, hfg, hfg, hfg]
        exact (hgf _).symm.trans ((congrArg g h).trans (hgf _))⟩
  hom_inv_id := CommRingCat.hom_ext (RingHom.ext hgf)
  inv_hom_id := CommRingCat.hom_ext (RingHom.ext hfg)

private def curveAffineBaseIso (a : Fin 2) :
    CommRingCat.of (curveAffineRing a) ≅ CommRingCat.of (CurveAffineBase a) :=
  commRingCatIsoOfEquiv
    (fun x ↦ curveAffineToBase a x) (fun y ↦ (curveAffineToBase a).symm y)
    (map_one (curveAffineToBase a)) (curveAffineToBase a).map_mul'
    (map_zero (curveAffineToBase a)) (curveAffineToBase a).map_add'
    (fun y ↦ (curveAffineToBase a).apply_symm_apply y)
    (fun x ↦ (curveAffineToBase a).symm_apply_apply x)

/-- The open immersion `Spec (CurveSmoothChartRing a e v) ⟶ genericCurveScheme`. -/
def curveSmoothChart (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Spec (CommRingCat.of (CurveSmoothChartRing a e v)) ⟶ genericCurveScheme :=
  Spec.map (CommRingCat.ofHom (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v))) ≫
    Spec.map (curveAffineBaseIso a).hom ≫
    genericCurveChart a

instance curveSmoothChart_isOpenImmersion (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsOpenImmersion (curveSmoothChart a e v) := by
  unfold curveSmoothChart
  have : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (CurveAffineBase a))
      (chartElemBase a e v)
  have : IsIso (Spec.map (curveAffineBaseIso a).hom) :=
    ⟨⟨Spec.map (curveAffineBaseIso a).inv,
      by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]⟩⟩
  infer_instance

theorem curveSmoothChart_structure (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    curveSmoothChart a e v ≫ genericCurveStructure =
      affineStructure PfaffianField (CurveSmoothChartRing a e v) := by
  rw [curveSmoothChart, Category.assoc, Category.assoc, genericCurveChart_structure a]
  unfold affineStructure
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

/-- The smooth affine open `U_{a,e,v} ⊆ genericCurveScheme`. -/
def curveSmoothOpen (a : Fin 2) (e : Fin 7) (v : Fin 6) : genericCurveScheme.Opens :=
  (curveSmoothChart a e v).opensRange

theorem curveSmoothOpen_le (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    curveSmoothOpen a e v ≤ genericCurveOpen a := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨_, rfl⟩

/-- Canonical `L`-algebra equivalence on sections of `curveSmoothOpen a e v`. -/
def curveSmoothOpenSecEquivL (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Sec genericCurveStructure (curveSmoothOpen a e v) ≃ₐ[PfaffianField]
      CurveSmoothChartRing a e v :=
  secEquivOfAffineChart genericCurveStructure (curveSmoothChart a e v)
    (curveSmoothChart_structure a e v) (curveSmoothOpen a e v) rfl

/-- Canonical `K`-algebra equivalence on sections of `curveSmoothOpen a e v`. -/
def curveSmoothOpenSecEquiv (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Sec genericCurveToGenericField (curveSmoothOpen a e v) ≃ₐ[GenericField]
      CurveSmoothChartRing a e v :=
  secEquivBaseChange (K := GenericField) (L := PfaffianField) (A := CurveSmoothChartRing a e v)
    genericCurveStructure (curveSmoothOpen a e v) (curveSmoothOpenSecEquivL a e v)

/-- Index decoding for the 84 smooth affine charts covering `genericCurveScheme`. -/
def curveSmoothIndexEquiv : Fin 84 ≃ Fin 2 × Fin 7 × Fin 6 :=
  (finProdFinEquiv (m := 2) (n := 42)).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin 2)) (finProdFinEquiv (m := 7) (n := 6)).symm)

private theorem curveSmoothChart_mem_iff (a : Fin 2) (e : Fin 7) (v : Fin 6)
    (y : PrimeSpectrum (curveAffineRing a)) :
    (∃ z, curveSmoothChart a e v z = genericCurveChart a y) ↔ chartElem a e v ∉ y.asIdeal := by
  have hinj : Function.Injective (genericCurveChart a) :=
    (inferInstance : IsOpenImmersion (genericCurveChart a)).base_open.injective
  let yBase : PrimeSpectrum (CurveAffineBase a) :=
    PrimeSpectrum.comap (curveAffineBaseIso a).inv.hom y
  have hy_eq : PrimeSpectrum.comap (curveAffineBaseIso a).hom.hom yBase = y := by
    ext x
    change (curveAffineToBase a).symm (curveAffineToBase a x) ∈ y.asIdeal ↔ x ∈ y.asIdeal
    rw [RingEquiv.symm_apply_apply]
  have hmem_base : chartElemBase a e v ∉ yBase.asIdeal ↔ chartElem a e v ∉ y.asIdeal := by
    change (curveAffineToBase a).symm (chartElemBase a e v) ∉ y.asIdeal ↔ _
    rw [chartElemBase, RingEquiv.symm_apply_apply]
  have hrange : yBase ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v))) ↔
      chartElemBase a e v ∉ yBase.asIdeal := by
    rw [PrimeSpectrum.localization_away_comap_range
      (CurveSmoothChartRing a e v) (chartElemBase a e v)]
    rfl
  rw [← hmem_base, ← hrange]
  constructor
  · rintro ⟨z, hz⟩
    have h1 : PrimeSpectrum.comap (curveAffineBaseIso a).hom.hom
        (PrimeSpectrum.comap (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)) z) = y :=
      hinj hz
    refine ⟨z, ?_⟩
    apply PrimeSpectrum.ext
    ext b
    have hb := congrArg (fun p : PrimeSpectrum (curveAffineRing a) ↦
      (curveAffineToBase a).symm b ∈ p.asIdeal) h1
    have hb' : curveAffineToBase a ((curveAffineToBase a).symm b) ∈
        (PrimeSpectrum.comap (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)) z).asIdeal ↔
      (curveAffineToBase a).symm b ∈ y.asIdeal := iff_of_eq hb
    rw [RingEquiv.apply_symm_apply] at hb'
    exact hb'
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change genericCurveChart a (PrimeSpectrum.comap (curveAffineBaseIso a).hom.hom
      (PrimeSpectrum.comap (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)) z)) =
      genericCurveChart a y
    rw [hz, hy_eq]

/-- The finite affine smooth cover of `genericCurveScheme` by 84 étale-over-`L[t]` charts. -/
def genericCurveSmoothCover : FinAffineCover genericCurveScheme where
  m := 84
  open_ i :=
    let idx := curveSmoothIndexEquiv i
    curveSmoothOpen idx.1 idx.2.1 idx.2.2
  isAffine i := by
    let idx := curveSmoothIndexEquiv i
    exact isAffineOpen_opensRange (curveSmoothChart idx.1 idx.2.1 idx.2.2)
  covers := by
    rw [eq_top_iff]
    intro x _
    have hx_cov : x ∈ ⨆ a : Fin 2, genericCurveOpen a := by
      rw [genericCurveOpen_cover]; trivial
    obtain ⟨a, y, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_cov
    have hnot : ∃ ev : Fin 7 × Fin 6, chartElem a ev.1 ev.2 ∉ y.asIdeal := by
      by_contra hall
      push Not at hall
      have hle : Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElem a ev.1 ev.2) ≤
          y.asIdeal := by
        rw [Ideal.span_le]
        rintro _ ⟨ev, rfl⟩
        exact hall ev
      rw [chartElem_span_eq_top a] at hle
      exact y.isPrime.ne_top (top_le_iff.mp hle)
    obtain ⟨⟨e, v⟩, hmem⟩ := hnot
    obtain ⟨z, hz⟩ := (curveSmoothChart_mem_iff a e v y).mpr hmem
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨curveSmoothIndexEquiv.symm (a, e, v), ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨z, hz⟩

/-- Four-forms over `K` vanish on every smooth chart in `genericCurveSmoothCover`. -/
theorem genericCurveSmoothCover_deRham_four_eq_zero (i : Fin genericCurveSmoothCover.m)
    (ω : deRhamModule GenericField
      (Sec genericCurveToGenericField (genericCurveSmoothCover.open_ i)) 4) : ω = 0 := by
  let idx := curveSmoothIndexEquiv i
  let e : Sec genericCurveToGenericField (genericCurveSmoothCover.open_ i) ≃ₐ[GenericField]
      CurveSmoothChartRing idx.1 idx.2.1 idx.2.2 :=
    curveSmoothOpenSecEquiv idx.1 idx.2.1 idx.2.2
  have h0 : deRhamMap e.toAlgHom 4 ω = 0 :=
    curveSmoothChart_deRham_four_eq_zero idx.1 idx.2.1 idx.2.2 _
  have hinv := congrArg (deRhamMap e.symm.toAlgHom 4) h0
  rw [map_zero, ← LinearMap.comp_apply, ← deRhamMap_comp] at hinv
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id GenericField _ := by
    ext x; exact e.symm_apply_apply x
  rw [hid, deRhamMap_id, LinearMap.id_apply] at hinv
  exact hinv

private theorem away_pullback_elem {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (f : R) [IsLocalization.Away f S] (h : S) :
    ∃ g : R, ∀ y : PrimeSpectrum R,
      (∃ z : PrimeSpectrum S, PrimeSpectrum.comap (algebraMap R S) z = y ∧ h ∉ z.asIdeal) ↔
      g ∉ y.asIdeal := by
  let s := IsLocalization.Away.sec (R := R) f h
  refine ⟨f * s.1, fun y ↦ ?_⟩
  have hspec : algebraMap R S s.1 = h * (algebraMap R S f) ^ s.2 := by
    have hs := IsLocalization.Away.sec_spec (R := R) f h
    simpa only [map_pow, mul_comm] using hs.symm
  constructor
  · rintro ⟨z, rfl, hh⟩
    have hf : algebraMap R S f ∉ z.asIdeal :=
      fun hm ↦ z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal hm
        (IsLocalization.Away.algebraMap_isUnit (R := R) f))
    have hs1 : algebraMap R S s.1 ∉ z.asIdeal := by
      rw [hspec]
      exact z.isPrime.mul_notMem hh (fun hm ↦ hf (z.isPrime.mem_of_pow_mem s.2 hm))
    exact (PrimeSpectrum.comap (algebraMap R S) z).isPrime.mul_notMem hf hs1
  · intro hnot
    have hf : f ∉ y.asIdeal := fun hm ↦ hnot (y.asIdeal.mul_mem_right _ hm)
    have hs1 : s.1 ∉ y.asIdeal := fun hm ↦ hnot (y.asIdeal.mul_mem_left _ hm)
    have hy_range : y ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
      rw [PrimeSpectrum.localization_away_comap_range S f]
      exact hf
    rcases hy_range with ⟨z, hz⟩
    have hs1z : algebraMap R S s.1 ∉ z.asIdeal := by rw [← hz] at hs1; exact hs1
    rw [hspec] at hs1z
    exact ⟨z, hz, fun hm ↦ hs1z (z.asIdeal.mul_mem_right _ hm)⟩

private theorem curveSmoothOpen_preimage_chart (a₀ : Fin 2) (k : Fin genericCurveSmoothCover.m) :
    ∃ g : curveAffineRing a₀, ∀ y : PrimeSpectrum (curveAffineRing a₀),
      genericCurveChart a₀ y ∈ genericCurveSmoothCover.open_ k ↔ g ∉ y.asIdeal := by
  have hinj : ∀ (a : Fin 2), Function.Injective (genericCurveChart a) := fun a ↦
    (inferInstance : IsOpenImmersion (genericCurveChart a)).base_open.injective
  rcases hidx : curveSmoothIndexEquiv k with ⟨ak, ek, vk⟩
  have hopen : genericCurveSmoothCover.open_ k = curveSmoothOpen ak ek vk := by
    change curveSmoothOpen (curveSmoothIndexEquiv k).1 (curveSmoothIndexEquiv k).2.1
      (curveSmoothIndexEquiv k).2.2 = _
    rw [hidx]
  rw [hopen]
  by_cases hak : ak = a₀
  · subst hak
    exact ⟨chartElem ak ek vk, fun y ↦ curveSmoothChart_mem_iff ak ek vk y⟩
  · have h0w : curveOverlapInclusion 0 ≫ genericCurveChart 0 = genericCurveOverlapChart :=
      colimit.w curveGluingDiagram (.init 0)
    have h1w : curveOverlapInclusion 1 ≫ genericCurveChart 1 = genericCurveOverlapChart :=
      colimit.w curveGluingDiagram (.init 1)
    have hfin : (a₀ = 0 ∧ ak = 1) ∨ (a₀ = 1 ∧ ak = 0) := by
      rcases Fin.eq_zero_or_eq_succ a₀ with rfl | ⟨x, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ ak with rfl | ⟨y, rfl⟩
        · exact absurd rfl hak
        · exact Or.inl ⟨rfl, congrArg Fin.succ (Subsingleton.elim y 0)⟩
      · rcases Fin.eq_zero_or_eq_succ ak with rfl | ⟨y, rfl⟩
        · exact Or.inr ⟨congrArg Fin.succ (Subsingleton.elim x 0), rfl⟩
        · exact absurd (congrArg Fin.succ (Subsingleton.elim y x)) hak
    rcases hfin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let h1 : curveOverlapRing := overlapRight (chartElem 1 ek vk)
      obtain ⟨g, hg⟩ := away_pullback_elem (R := curveAffineRing0) (S := curveOverlapRing)
        curveAffineCoordinate0 h1
      refine ⟨g, fun y ↦ ?_⟩
      rw [← hg y]
      have hmap1 : ∀ z : PrimeSpectrum curveOverlapRing,
          curveOverlapInclusion 1 z = PrimeSpectrum.comap overlapRight.toRingHom z := fun z ↦ by
        change curveOverlapInclusion1 z = _
        rw [← spec_overlapRight]
        rfl
      constructor
      · rintro ⟨z1, hz1⟩
        have hov : genericCurveChart 0 y ∈ genericCurveOpen 0 ⊓ genericCurveOpen 1 :=
          ⟨⟨y, rfl⟩, ⟨_, hz1⟩⟩
        rw [← genericCurveOverlapChart_opensRange] at hov
        rcases hov with ⟨z, hz⟩
        have hyz : PrimeSpectrum.comap (algebraMap curveAffineRing0 curveOverlapRing) z = y :=
          hinj 0 ((congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h0w).trans hz)
        have hce : chartElem 1 ek vk ∉ (curveOverlapInclusion 1 z).asIdeal := by
          rw [← curveSmoothChart_mem_iff 1 ek vk (curveOverlapInclusion 1 z)]
          refine ⟨z1, ?_⟩
          have h1z := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h1w
          exact hz1.trans (hz.symm.trans h1z.symm)
        rw [hmap1 z] at hce
        exact ⟨z, hyz, hce⟩
      · rintro ⟨z, hz, hh1⟩
        have hce : chartElem 1 ek vk ∉ (curveOverlapInclusion 1 z).asIdeal := by
          rw [hmap1 z]; exact hh1
        obtain ⟨z1, hz1⟩ := (curveSmoothChart_mem_iff 1 ek vk (curveOverlapInclusion 1 z)).mpr hce
        refine ⟨z1, ?_⟩
        have h1z := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h1w
        have h0z := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h0w
        exact hz1.trans (h1z.trans (h0z.symm.trans (congrArg (genericCurveChart 0) hz)))
    · let h0 : curveOverlapRing1 := curveOverlapEquiv (overlapLeft (chartElem 0 ek vk))
      obtain ⟨g, hg⟩ := away_pullback_elem (R := curveAffineRing1) (S := curveOverlapRing1)
        curveAffineCoordinate1 h0
      refine ⟨g, fun y ↦ ?_⟩
      rw [← hg y]
      constructor
      · rintro ⟨z0, hz0⟩
        have hov : genericCurveChart 1 y ∈ genericCurveOpen 0 ⊓ genericCurveOpen 1 :=
          ⟨⟨_, hz0⟩, ⟨y, rfl⟩⟩
        rw [← genericCurveOverlapChart_opensRange] at hov
        rcases hov with ⟨z, hz⟩
        have hyz : curveOverlapInclusion 1 z = y :=
          hinj 1 ((congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h1w).trans hz)
        have hce : chartElem 0 ek vk ∉ (curveOverlapInclusion 0 z).asIdeal := by
          rw [← curveSmoothChart_mem_iff 0 ek vk (curveOverlapInclusion 0 z)]
          refine ⟨z0, ?_⟩
          have h0z := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h0w
          exact hz0.trans (hz.symm.trans h0z.symm)
        let z1 : PrimeSpectrum curveOverlapRing1 :=
          PrimeSpectrum.comap curveOverlapEquiv.symm.toRingHom z
        have hh0 : h0 ∉ z1.asIdeal := by
          change curveOverlapEquiv.symm h0 ∉ z.asIdeal
          have hce' : overlapLeft (chartElem 0 ek vk) ∉ z.asIdeal := hce
          simpa only [h0, AlgEquiv.symm_apply_apply] using hce'
        exact ⟨z1, hyz, hh0⟩
      · rintro ⟨z1, hz1, hh0⟩
        let z : PrimeSpectrum curveOverlapRing := PrimeSpectrum.comap curveOverlapEquiv.toRingHom z1
        have hz1_back : PrimeSpectrum.comap curveOverlapEquiv.symm.toRingHom z = z1 := by
          ext x
          change curveOverlapEquiv (curveOverlapEquiv.symm x) ∈ z1.asIdeal ↔ x ∈ z1.asIdeal
          rw [AlgEquiv.apply_symm_apply]
        have hyz : curveOverlapInclusion 1 z = y := by
          change PrimeSpectrum.comap (algebraMap curveAffineRing1 curveOverlapRing1)
            (PrimeSpectrum.comap curveOverlapEquiv.symm.toRingHom z) = y
          rw [hz1_back, hz1]
        have hce : chartElem 0 ek vk ∉ (curveOverlapInclusion 0 z).asIdeal := hh0
        obtain ⟨z0, hz0⟩ := (curveSmoothChart_mem_iff 0 ek vk (curveOverlapInclusion 0 z)).mpr hce
        refine ⟨z0, ?_⟩
        have h0z := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h0w
        have h1z := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z) h1w
        exact hz0.trans (h0z.trans (h1z.symm.trans (congrArg (genericCurveChart 1) hyz)))

private theorem specMap_comp_apply {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {Y : Scheme.{0}} (g : Spec (CommRingCat.of R) ⟶ Y) (w : PrimeSpectrum S) :
    (Spec.map (CommRingCat.ofHom φ) ≫ g) w = g (PrimeSpectrum.comap φ w) := rfl

/-- Four-forms over `K` vanish on EVERY finite intersection of smooth charts in
`genericCurveSmoothCover` (every Čech 4-cochain on `genericCurveSmoothCover` is zero!). -/
theorem genericCurveSmoothCover_inter_deRham_four_eq_zero {q : ℕ}
    (α : Fin (q + 1) → Fin genericCurveSmoothCover.m)
    (ω : deRhamModule GenericField
      (Sec genericCurveToGenericField (genericCurveSmoothCover.inter α)) 4) : ω = 0 := by
  let idx0 := curveSmoothIndexEquiv (α 0)
  let a0 := idx0.1
  let e0 := idx0.2.1
  let v0 := idx0.2.2
  have hfac : ∀ k : Fin (q + 1), ∃ g : curveAffineRing a0, ∀ y : PrimeSpectrum (curveAffineRing a0),
      genericCurveChart a0 y ∈ genericCurveSmoothCover.open_ (α k) ↔ g ∉ y.asIdeal :=
    fun k ↦ curveSmoothOpen_preimage_chart a0 (α k)
  choose g hg using hfac
  let gProd : curveAffineRing a0 := ∏ k : Fin (q + 1), g k
  let gA : CurveSmoothChartRing a0 e0 v0 :=
    algebraMap (CurveAffineBase a0) (CurveSmoothChartRing a0 e0 v0) (curveAffineToBase a0 gProd)
  let B := Localization.Away gA
  have : Algebra.FormallyEtale (CurveSmoothChartRing a0 e0 v0) B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers gA)
  have : Algebra.FormallyEtale CurveParameterPolynomial B :=
    Algebra.FormallyEtale.comp CurveParameterPolynomial (CurveSmoothChartRing a0 e0 v0) B
  let ιB : Spec (CommRingCat.of B) ⟶ genericCurveScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap (CurveSmoothChartRing a0 e0 v0) B)) ≫
      curveSmoothChart a0 e0 v0
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (CurveSmoothChartRing a0 e0 v0) B))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (CurveSmoothChartRing a0 e0 v0)) gA
  have : IsOpenImmersion ιB := inferInstance
  have hιB_str : ιB ≫ genericCurveStructure = affineStructure PfaffianField B := by
    rw [Category.assoc, curveSmoothChart_structure a0 e0 v0]
    unfold affineStructure
    rw [← Spec.map_comp]
    congr 1
  have hιB_range : ιB.opensRange = genericCurveSmoothCover.inter α := by
    apply TopologicalSpace.Opens.ext
    ext x
    change (∃ w, ιB w = x) ↔ x ∈ genericCurveSmoothCover.inter α
    constructor
    · rintro ⟨w, rfl⟩
      rw [FinAffineCover.inter, HodgeComputer.CechDeRham.mem_opensInter]
      intro k
      let z : PrimeSpectrum (CurveSmoothChartRing a0 e0 v0) :=
        Spec.map (CommRingCat.ofHom (algebraMap (CurveSmoothChartRing a0 e0 v0) B)) w
      let yBase : PrimeSpectrum (CurveAffineBase a0) :=
        PrimeSpectrum.comap (algebraMap (CurveAffineBase a0) (CurveSmoothChartRing a0 e0 v0)) z
      let y : PrimeSpectrum (curveAffineRing a0) :=
        PrimeSpectrum.comap (curveAffineBaseIso a0).hom.hom yBase
      have hx : ιB w = genericCurveChart a0 y := rfl
      rw [hx, hg k y]
      have hgp : gA ∉ z.asIdeal := by
        have hmem : z ∈ Set.range (PrimeSpectrum.comap
            (algebraMap (CurveSmoothChartRing a0 e0 v0) B)) := ⟨w, rfl⟩
        rw [PrimeSpectrum.localization_away_comap_range B gA] at hmem
        exact hmem
      have hgp' : gProd ∉ y.asIdeal := hgp
      intro hgk
      apply hgp'
      have hdvd : g k ∣ gProd := Finset.dvd_prod_of_mem g (Finset.mem_univ k)
      rcases hdvd with ⟨r, hr⟩
      rw [hr]
      exact y.asIdeal.mul_mem_right r hgk
    · intro hx
      rw [FinAffineCover.inter, HodgeComputer.CechDeRham.mem_opensInter] at hx
      have hx0 : x ∈ genericCurveSmoothCover.open_ (α 0) := hx 0
      rcases hx0 with ⟨z, rfl⟩
      let yBase : PrimeSpectrum (CurveAffineBase a0) :=
        PrimeSpectrum.comap (algebraMap (CurveAffineBase a0) (CurveSmoothChartRing a0 e0 v0)) z
      let y : PrimeSpectrum (curveAffineRing a0) :=
        PrimeSpectrum.comap (curveAffineBaseIso a0).hom.hom yBase
      have hgk : ∀ k : Fin (q + 1), g k ∉ y.asIdeal := fun k ↦
        (hg k y).mp (hx k)
      have hgp : gProd ∉ y.asIdeal := by
        have hprod : ∀ s : Finset (Fin (q + 1)), (∏ k ∈ s, g k) ∉ y.asIdeal := by
          intro s
          induction s using Finset.induction with
          | empty =>
            rw [Finset.prod_empty]
            exact fun h1 ↦ y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
          | insert k s hks ih =>
            rw [Finset.prod_insert hks]
            exact y.isPrime.mul_notMem (hgk k) ih
        exact hprod Finset.univ
      have hz_range : z ∈ Set.range (PrimeSpectrum.comap
          (algebraMap (CurveSmoothChartRing a0 e0 v0) B)) := by
        rw [PrimeSpectrum.localization_away_comap_range B gA]
        exact hgp
      rcases hz_range with ⟨w, hw⟩
      exact ⟨w, (specMap_comp_apply (algebraMap (CurveSmoothChartRing a0 e0 v0) B)
        (curveSmoothChart a0 e0 v0) w).trans (congrArg (curveSmoothChart a0 e0 v0) hw)⟩
  let eL : Sec genericCurveStructure (genericCurveSmoothCover.inter α) ≃ₐ[PfaffianField] B :=
    secEquivOfAffineChart genericCurveStructure ιB hιB_str (genericCurveSmoothCover.inter α) hιB_range
  let eK : Sec genericCurveToGenericField (genericCurveSmoothCover.inter α) ≃ₐ[GenericField] B :=
    secEquivBaseChange (K := GenericField) (L := PfaffianField) (A := B)
      genericCurveStructure (genericCurveSmoothCover.inter α) eL
  have h0 : deRhamMap eK.toAlgHom 4 ω = 0 :=
    QcrCurveIncidence.curveChart_deRham_four_eq_zero B _
  have hinv := congrArg (deRhamMap eK.symm.toAlgHom 4) h0
  rw [map_zero, ← LinearMap.comp_apply, ← deRhamMap_comp] at hinv
  have hid : eK.symm.toAlgHom.comp eK.toAlgHom = AlgHom.id GenericField _ := by
    ext x; exact eK.symm_apply_apply x
  rw [hid, deRhamMap_id, LinearMap.id_apply] at hinv
  exact hinv

/-- An étale algebra over an integral domain is reduced (flatness injects it into its base
change to the fraction field, which is a finite product of separable field extensions). -/
theorem isReduced_of_etale_domain {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] : IsReduced S := by
  let K := FractionRing R
  have : Algebra.Etale K (K ⊗[R] S) := Algebra.Etale.baseChange R S K
  obtain ⟨I, _, Ai, _, _, e, _⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod (K := K) (A := K ⊗[R] S)).mp inferInstance
  have hKred : IsReduced (K ⊗[R] S) := by
    refine ⟨fun x hx ↦ ?_⟩
    apply e.injective
    rw [map_zero]
    ext i
    have hni : IsNilpotent (e x i) := by
      rcases hx with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have := congrArg (fun z ↦ e z i) hn
      simpa only [map_pow, map_zero, Pi.pow_apply, Pi.zero_apply] using this
    exact IsReduced.eq_zero _ hni
  have : Module.Flat R S := inferInstance
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := S)) := by
    have hR : Function.Injective (Algebra.linearMap R K) := IsFractionRing.injective R K
    have hten : Function.Injective (LinearMap.rTensor S (Algebra.linearMap R K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap R K) hR
    intro x y hxy
    apply (TensorProduct.lid R S).symm.injective
    apply hten
    simp only [Algebra.TensorProduct.includeRight_apply] at hxy
    simpa only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply,
      map_one] using hxy
  exact ⟨fun x ⟨n, hn⟩ ↦ hinj (by
    rw [map_zero]
    exact hKred.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩)⟩

instance curveSmoothChart_isReduced (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsReduced (CurveSmoothChartRing a e v) :=
  isReduced_of_etale_domain (R := CurveParameterPolynomial) (S := CurveSmoothChartRing a e v)

/-- Both affine coordinate rings (wrapped) of the generic incidence curve `C_L` are reduced! -/
instance curveAffineBase_isReduced (a : Fin 2) : IsReduced (CurveAffineBase a) := by
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  have hloc : ∀ ev : Fin 7 × Fin 6,
      algebraMap (CurveAffineBase a) (CurveSmoothChartRing a ev.1 ev.2) x = 0 := fun ev ↦
    (curveSmoothChart_isReduced a ev.1 ev.2).eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
  have hann : ∀ ev : Fin 7 × Fin 6, ∃ k : ℕ, (chartElemBase a ev.1 ev.2) ^ k * x = 0 := fun ev ↦ by
    have h0 := (IsLocalization.map_eq_zero_iff (Submonoid.powers (chartElemBase a ev.1 ev.2))
      (CurveSmoothChartRing a ev.1 ev.2) x).mp (hloc ev)
    rcases h0 with ⟨⟨_, k, rfl⟩, hk⟩
    exact ⟨k, hk⟩
  choose k hk using hann
  let I : Ideal (CurveAffineBase a) :=
    Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ (chartElemBase a ev.1 ev.2) ^ k ev)
  have hItop : I = ⊤ := by
    have hrad : Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElemBase a ev.1 ev.2) ≤
        I.radical := by
      rw [Ideal.span_le]
      rintro _ ⟨ev, rfl⟩
      exact ⟨k ev, Ideal.subset_span ⟨ev, rfl⟩⟩
    rw [chartElemBase_span_eq_top a, top_le_iff] at hrad
    have h1 : (1 : CurveAffineBase a) ∈ I.radical := by rw [hrad]; trivial
    rcases h1 with ⟨m, hm⟩
    rw [one_pow] at hm
    exact (Ideal.eq_top_iff_one _).mpr hm
  have h1 : (1 : CurveAffineBase a) ∈ I := by rw [hItop]; trivial
  have hx0 : ∀ y ∈ I, y * x = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => rcases hz with ⟨ev, rfl⟩; exact hk ev
    | zero => rw [zero_mul]
    | add z₁ z₂ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
    | smul r z _ hz => rw [smul_eq_mul, mul_assoc, hz, mul_zero]
  simpa only [one_mul] using hx0 1 h1

/-- Both affine coordinate rings of the generic incidence curve `C_L` are reduced! -/
instance curveAffineRing_isReduced (a : Fin 2) : IsReduced (curveAffineRing a) :=
  curveAffineBase_isReduced a

end CurveSmoothChartsFiber

/-! ## Step 4: Reduced / Étale Generic Fiber and Differential Trace Exports -/

section GenericFiberReducedEtale

open QcrSymbols HodgeComputer.CechDeRham
open scoped DirectSum

/-- The generic fiber ring `CurveGenericFiberRing` of `π : C_L → ℙ¹_L` is reduced. -/
instance curveGenericFiber_isReduced : IsReduced CurveGenericFiberRing := by
  refine ⟨fun z ⟨n, hn⟩ ↦ ?_⟩
  have hmain : ∀ w : Localization curveFiberSubmonoid, w ^ n = 0 → w = 0 := by
    intro w hw
    induction w using Localization.induction_on with
    | H data =>
      rcases data with ⟨b, s⟩
      rw [Localization.mk_pow] at hw
      have hzero : Localization.mk (b ^ n) (s ^ n) = Localization.mk 0 1 := by
        rw [Localization.mk_zero 1]; exact hw
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hzero
      rcases hzero with ⟨c, hc⟩
      simp only [mul_zero, Submonoid.coe_one, one_mul] at hc
      have hred : IsReduced CurveAffine0Base := curveAffineBase_isReduced 0
      have hcb0 : (c : CurveAffine0Base) * b = 0 := by
        cases n with
        | zero =>
          simp only [pow_zero, mul_one] at hc
          rw [hc, zero_mul]
        | succ m =>
          apply hred.eq_zero
          refine ⟨m + 1, ?_⟩
          rw [mul_pow, pow_succ, mul_assoc, hc, mul_zero]
      rw [← Localization.mk_zero 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨c, by simpa only [mul_zero, Submonoid.coe_one, one_mul] using hcb0⟩
  exact hmain z hn

/-- Canonical `L(t)`-algebra isomorphism splitting the reduced Artinian generic fiber
into the finite product of its separable field components `CurveFiberComponent m`. -/
def curveGenericFiberEquivProd :
    CurveGenericFiberRing ≃ₐ[CurveBaseField]
      ∀ m : MaximalSpectrum CurveGenericFiberRing, CurveFiberComponent m :=
  let e := IsArtinianRing.equivPi CurveGenericFiberRing
  { toFun := fun x m ↦ curveFiberComponentQuotHom m x
    invFun := fun y ↦ e.symm y
    left_inv := fun x ↦ e.symm_apply_apply x
    right_inv := fun y ↦ e.apply_symm_apply y
    map_mul' := fun x y ↦ funext fun m ↦ map_mul (curveFiberComponentQuotHom m) x y
    map_add' := fun x y ↦ funext fun m ↦ map_add (curveFiberComponentQuotHom m) x y
    commutes' := fun _ ↦ funext fun _ ↦ rfl }

/-- The generic fiber of `π : C_L → ℙ¹_L` is an étale `L(t)`-algebra. -/
instance curveGenericFiber_etale :
    Algebra.Etale CurveBaseField CurveGenericFiberRing :=
  (Algebra.Etale.iff_exists_algEquiv_prod (K := CurveBaseField)
    (A := CurveGenericFiberRing)).mpr
    ⟨MaximalSpectrum CurveGenericFiberRing, inferInstance, CurveFiberComponent,
      inferInstance, inferInstance, curveGenericFiberEquivProd,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- The generic fiber of `π : C_L → ℙ¹_L` is formally étale over `L(t)`. -/
instance curveGenericFiber_formallyEtale :
    Algebra.FormallyEtale CurveBaseField CurveGenericFiberRing :=
  inferInstance

noncomputable instance curveGenericFiber_maximalSpectrum_fintype :
    Fintype (MaximalSpectrum CurveGenericFiberRing) :=
  Fintype.ofFinite _

private def deRhamMapLinear {K E A B : Type} [CommRing K] [CommRing E] [CommRing A] [CommRing B]
    [Algebra K E] [Algebra K A] [Algebra K B] [Algebra E A] [Algebra E B]
    [IsScalarTower K E A] [IsScalarTower K E B] (f : A →ₐ[E] B) (p : ℕ) :
    deRhamModule K A p →ₗ[E] deRhamModule K B p where
  toFun := deRhamMap (f.restrictScalars K) p
  map_add' := map_add _
  map_smul' c ω := by
    change deRhamMap (f.restrictScalars K) p (algebraMap E A c • ω) =
      algebraMap E B c • deRhamMap (f.restrictScalars K) p ω
    rw [deRhamMap_smul, AlgHom.restrictScalars_apply, f.commutes]

/-- Canonical `L(t)`-algebra quotient map from the generic fiber to its `m`-th field component. -/
def curveGenericFiberToComponentBase (m : MaximalSpectrum CurveGenericFiberRing) :
    CurveGenericFiberRing →ₐ[CurveBaseField] CurveFiberComponent m where
  toRingHom := curveFiberComponentQuotHom m
  commutes' _ := rfl

/-- Canonical `L(t)`-linear differential trace `Ω^p_{C_η/K} →ₗ[L(t)] Ω^p_{L(t)/K}` on the
entire generic fiber algebra, equal to the sum of field traces over its separable components. -/
def curveGenericFiberDiffTrace (p : ℕ) :
    deRhamModule GenericField CurveGenericFiberRing p →ₗ[CurveBaseField]
      deRhamModule GenericField CurveBaseField p :=
  ∑ m : MaximalSpectrum CurveGenericFiberRing,
    (finiteDiffTrace GenericField CurveBaseField (CurveFiberComponent m) p).comp
      (deRhamMapLinear (K := GenericField) (curveGenericFiberToComponentBase m) p)

/-- The total generic-fiber differential trace equals the sum of component field traces. -/
theorem curveGenericFiberDiffTrace_eq_sum (p : ℕ)
    (ω : deRhamModule GenericField CurveGenericFiberRing p) :
    curveGenericFiberDiffTrace p ω =
      ∑ m : MaximalSpectrum CurveGenericFiberRing,
        finiteDiffTrace GenericField CurveBaseField (CurveFiberComponent m) p
          (deRhamMap (curveGenericFiberToComponent m) p ω) := by
  unfold curveGenericFiberDiffTrace
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change finiteDiffTrace GenericField CurveBaseField (CurveFiberComponent m) p
      (deRhamMap ((curveGenericFiberToComponentBase m).restrictScalars GenericField) p ω) = _
  have hhom : (curveGenericFiberToComponentBase m).restrictScalars GenericField =
      curveGenericFiberToComponent m := by
    ext x; rfl
  rw [hhom]

end GenericFiberReducedEtale

/-! ## Step 5: Projective Hypersurface `X_L`, 3-Equation Charts, `GL_3` Transitions, and Glued Class -/

section GenericHypersurfaceThreeEquations

open QcrSymbols HodgeComputer.CechDeRham
open scoped DirectSum

/-! ### Step 5A: Graded Homogeneous Coordinate Ring and Projective Hypersurface `X_L` -/

private theorem d0_isHomogeneous {R : Type*} [CommRing R] :
    (d0 (R := R)).IsHomogeneous 2 :=
  (isHomogeneous_X_pow (0 : Fin 6) 2).sub (isHomogeneous_X_pow 3 2)

private theorem d1_isHomogeneous {R : Type*} [CommRing R] :
    (d1 (R := R)).IsHomogeneous 2 :=
  (isHomogeneous_X_pow (1 : Fin 6) 2).sub (isHomogeneous_X_pow 4 2)

private theorem qmMap_isHomogeneous {R : Type*} [CommRing R] (s : R) :
    (qmMap s).IsHomogeneous 2 :=
  d0_isHomogeneous.sub (d1_isHomogeneous.C_mul s)

private theorem polyR_isHomogeneous {R : Type*} [CommRing R] (r : Fin 4 → R) :
    (polyR r).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun k _ ↦ (z_homogeneous k).C_mul (r k)

/-- The 6 homogeneous ambient curve generators `(pf₀, …, pf₄, q)` in `L[X₀,…,X₅]`. -/
def curveGenPoly (k : Fin 6) : MvPolynomial (Fin 6) PfaffianField :=
  curveGenerators (familyB genericParameters) (familyQ genericParameters) k

/-- Degree of the `k`-th ambient curve generator (`4` for Pfaffians, `2` for the quadric). -/
def curveGenDeg (k : Fin 6) : ℕ :=
  if k = Fin.last 5 then 2 else 4

theorem curveGenDeg_pos (k : Fin 6) : 0 < curveGenDeg k := by
  unfold curveGenDeg; split_ifs <;> omega

theorem curveGenPoly_isHomogeneous (k : Fin 6) :
    (curveGenPoly k).IsHomogeneous (curveGenDeg k) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp only [curveGenPoly, curveGenDeg, ↓reduceIte, curveGenerators, Fin.snoc_last]
    exact familyQ_homogeneous genericParameters
  · simp only [curveGenPoly, curveGenDeg, Fin.castSucc_ne_last, ↓reduceIte, curveGenerators,
      Fin.snoc_castSucc]
    exact familyPf_homogeneous genericParameters j

/-- The 4 indices remaining on pivot chart `e : Fin 7`: the 3 complementary Pfaffians and `q`. -/
def pivotFourIdx (e : Fin 7) : Fin 4 → Fin 6 :=
  Fin.snoc (fun m : Fin 3 ↦ Fin.castSucc (pivotOther3 e m)) (Fin.last 5)

/-- The 3 equation indices on chart `(e, r)` obtained by dropping `r`-th among the 4 generators. -/
def threeEqIdx (e : Fin 7) (r : Fin 4) : Fin 3 → Fin 6 :=
  fun m ↦ pivotFourIdx e (r.succAbove m)

/-- The 4 homogeneous coefficients of the pivot-cleared hypersurface relation in `L[X₀,…,X₅]`. -/
def pivotCoeffPoly (e : Fin 7) (r : Fin 4) : MvPolynomial (Fin 6) PfaffianField :=
  pivotCurveCoefficients (familyB genericParameters)
    (fun k ↦ -familyM genericParameters (Fin.castSucc k) 5)
    (C (genericParameters 0) ^ 2 * qmMap (genericParameters 41) * polyR (paramR genericParameters))
    (B7Pairs e).1 (B7Pairs e).2 (pivotFourIdx e r)

/-- Degree of `pivotCoeffPoly e r`: `4` for Pfaffian coefficients (`r < 3`), `6` for quadric (`r = 3`). -/
def pivotCoeffDeg (r : Fin 4) : ℕ :=
  if r = Fin.last 3 then 6 else 4

theorem pivotCoeffPoly_isHomogeneous (e : Fin 7) (r : Fin 4) :
    (pivotCoeffPoly e r).IsHomogeneous (pivotCoeffDeg r) := by
  refine Fin.lastCases ?_ (fun m ↦ ?_) r
  · simp only [pivotCoeffPoly, pivotCoeffDeg, ↓reduceIte, pivotFourIdx, Fin.snoc_last,
      pivotCurveCoefficients]
    have h1 : (C (genericParameters 0) ^ 2 * qmMap (genericParameters 41)).IsHomogeneous 2 := by
      rw [← map_pow]; exact (qmMap_isHomogeneous _).C_mul _
    have h2 : (C (genericParameters 0) ^ 2 * qmMap (genericParameters 41) *
        polyR (paramR genericParameters)).IsHomogeneous 4 :=
      h1.mul (polyR_isHomogeneous _)
    exact (familyB_homogeneous genericParameters (B7Pairs e).1 (B7Pairs e).2).mul h2
  · simp only [pivotCoeffPoly, pivotCoeffDeg, Fin.castSucc_ne_last, ↓reduceIte, pivotFourIdx,
      Fin.snoc_castSucc, pivotCurveCoefficients, pivotCoefficient]
    have hB := familyB_homogeneous genericParameters
    have hM := fun k ↦ (familyM_homogeneous genericParameters (Fin.castSucc k) 5).neg
    exact (((hB _ _).mul (hM _)).add ((hM _).mul (hB _ _))).sub ((hM _).mul (hB _ _))

/-- Generic opaque quotient ring wrapper carrying a single canonical `CommRing` instance
(no `Ideal.Quotient.semiring` diamond!). -/
def QuotRingWrapper {A : Type*} [CommRing A] (I : Ideal A) : Type _ := A ⧸ I

instance {A : Type*} [CommRing A] (I : Ideal A) : CommRing (QuotRingWrapper I) :=
  inferInstanceAs (CommRing (A ⧸ I))

instance {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (I : Ideal A) :
    Algebra K (QuotRingWrapper I) :=
  inferInstanceAs (Algebra K (A ⧸ I))

private def quotWrapperMk {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (I : Ideal A) :
    A →ₐ[K] QuotRingWrapper I where
  toFun := Ideal.Quotient.mk I
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' _ := rfl

private theorem quotWrapperMk_surjective {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) : Function.Surjective (quotWrapperMk (K := K) I) :=
  Ideal.Quotient.mk_surjective

private theorem quotWrapperMk_eq_zero_iff {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) (p : A) : quotWrapperMk (K := K) I p = 0 ↔ p ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Opaque graded coordinate ring `L[X₀,…,X₅] / (pfaffianGenericF)` of the generic sextic
hypersurface `X_L`, carrying a single canonical `CommRing` instance. -/
abbrev HypersurfaceHomogRing : Type :=
  QuotRingWrapper (Ideal.span {pfaffianGenericF})

/-- Canonical quotient `L`-algebra map `L[X₀,…,X₅] →ₐ[L] HypersurfaceHomogRing`. -/
def hypersurfaceQuot : MvPolynomial (Fin 6) PfaffianField →ₐ[PfaffianField] HypersurfaceHomogRing :=
  quotWrapperMk (Ideal.span {pfaffianGenericF})

theorem hypersurfaceQuot_surjective : Function.Surjective hypersurfaceQuot :=
  quotWrapperMk_surjective (Ideal.span {pfaffianGenericF})

theorem hypersurfaceQuot_eq_zero_iff (p : MvPolynomial (Fin 6) PfaffianField) :
    hypersurfaceQuot p = 0 ↔ p ∈ Ideal.span {pfaffianGenericF} :=
  quotWrapperMk_eq_zero_iff (Ideal.span {pfaffianGenericF}) p

theorem hypersurfaceQuot_pfaffianGenericF : hypersurfaceQuot pfaffianGenericF = 0 :=
  (hypersurfaceQuot_eq_zero_iff _).mpr (Ideal.subset_span rfl)

/-- Homogeneous degree-`n` piece of `HypersurfaceHomogRing`. -/
def hypersurfaceGrading (n : ℕ) : Submodule PfaffianField HypersurfaceHomogRing :=
  (MvPolynomial.homogeneousSubmodule (Fin 6) PfaffianField n).map hypersurfaceQuot.toLinearMap

theorem hypersurfaceQuot_mem_grading {n : ℕ} {p : MvPolynomial (Fin 6) PfaffianField}
    (hp : p.IsHomogeneous n) : hypersurfaceQuot p ∈ hypersurfaceGrading n :=
  ⟨p, hp, rfl⟩

private theorem homogeneousComponent_mul_homogeneous {R : Type*} [CommRing R] {σ : Type*}
    [DecidableEq σ] (q f : MvPolynomial σ R) {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    homogeneousComponent n (q * f) =
      if d ≤ n then homogeneousComponent (n - d) q * f else 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with h1 h2 h2
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hfb : f.coeff ab.2 = 0
    · simp only [hfb, mul_zero]
    · have hb_deg : ab.2.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hf hfb
      have ha_deg : ab.1.degree = n - d := by
        have hsum : ab.1.degree + ab.2.degree = m.degree := by
          rw [← hab]; simp only [Finsupp.degree_eq_weight_one, map_add]
        omega
      rw [coeff_homogeneousComponent]; simp only [ha_deg, ↓reduceIte]
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hfb : f.coeff ab.2 = 0
    · simp only [hfb, mul_zero]
    · exfalso
      have hb_deg : ab.2.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hf hfb
      have hsum : ab.1.degree + ab.2.degree = m.degree := by
        rw [← hab]; simp only [Finsupp.degree_eq_weight_one, map_add]
      omega
  · rw [coeff_mul]
    refine (Finset.sum_eq_zero fun ab hab ↦ ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hfb : f.coeff ab.2 = 0
    · simp only [hfb, mul_zero]
    · have hb_deg : ab.2.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hf hfb
      have hne : ab.1.degree ≠ n - d := by
        have hsum : ab.1.degree + ab.2.degree = m.degree := by
          rw [← hab]; simp only [Finsupp.degree_eq_weight_one, map_add]
        omega
      rw [coeff_homogeneousComponent]; simp only [hne, ↓reduceIte, zero_mul]
  · simp

private theorem homogeneousComponent_mem_span_pfaffianGenericF
    {p : MvPolynomial (Fin 6) PfaffianField} (hp : p ∈ Ideal.span {pfaffianGenericF}) (n : ℕ) :
    homogeneousComponent n p ∈ Ideal.span {pfaffianGenericF} := by
  rw [Ideal.mem_span_singleton] at hp
  rcases hp with ⟨q, rfl⟩
  rw [mul_comm, homogeneousComponent_mul_homogeneous q pfaffianGenericF
    pfaffianGenericF_isHomogeneous n]
  split_ifs
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · exact Ideal.zero_mem _

private def hypersurfaceProjFun (n : ℕ) (x : HypersurfaceHomogRing) : hypersurfaceGrading n :=
  ⟨hypersurfaceQuot (homogeneousComponent n (hypersurfaceQuot_surjective x).choose),
    hypersurfaceQuot_mem_grading (homogeneousComponent_isHomogeneous n _)⟩

private theorem hypersurfaceProjFun_quot (n : ℕ) (p : MvPolynomial (Fin 6) PfaffianField) :
    (hypersurfaceProjFun n (hypersurfaceQuot p) : HypersurfaceHomogRing) =
      hypersurfaceQuot (homogeneousComponent n p) := by
  let q := (hypersurfaceQuot_surjective (hypersurfaceQuot p)).choose
  have hq : hypersurfaceQuot q = hypersurfaceQuot p :=
    (hypersurfaceQuot_surjective (hypersurfaceQuot p)).choose_spec
  have hsub : q - p ∈ Ideal.span {pfaffianGenericF} :=
    (hypersurfaceQuot_eq_zero_iff _).mp (by rw [map_sub, hq, sub_self])
  have hcomp := homogeneousComponent_mem_span_pfaffianGenericF hsub n
  have h0 : hypersurfaceQuot (homogeneousComponent n (q - p)) = 0 :=
    (hypersurfaceQuot_eq_zero_iff _).mpr hcomp
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0

private def hypersurfaceProj (n : ℕ) :
    HypersurfaceHomogRing →ₗ[PfaffianField] hypersurfaceGrading n where
  toFun := hypersurfaceProjFun n
  map_add' x y := by
    obtain ⟨p, rfl⟩ := hypersurfaceQuot_surjective x
    obtain ⟨q, rfl⟩ := hypersurfaceQuot_surjective y
    apply Subtype.ext
    rw [Submodule.coe_add, ← map_add, hypersurfaceProjFun_quot, hypersurfaceProjFun_quot,
      hypersurfaceProjFun_quot, map_add, map_add]
  map_smul' c x := by
    obtain ⟨p, rfl⟩ := hypersurfaceQuot_surjective x
    apply Subtype.ext
    rw [SetLike.val_smul, ← map_smul, hypersurfaceProjFun_quot, hypersurfaceProjFun_quot,
      map_smul, map_smul, RingHom.id_apply]

private theorem hypersurfaceProj_quot (n : ℕ) (p : MvPolynomial (Fin 6) PfaffianField) :
    (hypersurfaceProj n (hypersurfaceQuot p) : HypersurfaceHomogRing) =
      hypersurfaceQuot (homogeneousComponent n p) :=
  hypersurfaceProjFun_quot n p

private theorem hypersurfaceProj_eq_zero_of_gt (p : MvPolynomial (Fin 6) PfaffianField)
    {n : ℕ} (hn : p.totalDegree < n) : hypersurfaceProj n (hypersurfaceQuot p) = 0 := by
  apply Subtype.ext
  rw [hypersurfaceProj_quot, homogeneousComponent_eq_zero n p hn, map_zero]
  rfl

private def hypersurfaceDecompose (x : HypersurfaceHomogRing) :
    ⨁ n : ℕ, hypersurfaceGrading n :=
  let p := (hypersurfaceQuot_surjective x).choose
  ∑ n ∈ Finset.range (p.totalDegree + 1),
    DirectSum.of (fun n ↦ hypersurfaceGrading n) n (hypersurfaceProj n x)

private theorem hypersurfaceDecompose_apply (x : HypersurfaceHomogRing) (n : ℕ) :
    hypersurfaceDecompose x n = hypersurfaceProj n x := by
  let p := (hypersurfaceQuot_surjective x).choose
  have hp : hypersurfaceQuot p = x := (hypersurfaceQuot_surjective x).choose_spec
  unfold hypersurfaceDecompose
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ⨁ k, hypersurfaceGrading k),
      (∑ k ∈ s, f k) n = ∑ k ∈ s, f k n := by
    intro s f
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, DFinsupp.zero_apply]
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, DFinsupp.add_apply, ih]
  rw [hsum]
  by_cases hn : n ∈ Finset.range (p.totalDegree + 1)
  · rw [Finset.sum_eq_single n]
    · simp only [DirectSum.of_eq_same]
    · intro k _ hkn; exact DirectSum.of_eq_of_ne k n _ (Ne.symm hkn)
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero fun k hk ↦ DirectSum.of_eq_of_ne k n _ (fun h ↦ hn (h ▸ hk))]
    rw [← hp, hypersurfaceProj_eq_zero_of_gt p (by rw [Finset.mem_range] at hn; omega)]

instance hypersurfaceGradedMonoid : SetLike.GradedMonoid hypersurfaceGrading where
  one_mem := ⟨1, isHomogeneous_one (Fin 6) PfaffianField, map_one hypersurfaceQuot⟩
  mul_mem := by
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, hp.mul hq, map_mul hypersurfaceQuot p q⟩

instance hypersurfaceDecomposition : DirectSum.Decomposition hypersurfaceGrading where
  decompose' := hypersurfaceDecompose
  left_inv x := by
    let p := (hypersurfaceQuot_surjective x).choose
    have hp : hypersurfaceQuot p = x := (hypersurfaceQuot_surjective x).choose_spec
    unfold hypersurfaceDecompose
    rw [map_sum]
    have hterm : ∀ n : ℕ,
        DirectSum.coeAddMonoidHom hypersurfaceGrading
          (DirectSum.of (fun n ↦ hypersurfaceGrading n) n (hypersurfaceProj n x)) =
          hypersurfaceQuot (homogeneousComponent n p) := fun n ↦ by
      rw [DirectSum.coeAddMonoidHom_of, ← hp, hypersurfaceProj_quot]
    simp_rw [hterm]
    rw [← map_sum, sum_homogeneousComponent, hp]
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      ext n
      rw [map_zero, hypersurfaceDecompose_apply, map_zero]
      rfl
    | of i y =>
      rcases y with ⟨_, p, hp, rfl⟩
      ext n
      rw [DirectSum.coeAddMonoidHom_of, hypersurfaceDecompose_apply]
      by_cases hni : i = n
      · subst hni
        rw [DirectSum.of_eq_same]
        change (hypersurfaceProj i (hypersurfaceQuot p) : HypersurfaceHomogRing) = hypersurfaceQuot p
        rw [hypersurfaceProj_quot, homogeneousComponent_eq_self hp]
      · rw [DirectSum.of_eq_of_ne i n _ (Ne.symm hni)]
        change (hypersurfaceProj n (hypersurfaceQuot p) : HypersurfaceHomogRing) = 0
        rw [hypersurfaceProj_quot, homogeneousComponent_of_mem hp]
        simp only [Ne.symm hni, ↓reduceIte, map_zero]
    | add x y hx hy =>
      ext n
      rw [map_add, hypersurfaceDecompose_apply, map_add, DFinsupp.add_apply]
      have hx' := congrArg (fun f : ⨁ k, hypersurfaceGrading k ↦ f n) hx
      have hy' := congrArg (fun f : ⨁ k, hypersurfaceGrading k ↦ f n) hy
      rw [hypersurfaceDecompose_apply] at hx' hy'
      rw [hx', hy']

instance hypersurfaceGradedRing : GradedRing hypersurfaceGrading where

/-- Degree-`0` elements of `HypersurfaceHomogRing` are canonically identified with `PfaffianField`. -/
def hypersurfaceDegreeZeroEquiv : hypersurfaceGrading 0 ≃+* PfaffianField :=
  let lift : hypersurfaceGrading 0 → MvPolynomial (Fin 6) PfaffianField := fun y ↦ y.2.choose
  have hlift_hom : ∀ y : hypersurfaceGrading 0, (lift y).IsHomogeneous 0 := fun y ↦ y.2.choose_spec.1
  have hlift_eq : ∀ y : hypersurfaceGrading 0, hypersurfaceQuot (lift y) = y.1 :=
    fun y ↦ y.2.choose_spec.2
  have hwell : ∀ (p q : MvPolynomial (Fin 6) PfaffianField),
      p.IsHomogeneous 0 → q.IsHomogeneous 0 →
      hypersurfaceQuot p = hypersurfaceQuot q → p.coeff 0 = q.coeff 0 := fun p q _ _ heq ↦ by
    have hsub : p - q ∈ Ideal.span {pfaffianGenericF} :=
      (hypersurfaceQuot_eq_zero_iff _).mp (by rw [map_sub, heq, sub_self])
    have h0 := homogeneousComponent_mem_span_pfaffianGenericF hsub 0
    rw [Ideal.mem_span_singleton] at h0
    rcases h0 with ⟨r, hr⟩
    have hcomp : homogeneousComponent 0 (p - q) = C (p.coeff 0 - q.coeff 0) := by
      rw [homogeneousComponent_zero, MvPolynomial.coeff_sub]
    have hdeg0 : homogeneousComponent 0 (pfaffianGenericF * r) = 0 := by
      rw [mul_comm, homogeneousComponent_mul_homogeneous r pfaffianGenericF
        pfaffianGenericF_isHomogeneous 0]
      simp only [show ¬ (6 : ℕ) ≤ 0 by decide, ↓reduceIte]
    have hzero : C (p.coeff 0 - q.coeff 0) = (0 : MvPolynomial (Fin 6) PfaffianField) := by
      have h1 : homogeneousComponent 0 (p - q) = homogeneousComponent 0 (pfaffianGenericF * r) := by
        rw [← hr, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous 0 (p - q))]
      rw [hcomp, hdeg0] at h1
      exact h1
    exact sub_eq_zero.mp (by
      have h0' := congrArg (fun f : MvPolynomial (Fin 6) PfaffianField ↦ f.coeff 0) hzero
      simpa only [MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using h0')
  { toFun := fun y ↦ (lift y).coeff 0
    invFun := fun a ↦ ⟨hypersurfaceQuot (C a), ⟨C a, isHomogeneous_C (Fin 6) a, rfl⟩⟩
    left_inv := fun y ↦ by
      apply Subtype.ext
      have hC : C ((lift y).coeff 0) = lift y := by
        rw [← homogeneousComponent_zero, homogeneousComponent_eq_self (hlift_hom y)]
      change hypersurfaceQuot (C ((lift y).coeff 0)) = y.1
      rw [hC, hlift_eq y]
    right_inv := fun a ↦ by
      let y : hypersurfaceGrading 0 :=
        ⟨hypersurfaceQuot (C a), ⟨C a, isHomogeneous_C (Fin 6) a, rfl⟩⟩
      have h := hwell (lift y) (C a) (hlift_hom y) (isHomogeneous_C (Fin 6) a) (hlift_eq y)
      simpa only [MvPolynomial.coeff_C, ↓reduceIte] using h
    map_mul' := fun x y ↦ by
      have hxy := hwell (lift (x * y)) (lift x * lift y)
        (hlift_hom (x * y)) ((hlift_hom x).mul (hlift_hom y))
        (by rw [hlift_eq (x * y), map_mul, hlift_eq x, hlift_eq y]; rfl)
      have hmul : (lift x * lift y).coeff 0 = (lift x).coeff 0 * (lift y).coeff 0 := by
        have hCx : lift x = C ((lift x).coeff 0) := by
          rw [← homogeneousComponent_zero, homogeneousComponent_eq_self (hlift_hom x)]
        have hCy : lift y = C ((lift y).coeff 0) := by
          rw [← homogeneousComponent_zero, homogeneousComponent_eq_self (hlift_hom y)]
        conv_lhs => rw [hCx, hCy, ← map_mul]
        simp only [MvPolynomial.coeff_C, ↓reduceIte]
      exact hxy.trans hmul
    map_add' := fun x y ↦ by
      have hxy := hwell (lift (x + y)) (lift x + lift y)
        (hlift_hom (x + y)) ((hlift_hom x).add (hlift_hom y))
        (by rw [hlift_eq (x + y), map_add, hlift_eq x, hlift_eq y]; rfl)
      exact hxy.trans (by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]) }

/-- The generic projective sextic hypersurface `X_L = Proj(L[X₀,…,X₅]/(pfaffianGenericF))`. -/
abbrev genericHypersurfaceScheme : Scheme.{0} :=
  AlgebraicGeometry.Proj hypersurfaceGrading

instance genericHypersurfaceScheme_isSeparated :
    Scheme.IsSeparated genericHypersurfaceScheme :=
  inferInstance

/-- Structure morphism `X_L ⟶ Spec(L)`. -/
def genericHypersurfaceStructure :
    genericHypersurfaceScheme ⟶ Spec (CommRingCat.of PfaffianField) :=
  Proj.toSpecZero hypersurfaceGrading ≫
    Spec.map (CommRingCat.ofHom hypersurfaceDegreeZeroEquiv.symm.toRingHom)

/-- Structure morphism `X_L ⟶ Spec(K)` over the generic coefficient field `K`. -/
def genericHypersurfaceToGenericField :
    genericHypersurfaceScheme ⟶ Spec (CommRingCat.of GenericField) :=
  genericHypersurfaceStructure ≫
    Spec.map (CommRingCat.ofHom (algebraMap GenericField PfaffianField))

/-- The image of the `k`-th homogeneous curve generator in `HypersurfaceHomogRing`. -/
def curveGenHom (k : Fin 6) : HypersurfaceHomogRing :=
  hypersurfaceQuot (curveGenPoly k)

theorem curveGenHom_mem_grading (k : Fin 6) :
    curveGenHom k ∈ hypersurfaceGrading (curveGenDeg k) :=
  hypersurfaceQuot_mem_grading (curveGenPoly_isHomogeneous k)

/-- The open complement `W = X_L \ C_L` cut out by the nonvanishing of the 6 curve generators. -/
def genericCurveComplement : genericHypersurfaceScheme.Opens :=
  ⨆ k : Fin 6, Proj.basicOpen hypersurfaceGrading (curveGenHom k)

/-- The 6-chart finite affine cover of the open complement `W = X_L \ C_L`. -/
def genericCurveComplementCover : FinAffineCover genericCurveComplement.toScheme where
  m := 6
  open_ k := genericCurveComplement.ι ⁻¹ᵁ Proj.basicOpen hypersurfaceGrading (curveGenHom k)
  isAffine k := by
    have hle : Proj.basicOpen hypersurfaceGrading (curveGenHom k) ≤ genericCurveComplement :=
      le_iSup (fun j : Fin 6 ↦ Proj.basicOpen hypersurfaceGrading (curveGenHom j)) k
    have hiso : (genericCurveComplement.ι ⁻¹ᵁ Proj.basicOpen hypersurfaceGrading (curveGenHom k)) =
        (genericHypersurfaceScheme.homOfLE hle).opensRange := by
      rw [Scheme.opensRange_homOfLE]
    rw [hiso]
    have hcomp := isAffineOpen_opensRange
      ((Proj.basicOpenIsoSpec hypersurfaceGrading (curveGenHom k)
        (curveGenHom_mem_grading k) (curveGenDeg_pos k)).inv ≫
        genericHypersurfaceScheme.homOfLE hle)
    rwa [Scheme.Hom.opensRange_comp_of_isIso] at hcomp
  covers := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ genericCurveComplement := x.2
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩

/-- The image of the `u`-th coordinate `X u` in `HypersurfaceHomogRing`. -/
def homogX (u : Fin 6) : HypersurfaceHomogRing :=
  hypersurfaceQuot (X u)

theorem homogX_mem (u : Fin 6) : homogX u ∈ hypersurfaceGrading 1 :=
  hypersurfaceQuot_mem_grading (isHomogeneous_X PfaffianField u)

/-- Canonical dehomogenization ring homomorphism `L[X₀,…,X₅] →+* Away hypersurfaceGrading (X_u)`
sending `X k ↦ X_k / X_u`. -/
def dehomogHom (u : Fin 6) :
    MvPolynomial (Fin 6) PfaffianField →+*
      HomogeneousLocalization.Away hypersurfaceGrading (homogX u) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom hypersurfaceGrading _).comp
      hypersurfaceDegreeZeroEquiv.symm.toRingHom)
    (fun k ↦ HomogeneousLocalization.Away.mk hypersurfaceGrading (homogX_mem u) 1 (homogX k)
      (by simpa only [one_smul] using homogX_mem k))

private theorem ringHom_map_sum {R S ι : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : Finset ι) (g : ι → R) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum f g s

theorem dehomogHom_of_isHomogeneous (u : Fin 6) {d : ℕ}
    {p : MvPolynomial (Fin 6) PfaffianField} (hp : p.IsHomogeneous d) :
    dehomogHom u p =
      HomogeneousLocalization.Away.mk hypersurfaceGrading (homogX_mem u) d (hypersurfaceQuot p)
        (by simpa only [smul_eq_mul, mul_one] using hypersurfaceQuot_mem_grading hp) := by
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  rw [HomogeneousLocalization.Away.val_mk]
  have hp_sum : p = ∑ m ∈ p.support, monomial m (p.coeff m) := as_sum p
  conv_lhs => rw [hp_sum]
  rw [ringHom_map_sum]
  have hval_sum : ∀ (s : Finset (Fin 6 →₀ ℕ))
      (f : (Fin 6 →₀ ℕ) → HomogeneousLocalization.Away hypersurfaceGrading (homogX u)),
      (∑ m ∈ s, f m).val = ∑ m ∈ s, (f m).val := by
    intro s f
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, HomogeneousLocalization.val_zero]
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, HomogeneousLocalization.val_add, ih]
  rw [hval_sum]
  have hterm : ∀ m ∈ p.support,
      (dehomogHom u (monomial m (p.coeff m))).val =
        Localization.mk (hypersurfaceQuot (monomial m (p.coeff m)))
          (⟨homogX u ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers (homogX u)) := by
    intro m hm
    have hdeg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hm)
    rw [monomial_eq, map_mul, HomogeneousLocalization.val_mul]
    change (dehomogHom u (C (p.coeff m))).val *
        (dehomogHom u (∏ k ∈ m.support, X k ^ m k)).val =
      Localization.mk (hypersurfaceQuot (C (p.coeff m) * ∏ k ∈ m.support, X k ^ m k))
        (⟨homogX u ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers (homogX u))
    rw [map_prod]
    have hC : (dehomogHom u (C (p.coeff m))).val =
        Localization.mk (hypersurfaceQuot (C (p.coeff m))) 1 := by
      simp only [dehomogHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      rfl
    have hprod : ∀ s : Finset (Fin 6),
        (∏ k ∈ s, dehomogHom u (X k ^ m k)).val =
          Localization.mk (hypersurfaceQuot (∏ k ∈ s, X k ^ m k))
            (⟨homogX u ^ (∑ k ∈ s, m k), ⟨∑ k ∈ s, m k, rfl⟩⟩ : Submonoid.powers (homogX u)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, map_one, pow_zero]
        rfl
      | insert k s hks ih =>
        rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.sum_insert hks,
          HomogeneousLocalization.val_mul, ih, map_pow, HomogeneousLocalization.val_pow, map_mul]
        have hXk : (dehomogHom u (X k)).val =
            Localization.mk (homogX k) (⟨homogX u, ⟨1, pow_one _⟩⟩ : Submonoid.powers (homogX u)) := by
          simp only [dehomogHom, MvPolynomial.eval₂Hom_X', HomogeneousLocalization.Away.val_mk,
            pow_one]
        rw [hXk, Localization.mk_pow, Localization.mk_mul]
        refine congrArg₂ Localization.mk ?_ ?_
        · change homogX k ^ m k * hypersurfaceQuot (∏ x ∈ s, X x ^ m x) =
            hypersurfaceQuot (X k ^ m k) * hypersurfaceQuot (∏ x ∈ s, X x ^ m x)
          rw [map_pow]; rfl
        · apply Subtype.ext
          change homogX u ^ m k * homogX u ^ ∑ x ∈ s, m x = homogX u ^ (m k + ∑ x ∈ s, m x)
          rw [pow_add]
    rw [hC, hprod m.support, Localization.mk_mul, one_mul, ← map_mul]
    have hsum_deg : ∑ k ∈ m.support, m k = d := hdeg
    congr 1
    apply Subtype.ext
    change homogX u ^ (∑ k ∈ m.support, m k) = homogX u ^ d
    rw [hsum_deg]
  rw [Finset.sum_congr rfl hterm]
  have hsum_mk : ∀ (s : Finset (Fin 6 →₀ ℕ)) (f : (Fin 6 →₀ ℕ) → HypersurfaceHomogRing)
      (t : Submonoid.powers (homogX u)),
      (∑ m ∈ s, Localization.mk (f m) t) = Localization.mk (∑ m ∈ s, f m) t := by
    intro s f t
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, Localization.mk_zero]
    | insert m s hms ih =>
      rw [Finset.sum_insert hms, Finset.sum_insert hms, ih, Localization.add_mk_self]
  rw [hsum_mk, ← map_sum, ← hp_sum]

/-- `pfaffianGenericF` vanishes under every dehomogenization map `dehomogHom u`. -/
theorem dehomogHom_pfaffianGenericF (u : Fin 6) :
    dehomogHom u pfaffianGenericF = 0 := by
  rw [dehomogHom_of_isHomogeneous u pfaffianGenericF_isHomogeneous]
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  rw [HomogeneousLocalization.Away.val_mk, hypersurfaceQuot_pfaffianGenericF,
    Localization.mk_zero, HomogeneousLocalization.val_zero]

/-! ### Step 5B: Universal 3-Equation Elimination and Explicit `3 × 3` Transition Matrices -/

section UniversalThreeEquations

variable {S : Type*} [CommRing S]

private theorem B7Pairs_ne (e : Fin 7) : (B7Pairs e).1 ≠ (B7Pairs e).2 := by
  revert e; decide

private theorem pivotOther3_ne_fst (e : Fin 7) (m : Fin 3) :
    pivotOther3 e m ≠ (B7Pairs e).1 := by
  revert e m; decide

private theorem pivotOther3_ne_snd (e : Fin 7) (m : Fin 3) :
    pivotOther3 e m ≠ (B7Pairs e).2 := by
  revert e m; decide

private theorem pivotOther3_injective (e : Fin 7) : Function.Injective (pivotOther3 e) := by
  intro m₁ m₂; revert e m₁ m₂; decide

/-- The 4 × 4 Pfaffian expression `B a b * B c d - B a c * B b d + B a d * B b c`. -/
private def pf4 (B : Matrix (Fin 5) (Fin 5) S) (a b c d : Fin 5) : S :=
  B a b * B c d - B a c * B b d + B a d * B b c

private theorem pf4_swap12 (B : Matrix (Fin 5) (Fin 5) S) (hs : ∀ i j, B j i = -B i j)
    (a b c d : Fin 5) : pf4 B b a c d = -pf4 B a b c d := by
  unfold pf4; rw [hs a b]; ring

private theorem pf4_swap23 (B : Matrix (Fin 5) (Fin 5) S) (hs : ∀ i j, B j i = -B i j)
    (a b c d : Fin 5) : pf4 B a c b d = -pf4 B a b c d := by
  unfold pf4; rw [hs b c]; ring

private theorem pf4_swap34 (B : Matrix (Fin 5) (Fin 5) S) (hs : ∀ i j, B j i = -B i j)
    (a b c d : Fin 5) : pf4 B a b d c = -pf4 B a b c d := by
  unfold pf4; rw [hs c d]; ring

private theorem pf4_eq_zero_12 (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (a c d : Fin 5) : pf4 B a a c d = 0 := by
  unfold pf4; rw [hd a]; ring

private theorem pf4_eq_zero_23 (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (a b d : Fin 5) : pf4 B a b b d = 0 := by
  unfold pf4; rw [hd b]; ring

private theorem pf4_eq_zero_34 (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (a b c : Fin 5) : pf4 B a b c c = 0 := by
  unfold pf4; rw [hd c]; ring

private theorem pf4_mem_surfaceIdeal_ordered (B : Matrix (Fin 5) (Fin 5) S)
    {a b c d : Fin 5} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    pf4 B a b c d ∈ surfaceIdeal B := by
  have hcases : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
      (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨
      (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
    have ha : a.1 < b.1 := hab
    have hb : b.1 < c.1 := hbc
    have hc : c.1 < d.1 := hcd
    have hd : d.1 < 5 := d.2
    rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
    · have ha' : a = 0 := Fin.ext ha0
      rcases eq_or_lt_of_le (show 1 ≤ b.1 by omega) with hb1 | hbgt
      · have hb' : b = 1 := Fin.ext hb1.symm
        rcases eq_or_lt_of_le (show 2 ≤ c.1 by omega) with hc2 | hcgt
        · have hc' : c = 2 := Fin.ext hc2.symm
          rcases eq_or_lt_of_le (show 3 ≤ d.1 by omega) with hd3 | hdgt
          · exact Or.inl ⟨ha', hb', hc', Fin.ext hd3.symm⟩
          · exact Or.inr (Or.inl ⟨ha', hb', hc', Fin.ext (by omega)⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨ha', hb', Fin.ext (by omega), Fin.ext (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ha', Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩)))
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Ideal.subset_span ⟨4, rfl⟩
  · have hm : pf5 B 3 ∈ surfaceIdeal B := Ideal.subset_span ⟨3, rfl⟩
    have heq : pf4 B 0 1 2 4 = -pf5 B 3 := (neg_neg _).symm
    rw [heq]; exact (surfaceIdeal B).neg_mem hm
  · exact Ideal.subset_span ⟨2, rfl⟩
  · have hm : pf5 B 1 ∈ surfaceIdeal B := Ideal.subset_span ⟨1, rfl⟩
    have heq : pf4 B 0 2 3 4 = -pf5 B 1 := (neg_neg _).symm
    rw [heq]; exact (surfaceIdeal B).neg_mem hm
  · exact Ideal.subset_span ⟨0, rfl⟩

/-- Every `4 × 4` Pfaffian identity of a skew-symmetric `5 × 5` matrix lies in `surfaceIdeal B`. -/
theorem pf4_mem_surfaceIdeal (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j) (a b c d : Fin 5) :
    pf4 B a b c d ∈ surfaceIdeal B := by
  let I := surfaceIdeal B
  have h12 : ∀ x y z w, pf4 B x y z w ∈ I ↔ pf4 B y x z w ∈ I := fun x y z w ↦ by
    rw [pf4_swap12 B hs x y z w, I.neg_mem_iff]
  have h23 : ∀ x y z w, pf4 B x y z w ∈ I ↔ pf4 B x z y w ∈ I := fun x y z w ↦ by
    rw [pf4_swap23 B hs x y z w, I.neg_mem_iff]
  have h34 : ∀ x y z w, pf4 B x y z w ∈ I ↔ pf4 B x y w z ∈ I := fun x y z w ↦ by
    rw [pf4_swap34 B hs x y z w, I.neg_mem_iff]
  have hle : ∀ x y z w, x ≤ y → y ≤ z → z ≤ w → pf4 B x y z w ∈ I := by
    intro x y z w hxy hyz hzw
    rcases eq_or_lt_of_le hxy with rfl | hxy'
    · rw [pf4_eq_zero_12 B hd]; exact I.zero_mem
    rcases eq_or_lt_of_le hyz with rfl | hyz'
    · rw [pf4_eq_zero_23 B hd]; exact I.zero_mem
    rcases eq_or_lt_of_le hzw with rfl | hzw'
    · rw [pf4_eq_zero_34 B hd]; exact I.zero_mem
    exact pf4_mem_surfaceIdeal_ordered B hxy' hyz' hzw'
  have hsort3 : ∀ x y z w, x ≤ y → y ≤ z → pf4 B x y z w ∈ I := by
    intro x y z w hxy hyz
    by_cases hzw : z ≤ w
    · exact hle x y z w hxy hyz hzw
    · rw [h34]
      by_cases hyw : y ≤ w
      · exact hle x y w z hxy hyw (le_of_not_ge hzw)
      · rw [h23]
        by_cases hxw : x ≤ w
        · exact hle x w y z hxw (le_of_not_ge hyw) hyz
        · rw [h12]
          exact hle w x y z (le_of_not_ge hxw) hxy hyz
  have hsort2 : ∀ x y z w, x ≤ y → pf4 B x y z w ∈ I := by
    intro x y z w hxy
    by_cases hyz : y ≤ z
    · exact hsort3 x y z w hxy hyz
    · rw [h23]
      by_cases hxz : x ≤ z
      · exact hsort3 x z y w hxz (le_of_not_ge hyz)
      · rw [h12]
        exact hsort3 z x y w (le_of_not_ge hxz) hxy
  by_cases hab : a ≤ b
  · exact hsort2 a b c d hab
  · rw [h12]
    exact hsort2 b a c d (le_of_not_ge hab)

/-- The 3 displayed generators on chart `(e, r)` for any `(B, q)`. -/
def threeEqGenerators (B : Matrix (Fin 5) (Fin 5) S) (q : S) (e : Fin 7) (r : Fin 4) : Fin 3 → S :=
  fun m ↦ curveGenerators B q (threeEqIdx e r m)

/-- The `4 × 3` matrix expressing the 4 pivot generators in terms of the 3 generators `(e, r)`. -/
def fourFromThree (B : Matrix (Fin 5) (Fin 5) S) (c : Fin 5 → S) (G : S)
    (e : Fin 7) (r : Fin 4) (uA : Sˣ) : Matrix (Fin 4) (Fin 3) S :=
  Matrix.of (Fin.insertNth (α := fun _ ↦ Fin 3 → S) r
    (fun m ↦ -(↑(uA⁻¹) : S) *
      pivotCurveCoefficients B c G (B7Pairs e).1 (B7Pairs e).2 (threeEqIdx e r m))
    (fun m n ↦ if m = n then 1 else 0))

private theorem fourFromThree_mulVec_succAbove (B : Matrix (Fin 5) (Fin 5) S) (c : Fin 5 → S) (G : S)
    (e : Fin 7) (r : Fin 4) (uA : Sˣ) (x : Fin 3 → S) (m : Fin 3) :
    (fourFromThree B c G e r uA).mulVec x (r.succAbove m) = x m := by
  change ∑ n : Fin 3, fourFromThree B c G e r uA (r.succAbove m) n * x n = x m
  simp only [fourFromThree, Matrix.of_apply, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte, one_mul]
  · intro n _ hnm; simp only [Ne.symm hnm, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- The `6 × 4` matrix expressing all 6 ambient curve generators from the 4 pivot generators. -/
def sixFromFour (B : Matrix (Fin 5) (Fin 5) S) (e : Fin 7) (uB : Sˣ) : Matrix (Fin 6) (Fin 4) S :=
  Matrix.of fun k l ↦
    Fin.lastCases (if l = Fin.last 3 then 1 else 0) (fun p ↦
      if p = (B7Pairs e).1 then
        Fin.lastCases 0 (fun m ↦ (↑(uB⁻¹) : S) * B (B7Pairs e).2 (pivotOther3 e m)) l
      else if p = (B7Pairs e).2 then
        Fin.lastCases 0 (fun m ↦ -(↑(uB⁻¹) : S) * B (B7Pairs e).1 (pivotOther3 e m)) l
      else
        Fin.lastCases 0 (fun m ↦ if pivotOther3 e m = p then 1 else 0) l) k

private theorem sixFromFour_mulVec_last (B : Matrix (Fin 5) (Fin 5) S) (e : Fin 7) (uB : Sˣ)
    (v : Fin 4 → S) :
    (sixFromFour B e uB).mulVec v (Fin.last 5) = v (Fin.last 3) := by
  change ∑ l : Fin 4, sixFromFour B e uB (Fin.last 5) l * v l = _
  rw [Finset.sum_eq_single (Fin.last 3)]
  · simp only [sixFromFour, Matrix.of_apply, Fin.lastCases_last, ↓reduceIte, one_mul]
  · intro l _ hl
    simp only [sixFromFour, Matrix.of_apply, Fin.lastCases_last, hl, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sixFromFour_mulVec_other (B : Matrix (Fin 5) (Fin 5) S) (e : Fin 7) (uB : Sˣ)
    (v : Fin 4 → S) (m : Fin 3) :
    (sixFromFour B e uB).mulVec v (Fin.castSucc (pivotOther3 e m)) = v (Fin.castSucc m) := by
  change ∑ l : Fin 4, sixFromFour B e uB (Fin.castSucc (pivotOther3 e m)) l * v l = _
  rw [Fin.sum_univ_castSucc]
  simp only [sixFromFour, Matrix.of_apply, Fin.lastCases_castSucc, pivotOther3_ne_fst,
    pivotOther3_ne_snd, ↓reduceIte, Fin.lastCases_last, zero_mul, add_zero]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte, one_mul]
  · intro m' _ hm'
    have hne : pivotOther3 e m' ≠ pivotOther3 e m := fun h ↦ hm' (pivotOther3_injective e h)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ m) h

private theorem sixFromFour_mulVec_pivotFour (B : Matrix (Fin 5) (Fin 5) S) (e : Fin 7) (uB : Sˣ)
    (v : Fin 4 → S) (l : Fin 4) :
    (sixFromFour B e uB).mulVec v (pivotFourIdx e l) = v l := by
  refine Fin.lastCases ?_ (fun m ↦ ?_) l
  · simp only [pivotFourIdx, Fin.snoc_last]; exact sixFromFour_mulVec_last B e uB v
  · simp only [pivotFourIdx, Fin.snoc_castSucc]; exact sixFromFour_mulVec_other B e uB v m

/-- The explicit `6 × 3` matrix expressing all 6 ambient curve generators from the 3 chart equations. -/
def threeEqLiftMatrix (B : Matrix (Fin 5) (Fin 5) S) (c : Fin 5 → S) (G : S)
    (e : Fin 7) (r : Fin 4) (uB uA : Sˣ) : Matrix (Fin 6) (Fin 3) S :=
  sixFromFour B e uB * fourFromThree B c G e r uA

private theorem threeEqLiftMatrix_mulVec_of_ker (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (c : Fin 5 → S) (G : S) (e : Fin 7) (r : Fin 4) (uB uA : Sˣ)
    (huB : (uB : S) = B (B7Pairs e).1 (B7Pairs e).2)
    (huA : (uA : S) = pivotCurveCoefficients B c G (B7Pairs e).1 (B7Pairs e).2 (pivotFourIdx e r))
    (w : Fin 6 → S)
    (hBw : ∀ i : Fin 5, ∑ k : Fin 5, B i k * w (Fin.castSucc k) = 0)
    (hcw : (∑ k : Fin 5, c k * w (Fin.castSucc k)) + G * w (Fin.last 5) = 0) :
    (threeEqLiftMatrix B c G e r uB uA).mulVec (fun m ↦ w (threeEqIdx e r m)) = w := by
  let a := pivotCurveCoefficients B c G (B7Pairs e).1 (B7Pairs e).2
  have h4 : (fourFromThree B c G e r uA).mulVec (fun m ↦ w (threeEqIdx e r m)) =
      fun l ↦ w (pivotFourIdx e l) := by
    have hsum4 : ∑ l : Fin 4, a (pivotFourIdx e l) * w (pivotFourIdx e l) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [pivotFourIdx, Fin.snoc_castSucc, Fin.snoc_last, a, pivotCurveCoefficients]
      have hpf : ∑ m : Fin 3,
          pivotCoefficient B c (B7Pairs e).1 (B7Pairs e).2 (pivotOther3 e m) *
            w (Fin.castSucc (pivotOther3 e m)) =
          ∑ k : Fin 5, pivotCoefficient B c (B7Pairs e).1 (B7Pairs e).2 k *
            w (Fin.castSucc k) := by
        rw [sum_fin5_pivot e (fun k ↦
          pivotCoefficient B c (B7Pairs e).1 (B7Pairs e).2 k * w (Fin.castSucc k)),
          pivotCoefficient_left B hd hs c, pivotCoefficient_right B hd c, zero_mul, zero_mul,
          zero_add, zero_add]
      rw [hpf]
      have hexp : (∑ k : Fin 5, pivotCoefficient B c (B7Pairs e).1 (B7Pairs e).2 k *
          w (Fin.castSucc k)) =
          B (B7Pairs e).1 (B7Pairs e).2 * (∑ k : Fin 5, c k * w (Fin.castSucc k)) := by
        simp only [pivotCoefficient, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hBw, mul_zero, add_zero, sub_zero]
      rw [hexp, mul_assoc, ← mul_add, hcw, mul_zero]
    funext l
    refine Fin.succAboveCases r ?_ (fun m ↦ fourFromThree_mulVec_succAbove B c G e r uA _ m) l
    change ∑ m : Fin 3, fourFromThree B c G e r uA r m * w (threeEqIdx e r m) = _
    simp only [fourFromThree, Matrix.of_apply, Fin.insertNth_apply_same]
    rw [Fin.sum_univ_succAbove _ r] at hsum4
    have heq : a (pivotFourIdx e r) * w (pivotFourIdx e r) =
        -(∑ m : Fin 3, a (threeEqIdx e r m) * w (threeEqIdx e r m)) :=
      eq_neg_of_add_eq_zero_left hsum4
    calc
      ∑ m : Fin 3, -(↑(uA⁻¹) : S) * a (threeEqIdx e r m) * w (threeEqIdx e r m)
          = (↑(uA⁻¹) : S) * (-(∑ m : Fin 3, a (threeEqIdx e r m) * w (threeEqIdx e r m))) := by
            rw [← Finset.sum_neg_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (↑(uA⁻¹) : S) * (a (pivotFourIdx e r) * w (pivotFourIdx e r)) := by rw [← heq]
      _ = w (pivotFourIdx e r) := by
            rw [show a (pivotFourIdx e r) = (uA : S) from huA.symm, ← mul_assoc,
              Units.inv_mul, one_mul]
  unfold threeEqLiftMatrix
  rw [← Matrix.mulVec_mulVec, h4]
  funext k
  refine Fin.lastCases (by simpa only [pivotFourIdx, Fin.snoc_last] using
    sixFromFour_mulVec_last B e uB (fun l ↦ w (pivotFourIdx e l))) (fun p ↦ ?_) k
  by_cases hp1 : p = (B7Pairs e).1
  · subst hp1
    change ∑ l : Fin 4, sixFromFour B e uB (Fin.castSucc (B7Pairs e).1) l * w (pivotFourIdx e l) = _
    rw [Fin.sum_univ_castSucc]
    simp only [sixFromFour, Matrix.of_apply, Fin.lastCases_castSucc, ↓reduceIte,
      Fin.lastCases_last, zero_mul, add_zero, pivotFourIdx, Fin.snoc_castSucc]
    have hsyz := hBw (B7Pairs e).2
    rw [sum_fin5_pivot e, hd, zero_mul, add_zero, hs (B7Pairs e).1 (B7Pairs e).2] at hsyz
    have heq : B (B7Pairs e).1 (B7Pairs e).2 * w (Fin.castSucc (B7Pairs e).1) =
        ∑ m : Fin 3, B (B7Pairs e).2 (pivotOther3 e m) *
          w (Fin.castSucc (pivotOther3 e m)) := by
      have h1 : -(B (B7Pairs e).1 (B7Pairs e).2 * w (Fin.castSucc (B7Pairs e).1)) +
          ∑ m : Fin 3, B (B7Pairs e).2 (pivotOther3 e m) *
            w (Fin.castSucc (pivotOther3 e m)) = 0 := by
        simpa only [neg_mul] using hsyz
      exact neg_injective (eq_neg_of_add_eq_zero_left h1)
    calc
      ∑ m : Fin 3, (↑(uB⁻¹) : S) * B (B7Pairs e).2 (pivotOther3 e m) *
            w (Fin.castSucc (pivotOther3 e m))
          = (↑(uB⁻¹) : S) * ∑ m : Fin 3, B (B7Pairs e).2 (pivotOther3 e m) *
              w (Fin.castSucc (pivotOther3 e m)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (↑(uB⁻¹) : S) * (B (B7Pairs e).1 (B7Pairs e).2 * w (Fin.castSucc (B7Pairs e).1)) := by
            rw [heq]
      _ = w (Fin.castSucc (B7Pairs e).1) := by rw [← huB, ← mul_assoc, Units.inv_mul, one_mul]
  · by_cases hp2 : p = (B7Pairs e).2
    · subst hp2
      change ∑ l : Fin 4, sixFromFour B e uB (Fin.castSucc (B7Pairs e).2) l * w (pivotFourIdx e l) = _
      rw [Fin.sum_univ_castSucc]
      simp only [sixFromFour, Matrix.of_apply, Fin.lastCases_castSucc, hp1, ↓reduceIte,
        Fin.lastCases_last, zero_mul, add_zero, pivotFourIdx, Fin.snoc_castSucc]
      have hsyz := hBw (B7Pairs e).1
      rw [sum_fin5_pivot e, hd, zero_mul, zero_add] at hsyz
      have heq : B (B7Pairs e).1 (B7Pairs e).2 * w (Fin.castSucc (B7Pairs e).2) =
          -(∑ m : Fin 3, B (B7Pairs e).1 (pivotOther3 e m) *
            w (Fin.castSucc (pivotOther3 e m))) :=
        eq_neg_of_add_eq_zero_left hsyz
      calc
        ∑ m : Fin 3, -(↑(uB⁻¹) : S) * B (B7Pairs e).1 (pivotOther3 e m) *
              w (Fin.castSucc (pivotOther3 e m))
            = (↑(uB⁻¹) : S) * (-(∑ m : Fin 3, B (B7Pairs e).1 (pivotOther3 e m) *
                w (Fin.castSucc (pivotOther3 e m)))) := by
              rw [← Finset.sum_neg_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = (↑(uB⁻¹) : S) * (B (B7Pairs e).1 (B7Pairs e).2 * w (Fin.castSucc (B7Pairs e).2)) := by
              rw [← heq]
        _ = w (Fin.castSucc (B7Pairs e).2) := by rw [← huB, ← mul_assoc, Units.inv_mul, one_mul]
    · obtain ⟨m₀, rfl⟩ := pivotOther3_complete e p hp1 hp2
      simpa only [pivotFourIdx, Fin.snoc_castSucc] using
        sixFromFour_mulVec_other B e uB (fun l ↦ w (pivotFourIdx e l)) m₀

theorem threeEqLiftMatrix_mulVec (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (c : Fin 5 → S) (G q : S) (hrel : (∑ k, c k * pf5 B k) + G * q = 0)
    (e : Fin 7) (r : Fin 4) (uB uA : Sˣ)
    (huB : (uB : S) = B (B7Pairs e).1 (B7Pairs e).2)
    (huA : (uA : S) = pivotCurveCoefficients B c G (B7Pairs e).1 (B7Pairs e).2 (pivotFourIdx e r)) :
    (threeEqLiftMatrix B c G e r uB uA).mulVec (threeEqGenerators B q e r) =
      curveGenerators B q :=
  threeEqLiftMatrix_mulVec_of_ker B hd hs c G e r uB uA huB huA (curveGenerators B q)
    (fun i ↦ by simpa only [curveGenerators, Fin.snoc_castSucc] using pf5_syzygy B hd hs i)
    (by simpa only [curveGenerators, Fin.snoc_castSucc, Fin.snoc_last] using hrel)

/-- Explicit `3 × 3` transition matrix expressing chart `(e₁, r₁)` equations in terms of chart
`(e₂, r₂)` equations. -/
def threeEqTransitionMatrix (B : Matrix (Fin 5) (Fin 5) S) (c : Fin 5 → S) (G : S)
    (e₁ : Fin 7) (r₁ : Fin 4) (e₂ : Fin 7) (r₂ : Fin 4) (uB₂ uA₂ : Sˣ) :
    Matrix (Fin 3) (Fin 3) S :=
  Matrix.of fun m n ↦ threeEqLiftMatrix B c G e₂ r₂ uB₂ uA₂ (threeEqIdx e₁ r₁ m) n

theorem threeEqTransitionMatrix_mulVec (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (c : Fin 5 → S) (G q : S) (hrel : (∑ k, c k * pf5 B k) + G * q = 0)
    (e₁ : Fin 7) (r₁ : Fin 4) (e₂ : Fin 7) (r₂ : Fin 4) (uB₂ uA₂ : Sˣ)
    (huB₂ : (uB₂ : S) = B (B7Pairs e₂).1 (B7Pairs e₂).2)
    (huA₂ : (uA₂ : S) =
      pivotCurveCoefficients B c G (B7Pairs e₂).1 (B7Pairs e₂).2 (pivotFourIdx e₂ r₂)) :
    (threeEqTransitionMatrix B c G e₁ r₁ e₂ r₂ uB₂ uA₂).mulVec (threeEqGenerators B q e₂ r₂) =
      threeEqGenerators B q e₁ r₁ := by
  funext m
  have h := congrFun (threeEqLiftMatrix_mulVec B hd hs c G q hrel e₂ r₂ uB₂ uA₂ huB₂ huA₂)
    (threeEqIdx e₁ r₁ m)
  exact h

/-- Abstract rank-2 kernel characterization: over any ring `R` where all `4 × 4` Pfaffians of `B`
vanish, `threeEqTransitionMatrix e₂ r₂ e₁ r₁ * threeEqTransitionMatrix e₁ r₁ e₂ r₂ = 1`! -/
private theorem threeEqTransitionMatrix_mul_eq_one_of_pf4_zero
    {R : Type*} [CommRing R] (B : Matrix (Fin 5) (Fin 5) R)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (hpf4 : ∀ a b c d : Fin 5, pf4 B a b c d = 0)
    (c : Fin 5 → R) (G : R)
    (e₁ : Fin 7) (r₁ : Fin 4) (uB₁ uA₁ : Rˣ)
    (huB₁ : (uB₁ : R) = B (B7Pairs e₁).1 (B7Pairs e₁).2)
    (huA₁ : (uA₁ : R) =
      pivotCurveCoefficients B c G (B7Pairs e₁).1 (B7Pairs e₁).2 (pivotFourIdx e₁ r₁))
    (e₂ : Fin 7) (r₂ : Fin 4) (uB₂ uA₂ : Rˣ)
    (huB₂ : (uB₂ : R) = B (B7Pairs e₂).1 (B7Pairs e₂).2)
    (huA₂ : (uA₂ : R) =
      pivotCurveCoefficients B c G (B7Pairs e₂).1 (B7Pairs e₂).2 (pivotFourIdx e₂ r₂)) :
    threeEqTransitionMatrix B c G e₂ r₂ e₁ r₁ uB₁ uA₁ *
      threeEqTransitionMatrix B c G e₁ r₁ e₂ r₂ uB₂ uA₂ = 1 := by
  let inKer (w : Fin 6 → R) : Prop :=
    (∀ i : Fin 5, ∑ k : Fin 5, B i k * w (Fin.castSucc k) = 0) ∧
    (∑ k : Fin 5, c k * w (Fin.castSucc k)) + G * w (Fin.last 5) = 0
  have hlift_inKer : ∀ (e : Fin 7) (r : Fin 4) (uB uA : Rˣ),
      (uB : R) = B (B7Pairs e).1 (B7Pairs e).2 →
      (uA : R) = pivotCurveCoefficients B c G (B7Pairs e).1 (B7Pairs e).2 (pivotFourIdx e r) →
      ∀ (x : Fin 3 → R), inKer ((threeEqLiftMatrix B c G e r uB uA).mulVec x) := by
    intro e r uB uA huB huA x
    let v : Fin 4 → R := (fourFromThree B c G e r uA).mulVec x
    let w : Fin 6 → R := (sixFromFour B e uB).mulVec v
    have hw_eq : (threeEqLiftMatrix B c G e r uB uA).mulVec x = w := by
      unfold threeEqLiftMatrix; rw [← Matrix.mulVec_mulVec]
    rw [hw_eq]
    have hw_other : ∀ m : Fin 3, w (Fin.castSucc (pivotOther3 e m)) = v (Fin.castSucc m) :=
      sixFromFour_mulVec_other B e uB v
    have hw_last : w (Fin.last 5) = v (Fin.last 3) :=
      sixFromFour_mulVec_last B e uB v
    have hw_fst : w (Fin.castSucc (B7Pairs e).1) =
        ∑ m : Fin 3, (↑(uB⁻¹) : R) * B (B7Pairs e).2 (pivotOther3 e m) * v (Fin.castSucc m) := by
      change ∑ l : Fin 4, sixFromFour B e uB (Fin.castSucc (B7Pairs e).1) l * v l = _
      rw [Fin.sum_univ_castSucc]
      simp only [sixFromFour, Matrix.of_apply, Fin.lastCases_castSucc, ↓reduceIte,
        Fin.lastCases_last, zero_mul, add_zero]
    have hw_snd : w (Fin.castSucc (B7Pairs e).2) =
        ∑ m : Fin 3, -(↑(uB⁻¹) : R) * B (B7Pairs e).1 (pivotOther3 e m) * v (Fin.castSucc m) := by
      change ∑ l : Fin 4, sixFromFour B e uB (Fin.castSucc (B7Pairs e).2) l * v l = _
      rw [Fin.sum_univ_castSucc]
      simp only [sixFromFour, Matrix.of_apply, Fin.lastCases_castSucc, (B7Pairs_ne e).symm,
        ↓reduceIte, Fin.lastCases_last, zero_mul, add_zero]
    have hBi : ∑ k : Fin 5, B (B7Pairs e).1 k * w (Fin.castSucc k) = 0 := by
      rw [sum_fin5_pivot e, hd, zero_mul, zero_add, hw_snd]
      simp_rw [hw_other]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hmul : B (B7Pairs e).1 (B7Pairs e).2 * (↑(uB⁻¹) : R) = 1 := by
        rw [← huB, Units.mul_inv]
      calc
        B (B7Pairs e).1 (B7Pairs e).2 *
            (-(↑(uB⁻¹) : R) * B (B7Pairs e).1 (pivotOther3 e m) * v (Fin.castSucc m)) +
            B (B7Pairs e).1 (pivotOther3 e m) * v (Fin.castSucc m)
            = -(B (B7Pairs e).1 (B7Pairs e).2 * (↑(uB⁻¹) : R)) *
                (B (B7Pairs e).1 (pivotOther3 e m) * v (Fin.castSucc m)) +
                B (B7Pairs e).1 (pivotOther3 e m) * v (Fin.castSucc m) := by ring
        _ = 0 := by rw [hmul]; ring
    have hBj : ∑ k : Fin 5, B (B7Pairs e).2 k * w (Fin.castSucc k) = 0 := by
      rw [sum_fin5_pivot e, hd, zero_mul, add_zero, hw_fst]
      simp_rw [hw_other]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hmul : B (B7Pairs e).2 (B7Pairs e).1 * (↑(uB⁻¹) : R) = -1 := by
        rw [hs (B7Pairs e).1 (B7Pairs e).2, neg_mul, ← huB, Units.mul_inv]
      calc
        B (B7Pairs e).2 (B7Pairs e).1 *
            ((↑(uB⁻¹) : R) * B (B7Pairs e).2 (pivotOther3 e m) * v (Fin.castSucc m)) +
            B (B7Pairs e).2 (pivotOther3 e m) * v (Fin.castSucc m)
            = (B (B7Pairs e).2 (B7Pairs e).1 * (↑(uB⁻¹) : R)) *
                (B (B7Pairs e).2 (pivotOther3 e m) * v (Fin.castSucc m)) +
                B (B7Pairs e).2 (pivotOther3 e m) * v (Fin.castSucc m) := by ring
        _ = 0 := by rw [hmul]; ring
    have hBall : ∀ t : Fin 5, ∑ k : Fin 5, B t k * w (Fin.castSucc k) = 0 := by
      intro t
      have hmul0 : (uB : R) * ∑ k : Fin 5, B t k * w (Fin.castSucc k) = 0 := by
        rw [huB, Finset.mul_sum]
        have hterm : ∀ k : Fin 5,
            B (B7Pairs e).1 (B7Pairs e).2 * (B t k * w (Fin.castSucc k)) =
              B (B7Pairs e).1 t * (B (B7Pairs e).2 k * w (Fin.castSucc k)) -
              B (B7Pairs e).2 t * (B (B7Pairs e).1 k * w (Fin.castSucc k)) := fun k ↦ by
          have hp := hpf4 (B7Pairs e).1 (B7Pairs e).2 t k
          unfold pf4 at hp
          have h1 : B (B7Pairs e).1 (B7Pairs e).2 * B t k =
              B (B7Pairs e).1 t * B (B7Pairs e).2 k - B (B7Pairs e).1 k * B (B7Pairs e).2 t :=
            sub_eq_zero.mp (by rw [sub_sub_eq_add_sub, add_sub_right_comm]; exact hp)
          rw [← mul_assoc, h1, sub_mul, mul_assoc, mul_assoc, mul_left_comm (B (B7Pairs e).1 k)]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hBj, hBi,
          mul_zero, mul_zero, sub_self]
      have hinv := congrArg (fun z ↦ (↑(uB⁻¹) : R) * z) hmul0
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hinv
    refine ⟨hBall, ?_⟩
    have hmulc : (uB : R) *
        ((∑ k : Fin 5, c k * w (Fin.castSucc k)) + G * w (Fin.last 5)) = 0 := by
      rw [huB]
      have hexp : B (B7Pairs e).1 (B7Pairs e).2 * (∑ k : Fin 5, c k * w (Fin.castSucc k)) =
          ∑ k : Fin 5, pivotCoefficient B c (B7Pairs e).1 (B7Pairs e).2 k * w (Fin.castSucc k) := by
        simp only [pivotCoefficient, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hBi, hBj, mul_zero, add_zero, sub_zero]
      rw [mul_add, hexp, sum_fin5_pivot e, pivotCoefficient_left B hd hs c,
        pivotCoefficient_right B hd c, zero_mul, zero_mul, zero_add, zero_add]
      simp_rw [hw_other]
      rw [hw_last, ← mul_assoc]
      let a := pivotCurveCoefficients B c G (B7Pairs e).1 (B7Pairs e).2
      have hsum4 : ∑ l : Fin 4, a (pivotFourIdx e l) * v l = 0 := by
        rw [Fin.sum_univ_succAbove _ r]
        have hv_r : v r = ∑ m : Fin 3, -(↑(uA⁻¹) : R) * a (threeEqIdx e r m) * x m := by
          change ∑ m : Fin 3, fourFromThree B c G e r uA r m * x m = _
          simp only [fourFromThree, Matrix.of_apply, Fin.insertNth_apply_same, a]
        have hv_s : ∀ m : Fin 3, v (r.succAbove m) = x m :=
          fourFromThree_mulVec_succAbove B c G e r uA x
        simp_rw [hv_s]
        rw [hv_r, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hmulA : a (pivotFourIdx e r) * (↑(uA⁻¹) : R) = 1 := by
          rw [show a (pivotFourIdx e r) = (uA : R) from huA.symm, Units.mul_inv]
        calc
          a (pivotFourIdx e r) * (-(↑(uA⁻¹) : R) * a (threeEqIdx e r m) * x m) +
              a (pivotFourIdx e (r.succAbove m)) * x m
              = -(a (pivotFourIdx e r) * (↑(uA⁻¹) : R)) * (a (threeEqIdx e r m) * x m) +
                  a (threeEqIdx e r m) * x m := by unfold threeEqIdx; ring
          _ = 0 := by rw [hmulA]; ring
      rw [Fin.sum_univ_castSucc] at hsum4
      simpa only [a, pivotFourIdx, Fin.snoc_castSucc, Fin.snoc_last, pivotCurveCoefficients]
        using hsum4
    have hinv := congrArg (fun z ↦ (↑(uB⁻¹) : R) * z) hmulc
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hinv
  ext m n
  let en : Fin 3 → R := Pi.single n 1
  let w : Fin 6 → R := (threeEqLiftMatrix B c G e₂ r₂ uB₂ uA₂).mulVec en
  have hw_ker : inKer w := hlift_inKer e₂ r₂ uB₂ uA₂ huB₂ huA₂ en
  have hw_rec := threeEqLiftMatrix_mulVec_of_ker B hd hs c G e₁ r₁ uB₁ uA₁ huB₁ huA₁ w hw_ker.1 hw_ker.2
  have hcol : (threeEqTransitionMatrix B c G e₁ r₁ e₂ r₂ uB₂ uA₂).mulVec en =
      fun k ↦ w (threeEqIdx e₁ r₁ k) := rfl
  have hlhs : (threeEqTransitionMatrix B c G e₂ r₂ e₁ r₁ uB₁ uA₁ *
      threeEqTransitionMatrix B c G e₁ r₁ e₂ r₂ uB₂ uA₂) m n =
      ((threeEqTransitionMatrix B c G e₂ r₂ e₁ r₁ uB₁ uA₁).mulVec
        ((threeEqTransitionMatrix B c G e₁ r₁ e₂ r₂ uB₂ uA₂).mulVec en)) m := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  rw [hlhs, hcol]
  have hstep : ((threeEqTransitionMatrix B c G e₂ r₂ e₁ r₁ uB₁ uA₁).mulVec
      (fun k ↦ w (threeEqIdx e₁ r₁ k))) m = w (threeEqIdx e₂ r₂ m) :=
    congrFun hw_rec (threeEqIdx e₂ r₂ m)
  rw [hstep]
  have h6 : w (threeEqIdx e₂ r₂ m) = en m := by
    change ((sixFromFour B e₂ uB₂ * fourFromThree B c G e₂ r₂ uA₂).mulVec en)
      (pivotFourIdx e₂ (r₂.succAbove m)) = en m
    rw [← Matrix.mulVec_mulVec, sixFromFour_mulVec_pivotFour, fourFromThree_mulVec_succAbove]
  rw [h6]
  by_cases hmn : m = n
  · subst hmn; simp only [en, Pi.single_eq_same, Matrix.one_apply_eq]
  · simp only [en, Pi.single_eq_of_ne hmn, Matrix.one_apply_ne hmn]

/-- **Universal `GL_3` invertibility mod `I_C`:** for ANY two 3-equation charts `(e₁, r₁)` and
`(e₂, r₂)`, the determinant of `threeEqTransitionMatrix` is a unit modulo the 3 chart generators
`threeEqGenerators B q e₂ r₂` (in fact `M_{2,1} * M_{1,2} ≡ I_3 mod surfaceIdeal B`)! -/
theorem threeEqTransitionMatrix_det_unit_mod_generators (B : Matrix (Fin 5) (Fin 5) S)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (c : Fin 5 → S) (G q : S) (hrel : (∑ k, c k * pf5 B k) + G * q = 0)
    (e₁ : Fin 7) (r₁ : Fin 4) (uB₁ uA₁ : Sˣ)
    (huB₁ : (uB₁ : S) = B (B7Pairs e₁).1 (B7Pairs e₁).2)
    (huA₁ : (uA₁ : S) =
      pivotCurveCoefficients B c G (B7Pairs e₁).1 (B7Pairs e₁).2 (pivotFourIdx e₁ r₁))
    (e₂ : Fin 7) (r₂ : Fin 4) (uB₂ uA₂ : Sˣ)
    (huB₂ : (uB₂ : S) = B (B7Pairs e₂).1 (B7Pairs e₂).2)
    (huA₂ : (uA₂ : S) =
      pivotCurveCoefficients B c G (B7Pairs e₂).1 (B7Pairs e₂).2 (pivotFourIdx e₂ r₂)) :
    Ideal.span (Set.range (threeEqGenerators B q e₂ r₂) ∪
      {(threeEqTransitionMatrix B c G e₁ r₁ e₂ r₂ uB₂ uA₂).det}) = ⊤ := by
  let R₀ := QuotRingWrapper (surfaceIdeal B)
  let π : S →+* R₀ := (quotWrapperMk (K := ℤ) (surfaceIdeal B)).toRingHom
  have hπ_zero : ∀ x, π x = 0 ↔ x ∈ surfaceIdeal B := quotWrapperMk_eq_zero_iff (surfaceIdeal B)
  have hhd' : ∀ i, (B.map π) i i = 0 := fun i ↦ by
    simp only [Matrix.map_apply, hd i, map_zero]
  have hhs' : ∀ i j, (B.map π) j i = -(B.map π) i j := fun i j ↦ by
    simp only [Matrix.map_apply, hs i j, map_neg]
  have hpf4' : ∀ a b d₁ d₂ : Fin 5, pf4 (B.map π) a b d₁ d₂ = 0 := fun a b d₁ d₂ ↦ by
    have hmap : pf4 (B.map π) a b d₁ d₂ = π (pf4 B a b d₁ d₂) := by
      simp only [pf4, Matrix.map_apply, map_add, map_sub, map_mul]
    rw [hmap, hπ_zero]
    exact pf4_mem_surfaceIdeal B hd hs a b d₁ d₂
  let uB₁' := Units.map π.toMonoidHom uB₁
  let uA₁' := Units.map π.toMonoidHom uA₁
  let uB₂' := Units.map π.toMonoidHom uB₂
  let uA₂' := Units.map π.toMonoidHom uA₂
  have hpc_map : ∀ (e : Fin 7) (k : Fin 6),
      π (pivotCurveCoefficients B c G (B7Pairs e).1 (B7Pairs e).2 k) =
        pivotCurveCoefficients (B.map π) (π ∘ c) (π G) (B7Pairs e).1 (B7Pairs e).2 k := by
    intro e k
    refine Fin.lastCases ?_ (fun p ↦ ?_) k
    · simp only [pivotCurveCoefficients, Fin.snoc_last, Matrix.map_apply, map_mul]
    · simp only [pivotCurveCoefficients, Fin.snoc_castSucc, pivotCoefficient, Matrix.map_apply,
        Function.comp_apply, map_sub, map_add, map_mul]
  have hM_map : ∀ (ea : Fin 7) (ra : Fin 4) (eb : Fin 7) (rb : Fin 4) (uB uA : Sˣ),
      (threeEqTransitionMatrix B c G ea ra eb rb uB uA).map π =
        threeEqTransitionMatrix (B.map π) (π ∘ c) (π G) ea ra eb rb
          (Units.map π.toMonoidHom uB) (Units.map π.toMonoidHom uA) := by
    intro ea ra eb rb uB uA
    have h6 : (sixFromFour B eb uB).map π =
        sixFromFour (B.map π) eb (Units.map π.toMonoidHom uB) := by
      ext k l
      refine Fin.lastCases ?_ (fun p ↦ ?_) k
      · simp only [Matrix.map_apply, sixFromFour, Matrix.of_apply, Fin.lastCases_last]
        split_ifs <;> first | exact π.map_one | exact π.map_zero
      · simp only [Matrix.map_apply, sixFromFour, Matrix.of_apply, Fin.lastCases_castSucc]
        split_ifs
        · refine Fin.lastCases (by simp only [Fin.lastCases_last, π.map_zero]) (fun m ↦ by
            simp only [Fin.lastCases_castSucc, π.map_mul, Units.coe_map_inv]; rfl) l
        · refine Fin.lastCases (by simp only [Fin.lastCases_last, π.map_zero]) (fun m ↦ by
            simp only [Fin.lastCases_castSucc, π.map_mul, π.map_neg, Units.coe_map_inv]; rfl) l
        · refine Fin.lastCases (by simp only [Fin.lastCases_last, π.map_zero]) (fun m ↦ by
            simp only [Fin.lastCases_castSucc]
            split_ifs <;> first | exact π.map_one | exact π.map_zero) l
    have h4 : (fourFromThree B c G eb rb uA).map π =
        fourFromThree (B.map π) (π ∘ c) (π G) eb rb (Units.map π.toMonoidHom uA) := by
      ext l n
      refine Fin.succAboveCases rb ?_ (fun m ↦ ?_) l
      · simp only [Matrix.map_apply, fourFromThree, Matrix.of_apply, Fin.insertNth_apply_same,
          π.map_mul, π.map_neg, Units.coe_map_inv, hpc_map]
        rfl
      · simp only [Matrix.map_apply, fourFromThree, Matrix.of_apply, Fin.insertNth_apply_succAbove]
        split_ifs <;> first | exact π.map_one | exact π.map_zero
    ext m n
    have hlift : (threeEqLiftMatrix B c G eb rb uB uA).map π =
        threeEqLiftMatrix (B.map π) (π ∘ c) (π G) eb rb
          (Units.map π.toMonoidHom uB) (Units.map π.toMonoidHom uA) := by
      unfold threeEqLiftMatrix
      rw [Matrix.map_mul, h6, h4]
    exact congrFun (congrFun hlift (threeEqIdx ea ra m)) n
  have hprod := threeEqTransitionMatrix_mul_eq_one_of_pf4_zero (B.map π) hhd' hhs' hpf4'
    (π ∘ c) (π G) e₁ r₁ uB₁' uA₁'
    (by change π (uB₁ : S) = _; rw [huB₁]; rfl)
    (by change π (uA₁ : S) = _; rw [huA₁, hpc_map])
    e₂ r₂ uB₂' uA₂'
    (by change π (uB₂ : S) = _; rw [huB₂]; rfl)
    (by change π (uA₂ : S) = _; rw [huA₂, hpc_map])
  let M12 := threeEqTransitionMatrix B c G e₁ r₁ e₂ r₂ uB₂ uA₂
  let M21 := threeEqTransitionMatrix B c G e₂ r₂ e₁ r₁ uB₁ uA₁
  have hdet1 : π (M21.det * M12.det) = 1 := by
    rw [map_mul, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
    simp only [RingHom.mapMatrix_apply]
    rw [hM_map e₂ r₂ e₁ r₁ uB₁ uA₁, hM_map e₁ r₁ e₂ r₂ uB₂ uA₂, hprod, Matrix.det_one]
  have hdiff_mem : 1 - M21.det * M12.det ∈ surfaceIdeal B := by
    rw [← hπ_zero, map_sub, map_one, hdet1, sub_self]
  have hsurf_le : surfaceIdeal B ≤ Ideal.span (Set.range (threeEqGenerators B q e₂ r₂)) := by
    rw [surfaceIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have hgen := congrFun (threeEqLiftMatrix_mulVec B hd hs c G q hrel e₂ r₂ uB₂ uA₂ huB₂ huA₂)
      (Fin.castSucc k)
    simp only [curveGenerators, Fin.snoc_castSucc] at hgen
    rw [← hgen]
    change ∑ n : Fin 3, threeEqLiftMatrix B c G e₂ r₂ uB₂ uA₂ (Fin.castSucc k) n *
      threeEqGenerators B q e₂ r₂ n ∈ Ideal.span (Set.range (threeEqGenerators B q e₂ r₂))
    exact Ideal.sum_mem _ fun n _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self n))
  let J := Ideal.span (Set.range (threeEqGenerators B q e₂ r₂) ∪ {M12.det})
  have h1 : (1 : S) ∈ J := by
    have ha : 1 - M21.det * M12.det ∈ J :=
      Ideal.span_mono Set.subset_union_left (hsurf_le hdiff_mem)
    have hb : M21.det * M12.det ∈ J :=
      Ideal.mul_mem_left J M21.det (Ideal.subset_span (Set.mem_union_right _ rfl))
    have hadd := J.add_mem ha hb
    rwa [sub_add_cancel] at hadd
  exact (Ideal.eq_top_iff_one J).mpr h1

end UniversalThreeEquations

/-! ### Step 5C: 174-Chart Cover of `X_L`, Local 3-Equation Charts, Transition Matrices, and Glued Class -/

/-- Homogeneous chart denominator `X_u * pivotB e * pivotCoeffPoly e r` cutting out the curve
chart `U_{u,e,r} ⊆ X_L`. -/
def chartDenomPoly (u : Fin 6) (e : Fin 7) (r : Fin 4) : MvPolynomial (Fin 6) PfaffianField :=
  X u * (pivotB e * pivotCoeffPoly e r)

/-- Degree of `chartDenomPoly u e r` (`7` for `r < 3`, `9` for `r = 3`). -/
def chartDenomDeg (r : Fin 4) : ℕ :=
  1 + (2 + pivotCoeffDeg r)

theorem chartDenomDeg_pos (r : Fin 4) : 0 < chartDenomDeg r := by
  unfold chartDenomDeg; omega

theorem chartDenomPoly_isHomogeneous (u : Fin 6) (e : Fin 7) (r : Fin 4) :
    (chartDenomPoly u e r).IsHomogeneous (chartDenomDeg r) :=
  (isHomogeneous_X PfaffianField u).mul
    ((familyB_homogeneous genericParameters (B7Pairs e).1 (B7Pairs e).2).mul
      (pivotCoeffPoly_isHomogeneous e r))

/-- Image of `chartDenomPoly u e r` in `HypersurfaceHomogRing`. -/
def chartDenomHom (u : Fin 6) (e : Fin 7) (r : Fin 4) : HypersurfaceHomogRing :=
  hypersurfaceQuot (chartDenomPoly u e r)

theorem chartDenomHom_mem_grading (u : Fin 6) (e : Fin 7) (r : Fin 4) :
    chartDenomHom u e r ∈ hypersurfaceGrading (chartDenomDeg r) :=
  hypersurfaceQuot_mem_grading (chartDenomPoly_isHomogeneous u e r)

private theorem pivot_genericF_identity (e : Fin 7) :
    pivotB e * (C (genericParameters 0) ^ 2 * pfaffianGenericF) =
      ∑ r : Fin 4, pivotCoeffPoly e r * curveGenPoly (pivotFourIdx e r) := by
  have hsec := family_sextic_identity genericParameters
  rw [← generic_incidence_equation] at hsec
  have hrel : C (genericParameters 0) ^ 2 * pfaffianGenericF =
      (∑ k : Fin 5, (-familyM genericParameters (Fin.castSucc k) 5) *
        pf5 (familyB genericParameters) k) +
      (C (genericParameters 0) ^ 2 * qmMap (genericParameters 41) *
        polyR (paramR genericParameters)) * familyQ genericParameters := by
    rw [hsec]
    change -(∑ i : Fin 5, familyM genericParameters (Fin.castSucc i) 5 *
        pf5 (familyB genericParameters) i) +
      C (genericParameters 0) ^ 2 * familyQ genericParameters *
        qmMap (genericParameters 41) * polyR (paramR genericParameters) = _
    rw [← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ (neg_mul _ _).symm) (by ring)
  have hpiv := pivot_equation (familyB genericParameters)
    (familyB_diag genericParameters) (familyB_skew genericParameters)
    (fun k ↦ -familyM genericParameters (Fin.castSucc k) 5)
    (C (genericParameters 0) ^ 2 * qmMap (genericParameters 41) * polyR (paramR genericParameters))
    (familyQ genericParameters) (C (genericParameters 0) ^ 2 * pfaffianGenericF)
    hrel (B7Pairs e).1 (B7Pairs e).2
  rw [Fin.sum_univ_castSucc]
  simp only [pivotCoeffPoly, curveGenPoly, pivotFourIdx, Fin.snoc_castSucc, Fin.snoc_last,
    pivotCurveCoefficients, curveGenerators]
  have hpf : ∑ m : Fin 3,
      pivotCoefficient (familyB genericParameters)
        (fun k ↦ -familyM genericParameters (Fin.castSucc k) 5)
        (B7Pairs e).1 (B7Pairs e).2 (pivotOther3 e m) *
        pf5 (familyB genericParameters) (pivotOther3 e m) =
      ∑ k : Fin 5, pivotCoefficient (familyB genericParameters)
        (fun k ↦ -familyM genericParameters (Fin.castSucc k) 5)
        (B7Pairs e).1 (B7Pairs e).2 k * pf5 (familyB genericParameters) k := by
    rw [sum_fin5_pivot e, pivotCoefficient_left _ (familyB_diag _) (familyB_skew _),
      pivotCoefficient_right _ (familyB_diag _), zero_mul, zero_mul, zero_add, zero_add]
  rw [hpf]
  exact hpiv

/-- Differentiating the pivot-cleared sextic relation shows that on `X_L`, `pivotB e * ∂_v F` lies
in the ideal generated by the 6 curve equations and the 4 pivot coefficients. -/
private theorem pivot_pderiv_mem_ideal (e : Fin 7) (v : Fin 6) :
    hypersurfaceQuot (pivotB e * C (genericParameters 0) ^ 2 * pderiv v pfaffianGenericF) ∈
      Ideal.span (Set.range curveGenHom ∪ Set.range (fun r : Fin 4 ↦ hypersurfaceQuot (pivotCoeffPoly e r))) := by
  let J := Ideal.span (Set.range curveGenHom ∪
    Set.range (fun r : Fin 4 ↦ hypersurfaceQuot (pivotCoeffPoly e r)))
  have hdiff := congrArg (pderiv v) (pivot_genericF_identity e)
  rw [← map_pow C (genericParameters 0) 2, Derivation.leibniz, Derivation.leibniz,
    pderiv_C, smul_zero, add_zero, map_sum] at hdiff
  have hq := congrArg hypersurfaceQuot hdiff
  simp only [smul_eq_mul, map_add, map_mul, hypersurfaceQuot_pfaffianGenericF, mul_zero,
    zero_mul, add_zero, map_sum] at hq
  have hlhs : hypersurfaceQuot (pivotB e * C (genericParameters 0) ^ 2 * pderiv v pfaffianGenericF) =
      hypersurfaceQuot (pivotB e) *
        (hypersurfaceQuot (C (genericParameters 0 ^ 2)) *
          hypersurfaceQuot (pderiv v pfaffianGenericF)) := by
    rw [← map_pow C, mul_assoc, map_mul, map_mul]
  rw [hlhs, hq]
  refine Ideal.sum_mem J fun r _ ↦ ?_
  rw [Derivation.leibniz, map_add]
  simp only [smul_eq_mul, map_mul]
  refine J.add_mem ?_ ?_
  · exact Ideal.mul_mem_right _ J
      (Ideal.subset_span (Set.mem_union_right _ ⟨r, rfl⟩))
  · exact Ideal.mul_mem_right _ J
      (Ideal.subset_span (Set.mem_union_left _ ⟨pivotFourIdx e r, rfl⟩))

/-- Index equivalence for the 174-chart cover of `X_L`: 168 curve charts `(u, e, r)` plus the 6
complement charts `W_k`. -/
def hypersurfaceCoverIndexEquiv : Fin 174 ≃ (Fin 6 × Fin 7 × Fin 4) ⊕ Fin 6 :=
  (finSumFinEquiv (m := 168) (n := 6)).symm.trans
    (Equiv.sumCongr
      ((finProdFinEquiv (m := 6) (n := 28)).symm.trans
        (Equiv.prodCongr (Equiv.refl (Fin 6)) (finProdFinEquiv (m := 7) (n := 4)).symm))
      (Equiv.refl (Fin 6)))

/-- The homogeneous element defining the `i`-th principal affine open of `X_L`. -/
def hypersurfaceCoverElem (i : Fin 174) : HypersurfaceHomogRing :=
  match hypersurfaceCoverIndexEquiv i with
  | Sum.inl ⟨u, e, r⟩ => chartDenomHom u e r
  | Sum.inr k => curveGenHom k

/-- Degree of `hypersurfaceCoverElem i`. -/
def hypersurfaceCoverDeg (i : Fin 174) : ℕ :=
  match hypersurfaceCoverIndexEquiv i with
  | Sum.inl ⟨_, _, r⟩ => chartDenomDeg r
  | Sum.inr k => curveGenDeg k

theorem hypersurfaceCoverDeg_pos (i : Fin 174) : 0 < hypersurfaceCoverDeg i := by
  unfold hypersurfaceCoverDeg
  rcases hypersurfaceCoverIndexEquiv i with ⟨u, e, r⟩ | k
  · exact chartDenomDeg_pos r
  · exact curveGenDeg_pos k

theorem hypersurfaceCoverElem_mem_grading (i : Fin 174) :
    hypersurfaceCoverElem i ∈ hypersurfaceGrading (hypersurfaceCoverDeg i) := by
  unfold hypersurfaceCoverElem hypersurfaceCoverDeg
  rcases hypersurfaceCoverIndexEquiv i with ⟨u, e, r⟩ | k
  · exact chartDenomHom_mem_grading u e r
  · exact curveGenHom_mem_grading k

/-- The 174-chart finite affine cover of the generic sextic hypersurface `X_L` (168 three-equation
curve charts `D_+(X_u · B_e · a_{e,r})` plus the 6 complement charts `D_+(g_k)`). -/
def genericHypersurfaceCurveCover : FinAffineCover genericHypersurfaceScheme where
  m := 174
  open_ i := Proj.basicOpen hypersurfaceGrading (hypersurfaceCoverElem i)
  isAffine i :=
    Proj.isAffineOpen_basicOpen hypersurfaceGrading (hypersurfaceCoverElem i)
      (hypersurfaceCoverElem_mem_grading i) (hypersurfaceCoverDeg_pos i)
  covers := by
    rw [eq_top_iff]
    intro x _
    by_cases hcomp : ∃ k : Fin 6, curveGenHom k ∉ x.asHomogeneousIdeal
    · rcases hcomp with ⟨k, hk⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hypersurfaceCoverIndexEquiv.symm (Sum.inr k), ?_⟩
      change hypersurfaceCoverElem (hypersurfaceCoverIndexEquiv.symm (Sum.inr k)) ∉
        x.asHomogeneousIdeal
      simpa only [hypersurfaceCoverElem, Equiv.apply_symm_apply] using hk
    · push Not at hcomp
      have hu_ex : ∃ u : Fin 6, homogX u ∉ x.asHomogeneousIdeal := by
        by_contra hall
        push Not at hall
        apply x.not_irrelevant_le
        intro y hy
        obtain ⟨p, rfl⟩ := hypersurfaceQuot_surjective y
        have h0 : (hypersurfaceProj 0 (hypersurfaceQuot p) : HypersurfaceHomogRing) = 0 := by
          have hirr := (HomogeneousIdeal.mem_irrelevant_iff hypersurfaceGrading (hypersurfaceQuot p)).mp hy
          have hdec : (DirectSum.decompose hypersurfaceGrading (hypersurfaceQuot p) 0 :
              hypersurfaceGrading 0) = hypersurfaceProj 0 (hypersurfaceQuot p) :=
            hypersurfaceDecompose_apply (hypersurfaceQuot p) 0
          rw [← hdec]
          exact hirr
        have hsub : hypersurfaceQuot p = hypersurfaceQuot (p - homogeneousComponent 0 p) := by
          rw [map_sub, ← hypersurfaceProj_quot 0 p, h0, sub_zero]
        rw [hsub]
        let IX := Ideal.span (Set.range (X : Fin 6 → MvPolynomial (Fin 6) PfaffianField))
        have hmem_X : p - homogeneousComponent 0 p ∈ IX := by
          rw [as_sum (p - homogeneousComponent 0 p)]
          refine Ideal.sum_mem IX fun m hm ↦ ?_
          have hm0 : m ≠ 0 := by
            intro h0m
            subst h0m
            have hdeg0 : (0 : Fin 6 →₀ ℕ).degree = 0 := by simp [Finsupp.degree_eq_weight_one]
            have hcoeff : (p - homogeneousComponent 0 p).coeff 0 = 0 := by
              simp only [MvPolynomial.coeff_sub, coeff_homogeneousComponent,
                hdeg0, ↓reduceIte, sub_self]
            exact MvPolynomial.mem_support_iff.mp hm hcoeff
          have hex : ∃ u : Fin 6, m u ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hm0 (Finsupp.ext hall)
          rcases hex with ⟨u, hu⟩
          have hmon : monomial m ((p - homogeneousComponent 0 p).coeff m) =
              X u * monomial (m - Finsupp.single u 1) ((p - homogeneousComponent 0 p).coeff m) := by
            rw [X, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le]
            rw [Finsupp.single_le_iff]
            omega
          rw [hmon]
          exact Ideal.mul_mem_right _ IX (Ideal.subset_span ⟨u, rfl⟩)
        have hle_X : IX ≤ x.asHomogeneousIdeal.toIdeal.comap hypersurfaceQuot.toRingHom := by
          rw [Ideal.span_le]
          rintro _ ⟨u, rfl⟩
          exact hall u
        exact hle_X hmem_X
      rcases hu_ex with ⟨u, hu⟩
      have he_ex : ∃ e : Fin 7, hypersurfaceQuot (pivotB e) ∉ x.asHomogeneousIdeal := by
        by_contra hall
        push Not at hall
        have hdeg19 : (X u ^ 19 : MvPolynomial (Fin 6) PfaffianField).IsHomogeneous 19 :=
          isHomogeneous_X_pow u 19
        have hmem19 := hom_deg19_mem_genericB7Ideal (X u ^ 19) hdeg19
        have hleB : genericB7Ideal ≤ x.asHomogeneousIdeal.toIdeal.comap hypersurfaceQuot.toRingHom := by
          unfold genericB7Ideal
          rw [Ideal.span_le]
          rintro _ ⟨e, rfl⟩
          exact hall e
        have hpow : homogX u ^ 19 ∈ x.asHomogeneousIdeal.toIdeal := by
          change (hypersurfaceQuot (X u)) ^ 19 ∈ _
          rw [← map_pow]
          exact hleB hmem19
        exact hu (x.isPrime.mem_of_pow_mem 19 hpow)
      rcases he_ex with ⟨e, he⟩
      have hr_ex : ∃ r : Fin 4, hypersurfaceQuot (pivotCoeffPoly e r) ∉ x.asHomogeneousIdeal := by
        by_contra hall
        push Not at hall
        have hJ_le : Ideal.span (Set.range curveGenHom ∪
            Set.range (fun r : Fin 4 ↦ hypersurfaceQuot (pivotCoeffPoly e r))) ≤
            x.asHomogeneousIdeal.toIdeal := by
          rw [Ideal.span_le]
          rintro _ (⟨k, rfl⟩ | ⟨r, rfl⟩)
          · exact hcomp k
          · exact hall r
        have hpd : ∀ v : Fin 6, hypersurfaceQuot (pderiv v pfaffianGenericF) ∈
            x.asHomogeneousIdeal.toIdeal := by
          intro v
          have hm := hJ_le (pivot_pderiv_mem_ideal e v)
          rw [map_mul, map_mul] at hm
          rcases x.isPrime.mem_or_mem hm with hleft | hright
          · exfalso
            rcases x.isPrime.mem_or_mem hleft with hb | hc
            · exact he hb
            · have hcu : IsUnit (hypersurfaceQuot (C (genericParameters 0) ^ 2)) := by
                rw [← map_pow]
                exact (generic_c_isUnit.pow 2).map (hypersurfaceQuot.toRingHom.comp C)
              exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc hcu)
          · exact hright
        have hcov := pfaffianGenericF_jacobian_covers (Finsupp.single u 25)
          (by simp only [Finsupp.degree_single])
        have hle_jac : pfaffianGenericFJacobianIdeal ≤
            x.asHomogeneousIdeal.toIdeal.comap hypersurfaceQuot.toRingHom := by
          unfold pfaffianGenericFJacobianIdeal
          rw [Ideal.span_le]
          rintro _ ⟨v, rfl⟩
          exact hpd v
        have hpow : homogX u ^ 25 ∈ x.asHomogeneousIdeal.toIdeal := by
          change (hypersurfaceQuot (X u)) ^ 25 ∈ _
          have hmon : (X u : MvPolynomial (Fin 6) PfaffianField) ^ 25 =
              monomial (Finsupp.single u 25) 1 := by
            rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [← map_pow, hmon]
          exact hle_jac hcov
        exact hu (x.isPrime.mem_of_pow_mem 25 hpow)
      rcases hr_ex with ⟨r, hr⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr
        ⟨hypersurfaceCoverIndexEquiv.symm (Sum.inl (u, e, r)), ?_⟩
      change hypersurfaceCoverElem (hypersurfaceCoverIndexEquiv.symm (Sum.inl (u, e, r))) ∉
        x.asHomogeneousIdeal
      simp only [hypersurfaceCoverElem, Equiv.apply_symm_apply, chartDenomHom, chartDenomPoly,
        map_mul]
      exact x.isPrime.mul_notMem hu (x.isPrime.mul_notMem he hr)

private def openRestrictHom {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hVU : V ≤ U) :
    Sec (U.ι ≫ sX) ⊤ →+* Sec (V.ι ≫ sX) ⊤ :=
  (secPullback (f := X.homOfLE hVU) (sY := U.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)).toRingHom

/-- Ring homomorphism `Away hypersurfaceGrading f →+* Sec (U.ι ≫ sX) ⊤` for any open `U` equal to
`Proj.basicOpen hypersurfaceGrading f`. -/
private def awayToTopSec (f : HypersurfaceHomogRing) {U : genericHypersurfaceScheme.Opens}
    (hU : U = Proj.basicOpen hypersurfaceGrading f) :
    HomogeneousLocalization.Away hypersurfaceGrading f →+*
      Sec (U.ι ≫ genericHypersurfaceToGenericField) ⊤ :=
  (Proj.awayToSection hypersurfaceGrading f ≫
    genericHypersurfaceScheme.presheaf.map (eqToHom hU).op ≫
    U.topIso.inv).hom

private theorem awayToTopSec_res {f g x : HypersurfaceHomogRing} {m' : ℕ}
    (g_deg : g ∈ hypersurfaceGrading m') (hx : x = f * g)
    {U V : genericHypersurfaceScheme.Opens}
    (hU : U = Proj.basicOpen hypersurfaceGrading f)
    (hV : V = Proj.basicOpen hypersurfaceGrading x)
    (hVU : V ≤ U) :
    (openRestrictHom genericHypersurfaceToGenericField hVU).comp (awayToTopSec f hU) =
      (awayToTopSec x hV).comp (HomogeneousLocalization.awayMap hypersurfaceGrading g_deg hx) := by
  ext a
  change ((Proj.awayToSection hypersurfaceGrading f ≫
      genericHypersurfaceScheme.presheaf.map (eqToHom hU).op ≫
      U.topIso.inv) ≫
      (genericHypersurfaceScheme.homOfLE hVU).appLE ⊤ ⊤ _).hom a =
    (CommRingCat.ofHom (HomogeneousLocalization.awayMap hypersurfaceGrading g_deg hx) ≫
      Proj.awayToSection hypersurfaceGrading x ≫
      genericHypersurfaceScheme.presheaf.map (eqToHom hV).op ≫
      V.topIso.inv).hom a
  congr 1
  rw [← Category.assoc (CommRingCat.ofHom _),
    Proj.awayMap_awayToSection hypersurfaceGrading g_deg hx]
  simp only [Category.assoc]
  congr 1
  simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appLE]
  rfl

private def chartDenomFactor (e : Fin 7) (r : Fin 4) : HypersurfaceHomogRing :=
  hypersurfaceQuot (pivotB e) * hypersurfaceQuot (pivotCoeffPoly e r)

private theorem chartDenomFactor_mem_grading (e : Fin 7) (r : Fin 4) :
    chartDenomFactor e r ∈ hypersurfaceGrading (2 + pivotCoeffDeg r) :=
  SetLike.mul_mem_graded
    (hypersurfaceQuot_mem_grading (show (pivotB e).IsHomogeneous 2 from
      familyB_homogeneous genericParameters (B7Pairs e).1 (B7Pairs e).2))
    (hypersurfaceQuot_mem_grading (pivotCoeffPoly_isHomogeneous e r))

private theorem chartDenomHom_eq_mul_factor (u : Fin 6) (e : Fin 7) (r : Fin 4) :
    chartDenomHom u e r = homogX u * chartDenomFactor e r := by
  simp only [chartDenomHom, chartDenomPoly, chartDenomFactor, homogX, map_mul]

/-- Canonical polynomial ring map `L[X₀,…,X₅] →+* Sec (U.ι ≫ sX) ⊤` on a curve chart `U = U_{u,e,r}`. -/
def curveChartPolyHom (u : Fin 6) (e : Fin 7) (r : Fin 4)
    {U : genericHypersurfaceScheme.Opens}
    (hU : U = Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r)) :
    MvPolynomial (Fin 6) PfaffianField →+*
      Sec (U.ι ≫ genericHypersurfaceToGenericField) ⊤ :=
  (awayToTopSec (chartDenomHom u e r) hU).comp
    ((HomogeneousLocalization.awayMap hypersurfaceGrading
      (chartDenomFactor_mem_grading e r)
      (chartDenomHom_eq_mul_factor u e r)).comp
      (dehomogHom u))

theorem curveChartPolyHom_pfaffianGenericF (u : Fin 6) (e : Fin 7) (r : Fin 4)
    {U : genericHypersurfaceScheme.Opens}
    (hU : U = Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r)) :
    curveChartPolyHom u e r hU pfaffianGenericF = 0 := by
  simp only [curveChartPolyHom, RingHom.comp_apply, dehomogHom_pfaffianGenericF, map_zero]

private theorem awayMap_dehomog_isUnit_of_dvd {u : Fin 6} {f g h : HypersurfaceHomogRing}
    {df dg dh dp : ℕ} {p : MvPolynomial (Fin 6) PfaffianField}
    (hf : f ∈ hypersurfaceGrading df) (hg : g ∈ hypersurfaceGrading dg)
    (hh : h ∈ hypersurfaceGrading dh) (hp : p.IsHomogeneous dp)
    (hfg : f = homogX u * g) (hdiv : g = hypersurfaceQuot p * h)
    (hdf : df = 1 + dg) (hdg : dg = dp + dh) :
    IsUnit (HomogeneousLocalization.awayMap hypersurfaceGrading hg hfg (dehomogHom u p)) := by
  have hmem_inv : homogX u ^ (dp + 1) * h ∈ hypersurfaceGrading (1 • df) := by
    have h1 : homogX u ^ (dp + 1) ∈ hypersurfaceGrading (dp + 1) := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (dp + 1) (homogX_mem u)
    have h2 : homogX u ^ (dp + 1) * h ∈ hypersurfaceGrading ((dp + 1) + dh) :=
      SetLike.mul_mem_graded h1 hh
    have hdeg : (dp + 1) + dh = 1 • df := by simp only [one_smul]; omega
    exact hdeg ▸ h2
  let invElem : HomogeneousLocalization.Away hypersurfaceGrading f :=
    HomogeneousLocalization.Away.mk hypersurfaceGrading hf 1 (homogX u ^ (dp + 1) * h) hmem_inv
  refine isUnit_iff_exists_inv.mpr ⟨invElem, ?_⟩
  rw [dehomogHom_of_isHomogeneous u hp, HomogeneousLocalization.awayMap_mk]
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]
  change (hypersurfaceQuot p * g ^ dp) * (homogX u ^ (dp + 1) * h) = f ^ dp * f
  rw [hfg, hdiv, pow_succ, mul_pow]
  ring

theorem curveChartPolyHom_pivotB_isUnit (u : Fin 6) (e : Fin 7) (r : Fin 4)
    {U : genericHypersurfaceScheme.Opens}
    (hU : U = Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r)) :
    IsUnit (curveChartPolyHom u e r hU (pivotB e)) := by
  unfold curveChartPolyHom
  rw [RingHom.comp_apply, RingHom.comp_apply]
  refine (awayMap_dehomog_isUnit_of_dvd
    (chartDenomHom_mem_grading u e r)
    (chartDenomFactor_mem_grading e r)
    (hypersurfaceQuot_mem_grading (pivotCoeffPoly_isHomogeneous e r))
    (show (pivotB e).IsHomogeneous 2 from
      familyB_homogeneous genericParameters (B7Pairs e).1 (B7Pairs e).2)
    (chartDenomHom_eq_mul_factor u e r)
    rfl rfl rfl).map _

theorem curveChartPolyHom_pivotCoeff_isUnit (u : Fin 6) (e : Fin 7) (r : Fin 4)
    {U : genericHypersurfaceScheme.Opens}
    (hU : U = Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r)) :
    IsUnit (curveChartPolyHom u e r hU (pivotCoeffPoly e r)) := by
  unfold curveChartPolyHom
  rw [RingHom.comp_apply, RingHom.comp_apply]
  refine (awayMap_dehomog_isUnit_of_dvd
    (chartDenomHom_mem_grading u e r)
    (chartDenomFactor_mem_grading e r)
    (hypersurfaceQuot_mem_grading (show (pivotB e).IsHomogeneous 2 from
      familyB_homogeneous genericParameters (B7Pairs e).1 (B7Pairs e).2))
    (pivotCoeffPoly_isHomogeneous e r)
    (chartDenomHom_eq_mul_factor u e r)
    (mul_comm _ _) rfl (add_comm _ _)).map _

private theorem map_eqToHom_refl_comp {X : Scheme.{0}} {U : X.Opens} {R : CommRingCat.{0}}
    (g : R ⟶ X.presheaf.obj (Opposite.op U)) :
    g ≫ X.presheaf.map (eqToHom (rfl : U = U)).op ≫ U.topIso.inv = g ≫ U.topIso.inv := by
  rw [eqToHom_refl, op_id, X.presheaf.map_id, Category.id_comp]

private theorem proj_basicOpen_awayToSection
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedRing 𝒜]
    {f : A} {df : ℕ} (hf : f ∈ 𝒜 df) (hdf : 0 < df)
    (a : HomogeneousLocalization.Away 𝒜 f) :
    (Proj.basicOpen 𝒜 f).toScheme.basicOpen
      ((Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv) a) =
      (Proj.basicOpenIsoSpec 𝒜 f hf hdf).hom ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
  let iso := Proj.basicOpenIsoSpec 𝒜 f hf hdf
  let R_f := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)
  have hsec : iso.hom.appTop ((Scheme.ΓSpecIso R_f).inv a) =
      (Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv) a := by
    have happ : iso.hom.appTop =
        (Scheme.ΓSpecIso R_f).hom ≫ Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv :=
      Proj.basicOpenToSpec_app_top 𝒜 f
    rw [happ]
    change (Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv)
      (((Scheme.ΓSpecIso R_f).inv ≫ (Scheme.ΓSpecIso R_f).hom) a) = _
    rw [Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [← hsec, ← Scheme.preimage_basicOpen_top]
  exact congrArg (fun V ↦ iso.hom ⁻¹ᵁ V) (basicOpen_eq_of_affine (R := R_f) a)

private theorem awayToTopSec_rfl_secToΓ {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens} {R : CommRingCat.{0}}
    (g : R ⟶ X.presheaf.obj (Opposite.op U)) (a : R) :
    secToΓ (U.ι ≫ sX) ⊤ ((g ≫ X.presheaf.map (eqToHom (rfl : U = U)).op ≫ U.topIso.inv).hom a) =
      (g ≫ U.topIso.inv) a :=
  congrArg (fun φ ↦ φ a) (map_eqToHom_refl_comp g)

private theorem basicOpen_awayMap_mk_poly
    {K R A : Type} [CommRing K] [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedRing 𝒜]
    (sX : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of K))
    {x f g q : A} {df dg dp : ℕ}
    (hx : x ∈ 𝒜 1) (hf : f ∈ 𝒜 df) (hg : g ∈ 𝒜 dg) (hq : q ∈ 𝒜 dp)
    (hdf : df = 1 + dg) (hfg : f = x * g) (hdp : 0 < dp)
    (hq' : q ∈ 𝒜 (dp • 1)) :
    (Proj.basicOpen 𝒜 f).toScheme.basicOpen
      (secToΓ ((Proj.basicOpen 𝒜 f).ι ≫ sX) ⊤
        ((Proj.awayToSection 𝒜 f ≫ (AlgebraicGeometry.Proj 𝒜).presheaf.map (eqToHom rfl).op ≫
          (Proj.basicOpen 𝒜 f).topIso.inv).hom
          (HomogeneousLocalization.awayMap 𝒜 hg hfg
            (HomogeneousLocalization.Away.mk 𝒜 hx dp q hq')))) =
      (Proj.basicOpen 𝒜 f).ι ⁻¹ᵁ Proj.basicOpen 𝒜 q := by
  have hdf_pos : 0 < df := by omega
  let a : HomogeneousLocalization.Away 𝒜 f :=
    HomogeneousLocalization.awayMap 𝒜 hg hfg (HomogeneousLocalization.Away.mk 𝒜 hx dp q hq')
  let t : HomogeneousLocalization.Away 𝒜 f := HomogeneousLocalization.Away.isLocalizationElem hf hq
  have hx_mem : x ^ (dp * df) ∈ 𝒜 (dp • df) := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (dp * df) hx
  let uPow : HomogeneousLocalization.Away 𝒜 f :=
    HomogeneousLocalization.Away.mk 𝒜 hf dp (x ^ (dp * df)) hx_mem
  have hunit : IsUnit uPow := by
    let w : HomogeneousLocalization.Away 𝒜 f :=
      HomogeneousLocalization.Away.mk 𝒜 hf 1 (x ^ df) (by
        simpa only [smul_eq_mul, mul_one, one_mul] using SetLike.pow_mem_graded df hx)
    have hpow : uPow = w ^ dp := by
      apply (HomogeneousLocalization.ext_iff_val _ _).mpr
      rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
      refine congrArg₂ Localization.mk (by rw [mul_comm, pow_mul]) ?_
      apply Subtype.ext; change f ^ dp = (f ^ 1) ^ dp; rw [pow_one]
    rw [hpow]
    refine IsUnit.pow dp ?_
    let wInv : HomogeneousLocalization.Away 𝒜 f :=
      HomogeneousLocalization.Away.mk 𝒜 hf dg (g ^ df) (by
        simpa only [smul_eq_mul, mul_comm df dg] using SetLike.pow_mem_graded df hg)
    refine isUnit_iff_exists_inv.mpr ⟨wInv, ?_⟩
    apply (HomogeneousLocalization.ext_iff_val _ _).mpr
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]
    change x ^ df * g ^ df = f * f ^ dg
    rw [← mul_pow, ← hfg, ← pow_succ', ← add_comm 1 dg, ← hdf]
  have hrel : a ^ df * uPow = t := by
    apply (HomogeneousLocalization.ext_iff_val _ _).mpr
    simp only [a, t, uPow, HomogeneousLocalization.awayMap_mk,
      HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
    change f ^ dp * ((q * g ^ dp) ^ df * x ^ (dp * df)) = (f ^ dp) ^ df * f ^ dp * q ^ df
    rw [mul_pow, ← pow_mul, hfg, mul_pow, mul_pow]; ring
  have hbo_spec : PrimeSpectrum.basicOpen a = PrimeSpectrum.basicOpen t := by
    have h1 : PrimeSpectrum.basicOpen a = PrimeSpectrum.basicOpen (a ^ df) :=
      (PrimeSpectrum.basicOpen_pow a df hdf_pos).symm
    have htop : PrimeSpectrum.basicOpen uPow = ⊤ :=
      TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun p hmem ↦
        p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit))
    rw [h1, ← hrel, PrimeSpectrum.basicOpen_mul, htop, inf_top_eq]
  have hpre : (Proj.basicOpenIsoSpec 𝒜 f hf hdf_pos).hom ⁻¹ᵁ PrimeSpectrum.basicOpen t =
      (Proj.basicOpen 𝒜 f).ι ⁻¹ᵁ Proj.basicOpen 𝒜 q := by
    have haway := Proj.awayι_preimage_basicOpen 𝒜 hf hdf_pos hq hdp
    have hcomp : (Proj.basicOpenIsoSpec 𝒜 f hf hdf_pos).hom ≫ Proj.awayι 𝒜 f hf hdf_pos =
        (Proj.basicOpen 𝒜 f).ι := by
      simp only [Proj.awayι, Iso.hom_inv_id_assoc]
    rw [← hcomp]
    exact congrArg (fun V ↦ (Proj.basicOpenIsoSpec 𝒜 f hf hdf_pos).hom ⁻¹ᵁ V) haway.symm
  rw [awayToTopSec_rfl_secToΓ sX (Proj.awayToSection 𝒜 f) a,
    proj_basicOpen_awayToSection hf hdf_pos a, hbo_spec, hpre]

/-- On any curve chart `U = U_{u,e,r}`, the principal open of `curveChartPolyHom u e r hU p` for a
positive-degree homogeneous polynomial `p` is the pullback `U.ι ⁻¹ᵁ D_+(p)`. -/
private theorem basicOpen_awayMap_dehomog
    (u : Fin 6) {f g : HypersurfaceHomogRing} {df dg : ℕ}
    (hf : f ∈ hypersurfaceGrading df) (hg : g ∈ hypersurfaceGrading dg)
    (hdf : df = 1 + dg) (hfg : f = homogX u * g)
    {dp : ℕ} (hdp : 0 < dp) {p : MvPolynomial (Fin 6) PfaffianField} (hp : p.IsHomogeneous dp) :
    (Proj.basicOpen hypersurfaceGrading f).toScheme.basicOpen
      (secToΓ ((Proj.basicOpen hypersurfaceGrading f).ι ≫ genericHypersurfaceToGenericField) ⊤
        (awayToTopSec f rfl (HomogeneousLocalization.awayMap hypersurfaceGrading hg hfg
          (dehomogHom u p)))) =
      (Proj.basicOpen hypersurfaceGrading f).ι ⁻¹ᵁ
        Proj.basicOpen hypersurfaceGrading (hypersurfaceQuot p) :=
  (congrArg (fun z ↦ (Proj.basicOpen hypersurfaceGrading f).toScheme.basicOpen
      (secToΓ ((Proj.basicOpen hypersurfaceGrading f).ι ≫ genericHypersurfaceToGenericField) ⊤
        (awayToTopSec f rfl (HomogeneousLocalization.awayMap hypersurfaceGrading hg hfg z))))
      (dehomogHom_of_isHomogeneous u hp)).trans
    (basicOpen_awayMap_mk_poly genericHypersurfaceToGenericField
      (homogX_mem u) hf hg (hypersurfaceQuot_mem_grading hp) hdf hfg hdp _)

private theorem basicOpen_curveChartPolyHom (u : Fin 6) (e : Fin 7) (r : Fin 4)
    {U : genericHypersurfaceScheme.Opens}
    (hU : U = Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r))
    {dp : ℕ} (hdp : 0 < dp) {p : MvPolynomial (Fin 6) PfaffianField} (hp : p.IsHomogeneous dp) :
    U.toScheme.basicOpen (secToΓ (U.ι ≫ genericHypersurfaceToGenericField) ⊤
        (curveChartPolyHom u e r hU p)) =
      U.ι ⁻¹ᵁ Proj.basicOpen hypersurfaceGrading (hypersurfaceQuot p) := by
  subst hU
  exact basicOpen_awayMap_dehomog u (chartDenomHom_mem_grading u e r)
    (chartDenomFactor_mem_grading e r) rfl (chartDenomHom_eq_mul_factor u e r) hdp hp

/-- The 3 local defining equations of `C_L ↪ X_L` on every chart `i` of `genericHypersurfaceCurveCover`
(the 3 dehomogenized Pfaffian/quadric equations on each of the 168 curve charts, and `fun _ ↦ 1`
on the 6 complement charts). -/
def curveChartThreeEqGenerators (i : Fin genericHypersurfaceCurveCover.m) :
    Fin 3 → Sec (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
      (affineChartLabel genericHypersurfaceCurveCover i)).ι ≫ genericHypersurfaceToGenericField) ⊤ :=
  match h : hypersurfaceCoverIndexEquiv i with
  | Sum.inl ⟨u, e, r⟩ =>
    let hU : (affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (affineChartLabel genericHypersurfaceCurveCover i) =
        Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r) :=
      (affineIntersection_open_chart genericHypersurfaceCurveCover i).trans (by
        change Proj.basicOpen hypersurfaceGrading (hypersurfaceCoverElem i) = _
        simp only [hypersurfaceCoverElem, h])
    fun m ↦ curveChartPolyHom u e r hU (curveGenPoly (threeEqIdx e r m))
  | Sum.inr _ => fun _ ↦ 1

private theorem map_familyB_diag {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 6) PfaffianField →+* R) (j : Fin 5) :
    ((familyB genericParameters).map f) j j = 0 :=
  (congrArg f (familyB_diag genericParameters j)).trans f.map_zero

private theorem map_familyB_skew {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 6) PfaffianField →+* R) (a b : Fin 5) :
    ((familyB genericParameters).map f) b a = -((familyB genericParameters).map f) a b :=
  (congrArg f (familyB_skew genericParameters a b)).trans (f.map_neg _)

private theorem map_curveGenPoly {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 6) PfaffianField →+* R) (k : Fin 6) :
    f (curveGenPoly k) =
      curveGenerators ((familyB genericParameters).map f) (f (familyQ genericParameters)) k := by
  refine Fin.lastCases ?_ (fun p ↦ ?_) k
  · simp only [curveGenPoly, curveGenerators, Fin.snoc_last]
  · simp only [curveGenPoly, curveGenerators, Fin.snoc_castSucc]
    exact congrFun (map_pfaffians f (familyB genericParameters)) p

private theorem map_pivotCoeffPoly {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 6) PfaffianField →+* R) (e : Fin 7) (r : Fin 4) :
    f (pivotCoeffPoly e r) =
      pivotCurveCoefficients ((familyB genericParameters).map f)
        (familyHypersurfaceCoefficients f genericParameters)
        (familyQuadricCoefficient f genericParameters) (B7Pairs e).1 (B7Pairs e).2
        (pivotFourIdx e r) := by
  refine Fin.lastCases ?_ (fun m ↦ ?_) r
  · simp only [pivotCoeffPoly, pivotFourIdx, Fin.snoc_last, pivotCurveCoefficients,
      familyQuadricCoefficient, Matrix.map_apply, f.map_mul]
  · simp only [pivotCoeffPoly, pivotFourIdx, Fin.snoc_castSucc, pivotCurveCoefficients,
      pivotCoefficient, familyHypersurfaceCoefficients, Matrix.map_apply, f.map_sub,
      f.map_add, f.map_mul, f.map_neg]

private theorem map_curveGenPoly_linear_comb {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 6) PfaffianField →+* R)
    (hF : f pfaffianGenericF = 0) (e : Fin 7) (r : Fin 4)
    (uB uA : Rˣ) (huB : (uB : R) = f (pivotB e)) (huA : (uA : R) = f (pivotCoeffPoly e r))
    (k : Fin 6) :
    f (curveGenPoly k) =
      ∑ m : Fin 3, threeEqLiftMatrix ((familyB genericParameters).map f)
        (familyHypersurfaceCoefficients f genericParameters)
        (familyQuadricCoefficient f genericParameters) e r uB uA k m *
        f (curveGenPoly (threeEqIdx e r m)) := by
  have hrel := family_hypersurface_relation f genericParameters (by
    rw [← generic_incidence_equation]; exact hF)
  have hlin := congrFun (threeEqLiftMatrix_mulVec
    ((familyB genericParameters).map f) (map_familyB_diag f) (map_familyB_skew f)
    (familyHypersurfaceCoefficients f genericParameters)
    (familyQuadricCoefficient f genericParameters)
    (f (familyQ genericParameters)) hrel e r uB uA huB
    (huA.trans (map_pivotCoeffPoly f e r))) k
  rw [map_curveGenPoly f k, ← hlin]
  change ∑ m : Fin 3, _ * curveGenerators ((familyB genericParameters).map f)
    (f (familyQ genericParameters)) (threeEqIdx e r m) = _
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← map_curveGenPoly f (threeEqIdx e r m)]

private theorem basicOpen_sum_notMem {X : Scheme.{0}} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Γ(X, ⊤)) (x : X) (hzero : ∀ m ∈ s, x ∉ X.basicOpen (g m)) :
    x ∉ X.basicOpen (∑ m ∈ s, g m) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Scheme.basicOpen_zero]; exact id
  | insert m s hms ih =>
    rw [Finset.sum_insert hms]
    intro hmem
    rcases X.basicOpen_add_le _ _ hmem with hm | hs
    · exact hzero m (Finset.mem_insert_self m s) hm
    · exact ih (fun i hi ↦ hzero i (Finset.mem_insert_of_mem hi)) hs

/-- On every chart `i` of `genericHypersurfaceCurveCover`, the union of the 3 principal opens
`D(t_{i,0}) ∪ D(t_{i,1}) ∪ D(t_{i,2})` is precisely the open complement `(X_L \ C_L) ∩ U_i`. -/
theorem curveChartThreeEq_complement (i : Fin genericHypersurfaceCurveCover.m) :
    basicOpenSup (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (affineChartLabel genericHypersurfaceCurveCover i)).ι ≫ genericHypersurfaceToGenericField)
        (curveChartThreeEqGenerators i) =
      (genericHypersurfaceScheme.homOfLE
        ((finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
          genericCurveComplementCover).open_le
          (affineChartLabel genericHypersurfaceCurveCover i))).opensRange := by
  let D := affineIntersectionCoverSystem genericHypersurfaceCurveCover
  let J := finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
    genericCurveComplementCover
  let U := D.open_ (affineChartLabel genericHypersurfaceCurveCover i)
  have hU_chart : U = genericHypersurfaceCurveCover.open_ i :=
    affineIntersection_open_chart genericHypersurfaceCurveCover i
  have hrhs : (genericHypersurfaceScheme.homOfLE
      (J.open_le (affineChartLabel genericHypersurfaceCurveCover i))).opensRange =
      U.ι ⁻¹ᵁ genericCurveComplement := by
    rw [Scheme.opensRange_homOfLE]
    apply TopologicalSpace.Opens.ext
    ext x
    change x.1 ∈ genericCurveComplement ∧ x.1 ∈ U ↔ x.1 ∈ genericCurveComplement
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2⟩⟩
  rw [hrhs]
  unfold curveChartThreeEqGenerators
  split
  · rename_i u e r hidx
    let hU : U = Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r) := by
      rw [hU_chart]
      change Proj.basicOpen hypersurfaceGrading (hypersurfaceCoverElem i) = _
      simp only [hypersurfaceCoverElem, hidx]
    apply le_antisymm
    · rw [basicOpenSup, iSup_le_iff]
      intro m
      rw [basicOpen_curveChartPolyHom u e r hU (curveGenDeg_pos _) (curveGenPoly_isHomogeneous _)]
      exact TopologicalSpace.Opens.comap_mono _
        (le_iSup (fun k : Fin 6 ↦ Proj.basicOpen hypersurfaceGrading (curveGenHom k))
          (threeEqIdx e r m))
    · intro x hx
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      have hgen_unit : x ∈ U.toScheme.basicOpen
          (secToΓ (U.ι ≫ genericHypersurfaceToGenericField) ⊤
            (curveChartPolyHom u e r hU (curveGenPoly k))) := by
        rw [basicOpen_curveChartPolyHom u e r hU (curveGenDeg_pos k) (curveGenPoly_isHomogeneous k)]
        exact hk
      let f := curveChartPolyHom u e r hU
      let uB := (curveChartPolyHom_pivotB_isUnit u e r hU).unit
      let uA := (curveChartPolyHom_pivotCoeff_isUnit u e r hU).unit
      rw [map_curveGenPoly_linear_comb f (curveChartPolyHom_pfaffianGenericF u e r hU)
        e r uB uA rfl rfl k, map_sum] at hgen_unit
      by_contra hnot
      rw [basicOpenSup, TopologicalSpace.Opens.mem_iSup] at hnot
      push Not at hnot
      exact basicOpen_sum_notMem Finset.univ _ x (fun m _ hmem ↦ by
        rw [map_mul, Scheme.basicOpen_mul] at hmem
        exact hnot m hmem.2) hgen_unit
  · rename_i k hidx
    have hle : U ≤ genericCurveComplement := by
      rw [hU_chart]
      change Proj.basicOpen hypersurfaceGrading (hypersurfaceCoverElem i) ≤ genericCurveComplement
      simp only [hypersurfaceCoverElem, hidx]
      exact le_iSup (fun j : Fin 6 ↦ Proj.basicOpen hypersurfaceGrading (curveGenHom j)) k
    have htop_rhs : U.ι ⁻¹ᵁ genericCurveComplement = ⊤ := by
      rw [eq_top_iff]; intro x _; exact hle x.2
    rw [htop_rhs, eq_top_iff]
    intro x _
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨0, ?_⟩
    simp only [map_one, Scheme.basicOpen_one]
    trivial

/-- **Overlap descent for matrices invertible modulo the generators:** if `M` satisfies
`t' = M.mulVec t` and `Ideal.span (Set.range t ∪ {M.det}) = ⊤` on an affine open `X`, then
`t'` and `t` define the EXACT SAME normalized supported class in `H^{2(q+2)}_{dR, Z}(X)`!
Proof: descend along the principal affine cover `{D(M.det), D(t_0), …, D(t_{q+1})}` of `X`;
on `D(M.det)` apply `localRegularImmersionClass_eq_of_matrix`, and on each `D(t_k)` the
complement inclusion is an isomorphism so `H_dR_support` is `Subsingleton` via
`H_dR_support_vanish_of_isIso`! -/
theorem localRegularImmersionClass_eq_of_matrix_mod_generators
    {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j]
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec sX ⊤))
    (hM : Ideal.span (Set.range t ∪ {M.det}) = ⊤)
    (ht' : basicOpenSup sX (M.mulVec t) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop (M.mulVec t) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  let W := j.opensRange
  let CW := regularImmersionPairCover (j := W.ι) hTop t
    (ht.trans (Scheme.Opens.opensRange_ι W).symm)
  let b : Fin (q + 3) → Sec sX ⊤ := Fin.cons M.det t
  have hb : Ideal.span (Set.range b) = ⊤ := by
    have hrange : Set.range b = Set.range t ∪ {M.det} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, b]
      constructor
      · rintro ⟨l, rfl⟩
        refine Fin.cases ?_ (fun k ↦ ?_) l
        · exact Or.inr rfl
        · exact Or.inl ⟨k, rfl⟩
      · rintro (⟨k, rfl⟩ | rfl)
        · exact ⟨k.succ, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hrange]; exact hM
  let V := regularImmersionPrincipalCover sX hTop b hb
  apply localRegularImmersionClassOn_eq_of_canonical_eq hj hTop t _ ht ht' hX hY ⟨CW⟩
  apply localRegularImmersionClass_eq_of_finite_restrict_eq sX V W CW hTop t _ ht ht'
    hX ⟨CW⟩ (hp.finiteAffine V CW)
  intro l
  let D := affineIntersectionCoverSystem V
  let E := D.complementSystem W CW
  let J := finiteAffineSupportInclusion V W CW
  let O := D.open_ (affineChartLabel V l)
  let ρ := secPullback (f := O.ι) (sY := sX) rfl (le_preimage_top O.ι ⊤)
  have hO : O = V.open_ l := affineIntersection_open_chart V l
  have hTopO : IsAffineOpen (⊤ : O.toScheme.Opens) :=
    regularImmersion_isAffineOpen_top (hO.symm ▸ V.isAffine l)
  have htO := ambientRegularImmersionGenerators_model_complement sX J t W ht
    (affineChartLabel V l) rfl
  have htO' := ambientRegularImmersionGenerators_model_complement sX J
    (M.mulVec t) W ht' (affineChartLabel V l) rfl
  by_cases hl : l.1 = 0
  · have hbl : b l = M.det := by
      rcases l with ⟨val, hval⟩
      simp only at hl
      subst hl
      rfl
    have hu : IsUnit (ρ.toRingHom M.det) := by
      rw [← hbl]
      exact isUnit_secPullback_of_range_le_basicOpen (f := O.ι) rfl (b l) (by
        rw [Scheme.Opens.opensRange_ι, hO]; exact le_rfl)
    have hMdet : IsUnit (M.map ρ.toRingHom).det := by
      change IsUnit (ρ.toRingHom.mapMatrix M).det
      rw [← RingHom.map_det]; exact hu
    have hgen : ambientRegularImmersionGenerators sX (M.mulVec t) O =
        (M.map ρ.toRingHom).mulVec (ambientRegularImmersionGenerators sX t O) := by
      funext i
      change ρ.toRingHom (M.mulVec t i) = _
      rw [ρ.toRingHom.map_mulVec]
      rfl
    have htR : basicOpenSup (O.ι ≫ sX)
        ((M.map ρ.toRingHom).mulVec (ambientRegularImmersionGenerators sX t O)) =
        (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange := by
      rw [← hgen]; exact htO'
    have hW : (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange = O.ι ⁻¹ᵁ W := by
      rw [Scheme.opensRange_homOfLE]
      apply TopologicalSpace.Opens.ext
      ext x
      change x.val ∈ W ∧ x.val ∈ O ↔ x.val ∈ W
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
    have hpO : RegularImmersionOpenPurity (O.ι ≫ sX)
        (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange (2 * (q + 2 : ℤ)) := by
      rw [hW]; exact hp.restrict O.ι rfl
    let Q := E.open_ (affineChartLabel V l)
    have hc := localRegularImmersionClass_eq_of_matrix
      (sX := O.ι ≫ sX) (sY := Q.ι ≫ sX)
      (j := X.homOfLE (J.open_le (affineChartLabel V l)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO
      (ambientRegularImmersionGenerators sX t O) htO (M.map ρ.toRingHom) hMdet htR
      ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ hpO
    have h1 := localRegularImmersionClassOn_congr
      (j := X.homOfLE (J.open_le (affineChartLabel V l)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO _ _ htO' htR
      ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ hgen
    exact h1.trans hc
  · have hbl : ∃ k : Fin (q + 2), b l = t k := by
      rcases l with ⟨_ | m, hm⟩
      · exact absurd rfl hl
      · change m + 1 < q + 3 at hm
        exact ⟨⟨m, by omega⟩, rfl⟩
    rcases hbl with ⟨k, hk⟩
    have hO_le_W : O ≤ W := by
      rw [hO]
      change X.basicOpen (secToΓ sX ⊤ (b l)) ≤ j.opensRange
      rw [hk, ← ht]
      exact le_iSup (fun r ↦ X.basicOpen (secToΓ sX ⊤ (t r))) k
    have hQO : E.open_ (affineChartLabel V l) = O := inf_eq_right.mpr hO_le_W
    exact (J.support_subsingleton_of_open_eq sX (affineChartLabel V l) hQO _).elim _ _

/-- Abstract overlap compatibility of local normalized classes for transition matrices invertible
modulo the generators (generalizing `AffineOpenCoverSystem.Inclusion.generatorClass_compat_of_transitionMatrix`). -/
theorem generatorClass_compat_of_transitionMatrix_mod_generators
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hUV : IsAffineOpen (⊤ : (D.open_ UV).toScheme.Opens))
    (hcartU : E.open_ UV = E.open_ U ⊓ D.open_ UV)
    (hcartV : E.open_ UV = E.open_ V ⊓ D.open_ UV)
    {q : ℕ} (tU : Fin (q + 2) → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (tV : Fin (q + 2) → Sec ((D.open_ V).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU = (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) tV = (X.homOfLE (j.open_le V)).opensRange)
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec ((D.open_ UV).ι ≫ sX) ⊤))
    (hM : Ideal.span (Set.range (D.generatorsRestrict sX hUV_R tV) ∪ {M.det}) = ⊤)
    (htrans : D.generatorsRestrict sX hUV_L tU =
      M.mulVec (D.generatorsRestrict sX hUV_R tV))
    (hp : RegularImmersionOpenPurity ((D.open_ UV).ι ≫ sX)
      (X.homOfLE (j.open_le UV)).opensRange (2 * (q + 2 : ℤ))) :
    j.supportRestrict sX hUV_L (2 * ((q + 1 : ℕ) + 1 : ℤ)) (j.generatorClass sX U hU tU htU) =
      j.supportRestrict sX hUV_R (2 * ((q + 1 : ℕ) + 1 : ℤ)) (j.generatorClass sX V hV tV htV) := by
  have htU' := j.generatorsRestrict_complement sX hUV_L hcartU tU htU
  have htV' := j.generatorsRestrict_complement sX hUV_R hcartV tV htV
  have hresU := j.generatorClass_restrict sX hUV_L hU hUV tU htU htU'
  have hresV := j.generatorClass_restrict sX hUV_R hV hUV tV htV htV'
  have htM : basicOpenSup ((D.open_ UV).ι ≫ sX)
      (M.mulVec (D.generatorsRestrict sX hUV_R tV)) =
      (X.homOfLE (j.open_le UV)).opensRange := by rw [← htrans]; exact htU'
  have hc := localRegularImmersionClass_eq_of_matrix_mod_generators
    (sX := (D.open_ UV).ι ≫ sX) (sY := (E.open_ UV).ι ≫ sX)
    (j := X.homOfLE (j.open_le UV))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hUV
    (D.generatorsRestrict sX hUV_R tV) htV' M hM htM
    ⟨D.cover UV⟩ ⟨E.cover UV⟩ hp
  have h1 := localRegularImmersionClassOn_congr
    (j := X.homOfLE (j.open_le UV))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hUV _ _ htU' htM
    ⟨D.cover UV⟩ ⟨E.cover UV⟩ htrans
  have hc' : j.generatorClass sX UV hUV
      (D.generatorsRestrict sX hUV_L tU) htU' =
      j.generatorClass sX UV hUV (D.generatorsRestrict sX hUV_R tV) htV' :=
    h1.trans hc
  rw [hresU, hresV]
  exact hc'

private theorem two_mul_one_add_two_eq_six : (2 * ((1 : ℕ) + 2 : ℤ)) = 6 := by decide
private theorem two_mul_one_add_one_add_one_eq_six :
    (2 * (((1 : ℕ) + 1 : ℕ) + 1 : ℤ)) = 6 := by decide

private def codim3GeneratorClassOfField
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) (U : L)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (tU : Fin 3 → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU = (X.homOfLE (j.open_le U)).opensRange) :
    j.Support sX U 6 :=
  two_mul_one_add_one_add_one_eq_six ▸ j.generatorClass (q := 1 + 1) sX U hU tU htU

private theorem supportRestrict_cast_eq
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V)
    {n₁ n₂ : ℤ} (hn : n₁ = n₂)
    (a : j.Support sX U n₁) (b : j.Support sX V n₁)
    (hab : j.supportRestrict sX hUV_L n₁ a = j.supportRestrict sX hUV_R n₁ b) :
    j.supportRestrict sX hUV_L n₂ (hn ▸ a) = j.supportRestrict sX hUV_R n₂ (hn ▸ b) := by
  subst hn; exact hab

private theorem generatorClass_compat_of_transitionMatrix_mod_generators_codim3OfField
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hUV : IsAffineOpen (⊤ : (D.open_ UV).toScheme.Opens))
    (hcartU : E.open_ UV = E.open_ U ⊓ D.open_ UV)
    (hcartV : E.open_ UV = E.open_ V ⊓ D.open_ UV)
    (tU : Fin 3 → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (tV : Fin 3 → Sec ((D.open_ V).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU = (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) tV = (X.homOfLE (j.open_le V)).opensRange)
    (M : Matrix (Fin 3) (Fin 3) (Sec ((D.open_ UV).ι ≫ sX) ⊤))
    (hM : Ideal.span (Set.range (D.generatorsRestrict sX hUV_R tV) ∪ {M.det}) = ⊤)
    (htrans : D.generatorsRestrict sX hUV_L tU =
      M.mulVec (D.generatorsRestrict sX hUV_R tV))
    (hp : RegularImmersionOpenPurity ((D.open_ UV).ι ≫ sX)
      (X.homOfLE (j.open_le UV)).opensRange 6) :
    j.supportRestrict sX hUV_L 6 (codim3GeneratorClassOfField j sX U hU tU htU) =
      j.supportRestrict sX hUV_R 6 (codim3GeneratorClassOfField j sX V hV tV htV) := by
  have hp' : RegularImmersionOpenPurity ((D.open_ UV).ι ≫ sX)
      (X.homOfLE (j.open_le UV)).opensRange (2 * ((1 : ℕ) + 2 : ℤ)) :=
    two_mul_one_add_two_eq_six.symm ▸ hp
  exact supportRestrict_cast_eq j sX hUV_L hUV_R two_mul_one_add_one_add_one_eq_six
    (j.generatorClass (q := 1 + 1) sX U hU tU htU)
    (j.generatorClass (q := 1 + 1) sX V hV tV htV)
    (generatorClass_compat_of_transitionMatrix_mod_generators (q := 1) j sX hUV_L hUV_R
      hU hV hUV hcartU hcartV tU tV htU htV M hM htrans hp')

/-- Degree-6 cast of `AffineOpenCoverSystem.Inclusion.generatorClass` parameterized over an explicit
`CommRing` instance `cK` with `hcK : fK.toCommRing = cK`, preventing `isDefEq` from unfolding
`H_dR_support` across `Field.toCommRing` vs `Localization.commRing` diamonds. -/
def codim3GeneratorClass
    {K : Type} [cK : CommRing K] (fK : Field K) (hcK : fK.toCommRing = cK)
    (hz : @CharZero K fK.toAddMonoidWithOne)
    {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) (U : L)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (tU : Fin 3 → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU = (X.homOfLE (j.open_le U)).opensRange) :
    j.Support sX U 6 := by
  cases hcK
  exact @codim3GeneratorClassOfField K fK hz X _ L _ D E j sX U hU tU htU

/-- Codimension-3 (`q = 1`, degree `6`) specialization of
`generatorClass_compat_of_transitionMatrix_mod_generators` with zero `isDefEq` unfolding on
`H_dR_support` or `CommRing` instances. -/
theorem generatorClass_compat_of_transitionMatrix_mod_generators_codim3
    {K : Type} [cK : CommRing K] (fK : Field K) (hcK : fK.toCommRing = cK)
    (hz : @CharZero K fK.toAddMonoidWithOne)
    {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hUV : IsAffineOpen (⊤ : (D.open_ UV).toScheme.Opens))
    (hcartU : E.open_ UV = E.open_ U ⊓ D.open_ UV)
    (hcartV : E.open_ UV = E.open_ V ⊓ D.open_ UV)
    (tU : Fin 3 → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (tV : Fin 3 → Sec ((D.open_ V).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU = (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) tV = (X.homOfLE (j.open_le V)).opensRange)
    (M : Matrix (Fin 3) (Fin 3) (Sec ((D.open_ UV).ι ≫ sX) ⊤))
    (hM : Ideal.span (Set.range (fun m ↦ secPullback (f := X.homOfLE (OrderHomClass.mono D.open_ hUV_R))
      (sY := (D.open_ V).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (le_preimage_top _ ⊤) (tV m)) ∪ {M.det}) = ⊤)
    (htrans : (fun m ↦ secPullback (f := X.homOfLE (OrderHomClass.mono D.open_ hUV_L))
      (sY := (D.open_ U).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (le_preimage_top _ ⊤) (tU m)) =
      M.mulVec (fun m ↦ secPullback (f := X.homOfLE (OrderHomClass.mono D.open_ hUV_R))
        (sY := (D.open_ V).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (le_preimage_top _ ⊤) (tV m)))
    (hp : RegularImmersionOpenPurity ((D.open_ UV).ι ≫ sX)
      (X.homOfLE (j.open_le UV)).opensRange 6) :
    j.supportRestrict sX hUV_L 6 (codim3GeneratorClass fK hcK hz j sX U hU tU htU) =
      j.supportRestrict sX hUV_R 6 (codim3GeneratorClass fK hcK hz j sX V hV tV htV) := by
  cases hcK
  exact @generatorClass_compat_of_transitionMatrix_mod_generators_codim3OfField K fK hz X _ L _ D E
    j sX U V UV hUV_L hUV_R hU hV hUV hcartU hcartV tU tV htU htV M hM htrans hp

private theorem curveChartOpen_eq (i : Fin genericHypersurfaceCurveCover.m)
    (u : Fin 6) (e : Fin 7) (r : Fin 4)
    (hi : hypersurfaceCoverIndexEquiv i = Sum.inl (u, e, r)) :
    (affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
      (affineChartLabel genericHypersurfaceCurveCover i) =
      Proj.basicOpen hypersurfaceGrading (chartDenomHom u e r) :=
  (affineIntersection_open_chart genericHypersurfaceCurveCover i).trans (by
    change Proj.basicOpen _ (hypersurfaceCoverElem i) = _
    simp only [hypersurfaceCoverElem, hi])

private theorem curveChartOverlapOpen_eq (i k : Fin genericHypersurfaceCurveCover.m)
    (u₁ u₂ : Fin 6) (e₁ e₂ : Fin 7) (r₁ r₂ : Fin 4)
    (hi : hypersurfaceCoverIndexEquiv i = Sum.inl (u₁, e₁, r₁))
    (hk : hypersurfaceCoverIndexEquiv k = Sum.inl (u₂, e₂, r₂)) :
    (affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
      (affineChartLabel genericHypersurfaceCurveCover i ⊓
        affineChartLabel genericHypersurfaceCurveCover k) =
      Proj.basicOpen hypersurfaceGrading
        (chartDenomHom u₁ e₁ r₁ * chartDenomHom u₂ e₂ r₂) := by
  rw [map_inf, curveChartOpen_eq i u₁ e₁ r₁ hi, curveChartOpen_eq k u₂ e₂ r₂ hk,
    ← Proj.basicOpen_mul]

private def curveChartOverlapLamAway (u₁ u₂ : Fin 6) (e₁ e₂ : Fin 7) (r₁ r₂ : Fin 4) :
    HomogeneousLocalization.Away hypersurfaceGrading
      (chartDenomHom u₁ e₁ r₁ * chartDenomHom u₂ e₂ r₂) :=
  HomogeneousLocalization.Away.mk hypersurfaceGrading
    (SetLike.mul_mem_graded (chartDenomHom_mem_grading u₁ e₁ r₁) (chartDenomHom_mem_grading u₂ e₂ r₂))
    1
    (homogX u₂ * chartDenomFactor e₁ r₁ * chartDenomHom u₂ e₂ r₂)
    (by
      have h := SetLike.mul_mem_graded
        (SetLike.mul_mem_graded (homogX_mem u₂) (chartDenomFactor_mem_grading e₁ r₁))
        (chartDenomHom_mem_grading u₂ e₂ r₂)
      simpa only [one_smul, chartDenomDeg] using h)

private def curveChartOverlapPolyHom (i k j : Fin genericHypersurfaceCurveCover.m)
    (u : Fin 6) (e : Fin 7) (r : Fin 4)
    (hj : hypersurfaceCoverIndexEquiv j = Sum.inl (u, e, r))
    (hle : affineChartLabel genericHypersurfaceCurveCover i ⊓
      affineChartLabel genericHypersurfaceCurveCover k ≤
      affineChartLabel genericHypersurfaceCurveCover j) :
    MvPolynomial (Fin 6) PfaffianField →+*
      Sec (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
        genericHypersurfaceToGenericField) ⊤ :=
  (openRestrictHom genericHypersurfaceToGenericField
    (OrderHomClass.mono (affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_ hle)).comp
    (curveChartPolyHom u e r (curveChartOpen_eq j u e r hj))

private abbrev curveChartOverlapRightHom (i k : Fin genericHypersurfaceCurveCover.m)
    (u₂ : Fin 6) (e₂ : Fin 7) (r₂ : Fin 4)
    (hk : hypersurfaceCoverIndexEquiv k = Sum.inl (u₂, e₂, r₂)) :=
  curveChartOverlapPolyHom i k k u₂ e₂ r₂ hk inf_le_right

private theorem curveChartOverlapRightHom_pivotB_isUnit
    (i k : Fin genericHypersurfaceCurveCover.m)
    (u₂ : Fin 6) (e₂ : Fin 7) (r₂ : Fin 4)
    (hk : hypersurfaceCoverIndexEquiv k = Sum.inl (u₂, e₂, r₂)) :
    IsUnit (curveChartOverlapRightHom i k u₂ e₂ r₂ hk (pivotB e₂)) :=
  (curveChartPolyHom_pivotB_isUnit u₂ e₂ r₂ (curveChartOpen_eq k u₂ e₂ r₂ hk)).map
    (openRestrictHom genericHypersurfaceToGenericField _)

private theorem curveChartOverlapRightHom_pivotCoeff_isUnit
    (i k : Fin genericHypersurfaceCurveCover.m)
    (u₂ : Fin 6) (e₂ : Fin 7) (r₂ : Fin 4)
    (hk : hypersurfaceCoverIndexEquiv k = Sum.inl (u₂, e₂, r₂)) :
    IsUnit (curveChartOverlapRightHom i k u₂ e₂ r₂ hk (pivotCoeffPoly e₂ r₂)) :=
  (curveChartPolyHom_pivotCoeff_isUnit u₂ e₂ r₂ (curveChartOpen_eq k u₂ e₂ r₂ hk)).map
    (openRestrictHom genericHypersurfaceToGenericField _)

/-- Explicit `3 × 3` transition matrix on any pairwise overlap of two curve charts
`i = (u₁, e₁, r₁)` and `k = (u₂, e₂, r₂)` in `genericHypersurfaceCurveCover`! -/
def curveChartOverlapTransitionMatrix
    (i k : Fin genericHypersurfaceCurveCover.m)
    (u₁ u₂ : Fin 6) (e₁ e₂ : Fin 7) (r₁ r₂ : Fin 4)
    (hi : hypersurfaceCoverIndexEquiv i = Sum.inl (u₁, e₁, r₁))
    (hk : hypersurfaceCoverIndexEquiv k = Sum.inl (u₂, e₂, r₂)) :
    Matrix (Fin 3) (Fin 3)
      (Sec (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
        genericHypersurfaceToGenericField) ⊤) :=
  let fk := curveChartOverlapRightHom i k u₂ e₂ r₂ hk
  let lam := awayToTopSec (chartDenomHom u₁ e₁ r₁ * chartDenomHom u₂ e₂ r₂)
    (curveChartOverlapOpen_eq i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk)
    (curveChartOverlapLamAway u₁ u₂ e₁ e₂ r₁ r₂)
  Matrix.diagonal (fun m : Fin 3 ↦ lam ^ curveGenDeg (threeEqIdx e₁ r₁ m)) *
    threeEqTransitionMatrix ((familyB genericParameters).map fk)
      (familyHypersurfaceCoefficients fk genericParameters)
      (familyQuadricCoefficient fk genericParameters)
      e₁ r₁ e₂ r₂
      (curveChartOverlapRightHom_pivotB_isUnit i k u₂ e₂ r₂ hk).unit
      (curveChartOverlapRightHom_pivotCoeff_isUnit i k u₂ e₂ r₂ hk).unit

private abbrev curveChartOverlapLeftHom (i k : Fin genericHypersurfaceCurveCover.m)
    (u₁ : Fin 6) (e₁ : Fin 7) (r₁ : Fin 4)
    (hi : hypersurfaceCoverIndexEquiv i = Sum.inl (u₁, e₁, r₁)) :=
  curveChartOverlapPolyHom i k i u₁ e₁ r₁ hi inf_le_left

private theorem curveChartOverlapLamAway_isUnit (u₁ u₂ : Fin 6) (e₁ e₂ : Fin 7) (r₁ r₂ : Fin 4) :
    IsUnit (curveChartOverlapLamAway u₁ u₂ e₁ e₂ r₁ r₂) := by
  let f12 := chartDenomHom u₁ e₁ r₁ * chartDenomHom u₂ e₂ r₂
  let hf12 : f12 ∈ hypersurfaceGrading (chartDenomDeg r₁ + chartDenomDeg r₂) :=
    SetLike.mul_mem_graded (chartDenomHom_mem_grading u₁ e₁ r₁) (chartDenomHom_mem_grading u₂ e₂ r₂)
  let lamInvAway : HomogeneousLocalization.Away hypersurfaceGrading f12 :=
    HomogeneousLocalization.Away.mk hypersurfaceGrading hf12 1
      (chartDenomHom u₁ e₁ r₁ * (homogX u₁ * chartDenomFactor e₂ r₂)) (by
        have h := SetLike.mul_mem_graded
          (chartDenomHom_mem_grading u₁ e₁ r₁)
          (SetLike.mul_mem_graded (homogX_mem u₁) (chartDenomFactor_mem_grading e₂ r₂))
        simpa only [one_smul, chartDenomDeg] using h)
  refine isUnit_iff_exists_inv.mpr ⟨lamInvAway, ?_⟩
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  dsimp only [lamInvAway, curveChartOverlapLamAway]
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one, f12]
  rw [chartDenomHom_eq_mul_factor u₁ e₁ r₁, chartDenomHom_eq_mul_factor u₂ e₂ r₂]
  have hring : ∀ {R : Type} [CommRing R] (X₁ X₂ G₁ G₂ : R),
      (X₂ * G₁ * (X₂ * G₂)) * ((X₁ * G₁) * (X₁ * G₂)) =
        (X₁ * G₁ * (X₂ * G₂)) * (X₁ * G₁ * (X₂ * G₂)) := fun X₁ X₂ G₁ G₂ ↦ by ring
  exact hring (R := HypersurfaceHomogRing) (homogX u₁) (homogX u₂)
    (chartDenomFactor e₁ r₁) (chartDenomFactor e₂ r₂)

private theorem awayMap_overlap_scale_mk
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedRing 𝒜]
    {x₁ x₂ f₁ f₂ g₁ g₂ q : A} {df₁ df₂ dg₁ dg₂ d : ℕ}
    (hx₁ : x₁ ∈ 𝒜 1) (hx₂ : x₂ ∈ 𝒜 1)
    (hf₁ : f₁ ∈ 𝒜 df₁) (hf₂ : f₂ ∈ 𝒜 df₂)
    (hg₁ : g₁ ∈ 𝒜 dg₁) (hg₂ : g₂ ∈ 𝒜 dg₂)
    (hfg₁ : f₁ = x₁ * g₁) (hfg₂ : f₂ = x₂ * g₂)
    {hlam : x₂ * g₁ * f₂ ∈ 𝒜 (1 • (df₁ + df₂))}
    (hq : q ∈ 𝒜 (d • 1)) :
    HomogeneousLocalization.awayMap 𝒜 hf₂ rfl
      (HomogeneousLocalization.awayMap 𝒜 hg₁ hfg₁ (HomogeneousLocalization.Away.mk 𝒜 hx₁ d q hq)) =
    (HomogeneousLocalization.Away.mk 𝒜
        (SetLike.mul_mem_graded hf₁ hf₂) 1 (x₂ * g₁ * f₂) hlam) ^ d *
      HomogeneousLocalization.awayMap 𝒜 hf₁ (mul_comm f₁ f₂)
        (HomogeneousLocalization.awayMap 𝒜 hg₂ hfg₂ (HomogeneousLocalization.Away.mk 𝒜 hx₂ d q hq)) := by
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk]
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one]
  change (f₁ * f₂) ^ d * (f₁ * f₂) ^ d * (q * g₁ ^ d * f₂ ^ d) =
    (f₁ * f₂) ^ d * ((x₂ * g₁ * f₂) ^ d * (q * g₂ ^ d * f₁ ^ d))
  simp only [hfg₂, mul_pow]; ring

private theorem awayMap_overlap_scale
    {u₁ u₂ : Fin 6} {f₁ f₂ g₁ g₂ : HypersurfaceHomogRing}
    {df₁ df₂ dg₁ dg₂ d : ℕ}
    (hf₁ : f₁ ∈ hypersurfaceGrading df₁) (hf₂ : f₂ ∈ hypersurfaceGrading df₂)
    (hg₁ : g₁ ∈ hypersurfaceGrading dg₁) (hg₂ : g₂ ∈ hypersurfaceGrading dg₂)
    (hfg₁ : f₁ = homogX u₁ * g₁) (hfg₂ : f₂ = homogX u₂ * g₂)
    {hlam : homogX u₂ * g₁ * f₂ ∈ hypersurfaceGrading (1 • (df₁ + df₂))}
    {p : MvPolynomial (Fin 6) PfaffianField} (hp : p.IsHomogeneous d) :
    HomogeneousLocalization.awayMap hypersurfaceGrading hf₂ rfl
      (HomogeneousLocalization.awayMap hypersurfaceGrading hg₁ hfg₁ (dehomogHom u₁ p)) =
    (HomogeneousLocalization.Away.mk hypersurfaceGrading
        (SetLike.mul_mem_graded hf₁ hf₂) 1 (homogX u₂ * g₁ * f₂) hlam) ^ d *
      HomogeneousLocalization.awayMap hypersurfaceGrading hf₁ (mul_comm f₁ f₂)
        (HomogeneousLocalization.awayMap hypersurfaceGrading hg₂ hfg₂ (dehomogHom u₂ p)) := by
  have hL := congrArg (fun z ↦ HomogeneousLocalization.awayMap hypersurfaceGrading hf₂ rfl
    (HomogeneousLocalization.awayMap hypersurfaceGrading hg₁ hfg₁ z))
    (dehomogHom_of_isHomogeneous u₁ hp)
  have hR := congrArg (fun z ↦ (HomogeneousLocalization.Away.mk hypersurfaceGrading
      (SetLike.mul_mem_graded hf₁ hf₂) 1 (homogX u₂ * g₁ * f₂) hlam) ^ d *
    HomogeneousLocalization.awayMap hypersurfaceGrading hf₁ (mul_comm f₁ f₂)
      (HomogeneousLocalization.awayMap hypersurfaceGrading hg₂ hfg₂ z))
    (dehomogHom_of_isHomogeneous u₂ hp)
  exact hL.trans ((awayMap_overlap_scale_mk (homogX_mem u₁) (homogX_mem u₂) hf₁ hf₂ hg₁ hg₂
    hfg₁ hfg₂ _).trans hR.symm)

private theorem curveChartOverlap_scale (i k : Fin genericHypersurfaceCurveCover.m)
    (u₁ u₂ : Fin 6) (e₁ e₂ : Fin 7) (r₁ r₂ : Fin 4)
    (hi : hypersurfaceCoverIndexEquiv i = Sum.inl (u₁, e₁, r₁))
    (hk : hypersurfaceCoverIndexEquiv k = Sum.inl (u₂, e₂, r₂))
    {d : ℕ} {p : MvPolynomial (Fin 6) PfaffianField} (hp : p.IsHomogeneous d) :
    curveChartOverlapLeftHom i k u₁ e₁ r₁ hi p =
      (awayToTopSec (chartDenomHom u₁ e₁ r₁ * chartDenomHom u₂ e₂ r₂)
        (curveChartOverlapOpen_eq i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk)
        (curveChartOverlapLamAway u₁ u₂ e₁ e₂ r₁ r₂)) ^ d *
      curveChartOverlapRightHom i k u₂ e₂ r₂ hk p := by
  let D := affineIntersectionCoverSystem genericHypersurfaceCurveCover
  let hUi := curveChartOpen_eq i u₁ e₁ r₁ hi
  let hUk := curveChartOpen_eq k u₂ e₂ r₂ hk
  let hUik := curveChartOverlapOpen_eq i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk
  let hleL := OrderHomClass.mono D.open_
    (inf_le_left : affineChartLabel genericHypersurfaceCurveCover i ⊓
      affineChartLabel genericHypersurfaceCurveCover k ≤
      affineChartLabel genericHypersurfaceCurveCover i)
  let hleR := OrderHomClass.mono D.open_
    (inf_le_right : affineChartLabel genericHypersurfaceCurveCover i ⊓
      affineChartLabel genericHypersurfaceCurveCover k ≤
      affineChartLabel genericHypersurfaceCurveCover k)
  let f12 := chartDenomHom u₁ e₁ r₁ * chartDenomHom u₂ e₂ r₂
  have hresL := awayToTopSec_res (chartDenomHom_mem_grading u₂ e₂ r₂) rfl hUi hUik hleL
  have hresR := awayToTopSec_res (chartDenomHom_mem_grading u₁ e₁ r₁)
    (mul_comm (chartDenomHom u₁ e₁ r₁) (chartDenomHom u₂ e₂ r₂)) hUk hUik hleR
  have hfi : curveChartOverlapLeftHom i k u₁ e₁ r₁ hi p = awayToTopSec f12 hUik
      (HomogeneousLocalization.awayMap hypersurfaceGrading (chartDenomHom_mem_grading u₂ e₂ r₂) rfl
        (HomogeneousLocalization.awayMap hypersurfaceGrading
          (chartDenomFactor_mem_grading e₁ r₁)
          (chartDenomHom_eq_mul_factor u₁ e₁ r₁)
          (dehomogHom u₁ p))) :=
    RingHom.congr_fun hresL _
  have hfk : curveChartOverlapRightHom i k u₂ e₂ r₂ hk p = awayToTopSec f12 hUik
      (HomogeneousLocalization.awayMap hypersurfaceGrading (chartDenomHom_mem_grading u₁ e₁ r₁)
        (mul_comm _ _)
        (HomogeneousLocalization.awayMap hypersurfaceGrading
          (chartDenomFactor_mem_grading e₂ r₂)
          (chartDenomHom_eq_mul_factor u₂ e₂ r₂)
          (dehomogHom u₂ p))) :=
    RingHom.congr_fun hresR _
  rw [hfi, hfk]
  change awayToTopSec f12 hUik _ =
    (awayToTopSec f12 hUik (curveChartOverlapLamAway u₁ u₂ e₁ e₂ r₁ r₂)) ^ d *
      awayToTopSec f12 hUik _
  rw [← (awayToTopSec f12 hUik).map_pow, ← (awayToTopSec f12 hUik).map_mul]
  exact congrArg (awayToTopSec f12 hUik)
    (awayMap_overlap_scale
      (chartDenomHom_mem_grading u₁ e₁ r₁) (chartDenomHom_mem_grading u₂ e₂ r₂)
      (chartDenomFactor_mem_grading e₁ r₁) (chartDenomFactor_mem_grading e₂ r₂)
      (chartDenomHom_eq_mul_factor u₁ e₁ r₁) (chartDenomHom_eq_mul_factor u₂ e₂ r₂) hp)

private theorem curveChartThreeEqGenerators_inl (i : Fin genericHypersurfaceCurveCover.m)
    (u : Fin 6) (e : Fin 7) (r : Fin 4)
    (hi : hypersurfaceCoverIndexEquiv i = Sum.inl (u, e, r)) :
    curveChartThreeEqGenerators i =
      fun m ↦ curveChartPolyHom u e r (curveChartOpen_eq i u e r hi)
        (curveGenPoly (threeEqIdx e r m)) := by
  unfold curveChartThreeEqGenerators
  split
  · rename_i u' e' r' h'
    have heq := hi.symm.trans h'
    injection heq with heq'
    cases heq'
    rfl
  · rename_i k' h'; cases hi.symm.trans h'

private theorem ideal_span_mul_det_eq_top {R : Type*} [CommRing R] {n : ℕ}
    {v w : Fin n → R} (hvw : v = w) {D M : Matrix (Fin n) (Fin n) R}
    (hD : IsUnit D.det) (hM : Ideal.span (Set.range w ∪ {M.det}) = ⊤) :
    Ideal.span (Set.range v ∪ {(D * M).det}) = ⊤ := by
  subst hvw
  rw [Matrix.det_mul, eq_top_iff, ← hM, Ideal.span_le]
  rintro x (hx | rfl)
  · exact Ideal.subset_span (Set.mem_union_left _ hx)
  · rcases hD with ⟨u_d, hud⟩
    have hmem : (↑(u_d⁻¹) : R) * (D.det * M.det) ∈
        Ideal.span (Set.range v ∪ {D.det * M.det}) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_union_right _ rfl))
    exact SetLike.mem_coe.mpr (by
      simpa only [← hud, ← mul_assoc, Units.inv_mul, one_mul] using hmem)

private theorem curveOverlap_transition_abstract
    {R : Type*} [CommRing R]
    (fi fk : MvPolynomial (Fin 6) PfaffianField →+* R)
    (lam : R) (hlam_unit : IsUnit lam)
    (hscale : ∀ {d : ℕ} {p : MvPolynomial (Fin 6) PfaffianField},
      p.IsHomogeneous d → fi p = lam ^ d * fk p)
    (hFk : fk pfaffianGenericF = 0)
    (e₁ e₂ : Fin 7) (r₁ r₂ : Fin 4)
    (hB₁_i : IsUnit (fi (pivotB e₁)))
    (hA₁_i : IsUnit (fi (pivotCoeffPoly e₁ r₁)))
    (hB₂_k : IsUnit (fk (pivotB e₂)))
    (hA₂_k : IsUnit (fk (pivotCoeffPoly e₂ r₂))) :
    let M := Matrix.diagonal (fun m : Fin 3 ↦ lam ^ curveGenDeg (threeEqIdx e₁ r₁ m)) *
      threeEqTransitionMatrix ((familyB genericParameters).map fk)
        (familyHypersurfaceCoefficients fk genericParameters)
        (familyQuadricCoefficient fk genericParameters)
        e₁ r₁ e₂ r₂ hB₂_k.unit hA₂_k.unit
    (fun m ↦ fi (curveGenPoly (threeEqIdx e₁ r₁ m))) =
      M.mulVec (fun m ↦ fk (curveGenPoly (threeEqIdx e₂ r₂ m))) ∧
    Ideal.span (Set.range (fun m ↦ fk (curveGenPoly (threeEqIdx e₂ r₂ m))) ∪ {M.det}) = ⊤ := by
  have hrelk := family_hypersurface_relation fk genericParameters (by
    rw [← generic_incidence_equation]; exact hFk)
  let uB₂ := hB₂_k.unit
  let uA₂ := hA₂_k.unit
  have hB₁_k : IsUnit (fk (pivotB e₁)) := by
    have h := hscale (show (pivotB e₁).IsHomogeneous 2 from
      familyB_homogeneous genericParameters (B7Pairs e₁).1 (B7Pairs e₁).2)
    rw [h] at hB₁_i
    exact isUnit_of_mul_isUnit_right hB₁_i
  have hA₁_k : IsUnit (fk (pivotCoeffPoly e₁ r₁)) := by
    have h := hscale (pivotCoeffPoly_isHomogeneous e₁ r₁)
    rw [h] at hA₁_i
    exact isUnit_of_mul_isUnit_right hA₁_i
  have hgen_eq : ∀ (e : Fin 7) (r : Fin 4),
      (fun m ↦ fk (curveGenPoly (threeEqIdx e r m))) =
        threeEqGenerators ((familyB genericParameters).map fk) (fk (familyQ genericParameters)) e r :=
    fun e r ↦ funext fun m ↦ map_curveGenPoly fk (threeEqIdx e r m)
  let M0 := threeEqTransitionMatrix ((familyB genericParameters).map fk)
    (familyHypersurfaceCoefficients fk genericParameters)
    (familyQuadricCoefficient fk genericParameters) e₁ r₁ e₂ r₂ uB₂ uA₂
  let diagM := Matrix.diagonal (fun m : Fin 3 ↦ lam ^ curveGenDeg (threeEqIdx e₁ r₁ m))
  have huB1_eq : (↑hB₁_k.unit : R) =
      ((familyB genericParameters).map fk) (B7Pairs e₁).1 (B7Pairs e₁).2 := by
    rw [IsUnit.unit_spec, Matrix.map_apply]; rfl
  have huB2_eq : (↑uB₂ : R) =
      ((familyB genericParameters).map fk) (B7Pairs e₂).1 (B7Pairs e₂).2 := by
    rw [IsUnit.unit_spec, Matrix.map_apply]; rfl
  have hmulVec0 : M0.mulVec (fun m ↦ fk (curveGenPoly (threeEqIdx e₂ r₂ m))) =
      fun m ↦ fk (curveGenPoly (threeEqIdx e₁ r₁ m)) := by
    rw [hgen_eq e₂ r₂, hgen_eq e₁ r₁]
    exact threeEqTransitionMatrix_mulVec ((familyB genericParameters).map fk)
      (map_familyB_diag fk) (map_familyB_skew fk)
      (familyHypersurfaceCoefficients fk genericParameters)
      (familyQuadricCoefficient fk genericParameters)
      (fk (familyQ genericParameters)) hrelk e₁ r₁ e₂ r₂ uB₂ uA₂
      huB2_eq (map_pivotCoeffPoly fk e₂ r₂)
  dsimp only
  constructor
  · rw [← Matrix.mulVec_mulVec, hmulVec0]
    funext m
    exact (hscale (curveGenPoly_isHomogeneous (threeEqIdx e₁ r₁ m))).trans
      (Matrix.mulVec_diagonal (fun r : Fin 3 ↦ lam ^ curveGenDeg (threeEqIdx e₁ r₁ r))
        (fun r ↦ fk (curveGenPoly (threeEqIdx e₁ r₁ r))) m).symm
  · have hdet0 := threeEqTransitionMatrix_det_unit_mod_generators
      ((familyB genericParameters).map fk)
      (map_familyB_diag fk) (map_familyB_skew fk)
      (familyHypersurfaceCoefficients fk genericParameters)
      (familyQuadricCoefficient fk genericParameters)
      (fk (familyQ genericParameters)) hrelk
      e₁ r₁ hB₁_k.unit hA₁_k.unit huB1_eq (map_pivotCoeffPoly fk e₁ r₁)
      e₂ r₂ uB₂ uA₂ huB2_eq (map_pivotCoeffPoly fk e₂ r₂)
    have hdiag_unit : IsUnit diagM.det := by
      rw [Matrix.det_diagonal]
      exact IsUnit.prod_univ_iff.mpr fun m ↦ hlam_unit.pow _
    exact ideal_span_mul_det_eq_top (hgen_eq e₂ r₂) hdiag_unit hdet0

private theorem eq_and_ideal_congr {R : Type*} [CommRing R] {M : Matrix (Fin 3) (Fin 3) R}
    {tL tL' tR tR' : Fin 3 → R} (hL : tL = tL') (hR : tR = tR')
    (h : tL' = M.mulVec tR' ∧ Ideal.span (Set.range tR' ∪ {M.det}) = ⊤) :
    tL = M.mulVec tR ∧ Ideal.span (Set.range tR ∪ {M.det}) = ⊤ := by
  subst hL; subst hR; exact h

/-- On every pairwise overlap of two curve charts `i = (u₁, e₁, r₁)` and `k = (u₂, e₂, r₂)`, the
explicit `3 × 3` transition matrix relates the restricted 3-equation generators AND has unit
determinant modulo the generators! -/
theorem curveChartOverlapTransition_spec
    (i k : Fin genericHypersurfaceCurveCover.m)
    (u₁ u₂ : Fin 6) (e₁ e₂ : Fin 7) (r₁ r₂ : Fin 4)
    (hi : hypersurfaceCoverIndexEquiv i = Sum.inl (u₁, e₁, r₁))
    (hk : hypersurfaceCoverIndexEquiv k = Sum.inl (u₂, e₂, r₂)) :
    let D := affineIntersectionCoverSystem genericHypersurfaceCurveCover
    let hleL : affineChartLabel genericHypersurfaceCurveCover i ⊓
        affineChartLabel genericHypersurfaceCurveCover k ≤
        affineChartLabel genericHypersurfaceCurveCover i := inf_le_left
    let hleR : affineChartLabel genericHypersurfaceCurveCover i ⊓
        affineChartLabel genericHypersurfaceCurveCover k ≤
        affineChartLabel genericHypersurfaceCurveCover k := inf_le_right
    let tL := fun m ↦ secPullback
      (f := genericHypersurfaceScheme.homOfLE (OrderHomClass.mono D.open_ hleL))
      (sY := (D.open_ (affineChartLabel genericHypersurfaceCurveCover i)).ι ≫
        genericHypersurfaceToGenericField)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)
      (curveChartThreeEqGenerators i m)
    let tR := fun m ↦ secPullback
      (f := genericHypersurfaceScheme.homOfLE (OrderHomClass.mono D.open_ hleR))
      (sY := (D.open_ (affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
        genericHypersurfaceToGenericField)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)
      (curveChartThreeEqGenerators k m)
    let M := curveChartOverlapTransitionMatrix i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk
    tL = M.mulVec tR ∧ Ideal.span (Set.range tR ∪ {M.det}) = ⊤ := by
  dsimp only
  have hgen_i : (fun m ↦ secPullback
      (f := genericHypersurfaceScheme.homOfLE (OrderHomClass.mono
        (affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (inf_le_left : affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k ≤
          affineChartLabel genericHypersurfaceCurveCover i)))
      (sY := ((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (affineChartLabel genericHypersurfaceCurveCover i)).ι ≫
        genericHypersurfaceToGenericField)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)
      (curveChartThreeEqGenerators i m)) =
      fun m ↦ curveChartOverlapLeftHom i k u₁ e₁ r₁ hi (curveGenPoly (threeEqIdx e₁ r₁ m)) := by
    funext m
    rw [curveChartThreeEqGenerators_inl i u₁ e₁ r₁ hi]
    rfl
  have hgen_k : (fun m ↦ secPullback
      (f := genericHypersurfaceScheme.homOfLE (OrderHomClass.mono
        (affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (inf_le_right : affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k ≤
          affineChartLabel genericHypersurfaceCurveCover k)))
      (sY := ((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
        (affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
        genericHypersurfaceToGenericField)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)
      (curveChartThreeEqGenerators k m)) =
      fun m ↦ curveChartOverlapRightHom i k u₂ e₂ r₂ hk (curveGenPoly (threeEqIdx e₂ r₂ m)) := by
    funext m
    rw [curveChartThreeEqGenerators_inl k u₂ e₂ r₂ hk]
    rfl
  exact eq_and_ideal_congr hgen_i hgen_k (curveOverlap_transition_abstract
    (curveChartOverlapLeftHom i k u₁ e₁ r₁ hi)
    (curveChartOverlapRightHom i k u₂ e₂ r₂ hk)
    (awayToTopSec (chartDenomHom u₁ e₁ r₁ * chartDenomHom u₂ e₂ r₂)
      (curveChartOverlapOpen_eq i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk)
      (curveChartOverlapLamAway u₁ u₂ e₁ e₂ r₁ r₂))
    ((curveChartOverlapLamAway_isUnit u₁ u₂ e₁ e₂ r₁ r₂).map _)
    (fun hp ↦ curveChartOverlap_scale i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk hp)
    ((congrArg (openRestrictHom genericHypersurfaceToGenericField _)
      (curveChartPolyHom_pfaffianGenericF u₂ e₂ r₂ (curveChartOpen_eq k u₂ e₂ r₂ hk))).trans
      (map_zero _))
    e₁ e₂ r₁ r₂
    ((curveChartPolyHom_pivotB_isUnit u₁ e₁ r₁ (curveChartOpen_eq i u₁ e₁ r₁ hi)).map
      (openRestrictHom genericHypersurfaceToGenericField _))
    ((curveChartPolyHom_pivotCoeff_isUnit u₁ e₁ r₁ (curveChartOpen_eq i u₁ e₁ r₁ hi)).map
      (openRestrictHom genericHypersurfaceToGenericField _))
    (curveChartOverlapRightHom_pivotB_isUnit i k u₂ e₂ r₂ hk)
    (curveChartOverlapRightHom_pivotCoeff_isUnit i k u₂ e₂ r₂ hk))

/-- Local normalized codimension-3 fundamental class `[C_L ∩ U_i] ∈ H^6_{dR, C_L}(U_i)` on every
chart `i` of the 174-chart cover `genericHypersurfaceCurveCover` of `X_L`. -/
def curveChartLocalClass (i : Fin genericHypersurfaceCurveCover.m) :
    (finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
      genericCurveComplementCover).Support genericHypersurfaceToGenericField
      (affineChartLabel genericHypersurfaceCurveCover i) 6 :=
  codim3GeneratorClass (K := GenericField) (cK := OreLocalization.instCommRing)
    (FractionRing.field ParamPoly) rfl inferInstance
    (finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
      genericCurveComplementCover) genericHypersurfaceToGenericField
    (affineChartLabel genericHypersurfaceCurveCover i)
    (affineChartLabel_isAffine_top genericHypersurfaceCurveCover i)
    (curveChartThreeEqGenerators i) (curveChartThreeEq_complement i)

/-- **Full 174 × 174 overlap compatibility** of the codimension-3 local fundamental classes on `X_L`!
Every curve–curve overlap uses `curveChartOverlapTransition_spec` +
`localRegularImmersionClass_eq_of_matrix_mod_generators`; every overlap involving a complement chart
vanishes identically by `H_dR_support_vanish_of_isIso`! -/
theorem curveChartLocalClass_compatible
    (hp : ∀ i k : Fin genericHypersurfaceCurveCover.m,
      RegularImmersionOpenPurity
        (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
          (affineChartLabel genericHypersurfaceCurveCover i ⊓
            affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
          genericHypersurfaceToGenericField)
        (genericHypersurfaceScheme.homOfLE
          ((finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
            genericCurveComplementCover).open_le
            (affineChartLabel genericHypersurfaceCurveCover i ⊓
              affineChartLabel genericHypersurfaceCurveCover k))).opensRange 6)
    (i k : Fin genericHypersurfaceCurveCover.m) :
    (finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
      genericCurveComplementCover).supportRestrict genericHypersurfaceToGenericField
      inf_le_left 6 (curveChartLocalClass i) =
    (finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
      genericCurveComplementCover).supportRestrict genericHypersurfaceToGenericField
      inf_le_right 6 (curveChartLocalClass k) := by
  let D := affineIntersectionCoverSystem genericHypersurfaceCurveCover
  let E := D.complementSystem genericCurveComplement genericCurveComplementCover
  let J := finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
    genericCurveComplementCover
  let Uik := D.open_ (affineChartLabel genericHypersurfaceCurveCover i ⊓
    affineChartLabel genericHypersurfaceCurveCover k)
  let W := genericCurveComplement
  have hcart : ∀ {A B : LowerSet (AffineIntersectionIndex.{0} genericHypersurfaceCurveCover.m)},
      B ≤ A → E.open_ B = E.open_ A ⊓ D.open_ B := by
    intro A B hBA
    change W ⊓ D.open_ B = (W ⊓ D.open_ A) ⊓ D.open_ B
    rw [inf_assoc, inf_eq_right.mpr (OrderHomClass.mono D.open_ hBA)]
  rcases hi : hypersurfaceCoverIndexEquiv i with ⟨u₁, e₁, r₁⟩ | j₁
  · rcases hk : hypersurfaceCoverIndexEquiv k with ⟨u₂, e₂, r₂⟩ | j₂
    · obtain ⟨htrans, hdet⟩ := curveChartOverlapTransition_spec i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk
      have hres := generatorClass_compat_of_transitionMatrix_mod_generators_codim3
        (K := GenericField) (cK := OreLocalization.instCommRing)
        (FractionRing.field ParamPoly) rfl inferInstance
        (finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
          genericCurveComplementCover)
        genericHypersurfaceToGenericField
        (inf_le_left : affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k ≤
          affineChartLabel genericHypersurfaceCurveCover i)
        (inf_le_right : affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k ≤
          affineChartLabel genericHypersurfaceCurveCover k)
        (affineChartLabel_isAffine_top genericHypersurfaceCurveCover i)
        (affineChartLabel_isAffine_top genericHypersurfaceCurveCover k)
        (affineChartLabel_inf_isAffine_top genericHypersurfaceCurveCover i k)
        (hcart inf_le_left) (hcart inf_le_right)
        (curveChartThreeEqGenerators i) (curveChartThreeEqGenerators k)
        (curveChartThreeEq_complement i) (curveChartThreeEq_complement k)
        (curveChartOverlapTransitionMatrix i k u₁ u₂ e₁ e₂ r₁ r₂ hi hk)
        hdet htrans (hp i k)
      have hL : curveChartLocalClass i =
          codim3GeneratorClass (K := GenericField) (cK := OreLocalization.instCommRing)
            (FractionRing.field ParamPoly) rfl inferInstance
            (finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
              genericCurveComplementCover)
            genericHypersurfaceToGenericField
            (affineChartLabel genericHypersurfaceCurveCover i)
            (affineChartLabel_isAffine_top genericHypersurfaceCurveCover i)
            (curveChartThreeEqGenerators i) (curveChartThreeEq_complement i) := rfl
      have hR : curveChartLocalClass k =
          codim3GeneratorClass (K := GenericField) (cK := OreLocalization.instCommRing)
            (FractionRing.field ParamPoly) rfl inferInstance
            (finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
              genericCurveComplementCover)
            genericHypersurfaceToGenericField
            (affineChartLabel genericHypersurfaceCurveCover k)
            (affineChartLabel_isAffine_top genericHypersurfaceCurveCover k)
            (curveChartThreeEqGenerators k) (curveChartThreeEq_complement k) := rfl
      rw [hL, hR]
      exact hres
    · have hle : Uik ≤ W := by
        refine (OrderHomClass.mono D.open_ inf_le_right).trans
          ((affineIntersection_open_chart genericHypersurfaceCurveCover k).le.trans ?_)
        change Proj.basicOpen hypersurfaceGrading (hypersurfaceCoverElem k) ≤ W
        simp only [hypersurfaceCoverElem, hk]
        exact le_iSup (fun j : Fin 6 ↦ Proj.basicOpen hypersurfaceGrading (curveGenHom j)) j₂
      have hQO : E.open_ (affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k) = Uik := inf_eq_right.mpr hle
      exact (J.support_subsingleton_of_open_eq genericHypersurfaceToGenericField
        (affineChartLabel genericHypersurfaceCurveCover i ⊓
          affineChartLabel genericHypersurfaceCurveCover k) hQO 6).elim _ _
  · have hle : Uik ≤ W := by
      refine (OrderHomClass.mono D.open_ inf_le_left).trans
        ((affineIntersection_open_chart genericHypersurfaceCurveCover i).le.trans ?_)
      change Proj.basicOpen hypersurfaceGrading (hypersurfaceCoverElem i) ≤ W
      simp only [hypersurfaceCoverElem, hi]
      exact le_iSup (fun j : Fin 6 ↦ Proj.basicOpen hypersurfaceGrading (curveGenHom j)) j₁
    have hQO : E.open_ (affineChartLabel genericHypersurfaceCurveCover i ⊓
        affineChartLabel genericHypersurfaceCurveCover k) = Uik := inf_eq_right.mpr hle
    exact (J.support_subsingleton_of_open_eq genericHypersurfaceToGenericField
      (affineChartLabel genericHypersurfaceCurveCover i ⊓
        affineChartLabel genericHypersurfaceCurveCover k) hQO 6).elim _ _

/-- The global glued codimension-3 supported fundamental class `[C_L] ∈ H^6_{dR, C_L}(X_L)`
assembled from the 174-chart three-equation cover and explicit `3 × 3` transition matrices! -/
def genericCurveGluedFundamentalClass
    (hbase : ∀ b : AffineIntersectionIndex.{0} genericHypersurfaceCurveCover.m, ∀ d, d < 6 →
      Subsingleton ((finiteAffineSupportInclusion genericHypersurfaceCurveCover
        genericCurveComplement genericCurveComplementCover).Support
        genericHypersurfaceToGenericField (LowerSet.Iic b) d))
    (hp : ∀ i k : Fin genericHypersurfaceCurveCover.m,
      RegularImmersionOpenPurity
        (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
          (affineChartLabel genericHypersurfaceCurveCover i ⊓
            affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
          genericHypersurfaceToGenericField)
        (genericHypersurfaceScheme.homOfLE
          ((finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
            genericCurveComplementCover).open_le
            (affineChartLabel genericHypersurfaceCurveCover i ⊓
              affineChartLabel genericHypersurfaceCurveCover k))).opensRange 6) :
    H_dR_support (j := genericCurveComplement.ι) (sX := genericHypersurfaceToGenericField)
      rfl ⟨genericHypersurfaceCurveCover⟩ ⟨genericCurveComplementCover⟩ 6 :=
  gluedFundamentalClass genericHypersurfaceToGenericField genericHypersurfaceCurveCover
    genericCurveComplement genericCurveComplementCover
    ⟨genericHypersurfaceCurveCover⟩ ⟨genericCurveComplementCover⟩ 6
    hbase curveChartLocalClass (curveChartLocalClass_compatible hp)

theorem genericCurveGluedFundamentalClass_restrict
    (hbase : ∀ b : AffineIntersectionIndex.{0} genericHypersurfaceCurveCover.m, ∀ d, d < 6 →
      Subsingleton ((finiteAffineSupportInclusion genericHypersurfaceCurveCover
        genericCurveComplement genericCurveComplementCover).Support
        genericHypersurfaceToGenericField (LowerSet.Iic b) d))
    (hp : ∀ i k : Fin genericHypersurfaceCurveCover.m,
      RegularImmersionOpenPurity
        (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
          (affineChartLabel genericHypersurfaceCurveCover i ⊓
            affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
          genericHypersurfaceToGenericField)
        (genericHypersurfaceScheme.homOfLE
          ((finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
            genericCurveComplementCover).open_le
            (affineChartLabel genericHypersurfaceCurveCover i ⊓
              affineChartLabel genericHypersurfaceCurveCover k))).opensRange 6)
    (i : Fin genericHypersurfaceCurveCover.m) :
    finiteAffineSupportRestrict genericHypersurfaceCurveCover genericCurveComplement
      genericCurveComplementCover genericHypersurfaceToGenericField
      ⟨genericHypersurfaceCurveCover⟩ ⟨genericCurveComplementCover⟩ 6 i
      (genericCurveGluedFundamentalClass hbase hp) = curveChartLocalClass i :=
  gluedFundamentalClass_restrict genericHypersurfaceToGenericField genericHypersurfaceCurveCover
    genericCurveComplement genericCurveComplementCover
    ⟨genericHypersurfaceCurveCover⟩ ⟨genericCurveComplementCover⟩ 6
    hbase curveChartLocalClass (curveChartLocalClass_compatible hp) i

/-- Ambient global de Rham class `[C_L] ∈ H^6_{dR}(X_L / L)` obtained by forgetting support. -/
def genericCurveGluedFundamentalClass_to_H_dR
    (hbase : ∀ b : AffineIntersectionIndex.{0} genericHypersurfaceCurveCover.m, ∀ d, d < 6 →
      Subsingleton ((finiteAffineSupportInclusion genericHypersurfaceCurveCover
        genericCurveComplement genericCurveComplementCover).Support
        genericHypersurfaceToGenericField (LowerSet.Iic b) d))
    (hp : ∀ i k : Fin genericHypersurfaceCurveCover.m,
      RegularImmersionOpenPurity
        (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
          (affineChartLabel genericHypersurfaceCurveCover i ⊓
            affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
          genericHypersurfaceToGenericField)
        (genericHypersurfaceScheme.homOfLE
          ((finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
            genericCurveComplementCover).open_le
            (affineChartLabel genericHypersurfaceCurveCover i ⊓
              affineChartLabel genericHypersurfaceCurveCover k))).opensRange 6) :
    H_dR genericHypersurfaceToGenericField ⟨genericHypersurfaceCurveCover⟩ 6 :=
  gluedFundamentalClass_to_H_dR genericHypersurfaceToGenericField genericHypersurfaceCurveCover
    genericCurveComplement genericCurveComplementCover
    ⟨genericHypersurfaceCurveCover⟩ ⟨genericCurveComplementCover⟩ 6
    hbase curveChartLocalClass (curveChartLocalClass_compatible hp)

/-- The ambient global class `[C_L] ∈ H^6_{dR}(X_L / L)` restricts to zero on `X_L \ C_L`. -/
theorem pullback_genericCurveGluedFundamentalClass_to_H_dR
    (hbase : ∀ b : AffineIntersectionIndex.{0} genericHypersurfaceCurveCover.m, ∀ d, d < 6 →
      Subsingleton ((finiteAffineSupportInclusion genericHypersurfaceCurveCover
        genericCurveComplement genericCurveComplementCover).Support
        genericHypersurfaceToGenericField (LowerSet.Iic b) d))
    (hp : ∀ i k : Fin genericHypersurfaceCurveCover.m,
      RegularImmersionOpenPurity
        (((affineIntersectionCoverSystem genericHypersurfaceCurveCover).open_
          (affineChartLabel genericHypersurfaceCurveCover i ⊓
            affineChartLabel genericHypersurfaceCurveCover k)).ι ≫
          genericHypersurfaceToGenericField)
        (genericHypersurfaceScheme.homOfLE
          ((finiteAffineSupportInclusion genericHypersurfaceCurveCover genericCurveComplement
            genericCurveComplementCover).open_le
            (affineChartLabel genericHypersurfaceCurveCover i ⊓
              affineChartLabel genericHypersurfaceCurveCover k))).opensRange 6) :
    H_dR_pullback (f := genericCurveComplement.ι) (sY := genericHypersurfaceToGenericField) rfl
      ⟨genericCurveComplementCover⟩ ⟨genericHypersurfaceCurveCover⟩ 6
      (genericCurveGluedFundamentalClass_to_H_dR hbase hp) = 0 :=
  pullback_gluedFundamentalClass_to_H_dR genericHypersurfaceToGenericField
    genericHypersurfaceCurveCover genericCurveComplement genericCurveComplementCover
    ⟨genericHypersurfaceCurveCover⟩ ⟨genericCurveComplementCover⟩ 6
    hbase curveChartLocalClass (curveChartLocalClass_compatible hp)

end GenericHypersurfaceThreeEquations

end QcrCurveSmooth
