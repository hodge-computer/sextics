import Proposal.QcrGysinBTMonicFractions
import Proposal.QcrSeedTraceFinal
import HodgeComputer.Constructions.CechDeRham.PermRegularTools
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Homogeneous monic cover and bounded quotient coordinates

The generic fiber is nonzero by the frozen rank-eighty reciprocal-fiber equivalence.
Projection torsion is excluded by elimination modulo a nonzero base polynomial and
flatness of the existing étale coordinate charts. Minimal polynomials on the reciprocal
chart give the coefficient degree bounds by the rational-function degree at infinity.

The homogeneous equations define a six-open affine cover of projective five-space over
`PfaffianField`. Separate monic quotients have the bounded monomial basis in any number
of variables. First denominators identify the common annihilator. Regularity is proved
on nonzero free modules; weak regularity also includes the zero module.

## Public declarations

All names below belong to `QcrGysinBTMonicCover`.

- `curveFiberAlgebra_nontrivial`
- `fiberMonicDegree_pos`
- `curveAffineRing0_torsionFree`
- `curveAffine0ToFiber_injective`
- `fiberMonicModel_aeval_affine`
- `secondChart_coordinate`
- `fiberMonicModel_coeff_natDegree_le`
- `monicHomogRemainder`
- `monicHomogPoly`
- `monicHomogPoly_eq_pow_add`
- `monicHomogPoly_isHomogeneous`
- `monicHomogRemainder_mem`
- `monicHomogRemainder_degreeOf_lt`
- `monicCoverIdeal`
- `monicCoverIdeal_eq_six`
- `monicHomogPoly_radical_irrelevant`
- `monicHomogRemainder_vars`
- `monicHomogPoly_vars`
- `monicDehomog0`
- `monicHomogPoly_dehomog0`
- `monicHomogPoly_aeval_affine`
- `monicCoverPolynomial`
- `monicAffineCover`
- `mPoly`
- `MonicQuot`
- `monicQuotient`
- `MonicExponent`
- `boundedMonomial`
- `monicBasis`
- `monicBasis_apply`
- `monicIdeal_ne_top`
- `monicQuotEquiv`
- `monicNormalForm`
- `topMonicExponent`
- `topMonicCoeff`
- `topMonicCoeff_basis`
- `monicQuotient_normalForm`
- `monicNormalForm_idempotent`
- `monicNormalForm_eq_zero_iff`
- `monicNormalForm_degreeOf_lt`
- `mPoly_isPermRegular`
- `monicFirstDenominator`
- `monicFirstDenominator_injective`
- `regularFirstDenominator_mem_range_iff`
- `monicFirstDenominator_mem_range_iff`
- `mPoly_free_isRegular`
- `mPoly_isRegular`
- `mPoly_four_free_isRegular`
- `mPoly_free_isWeaklyRegular`
-/

set_option autoImplicit false

noncomputable section

namespace QcrGysinBTMonicCover

open QcrPfaffianFamily QcrCurveIncidence QcrTraceFormInstance
open QcrGysinBTFiberGeometry QcrGysinBTMonicFractions
open QcrSeedTraceBinding QcrSeedTraceFinal Polynomial

/-- The rank-eighty reciprocal generic fiber detects nontriviality of the frozen fiber. -/
theorem curveFiberAlgebra_nontrivial : Nontrivial curveFiberAlgebra := by
  have : Nontrivial GenericProjectionFiber := Module.nontrivial_of_finrank_pos
    (R := GenericFunctionField) (by rw [genericProjectionFiber_finrank]; decide)
  exact genericProjectionFiberEquiv.toRingEquiv.symm.toRingHom.domain_nontrivial

attribute [local instance] curveFiberAlgebra_nontrivial

theorem fiberMonicDegree_pos (k : Fin 4) : 0 < fiberMonicDegree k := by
  rw [fiberMonicModel_natDegree]
  exact minpoly.natDegree_pos (IsIntegral.of_finite (RatFunc PfaffianField) _)

private theorem monic_relation_mod_basePolynomial {L A : Type*} [Field L] [CommRing A] [Algebra L A] [Algebra (Polynomial L) A]
    [IsScalarTower L (Polynomial L) A] [Module.Finite (Polynomial L) A]
    (p : Polynomial L) (hp : p ≠ 0) (v : A) :
    ∃ q : Polynomial L, q.Monic ∧ Polynomial.aeval v q ∈
      Ideal.span {algebraMap (Polynomial L) A p} := by
  let I : Ideal (Polynomial L) := Ideal.span {p}
  let J := I.map (algebraMap (Polynomial L) A)
  let B := A ⧸ J
  have : Module.Finite L (Polynomial L ⧸ I) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux hp)
  let : Algebra (Polynomial L ⧸ I) B := Ideal.Quotient.algebraQuotientMapQuotient
  have : IsScalarTower (Polynomial L) (Polynomial L ⧸ I) B := by infer_instance
  have : Module.Finite (Polynomial L ⧸ I) B :=
    Module.Finite.of_restrictScalars_finite (Polynomial L) (Polynomial L ⧸ I) B
  have : IsScalarTower L (Polynomial L ⧸ I) B :=
    IsScalarTower.to₁₃₄ L (Polynomial L) (Polynomial L ⧸ I) B
  have : Module.Finite L B := Module.Finite.trans (Polynomial L ⧸ I) B
  obtain ⟨q, hq, heq⟩ := IsIntegral.of_finite L (Ideal.Quotient.mk J v : B)
  refine ⟨q, hq, ?_⟩
  have hz : Polynomial.aeval v q ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ L J) v q).symm.trans heq
  simpa only [J, I, Ideal.map_span, Set.image_singleton] using hz

private theorem eq_zero_of_principal_cover {A : Type*} [CommRing A] {ι : Type*} (s : ι → A)
    (hs : Ideal.span (Set.range s) = ⊤) (x : A)
    (hx : ∀ i, algebraMap A (Localization.Away (s i)) x = 0) : x = 0 := by
  let I : Ideal A :=
    { carrier := {r | r * x = 0}
      zero_mem' := zero_mul x
      add_mem' := fun {a b} ha hb ↦ by
        change a * x = 0 at ha
        change b * x = 0 at hb
        change (a + b) * x = 0
        rw [add_mul, ha, hb, add_zero]
      smul_mem' := fun r a ha ↦ by
        change a * x = 0 at ha
        change (r * a) * x = 0
        rw [mul_assoc, ha, mul_zero] }
  have hle : Ideal.span (Set.range s) ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (s i)) (Localization.Away (s i)) x).mp (hx i)
    exact ⟨n, hn⟩
  rw [hs, top_le_iff] at hle
  have h1 : (1 : A) ∈ I.radical := by rw [hle]; trivial
  obtain ⟨n, hn⟩ := h1
  change 1 ^ n * x = 0 at hn
  simpa only [one_pow, one_mul] using hn

private theorem mul_eq_zero_of_mem_span_singleton {A : Type*} [CommRing A] (p v u : A)
    (hv : v ∈ Ideal.span {p}) (hu : p * u = 0) : v * u = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [mul_right_comm, hu, zero_mul]

open QcrCurveSmooth

private def affineToSmooth (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    curveAffineRing a →ₐ[PfaffianField] CurveSmoothChartRing a e v :=
  { toRingHom := (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)).comp
      (curveAffineToBase a).toRingHom
    commutes' := fun _ ↦ rfl }

private theorem affineToSmooth_aeval (a : Fin 2) (e : Fin 7) (v : Fin 6) (q : Polynomial PfaffianField) :
    affineToSmooth a e v (Polynomial.aeval (curveAffineQuotient a (MvPolynomial.X v)) q) =
      algebraMap CurveParameterPolynomial (CurveSmoothChartRing a e v)
        ((MvPolynomial.uniqueAlgEquiv PfaffianField (Fin 1)).symm q) := by
  rw [← Polynomial.aeval_algHom_apply]
  change Polynomial.eval₂ (algebraMap PfaffianField (CurveSmoothChartRing a e v))
      (curveSmoothPolyMap a e v (MvPolynomial.X v)) q =
    MvPolynomial.eval₂ (algebraMap PfaffianField (CurveSmoothChartRing a e v))
      (fun _ : Fin 1 ↦ curveSmoothPolyMap a e v (MvPolynomial.X v))
      ((MvPolynomial.uniqueAlgEquiv PfaffianField (Fin 1)).symm q)
  exact (MvPolynomial.eval₂_uniqueAlgEquiv_symm (σ := Fin 1) (f := q)
    (φ := algebraMap PfaffianField (CurveSmoothChartRing a e v))
    (a := fun _ : Fin 1 ↦ curveSmoothPolyMap a e v (MvPolynomial.X v))).symm

private theorem affineToSmooth_eq_zero_of_projection_torsion (p : Polynomial PfaffianField) (hp : p ≠ 0) (u : curveAffineRing0)
    (hu : algebraMap (Polynomial PfaffianField) curveAffineRing0 p * u = 0)
    (e : Fin 7) (v : Fin 6) : affineToSmooth 0 e v u = 0 := by
  obtain ⟨q, hq, hmem⟩ := monic_relation_mod_basePolynomial p hp
    (curveAffineQuotient 0 (MvPolynomial.X v))
  have hzero : Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X v)) q * u = 0 :=
    mul_eq_zero_of_mem_span_singleton _ _ _ hmem hu
  have hz := congrArg (affineToSmooth 0 e v) hzero
  rw [map_mul, map_zero, affineToSmooth_aeval] at hz
  let qparam : CurveParameterPolynomial := (MvPolynomial.uniqueAlgEquiv PfaffianField (Fin 1)).symm q
  have hqparam : qparam ≠ 0 := by
    intro h
    apply hq.ne_zero
    apply (MvPolynomial.uniqueAlgEquiv PfaffianField (Fin 1)).symm.injective
    exact h.trans (map_zero _).symm
  have : Module.IsTorsionFree CurveParameterPolynomial (CurveSmoothChartRing 0 e v) :=
    Module.Flat.isTorsionFree
  have hreg : IsSMulRegular (CurveSmoothChartRing 0 e v) qparam :=
    Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.mpr hqparam)
  exact hreg.right_eq_zero_of_smul (by simpa only [Algebra.smul_def] using hz)

/-- Finiteness over the projection line and the étale coordinate charts rule out
projection torsion, including at ramification points. -/
private theorem curveAffine0_projection_torsion (p : Polynomial PfaffianField) (hp : p ≠ 0)
    (u : curveAffineRing0)
    (hu : algebraMap (Polynomial PfaffianField) curveAffineRing0 p * u = 0) : u = 0 := by
  apply (curveAffineToBase 0).injective
  rw [map_zero]
  apply eq_zero_of_principal_cover
    (fun ev : Fin 7 × Fin 6 ↦ chartElemBase 0 ev.1 ev.2) (chartElemBase_span_eq_top 0)
  intro ev
  exact affineToSmooth_eq_zero_of_projection_torsion p hp u hu ev.1 ev.2

private theorem torsionFree_of_mul_eq_zero {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    (h : ∀ p : R, p ≠ 0 → ∀ a : A, algebraMap R A p * a = 0 → a = 0) :
    Module.IsTorsionFree R A := by
  constructor
  intro p hp a b hab
  apply sub_eq_zero.mp
  apply h p (isRegular_iff_ne_zero.mp hp) (a-b)
  rw [mul_sub]
  exact sub_eq_zero.mpr (by simpa only [Algebra.smul_def] using hab)

theorem curveAffineRing0_torsionFree :
    Module.IsTorsionFree (Polynomial PfaffianField) curveAffineRing0 :=
  @torsionFree_of_mul_eq_zero (Polynomial PfaffianField) curveAffineRing0
    inferInstance inferInstance inferInstance inferInstance curveAffine0_projection_torsion

theorem curveAffine0ToFiber_injective : Function.Injective curveAffine0ToFiber := by
  change Function.Injective (algebraMap curveAffineRing0 curveFiberAlgebra)
  apply IsLocalization.injective (R := curveAffineRing0)
    (M := QcrTraceFormInstance.curveFiberSubmonoid) curveFiberAlgebra
  rintro s ⟨p, hp, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro u hu
    exact curveAffine0_projection_torsion p (mem_nonZeroDivisors_iff_ne_zero.mp hp) u hu
  · intro u hu
    exact curveAffine0_projection_torsion p (mem_nonZeroDivisors_iff_ne_zero.mp hp) u
      ((mul_comm (algebraMap (Polynomial PfaffianField) curveAffineRing0 p) u).trans hu)

theorem fiberMonicModel_aeval_affine (k : Fin 4) :
    Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
      (fiberMonicModel k) = 0 := by
  apply curveAffine0ToFiber_injective
  rw [map_zero]
  change (IsScalarTower.toAlgHom (Polynomial PfaffianField) curveAffineRing0 curveFiberAlgebra)
    (Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
      (fiberMonicModel k)) = 0
  rw [← Polynomial.aeval_algHom_apply]
  exact fiberMonicModel_aeval k

private theorem minpoly_smul_field {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    (x : B) (hx : IsIntegral F x) (r : F) (hr : r ≠ 0) :
    minpoly F (r • x) = (minpoly F x).scaleRoots r := by
  have hy : IsIntegral F (r • x) := hx.smul r
  apply Polynomial.eq_of_monic_of_associated (minpoly.monic hy)
    ((Polynomial.monic_scaleRoots_iff r).mpr (minpoly.monic hx))
  apply associated_of_dvd_dvd
  · apply minpoly.dvd F (r • x)
    simpa only [Algebra.smul_def] using
      (scaleRoots_aeval_eq_zero (r := r) (minpoly.aeval F x))
  · apply (scaleRoots_dvd_iff _ _ (IsUnit.mk0 (r⁻¹) (inv_ne_zero hr))).mp
    rw [← scaleRoots_mul, mul_inv_cancel₀ hr, scaleRoots_one]
    apply minpoly.dvd F x
    have h := scaleRoots_aeval_eq_zero (r := r⁻¹) (minpoly.aeval F (r • x))
    simpa only [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hr, one_smul] using h

private theorem minpoly_map_equiv {F G B C : Type*} [Field F] [Field G] [CommRing B] [CommRing C]
    [Algebra F B] [Algebra G C] (e : F ≃+* G) (b : B ≃+* C)
    (hcomp : (algebraMap G C).comp e.toRingHom = b.toRingHom.comp (algebraMap F B))
    (x : B) (hx : IsIntegral F x) : (minpoly F x).map e.toRingHom = minpoly G (b x) := by
  have hcomp' : (algebraMap F B).comp e.symm.toRingHom =
      b.symm.toRingHom.comp (algebraMap G C) := by
    ext r
    apply b.injective
    change b (algebraMap F B (e.symm r)) = b (b.symm (algebraMap G C r))
    rw [b.apply_symm_apply]
    have h := RingHom.congr_fun hcomp (e.symm r)
    change algebraMap G C (e (e.symm r)) = b (algebraMap F B (e.symm r)) at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  apply minpoly.unique G (b x) ((minpoly.monic hx).map _)
  · exact (Polynomial.map_aeval_eq_aeval_map hcomp _ _).symm.trans
      ((congrArg b (minpoly.aeval F x)).trans (map_zero b))
  · intro q hq hroot
    have hroot' : Polynomial.aeval x (q.map e.symm.toRingHom) = 0 := by
      have h := (Polynomial.map_aeval_eq_aeval_map hcomp' q (b x)).symm
      change Polynomial.aeval (b.symm (b x)) (q.map e.symm.toRingHom) =
        b.symm (Polynomial.aeval (b x) q) at h
      simpa only [b.symm_apply_apply, hroot, map_zero] using h
    have hmin := minpoly.min F x (hq.map e.symm.toRingHom) hroot'
    simpa only [Polynomial.degree_map_eq_of_injective (f := e.toRingHom) e.injective,
      Polynomial.degree_map_eq_of_injective (f := e.symm.toRingHom) e.symm.injective] using hmin

section InverseDegree

variable {L : Type*} [Field L]

private theorem intDegree_pow_of_ne_zero (x : RatFunc L) (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp only [pow_zero, RatFunc.intDegree_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem intDegree_add_nonpos (x y : RatFunc L) (hx : x.intDegree ≤ 0) (hy : y.intDegree ≤ 0) :
    (x+y).intDegree ≤ 0 := by
  by_cases h : x+y=0
  · rw [h, RatFunc.intDegree_zero]
  · exact (RatFunc.intDegree_add_le h).trans (max_le hx hy)
private theorem intDegree_mul_nonpos (x y : RatFunc L) (hx : x.intDegree ≤ 0) (hy : y.intDegree ≤ 0) :
    (x*y).intDegree ≤ 0 := by
  by_cases h : x=0 ∨ y=0
  · rcases h with h|h <;> simp only [h, zero_mul, mul_zero, RatFunc.intDegree_zero, le_refl]
  · push Not at h
    rw [RatFunc.intDegree_mul h.1 h.2]
    omega
private theorem intDegree_pow_nonpos (x : RatFunc L) (hx : x.intDegree ≤ 0) (n : ℕ) :
    (x^n).intDegree ≤ 0 := by
  induction n with
  | zero => simp only [pow_zero, RatFunc.intDegree_one, le_refl]
  | succ n ih => rw [pow_succ]; exact intDegree_mul_nonpos _ _ ih hx
private theorem inverse_polynomial_intDegree_nonpos (p : Polynomial L) :
    (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc L) p).intDegree ≤ 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact intDegree_add_nonpos _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    apply intDegree_mul_nonpos
    · rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_C]
    · apply intDegree_pow_nonpos
      rw [RatFunc.intDegree_inv, RatFunc.intDegree_X]
      decide

private theorem polynomial_degree_bound_of_inverse_polynomial {L : Type*} [Field L] (c a : Polynomial L) (n : ℕ)
    (h : algebraMap (Polynomial L) (RatFunc L) c =
      (RatFunc.X : RatFunc L) ^ n * Polynomial.aeval (RatFunc.X⁻¹ : RatFunc L) a) :
    c.natDegree ≤ n := by
  by_cases hc : c = 0
  · simp only [hc, Polynomial.natDegree_zero, Nat.zero_le]
  have hcmap : algebraMap (Polynomial L) (RatFunc L) c ≠ 0 := by
    intro hz
    apply hc
    exact RatFunc.algebraMap_injective L (hz.trans (map_zero _).symm)
  have ha : Polynomial.aeval (RatFunc.X⁻¹ : RatFunc L) a ≠ 0 := by
    intro ha
    apply hcmap
    rw [h, ha, mul_zero]
  have hdeg := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_polynomial,
    RatFunc.intDegree_mul (pow_ne_zero n RatFunc.X_ne_zero) ha,
    intDegree_pow_of_ne_zero RatFunc.X RatFunc.X_ne_zero n, RatFunc.intDegree_X, mul_one] at hdeg
  have hnonpos := inverse_polynomial_intDegree_nonpos a
  omega

end InverseDegree

open QcrTraceForm

theorem secondChart_coordinate (k : Fin 4) :
    curveAffine1ToFiber (curveAffineQuotient 1 (MvPolynomial.X (Fin.natAdd 2 k))) =
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra
        ((algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)⁻¹) *
          fiberCoordinate k := by
  have hi : curveOverlapChart1Map curveAffineCoordinate1 = curveOverlapInverse 0 :=
    (curveOverlapTransition_base 0 curveAffineCoordinate1).trans (curveOverlapChartMap_coordinate 0)
  have hs : curveOverlapChart1Map (curveAffineQuotient 1 (MvPolynomial.X (Fin.natAdd 2 k))) =
      curveOverlapChart1Map curveAffineCoordinate1 *
        curveOverlapMap0 (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k))) := by
    calc
      _ = curveOverlapChartMap 0 (curveAffineQuotient 1 (MvPolynomial.X (Fin.natAdd 2 k))) :=
        curveOverlapTransition_base 0 _
      _ = curveOverlapScale 0 (MvPolynomial.X (Fin.natAdd 2 k)) :=
        curveOverlapChartMap_quotient 0 _
      _ = curveOverlapInverse 0 ^ 1 * curveOverlapPolynomialMap 0 (MvPolynomial.X (Fin.natAdd 2 k)) :=
        curveOverlapScale_homogeneous 0 _ 1 (MvPolynomial.isHomogeneous_X _ _)
      _ = _ := by rw [hi, pow_one]; rfl
  change curveOverlapToFiberRing (curveOverlapChart1Map _) = _
  rw [hs, map_mul, curveOverlapToFiberRing_map0]
  change curveAffine1ToFiber curveAffineCoordinate1 * fiberCoordinate k = _
  rw [curveAffine1ToFiber_coordinate]

private def reciprocalCoordinate (k : Fin 4) : ReciprocalCurveFiber :=
  genericAffineToReciprocal (genericAffineCurveEquiv
    (curveAffineQuotient 1 (MvPolynomial.X (Fin.natAdd 2 k))))

private def reciprocalUnscaledCoordinate (k : Fin 4) : ReciprocalCurveFiber := fiberCoordinate k

private theorem reciprocalCoordinate_integral (k : Fin 4) :
    IsIntegral (Polynomial PfaffianField) (reciprocalCoordinate k) := by
  have : Module.Finite (Polynomial PfaffianField) GenericAffineCurve :=
    Module.Finite.of_basis genericAffineCurveBasis
  let a : GenericAffineCurve := genericAffineCurveEquiv
    (curveAffineQuotient 1 (MvPolynomial.X (Fin.natAdd 2 k)))
  have ha : IsIntegral (Polynomial PfaffianField) a :=
    IsIntegral.of_finite (Polynomial PfaffianField) a
  obtain ⟨p, hp, hpa⟩ := ha
  refine ⟨p, hp, ?_⟩
  exact (Polynomial.aeval_algHom_apply genericAffineToReciprocal a p).trans
    ((congrArg genericAffineToReciprocal hpa).trans (map_zero _))

private theorem reciprocalCoordinate_smul (k : Fin 4) :
    reciprocalCoordinate k =
      (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X) •
        reciprocalUnscaledCoordinate k := by
  change curveAffine1ToFiber (curveAffineQuotient 1 (MvPolynomial.X (Fin.natAdd 2 k))) =
    algebraMap (RatFunc PfaffianField) curveFiberAlgebra
      (ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)) *
        fiberCoordinate k
  rw [ratFuncInv_X]
  exact secondChart_coordinate k

private theorem reciprocalUnscaled_minpoly (k : Fin 4) :
    (minpoly (RatFunc PfaffianField) (fiberCoordinate k)).map
      (show RatFunc PfaffianField ≃+* GenericFunctionField from ratFuncInv.toRingEquiv).toRingHom =
        minpoly GenericFunctionField (reciprocalUnscaledCoordinate k) := by
  let e : RatFunc PfaffianField ≃+* GenericFunctionField := ratFuncInv.toRingEquiv
  let b : curveFiberAlgebra ≃+* ReciprocalCurveFiber := RingEquiv.refl _
  have hcomp : (algebraMap GenericFunctionField ReciprocalCurveFiber).comp e.toRingHom =
      b.toRingHom.comp (algebraMap (RatFunc PfaffianField) curveFiberAlgebra) := by
    apply RingHom.ext
    intro r
    change algebraMap (RatFunc PfaffianField) curveFiberAlgebra (ratFuncInv (ratFuncInv r)) =
      algebraMap (RatFunc PfaffianField) curveFiberAlgebra r
    rw [ratFuncInv_involutive]
  have hx : IsIntegral (RatFunc PfaffianField) (fiberCoordinate k) :=
    IsIntegral.of_finite (RatFunc PfaffianField) (fiberCoordinate k)
  have h := @minpoly_map_equiv (RatFunc PfaffianField) GenericFunctionField
    curveFiberAlgebra ReciprocalCurveFiber inferInstance inferInstance inferInstance inferInstance
    curveFiberAlgebra_algRatL reciprocalFiberAlgebra e b hcomp (fiberCoordinate k) hx
  exact h

private theorem reciprocalCoordinate_minpoly (k : Fin 4) :
    minpoly GenericFunctionField (reciprocalCoordinate k) =
      ((minpoly (RatFunc PfaffianField) (fiberCoordinate k)).map
        (show RatFunc PfaffianField ≃+* GenericFunctionField from ratFuncInv.toRingEquiv).toRingHom).scaleRoots
          (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X) := by
  have : Module.Finite GenericFunctionField ReciprocalCurveFiber :=
    Module.Finite.of_basis (genericProjectionFiberBasis.map genericProjectionFiberEquiv.toLinearEquiv)
  rw [reciprocalCoordinate_smul]
  have h := @minpoly_smul_field GenericFunctionField ReciprocalCurveFiber
    inferInstance inferInstance reciprocalFiberAlgebra (reciprocalUnscaledCoordinate k)
    (IsIntegral.of_finite GenericFunctionField (reciprocalUnscaledCoordinate k))
    (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X) genericParameter_ne_zero
  exact h.trans (congrArg (fun p ↦ Polynomial.scaleRoots p
    (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X))
      (reciprocalUnscaled_minpoly k).symm)

theorem fiberMonicModel_coeff_natDegree_le (k : Fin 4) (j : ℕ) : ((fiberMonicModel k).coeff j).natDegree ≤ fiberMonicDegree k - j := by
  obtain ⟨a, ha⟩ := @minpoly_coeff_descends (Polynomial PfaffianField) GenericFunctionField
    ReciprocalCurveFiber inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance reciprocalFiberPolynomialAlgebra reciprocalFiberAlgebra reciprocalFiberTower
    (reciprocalCoordinate k) (reciprocalCoordinate_integral k) j
  rw [reciprocalCoordinate_minpoly, Polynomial.coeff_scaleRoots, Polynomial.coeff_map] at ha
  have hd : ((minpoly (RatFunc PfaffianField) (fiberCoordinate k)).map
      (show RatFunc PfaffianField ≃+* GenericFunctionField from ratFuncInv.toRingEquiv).toRingHom).natDegree =
        fiberMonicDegree k := by
    rw [(minpoly.monic (IsIntegral.of_finite (RatFunc PfaffianField) (fiberCoordinate k))).natDegree_map,
      ← fiberMonicModel_natDegree]
  rw [hd] at ha
  have hc := congrArg (fun p : Polynomial (RatFunc PfaffianField) ↦ p.coeff j) (fiberMonicModel_map k)
  rw [Polynomial.coeff_map] at hc
  change algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) a =
    ratFuncInv ((minpoly (RatFunc PfaffianField) (fiberCoordinate k)).coeff j) *
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) ^
        (fiberMonicDegree k - j) at ha
  rw [← hc] at ha
  have hi := congrArg ratFuncInv ha
  simp only [map_mul, map_pow, ratFuncInv_involutive, ratFuncInv_X] at hi
  let t : RatFunc PfaffianField := algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X
  have ht : t ≠ 0 := by
    change algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X ≠ 0
    intro h
    exact Polynomial.X_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hcancel : t ^ (fiberMonicDegree k - j) * (t⁻¹) ^ (fiberMonicDegree k - j) = 1 := by
    rw [← mul_pow, @mul_inv_cancel₀ (RatFunc PfaffianField) inferInstance t ht, one_pow]
  apply polynomial_degree_bound_of_inverse_polynomial ((fiberMonicModel k).coeff j) a
  change algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) ((fiberMonicModel k).coeff j) =
    t ^ (fiberMonicDegree k - j) * Polynomial.aeval t⁻¹ a
  rw [← ratFuncInv_poly]
  calc
    _ = algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) ((fiberMonicModel k).coeff j) *
        (t ^ (fiberMonicDegree k - j) * (t⁻¹) ^ (fiberMonicDegree k - j)) := by rw [hcancel, mul_one]
    _ = t ^ (fiberMonicDegree k - j) *
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) ((fiberMonicModel k).coeff j) *
          (t⁻¹) ^ (fiberMonicDegree k - j)) := mul_left_comm _ _ _
    _ = _ := by rw [← hi]

/-- A coefficient term in the homogeneous monic equation. -/
private def monicHomogTerm (k : Fin 4) (j a : ℕ) : MvPolynomial (Fin 6) PfaffianField :=
  MvPolynomial.C (((fiberMonicModel k).coeff j).coeff a) *
    MvPolynomial.X 0 ^ (fiberMonicDegree k - j - a) *
    MvPolynomial.X 1 ^ a * MvPolynomial.X (Fin.natAdd 2 k) ^ j

def monicHomogRemainder (k : Fin 4) : MvPolynomial (Fin 6) PfaffianField :=
  ∑ j ∈ Finset.range (fiberMonicDegree k),
    ∑ a ∈ Finset.range (fiberMonicDegree k - j + 1), monicHomogTerm k j a

/-- Homogenization using the proved coefficient degree bounds. -/
def monicHomogPoly (k : Fin 4) : MvPolynomial (Fin 6) PfaffianField :=
  MvPolynomial.X (Fin.natAdd 2 k) ^ fiberMonicDegree k + monicHomogRemainder k

theorem monicHomogPoly_eq_pow_add (k : Fin 4) :
    monicHomogPoly k = MvPolynomial.X (Fin.natAdd 2 k) ^ fiberMonicDegree k +
      monicHomogRemainder k := rfl

private theorem monicHomogTerm_isHomogeneous (k : Fin 4) (j a : ℕ)
    (ha : a ≤ fiberMonicDegree k - j) (hj : j ≤ fiberMonicDegree k) :
    (monicHomogTerm k j a).IsHomogeneous (fiberMonicDegree k) := by
  have h := (((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6)
    (fiberMonicDegree k - j - a)).C_mul (((fiberMonicModel k).coeff j).coeff a)).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) a)).mul
        (MvPolynomial.isHomogeneous_X_pow (Fin.natAdd 2 k) j)
  simpa only [monicHomogTerm, Nat.sub_add_cancel ha, Nat.sub_add_cancel hj] using h

theorem monicHomogPoly_isHomogeneous (k : Fin 4) :
    (monicHomogPoly k).IsHomogeneous (fiberMonicDegree k) := by
  apply (MvPolynomial.isHomogeneous_X_pow _ _).add
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  apply MvPolynomial.IsHomogeneous.sum
  intro a ha
  exact monicHomogTerm_isHomogeneous k j a (by simpa using ha)
    (Nat.le_of_lt (Finset.mem_range.mp hj))

private theorem monicHomogTerm_mem (k : Fin 4) (j a : ℕ) (hj : j < fiberMonicDegree k) :
    monicHomogTerm k j a ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  let I : Ideal (MvPolynomial (Fin 6) PfaffianField) :=
    Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  have hx : MvPolynomial.X 0 ∈ I := Ideal.subset_span (by simp)
  have hz : MvPolynomial.X 1 ∈ I := Ideal.subset_span (by simp)
  by_cases ha : a = 0
  · subst a
    have hpow := I.pow_mem_of_mem hx (fiberMonicDegree k - j - 0) (by omega)
    exact I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_left _ hpow))
  · have hpow := I.pow_mem_of_mem hz a (by omega)
    exact I.mul_mem_right _ (I.mul_mem_left _ hpow)

theorem monicHomogRemainder_mem (k : Fin 4) :
    monicHomogRemainder k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  apply Ideal.sum_mem
  intro j hj
  apply Ideal.sum_mem
  intro a _
  exact monicHomogTerm_mem k j a (Finset.mem_range.mp hj)

private theorem normalIndex_ne_zero (k : Fin 4) : Fin.natAdd 2 k ≠ (0 : Fin 6) := by
  intro h
  have hv := congrArg Fin.val h
  change 2 + k.val = 0 at hv
  omega

private theorem normalIndex_ne_one (k : Fin 4) : Fin.natAdd 2 k ≠ (1 : Fin 6) := by
  intro h
  have hv := congrArg Fin.val h
  change 2 + k.val = 1 at hv
  omega

private theorem monicHomogTerm_degreeOf_le (k : Fin 4) (j a : ℕ) :
    (monicHomogTerm k j a).degreeOf (Fin.natAdd 2 k) ≤ j := by
  have h := MvPolynomial.degreeOf_mul_le (Fin.natAdd 2 k)
    (MvPolynomial.C (((fiberMonicModel k).coeff j).coeff a) *
      MvPolynomial.X 0 ^ (fiberMonicDegree k - j - a) * MvPolynomial.X 1 ^ a)
    (MvPolynomial.X (Fin.natAdd 2 k) ^ j)
  have h' := MvPolynomial.degreeOf_mul_le (Fin.natAdd 2 k)
    (MvPolynomial.C (((fiberMonicModel k).coeff j).coeff a) *
      MvPolynomial.X 0 ^ (fiberMonicDegree k - j - a)) (MvPolynomial.X 1 ^ a)
  have h'' := MvPolynomial.degreeOf_mul_le (Fin.natAdd 2 k)
    (MvPolynomial.C (((fiberMonicModel k).coeff j).coeff a))
    (MvPolynomial.X 0 ^ (fiberMonicDegree k - j - a))
  simp only [MvPolynomial.degreeOf_C,
    MvPolynomial.degreeOf_X_pow_of_ne _ (normalIndex_ne_zero k),
    MvPolynomial.degreeOf_X_pow_of_ne _ (normalIndex_ne_one k),
    MvPolynomial.degreeOf_X_self_pow, zero_add] at h h' h''
  exact h.trans (by omega)

theorem monicHomogRemainder_degreeOf_lt (k : Fin 4) :
    (monicHomogRemainder k).degreeOf (Fin.natAdd 2 k) < fiberMonicDegree k := by
  apply lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  apply lt_of_le_of_lt (Finset.sup_le (fun j hj ↦ ?_))
    (show fiberMonicDegree k - 1 < fiberMonicDegree k by
      have := fiberMonicDegree_pos k
      omega)
  apply le_trans (MvPolynomial.degreeOf_sum_le _ _ _) (Finset.sup_le (fun a _ ↦ ?_))
  exact (monicHomogTerm_degreeOf_le k j a).trans (by
    have := Finset.mem_range.mp hj
    omega)

def monicCoverIdeal : Ideal (MvPolynomial (Fin 6) PfaffianField) :=
  Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} ∪ Set.range monicHomogPoly)

theorem monicCoverIdeal_eq_six : monicCoverIdeal = Ideal.span
    {MvPolynomial.X 0, MvPolynomial.X 1, monicHomogPoly 0, monicHomogPoly 1,
      monicHomogPoly 2, monicHomogPoly 3} := by
  unfold monicCoverIdeal
  congr 1
  ext p
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (h | ⟨k, rfl⟩)
    · rcases h with h | h <;> simp [h]
    · fin_cases k <;> simp
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨0, h.symm⟩
    · exact Or.inr ⟨1, h.symm⟩
    · exact Or.inr ⟨2, h.symm⟩
    · exact Or.inr ⟨3, h.symm⟩

private theorem normal_power_mem_monicCoverIdeal (k : Fin 4) :
    MvPolynomial.X (Fin.natAdd 2 k) ^ fiberMonicDegree k ∈ monicCoverIdeal := by
  have hG : monicHomogPoly k ∈ monicCoverIdeal :=
    Ideal.subset_span (Or.inr ⟨k, rfl⟩)
  have hH : monicHomogRemainder k ∈ monicCoverIdeal :=
    (Ideal.span_mono Set.subset_union_left) (monicHomogRemainder_mem k)
  simpa only [monicHomogPoly, add_sub_cancel_right] using monicCoverIdeal.sub_mem hG hH

/-- Every projective coordinate has a positive power in the six-generator ideal. -/
theorem monicHomogPoly_radical_irrelevant (i : Fin 6) :
    ∃ n : ℕ, 0 < n ∧ MvPolynomial.X i ^ n ∈ monicCoverIdeal := by
  refine Fin.addCases (m := 2) (n := 4) (fun j ↦ ?_) (fun k ↦ ?_) i
  · refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [pow_one]
    apply Ideal.subset_span
    left
    fin_cases j <;> simp
  · exact ⟨fiberMonicDegree k, fiberMonicDegree_pos k, normal_power_mem_monicCoverIdeal k⟩

private theorem monicHomogTerm_vars (k : Fin 4) (j a : ℕ) :
    (monicHomogTerm k j a).vars ⊆ {0, 1, Fin.natAdd 2 k} := by
  have hp (i : Fin 6) (r : ℕ) (hi : i ∈ ({0, 1, Fin.natAdd 2 k} : Finset (Fin 6))) :
      ((MvPolynomial.X i : MvPolynomial (Fin 6) PfaffianField) ^ r).vars ⊆
        {0, 1, Fin.natAdd 2 k} :=
    (MvPolynomial.vars_pow _ _).trans
      (by simpa only [MvPolynomial.vars_X, Finset.singleton_subset_iff] using hi)
  apply (MvPolynomial.vars_mul _ _).trans
  apply Finset.union_subset
  · apply (MvPolynomial.vars_mul _ _).trans
    apply Finset.union_subset
    · apply (MvPolynomial.vars_mul _ _).trans
      apply Finset.union_subset
      · simp only [MvPolynomial.vars_C, Finset.empty_subset]
      · exact hp 0 _ (by simp)
    · exact hp 1 _ (by simp)
  · exact hp _ _ (by simp)

theorem monicHomogRemainder_vars (k : Fin 4) :
    (monicHomogRemainder k).vars ⊆ {0, 1, Fin.natAdd 2 k} := by
  apply (MvPolynomial.vars_sum_subset _ _).trans
  apply Finset.biUnion_subset.mpr
  intro j _
  apply (MvPolynomial.vars_sum_subset _ _).trans
  apply Finset.biUnion_subset.mpr
  intro a _
  exact monicHomogTerm_vars k j a

theorem monicHomogPoly_vars (k : Fin 4) :
    (monicHomogPoly k).vars ⊆ {0, 1, Fin.natAdd 2 k} := by
  apply (MvPolynomial.vars_add_subset _ _).trans
  apply Finset.union_subset
  · exact (MvPolynomial.vars_pow _ _).trans (by simp only [MvPolynomial.vars_X]; simp)
  · exact monicHomogRemainder_vars k

def monicDehomog0 (k : Fin 4) :
    MvPolynomial (Fin 6) PfaffianField →ₐ[PfaffianField] (Polynomial PfaffianField)[X] :=
  MvPolynomial.aeval (fun i : Fin 6 ↦ if i = 0 then (1 : (Polynomial PfaffianField)[X])
    else if i = 1 then Polynomial.C Polynomial.X
    else if i = Fin.natAdd 2 k then Polynomial.X else 0)

private theorem monicDehomog0_term (k : Fin 4) (j a : ℕ) :
    monicDehomog0 k (monicHomogTerm k j a) =
      Polynomial.C (Polynomial.C (((fiberMonicModel k).coeff j).coeff a) * Polynomial.X ^ a) *
        Polynomial.X ^ j := by
  simp [monicDehomog0, monicHomogTerm, normalIndex_ne_zero, normalIndex_ne_one,
    Polynomial.algebraMap_apply]

theorem monicHomogPoly_dehomog0 (k : Fin 4) : monicDehomog0 k (monicHomogPoly k) = fiberMonicModel k := by
  have hcoeff (j : ℕ) : (fiberMonicModel k).coeff j =
      ∑ a ∈ Finset.range (fiberMonicDegree k - j + 1),
        Polynomial.C (((fiberMonicModel k).coeff j).coeff a) * Polynomial.X ^ a := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      ((fiberMonicModel k).coeff j).as_sum_range' (fiberMonicDegree k - j + 1)
        (by have := fiberMonicModel_coeff_natDegree_le k j; omega)
  have hY : monicDehomog0 k (MvPolynomial.X (Fin.natAdd 2 k)) = Polynomial.X := by
    simp [monicDehomog0, normalIndex_ne_zero, normalIndex_ne_one]
  calc
    _ = Polynomial.X ^ fiberMonicDegree k +
        ∑ j ∈ Finset.range (fiberMonicDegree k), Polynomial.C ((fiberMonicModel k).coeff j) *
          Polynomial.X ^ j := by
      rw [monicHomogPoly, map_add, map_pow, hY]
      congr 1
      rw [monicHomogRemainder, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_sum]
      simp_rw [monicDehomog0_term]
      rw [← Finset.sum_mul, ← map_sum, ← hcoeff j]
    _ = _ := (fiberMonicModel_monic k).as_sum.symm

theorem monicHomogPoly_aeval_affine (k : Fin 4) :
    Polynomial.aeval (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))
      (monicDehomog0 k (monicHomogPoly k)) = 0 := by
  rw [monicHomogPoly_dehomog0]
  exact fiberMonicModel_aeval_affine k

def monicCoverPolynomial : Fin 6 → MvPolynomial (Fin 6) PfaffianField :=
  fun i ↦ Fin.addCases (m := 2) (n := 4)
    (fun j : Fin 2 ↦ MvPolynomial.X (Fin.castAdd 4 j)) monicHomogPoly i

private def monicCoverDegree : Fin 6 → ℕ :=
  fun i ↦ Fin.addCases (m := 2) (n := 4) (fun _ : Fin 2 ↦ 1) fiberMonicDegree i

private theorem monicCoverPolynomial_isHomogeneous (i : Fin 6) :
    (monicCoverPolynomial i).IsHomogeneous (monicCoverDegree i) := by
  refine Fin.addCases (m := 2) (n := 4) (fun j ↦ ?_) (fun k ↦ ?_) i
  · simpa only [monicCoverPolynomial, monicCoverDegree, Fin.addCases_left] using
      MvPolynomial.isHomogeneous_X PfaffianField (Fin.castAdd 4 j)
  · simpa only [monicCoverPolynomial, monicCoverDegree, Fin.addCases_right] using
      monicHomogPoly_isHomogeneous k

private theorem monicCoverDegree_pos (i : Fin 6) : 0 < monicCoverDegree i := by
  refine Fin.addCases (m := 2) (n := 4) (fun j ↦ ?_) (fun k ↦ ?_) i
  · simp only [monicCoverDegree, Fin.addCases_left, Nat.zero_lt_one]
  · simpa only [monicCoverDegree, Fin.addCases_right] using fiberMonicDegree_pos k

open AlgebraicGeometry QcrHypersurfaceResidue

private theorem monicCover_covers : (⨆ i : Fin 6, Proj.basicOpen (ProjGrad PfaffianField 5) (monicCoverPolynomial i)) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_projOpen_eq_top PfaffianField 5).ge (show x ∈ (⊤ : (ProjSpace PfaffianField 5).Opens) from trivial))
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_contra h
  push Not at h
  have hall : ∀ i : Fin 6, monicCoverPolynomial i ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    exact not_not.mp (h i)
  have hI : monicCoverIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro p (hp | ⟨k, rfl⟩)
    · rcases hp with rfl | rfl
      · exact hall 0
      · exact hall 1
    · have ht := hall (Fin.natAdd 2 k)
      have he : monicCoverPolynomial (Fin.natAdd 2 k) = monicHomogPoly k := Fin.addCases_right k
      exact he ▸ ht
  obtain ⟨N, _, hN⟩ := monicHomogPoly_radical_irrelevant j
  exact hj (x.isPrime.mem_of_pow_mem N (hI hN))

/-- The six distinguished affine opens of projective five-space over the parameter field. -/
def monicAffineCover : HodgeComputer.CechDeRham.FinAffineCover (ProjSpace PfaffianField 5) where
  m := 6
  open_ i := Proj.basicOpen (ProjGrad PfaffianField 5) (monicCoverPolynomial i)
  isAffine i := Proj.isAffineOpen_basicOpen (ProjGrad PfaffianField 5) _
    (monicCoverPolynomial_isHomogeneous i) (monicCoverDegree_pos i)
  covers := monicCover_covers

section SeparateVariables

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The separate univariate equations, with their variable order retained. -/
def mPoly (m : Fin n → Polynomial R) (k : Fin n) : MvPolynomial (Fin n) R :=
  Polynomial.aeval (MvPolynomial.X k) (m k)

abbrev MonicQuot (m : Fin n → Polynomial R) :=
  MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range (mPoly m))

def monicQuotient (m : Fin n → Polynomial R) :
    MvPolynomial (Fin n) R →ₐ[R] MonicQuot m :=
  Ideal.Quotient.mkₐ R _

private theorem monicQuotient_relation (m : Fin n → Polynomial R) (k : Fin n) :
    Polynomial.aeval (monicQuotient m (MvPolynomial.X k)) (m k) = 0 := by
  rw [Polynomial.aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)

private def monicQuotLift {A : Type*} [CommRing A] [Algebra R A]
    (m : Fin n → Polynomial R) (v : Fin n → A)
    (hv : ∀ k, Polynomial.aeval (v k) (m k) = 0) : MonicQuot m →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) (by
    have hle : Ideal.span (Set.range (mPoly m)) ≤ RingHom.ker (MvPolynomial.aeval v) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change MvPolynomial.aeval v (Polynomial.aeval (MvPolynomial.X k) (m k)) = 0
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact hv k
    exact hle)

private theorem monicQuotLift_mk {A : Type*} [CommRing A] [Algebra R A]
    (m : Fin n → Polynomial R) (v : Fin n → A)
    (hv : ∀ k, Polynomial.aeval (v k) (m k) = 0) (p : MvPolynomial (Fin n) R) :
    monicQuotLift m v hv (monicQuotient m p) = MvPolynomial.aeval v p := rfl

private theorem monicQuot_ext {A : Type*} [CommRing A] [Algebra R A]
    {m : Fin n → Polynomial R} {f g : MonicQuot m →ₐ[R] A}
    (h : ∀ k, f (monicQuotient m (MvPolynomial.X k)) =
      g (monicQuotient m (MvPolynomial.X k))) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact h

private def monicTailMap (m : Fin (n + 1) → Polynomial R) :
    MonicQuot (fun i : Fin n ↦ m i.succ) →ₐ[R] MonicQuot m :=
  monicQuotLift _ (fun i ↦ monicQuotient m (MvPolynomial.X i.succ))
    (fun i ↦ monicQuotient_relation m i.succ)

private def monicStepPolynomial (m : Fin (n + 1) → Polynomial R) :
    Polynomial (MonicQuot (fun i : Fin n ↦ m i.succ)) :=
  (m 0).map (algebraMap R _)

private def monicStepCoordinates (m : Fin (n + 1) → Polynomial R) :
    Fin (n + 1) → AdjoinRoot (monicStepPolynomial m) :=
  Fin.cons (AdjoinRoot.root _) (fun i ↦
    AdjoinRoot.of _ (monicQuotient (fun j : Fin n ↦ m j.succ) (MvPolynomial.X i)))

private theorem monicStepCoordinates_relation (m : Fin (n + 1) → Polynomial R)
    (i : Fin (n + 1)) : Polynomial.aeval (monicStepCoordinates m i) (m i) = 0 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change Polynomial.aeval (AdjoinRoot.root (monicStepPolynomial m)) (m 0) = 0
    rw [← Polynomial.aeval_map_algebraMap (MonicQuot (fun j : Fin n ↦ m j.succ))]
    exact AdjoinRoot.aeval_eq _ |>.trans AdjoinRoot.mk_self
  · change Polynomial.aeval (AdjoinRoot.ofAlgHom R (monicStepPolynomial m)
      (monicQuotient (fun j : Fin n ↦ m j.succ) (MvPolynomial.X j))) (m j.succ) = 0
    rw [Polynomial.aeval_algHom_apply (AdjoinRoot.ofAlgHom R (monicStepPolynomial m)),
      monicQuotient_relation, map_zero]

private def monicStepForward (m : Fin (n + 1) → Polynomial R) :
    MonicQuot m →ₐ[R] AdjoinRoot (monicStepPolynomial m) :=
  monicQuotLift m (monicStepCoordinates m) (monicStepCoordinates_relation m)

private theorem monicStepBackward_relation (m : Fin (n + 1) → Polynomial R) :
    Polynomial.eval₂ (monicTailMap m).toRingHom (monicQuotient m (MvPolynomial.X 0))
      (monicStepPolynomial m) = 0 := by
  rw [monicStepPolynomial, Polynomial.eval₂_map]
  have hc : (monicTailMap m).toRingHom.comp (algebraMap R _) = algebraMap R (MonicQuot m) :=
    RingHom.ext (monicTailMap m).commutes
  rw [hc]
  exact monicQuotient_relation m 0

private def monicStepBackward (m : Fin (n + 1) → Polynomial R) :
    AdjoinRoot (monicStepPolynomial m) →ₐ[R] MonicQuot m :=
  AdjoinRoot.liftAlgHom _ (monicTailMap m) (monicQuotient m (MvPolynomial.X 0))
    (monicStepBackward_relation m)

private theorem monicStepBackward_comp_forward (m : Fin (n + 1) → Polynomial R) :
    (monicStepBackward m).comp (monicStepForward m) = AlgHom.id R (MonicQuot m) := by
  apply monicQuot_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, monicStepForward, monicQuotLift_mk,
    MvPolynomial.aeval_X]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _
  · change monicStepBackward m (AdjoinRoot.of _ _) = _
    exact (AdjoinRoot.liftAlgHom_of (monicStepPolynomial m) (monicTailMap m)
      (monicQuotient m (MvPolynomial.X 0)) (monicStepBackward_relation m) _).trans
      (by simp only [monicTailMap, monicQuotLift_mk, MvPolynomial.aeval_X])

private theorem monicStepForward_comp_tail (m : Fin (n + 1) → Polynomial R) :
    (monicStepForward m).comp (monicTailMap m) = AdjoinRoot.ofAlgHom R (monicStepPolynomial m) := by
  apply monicQuot_ext
  intro i
  simp only [AlgHom.comp_apply, monicTailMap, monicQuotLift_mk, MvPolynomial.aeval_X,
    monicStepForward]
  rfl

private theorem monicStepForward_comp_backward (m : Fin (n + 1) → Polynomial R) :
    (monicStepForward m).comp (monicStepBackward m) = AlgHom.id R (AdjoinRoot (monicStepPolynomial m)) := by
  apply AdjoinRoot.algHom_ext'
  · ext q
    change monicStepForward m (monicStepBackward m (AdjoinRoot.of _ q)) = AdjoinRoot.of _ q
    have h := AdjoinRoot.liftAlgHom_of (monicStepPolynomial m) (monicTailMap m)
      (monicQuotient m (MvPolynomial.X 0)) (monicStepBackward_relation m) q
    change monicStepBackward m (AdjoinRoot.of _ q) = monicTailMap m q at h
    rw [h]
    exact AlgHom.congr_fun (monicStepForward_comp_tail m) q
  · change monicStepForward m (monicStepBackward m (AdjoinRoot.root _)) = AdjoinRoot.root _
    have h := AdjoinRoot.liftAlgHom_root (monicStepPolynomial m) (monicTailMap m)
      (monicQuotient m (MvPolynomial.X 0)) (monicStepBackward_relation m)
    change monicStepBackward m (AdjoinRoot.root _) = monicQuotient m (MvPolynomial.X 0) at h
    rw [h]
    simp only [monicStepForward, monicQuotLift_mk, MvPolynomial.aeval_X]
    rfl

/-- Separate monic quotients are iterated root extensions. -/
private def monicQuotStep (m : Fin (n + 1) → Polynomial R) :
    MonicQuot m ≃ₐ[R] AdjoinRoot (monicStepPolynomial m) :=
  AlgEquiv.ofAlgHom (monicStepForward m) (monicStepBackward m)
    (monicStepForward_comp_backward m) (monicStepBackward_comp_forward m)

private theorem monicQuotStep_symm_apply (m : Fin (n + 1) → Polynomial R)
    (a : AdjoinRoot (monicStepPolynomial m)) :
    (monicQuotStep m).symm a = monicStepBackward m a := rfl

abbrev MonicExponent (m : Fin n → Polynomial R) := ∀ i, Fin (m i).natDegree

def boundedMonomial (m : Fin n → Polynomial R) (e : MonicExponent m) :
    MvPolynomial (Fin n) R := ∏ i, MvPolynomial.X i ^ (e i).val

private theorem monicQuot_nontrivial_of_basis [Nontrivial R] (m : Fin n → Polynomial R)
    (hd : ∀ i, 0 < (m i).natDegree) (b : Module.Basis (MonicExponent m) R (MonicQuot m)) :
    Nontrivial (MonicQuot m) := by
  have : Nonempty (MonicExponent m) := ⟨fun i ↦ ⟨0, hd i⟩⟩
  exact b.equivFun.symm.injective.nontrivial

private def monicStepExponentEquiv (m : Fin (n + 1) → Polynomial R)
    (he : (monicStepPolynomial m).natDegree = (m 0).natDegree) :
    MonicExponent (fun i : Fin n ↦ m i.succ) × Fin (monicStepPolynomial m).natDegree ≃
      MonicExponent m :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (finCongr he) (Equiv.refl _)).trans
      (Fin.consEquiv (fun i ↦ Fin (m i).natDegree)))

private theorem monicStepPolynomial_monic (m : Fin (n + 1) → Polynomial R) (hm : (m 0).Monic) :
    (monicStepPolynomial m).Monic := hm.map (algebraMap R _)

private theorem monicStepPowerBasis_apply (m : Fin (n + 1) → Polynomial R)
    (hm : (m 0).Monic) (i : Fin (monicStepPolynomial m).natDegree) :
    AdjoinRoot.powerBasisAux' (monicStepPolynomial_monic m hm) i =
      AdjoinRoot.root _ ^ i.val :=
  (AdjoinRoot.powerBasis' (monicStepPolynomial_monic m hm)).basis_eq_pow i

private def monicStepBasis (m : Fin (n + 1) → Polynomial R)
    (b : Module.Basis (MonicExponent (fun i : Fin n ↦ m i.succ)) R
      (MonicQuot (fun i : Fin n ↦ m i.succ)))
    (hm : (m 0).Monic) (he : (monicStepPolynomial m).natDegree = (m 0).natDegree) :
    Module.Basis (MonicExponent m) R (MonicQuot m) :=
  ((b.smulTower (AdjoinRoot.powerBasisAux' (monicStepPolynomial_monic m hm))).map
    (monicQuotStep m).symm.toLinearEquiv).reindex (monicStepExponentEquiv m he)

private theorem monicStepBasis_apply (m : Fin (n+1) → Polynomial R)
    (b : Module.Basis (MonicExponent (fun i : Fin n ↦ m i.succ)) R
      (MonicQuot (fun i : Fin n ↦ m i.succ)))
    (hb : ∀ e, b e = monicQuotient _ (boundedMonomial _ e))
    (hm : (m 0).Monic) (he : (monicStepPolynomial m).natDegree = (m 0).natDegree)
    (e : MonicExponent m) :
    monicStepBasis m b hm he e = monicQuotient m (boundedMonomial m e) := by
  rw [monicStepBasis, Module.Basis.reindex_apply, Module.Basis.map_apply,
    Module.Basis.smulTower_apply, monicStepPowerBasis_apply m hm]
  simp only [AlgEquiv.toLinearEquiv_apply, monicQuotStep_symm_apply, Algebra.smul_def]
  change monicStepBackward m (AdjoinRoot.of (monicStepPolynomial m)
    (b ((monicStepExponentEquiv m he).symm e).1) *
      AdjoinRoot.root (monicStepPolynomial m) ^ (e 0).val) = _
  rw [map_mul, map_pow]
  have hcoeff := AdjoinRoot.liftAlgHom_of (monicStepPolynomial m) (monicTailMap m)
    (monicQuotient m (MvPolynomial.X 0)) (monicStepBackward_relation m)
      (b ((monicStepExponentEquiv m he).symm e).1)
  have hroot := AdjoinRoot.liftAlgHom_root (monicStepPolynomial m) (monicTailMap m)
    (monicQuotient m (MvPolynomial.X 0)) (monicStepBackward_relation m)
  change monicStepBackward m (AdjoinRoot.of _ _) = monicTailMap m _ at hcoeff
  change monicStepBackward m (AdjoinRoot.root _) = _ at hroot
  rw [hcoeff, hroot, hb]
  simp only [monicTailMap, monicQuotLift_mk, boundedMonomial, map_prod, map_pow,
    MvPolynomial.aeval_X, Fin.prod_univ_succ]
  rw [mul_comm]
  simp only [map_mul, map_prod, map_pow]
  rfl

private theorem monicBasis_exists (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) :
    ∃ b : Module.Basis (MonicExponent m) R (MonicQuot m),
      ∀ e, b e = monicQuotient m (boundedMonomial m e) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (MonicQuot m) := Module.subsingleton R _
    exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _),
      fun _ ↦ Subsingleton.elim _ _⟩
  · induction n with
    | zero =>
      have hI : Ideal.span (Set.range (mPoly m)) = ⊥ := by
        apply le_antisymm _ bot_le
        apply Ideal.span_le.mpr
        rintro _ ⟨i, _⟩
        exact Fin.elim0 i
      let e0 : MonicQuot m ≃ₐ[R] R :=
        (Ideal.quotientEquivAlgOfEq R hI).trans
          ((AlgEquiv.quotientBot R _).trans (MvPolynomial.isEmptyAlgEquiv R (Fin 0)))
      refine ⟨(Module.Basis.singleton (MonicExponent m) R).map e0.symm.toLinearEquiv, ?_⟩
      intro e
      simp only [Module.Basis.map_apply, Module.Basis.singleton_apply, AlgEquiv.toLinearEquiv_apply,
        boundedMonomial, Finset.univ_eq_empty, Finset.prod_empty, map_one]
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih (fun i ↦ m i.succ) (fun i ↦ hm i.succ) (fun i ↦ hd i.succ)
      have : Nontrivial (MonicQuot (fun i : Fin n ↦ m i.succ)) :=
        monicQuot_nontrivial_of_basis _ (fun i ↦ hd i.succ) b
      have he : (monicStepPolynomial m).natDegree = (m 0).natDegree :=
        (hm 0).natDegree_map (algebraMap R _)
      exact ⟨monicStepBasis m b (hm 0) he, monicStepBasis_apply m b hb (hm 0) he⟩

def monicBasis (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) : Module.Basis (MonicExponent m) R (MonicQuot m) :=
  (monicBasis_exists m hm hd).choose

theorem monicBasis_apply (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (e : MonicExponent m) :
    monicBasis m hm hd e = monicQuotient m (boundedMonomial m e) :=
  (monicBasis_exists m hm hd).choose_spec e

theorem monicIdeal_ne_top [Nontrivial R] (m : Fin n → Polynomial R)
    (hm : ∀ i, (m i).Monic) (hd : ∀ i, 0 < (m i).natDegree) :
    Ideal.span (Set.range (mPoly m)) ≠ ⊤ := by
  have : Nontrivial (MonicQuot m) := monicQuot_nontrivial_of_basis m hd (monicBasis m hm hd)
  exact Ideal.Quotient.nontrivial_iff.mp this

/-- Coefficient coordinates in the bounded monomial basis. -/
def monicQuotEquiv (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) : MonicQuot m ≃ₗ[R] (MonicExponent m → R) :=
  (monicBasis m hm hd).equivFun

private def monicRepresentative (m : Fin n → Polynomial R) :
    (MonicExponent m → R) →ₗ[R] MvPolynomial (Fin n) R :=
  Fintype.linearCombination R (boundedMonomial m)

/-- The polynomial representative with all separate degrees bounded. -/
def monicNormalForm (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R :=
  (monicRepresentative m).comp ((monicQuotEquiv m hm hd).toLinearMap.comp
    (monicQuotient m).toLinearMap)

def topMonicExponent (m : Fin n → Polynomial R) (hd : ∀ i, 0 < (m i).natDegree) :
    MonicExponent m := fun i ↦ ⟨(m i).natDegree - 1, by have := hd i; omega⟩

/-- The coefficient of the product of the four (or `n`) top allowed powers. -/
def topMonicCoeff (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) : MonicQuot m →ₗ[R] R :=
  (LinearMap.proj (topMonicExponent m hd)).comp (monicQuotEquiv m hm hd).toLinearMap

theorem topMonicCoeff_basis (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (e : MonicExponent m) :
    topMonicCoeff m hm hd (monicQuotient m (boundedMonomial m e)) =
      if e = topMonicExponent m hd then 1 else 0 := by
  rw [← monicBasis_apply m hm hd e]
  simp only [topMonicCoeff, LinearMap.comp_apply, LinearMap.proj_apply, monicQuotEquiv,
    LinearEquiv.coe_coe, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]

private theorem monicQuotient_representative (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (c : MonicExponent m → R) :
    monicQuotient m (monicRepresentative m c) = (monicQuotEquiv m hm hd).symm c := by
  simp only [monicRepresentative, Fintype.linearCombination_apply, map_sum, map_smul,
    monicQuotEquiv, Module.Basis.equivFun_symm_apply, monicBasis_apply]

theorem monicQuotient_normalForm (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (p : MvPolynomial (Fin n) R) :
    monicQuotient m (monicNormalForm m hm hd p) = monicQuotient m p := by
  exact (monicQuotient_representative m hm hd _).trans
    ((monicQuotEquiv m hm hd).symm_apply_apply _)

private theorem monicNormalForm_representative (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (c : MonicExponent m → R) :
    monicNormalForm m hm hd (monicRepresentative m c) = monicRepresentative m c := by
  change monicRepresentative m (monicQuotEquiv m hm hd
    (monicQuotient m (monicRepresentative m c))) = _
  rw [monicQuotient_representative m hm hd, LinearEquiv.apply_symm_apply]

theorem monicNormalForm_idempotent (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (p : MvPolynomial (Fin n) R) :
    monicNormalForm m hm hd (monicNormalForm m hm hd p) = monicNormalForm m hm hd p :=
  monicNormalForm_representative m hm hd _

theorem monicNormalForm_eq_zero_iff (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (p : MvPolynomial (Fin n) R) :
    monicNormalForm m hm hd p = 0 ↔ p ∈ Ideal.span (Set.range (mPoly m)) := by
  constructor
  · intro hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change monicQuotient m p = 0
    rw [← monicQuotient_normalForm m hm hd p, hp, map_zero]
  · intro hp
    have hq : monicQuotient m p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    change monicRepresentative m (monicQuotEquiv m hm hd (monicQuotient m p)) = 0
    rw [hq, map_zero, map_zero]

private theorem boundedMonomial_degreeOf_le (m : Fin n → Polynomial R)
    (e : MonicExponent m) (i : Fin n) : (boundedMonomial m e).degreeOf i ≤ (e i).val := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (MvPolynomial (Fin n) R) := Module.subsingleton R _
    rw [show boundedMonomial m e = 0 from Subsingleton.elim _ _, MvPolynomial.degreeOf_zero]
    exact Nat.zero_le _
  · apply le_trans (MvPolynomial.degreeOf_prod_le _ _ _) ?_
    calc
      (∑ k : Fin n, MvPolynomial.degreeOf i
        ((MvPolynomial.X k : MvPolynomial (Fin n) R) ^ (e k).val)) = (e i).val := by
          rw [Finset.sum_eq_single i]
          · exact MvPolynomial.degreeOf_X_self_pow i (e i).val
          · intro k _ hk
            exact MvPolynomial.degreeOf_X_pow_of_ne _ (Ne.symm hk)
          · simp
      _ ≤ (e i).val := le_rfl

private theorem monicRepresentative_degreeOf_lt (m : Fin n → Polynomial R)
    (hd : ∀ i, 0 < (m i).natDegree) (c : MonicExponent m → R) (i : Fin n) :
    (monicRepresentative m c).degreeOf i < (m i).natDegree := by
  rw [monicRepresentative, Fintype.linearCombination_apply]
  apply lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  apply lt_of_le_of_lt (Finset.sup_le (fun e _ ↦ ?_))
    (show (m i).natDegree - 1 < (m i).natDegree by have := hd i; omega)
  rw [MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((boundedMonomial_degreeOf_le m e i).trans
    (by have := (e i).isLt; omega))

theorem monicNormalForm_degreeOf_lt (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (hd : ∀ i, 0 < (m i).natDegree) (p : MvPolynomial (Fin n) R) (i : Fin n) :
    (monicNormalForm m hm hd p).degreeOf i < (m i).natDegree :=
  monicRepresentative_degreeOf_lt m hd _ i

private theorem finSuccEquiv_mPoly (m : Fin (n + 1) → Polynomial R) (i : Fin (n + 1)) :
    MvPolynomial.finSuccEquiv R n (mPoly m i) =
      Polynomial.aeval (MvPolynomial.finSuccEquiv R n (MvPolynomial.X i)) (m i) := by
  exact (Polynomial.aeval_algHom_apply (MvPolynomial.finSuccEquiv R n).toAlgHom _ _).symm

private theorem finSuccEquiv_mPoly_rotate (m : Fin (n + 1) → Polynomial R) :
    Fin.snoc (fun i ↦ Polynomial.C (mPoly (fun j ↦ m j.succ) i))
      ((m 0).map MvPolynomial.C) =
    (fun i ↦ MvPolynomial.finSuccEquiv R n (mPoly m i)) ∘ finRotate (n + 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last, Function.comp_apply, finRotate_last, finSuccEquiv_mPoly,
      MvPolynomial.finSuccEquiv_X_zero, Polynomial.aeval_X_left_eq_map]
    rfl
  · simp only [Fin.snoc_castSucc, Function.comp_apply]
    rw [show finRotate (n + 1) j.castSucc = j.succ from finRotate_of_lt j.isLt,
      finSuccEquiv_mPoly, MvPolynomial.finSuccEquiv_X_succ]
    exact (Polynomial.aeval_algHom_apply
      (Polynomial.CAlgHom (R := R) (A := MvPolynomial (Fin n) R)) _ _).symm

/-- Separate monic variables are permutably regular, even over a coefficient ring
with zero divisors. This is the precise regularity used by principal fractions. -/
theorem mPoly_isPermRegular (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic) :
    HodgeComputer.CechDeRham.IsPermRegular (MvPolynomial (Fin n) R) (mPoly m) := by
  induction n with
  | zero => intro S i; exact Fin.elim0 i
  | succ n ih =>
    have ht := (ih (fun i ↦ m i.succ) (fun i ↦ hm i.succ)).snoc_monic
      ((hm 0).map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))
    rw [finSuccEquiv_mPoly_rotate] at ht
    have hp := ht.comp_emb (finRotate (n + 1)).symm.toEmbedding
    simp only [Function.comp_def, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at hp
    have h := hp.ringEquiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv
    simpa only [Function.comp_def, AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply] using h

/-- The first-denominator map for the actual separate monic equations. -/
def monicFirstDenominator (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic) :
    (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range (mPoly m))) →ₗ[MvPolynomial (Fin n) R]
      GenFrac (MvPolynomial (Fin n) R) (mPoly m) :=
  regularFirstDenominator (mPoly_isPermRegular m hm)

theorem monicFirstDenominator_injective (m : Fin n → Polynomial R)
    (hm : ∀ i, (m i).Monic) : Function.Injective (monicFirstDenominator m hm) :=
  regularFirstDenominator_injective (mPoly_isPermRegular m hm)

end SeparateVariables

section Annihilator

open HodgeComputer.CechDeRham

variable {A : Type*} [CommRing A] {n : ℕ}

private theorem mkMod_pow_reset (f : Fin n → A) (a : A) (α : Fin n → ℕ) (i : Fin n) :
    f i ^ α i • mkMod f a α = mkMod f a (Function.update α i 0) := by
  generalize hk : α i = k
  induction k generalizing α with
  | zero =>
    rw [pow_zero, one_smul, Function.update_eq_self_iff.mpr hk.symm]
  | succ k ih =>
    rw [pow_succ, mul_smul, mkMod_mul_t_succ f a α i k hk]
    rw [ih (Function.update α i k) (Function.update_self _ _ _), Function.update_idem]

private theorem mkMod_reset_of_annihilated {f : Fin n → A} (hreg : IsPermRegular A f)
    (a : A) (α : Fin n → ℕ) (i : Fin n) (hk : f i • mkMod f a α = 0) :
    ∃ b : A, mkMod f a α = mkMod f b (Function.update α i 0) := by
  let ν := Function.update (fun j ↦ α j + 1) i (α i)
  have he : Function.update ν i (1 + ν i) = fun j ↦ α j + 1 := by
    funext j
    by_cases hj : j = i <;> simp [ν, hj, Nat.add_comm]
  have hc : a ∈ powIdeal f Finset.univ ν := by
    apply hreg.cancel_pow_in_powIdeal Finset.univ (Finset.mem_univ i) 1 ν a
    rw [he, pow_one]
    exact (mkMod_eq_zero_iff hreg _ α).mp (by rw [← mkMod_smul]; exact hk)
  obtain ⟨b, r, hr, ha⟩ := (mem_powIdeal_erase_iff f (Finset.mem_univ i) ν a).mp hc
  have hr' : r ∈ powIdeal f (Finset.univ.erase i) (fun j ↦ α j + 1) := by
    have hn : powIdeal f (Finset.univ.erase i) ν =
        powIdeal f (Finset.univ.erase i) (fun j ↦ α j + 1) :=
      powIdeal_congr f _ (fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
    exact hn ▸ hr
  have hz : mkMod f r α = 0 := (mkMod_eq_zero_iff hreg r α).mpr
    (powIdeal_mono_subset f (Finset.erase_subset i Finset.univ) _ hr')
  refine ⟨b, ?_⟩
  rw [ha, mkMod_add, hz, add_zero, show ν i = α i from Function.update_self _ _ _]
  rw [mul_comm, ← mkMod_smul, mkMod_pow_reset]

private theorem mkMod_first_of_annihilated {f : Fin n → A} (hreg : IsPermRegular A f)
    (a : A) (α : Fin n → ℕ) (hk : ∀ i, f i • mkMod f a α = 0) :
    ∃ b : A, mkMod f a α = mkMod f b 0 := by
  suffices ∀ N : ℕ, ∀ (a : A) (α : Fin n → ℕ), multiDeg α = N →
      (∀ i, f i • mkMod f a α = 0) → ∃ b : A, mkMod f a α = mkMod f b 0 from
    this _ a α rfl hk
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a α hN hk
    by_cases hα : α = 0
    · exact ⟨a, by rw [hα]⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < α i := by
      by_contra h
      push Not at h
      exact hα (funext (fun i ↦ Nat.eq_zero_of_le_zero (h i)))
    obtain ⟨b, hb⟩ := mkMod_reset_of_annihilated hreg a α i (hk i)
    have hlt : multiDeg (Function.update α i 0) < N := by
      unfold multiDeg at hN ⊢
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), zero_add,
        Finset.sdiff_singleton_eq_erase]
      have hs := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
      omega
    obtain ⟨c, hc⟩ := ih _ hlt b _ rfl (fun j ↦ by rw [← hb]; exact hk j)
    exact ⟨c, hb.trans hc⟩

private theorem localCohom_first_of_annihilated {f : Fin n → A} (hreg : IsPermRegular A f)
    (z : localCohomMod A f) (hz : ∀ i, f i • z = 0) : ∃ b : A, z = mkMod f b 0 := by
  obtain ⟨u, rfl⟩ := (localCohomSub A f).mkQ_surjective z
  obtain ⟨m, a, rfl⟩ := exists_mkFrac_eq f u
  exact mkMod_first_of_annihilated hreg a (fun _ ↦ m) hz

/-- First denominators identify the common annihilator of a permutably regular sequence. -/
theorem regularFirstDenominator_mem_range_iff {f : Fin n → A} (hreg : IsPermRegular A f)
    (z : GenFrac A f) :
    z ∈ LinearMap.range (regularFirstDenominator hreg) ↔ ∀ i, f i • z = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ i
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [regularFirstDenominator_mk]
    change f i • genFracLinear f a = 0
    rw [← map_smul]
    exact genFrac_smul_denominator f i a
  · intro hz
    obtain ⟨b, hb⟩ := localCohom_first_of_annihilated hreg (ringFractionEquiv f z)
      (fun i ↦ by rw [← map_smul, hz i, map_zero])
    refine ⟨Ideal.Quotient.mk _ b, ?_⟩
    apply (ringFractionEquiv f).injective
    rw [regularFirstDenominator_mk, ringFractionEquiv_genFrac]
    exact hb.symm

theorem monicFirstDenominator_mem_range_iff {R : Type*} [CommRing R]
    (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic)
    (z : GenFrac (MvPolynomial (Fin n) R) (mPoly m)) :
    z ∈ LinearMap.range (monicFirstDenominator m hm) ↔ ∀ i, mPoly m i • z = 0 :=
  regularFirstDenominator_mem_range_iff (mPoly_isPermRegular m hm) z

private theorem permRegular_free_module {A T : Type*} [CommRing A] [AddCommGroup T] [Module A T] [Module.Free A T]
    {n : ℕ} {f : Fin n → A} (hreg : IsPermRegular A f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    IsSMulRegular (T ⧸ (Ideal.span (f '' (S : Set (Fin n))) • (⊤ : Submodule A T))) (f i) := by
  let I := Ideal.span (f '' (S : Set (Fin n)))
  have hbase : IsSMulRegular (A ⧸ I) (f i) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hreg S i hi a
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact hq
  exact ((TensorProduct.quotTensorEquivQuotSMul T I).isSMulRegular_congr (f i)).mp
    (hbase.rTensor T)

private theorem permRegular_isWeaklyRegular {A T : Type*} [CommRing A] [AddCommGroup T] [Module A T] [Module.Free A T]
    {n : ℕ} {f : Fin n → A} (hreg : IsPermRegular A f) :
    RingTheory.Sequence.IsWeaklyRegular T (List.ofFn f) := by
  have hprefix (i : ℕ) : Ideal.ofList ((List.ofFn f).take i) =
      Ideal.span (f '' ((Finset.univ.filter (fun j : Fin n ↦ j.val < i)) : Set (Fin n))) := by
    unfold Ideal.ofList
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hja⟩
      refine ⟨⟨j, (lt_min_iff.mp hj).2⟩, (lt_min_iff.mp hj).1, ?_⟩
      simpa only [List.getElem_ofFn] using hja
    · rintro ⟨j, hji, hja⟩
      exact ⟨j.val, lt_min hji j.isLt, by simpa only [List.getElem_ofFn] using hja⟩
  constructor
  intro i hi
  rw [hprefix, List.getElem_ofFn]
  exact permRegular_free_module hreg _ ⟨i, by simpa only [List.length_ofFn] using hi⟩ (by simp)

theorem mPoly_free_isRegular {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic) (hd : ∀ i, 0 < (m i).natDegree)
    (T : Type*) [AddCommGroup T] [Module (MvPolynomial (Fin n) R) T]
    [Module.Free (MvPolynomial (Fin n) R) T] [Nontrivial T] :
    RingTheory.Sequence.IsRegular T (List.ofFn (mPoly m)) := by
  have hI : Ideal.ofList (List.ofFn (mPoly m)) = Ideal.span (Set.range (mPoly m)) := by
    unfold Ideal.ofList
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
  have : Nontrivial (MonicQuot m) := monicQuot_nontrivial_of_basis m hd (monicBasis m hm hd)
  have hten : Nontrivial (TensorProduct (MvPolynomial (Fin n) R) (MonicQuot m) T) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_left (MvPolynomial (Fin n) R) (MonicQuot m) (N := T)).mpr inferInstance
  have hquot : Nontrivial (T ⧸ (Ideal.span (Set.range (mPoly m)) •
      (⊤ : Submodule (MvPolynomial (Fin n) R) T))) :=
    (TensorProduct.quotTensorEquivQuotSMul T (Ideal.span (Set.range (mPoly m)))).injective.nontrivial
  refine ⟨permRegular_isWeaklyRegular (mPoly_isPermRegular m hm), ?_⟩
  rw [hI]
  exact Ne.symm (Submodule.Quotient.nontrivial_iff.mp hquot)

private theorem nontrivial_of_polynomial_natDegree_pos {R : Type*} [CommRing R]
    (p : Polynomial R) (hp : 0 < p.natDegree) : Nontrivial R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (Polynomial R) := Module.subsingleton R _
    have hz : p = 0 := Subsingleton.elim _ _
    rw [hz, Polynomial.natDegree_zero] at hp
    exact False.elim (Nat.not_lt_zero _ hp)
  · exact hR

theorem mPoly_isRegular {R : Type*} [CommRing R]
    (m : Fin 4 → Polynomial R) (hm : ∀ i, (m i).Monic) (hd : ∀ i, 0 < (m i).natDegree) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) R) (List.ofFn (mPoly m)) := by
  have : Nontrivial R := nontrivial_of_polynomial_natDegree_pos (m 0) (hd 0)
  exact mPoly_free_isRegular m hm hd (MvPolynomial (Fin 4) R)

theorem mPoly_four_free_isRegular {R : Type*} [CommRing R]
    (m : Fin 4 → Polynomial R) (hm : ∀ i, (m i).Monic) (hd : ∀ i, 0 < (m i).natDegree)
    (T : Type*) [AddCommGroup T] [Module (MvPolynomial (Fin 4) R) T]
    [Module.Free (MvPolynomial (Fin 4) R) T] [Nontrivial T] :
    RingTheory.Sequence.IsRegular T (List.ofFn (mPoly m)) := by
  have : Nontrivial R := nontrivial_of_polynomial_natDegree_pos (m 0) (hd 0)
  exact mPoly_free_isRegular m hm hd T

theorem mPoly_free_isWeaklyRegular {R T : Type*} [CommRing R] {n : ℕ}
    [AddCommGroup T] [Module (MvPolynomial (Fin n) R) T] [Module.Free (MvPolynomial (Fin n) R) T]
    (m : Fin n → Polynomial R) (hm : ∀ i, (m i).Monic) :
    RingTheory.Sequence.IsWeaklyRegular T (List.ofFn (mPoly m)) :=
  permRegular_isWeaklyRegular (mPoly_isPermRegular m hm)

end Annihilator

end QcrGysinBTMonicCover
