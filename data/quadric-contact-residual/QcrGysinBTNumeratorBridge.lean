import Proposal.QcrGysinBTRegularNumeratorEnd
import Proposal.QcrGysinBTMonicProjectiveTrace
import Proposal.QcrGysinBTMonicProjectiveTraceSeal
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Serialization of the regular monic numerator

The Laurent polynomial ring uses convolution multiplication. Its coefficient
representation is a finite support function, with its usual linear structure.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorClose
open QcrGysinBTRegularNumeratorEnd

namespace QcrGysinBTNumeratorBridge

/-- The frozen homogeneous equations, with their separate monic bounds. -/
def concreteMonicData : QcrGysinBTMonicProjectiveTraceSeal.MonicData monicHomogPoly where
  d := fiberMonicDegree
  H := monicHomogRemainder
  degree_pos := fiberMonicDegree_pos
  homogeneous := monicHomogPoly_isHomogeneous
  monic := monicHomogPoly_eq_pow_add
  remainder_mem := monicHomogRemainder_mem
  remainder_degree := monicHomogRemainder_degreeOf_lt
  remainder_vars := monicHomogRemainder_vars

@[simp] theorem concreteMonicData_d : concreteMonicData.d = fiberMonicDegree := rfl

instance : IsScalarTower PfaffianField (Polynomial PfaffianField)
    (LaurentPolynomial PfaffianField) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    exact (Polynomial.toLaurent_C c).symm

/-- The exact algebra isomorphism of the two localizations of `L[t]` at `t`. -/
def laurentAlgEquivR : R ≃ₐ[PfaffianField] LaurentPolynomial PfaffianField :=
  (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
    R (LaurentPolynomial PfaffianField)).restrictScalars PfaffianField

/-- Finite Laurent coefficient serialization. -/
def laurentEquivR : R ≃ₗ[PfaffianField] (ℤ →₀ PfaffianField) :=
  laurentAlgEquivR.toLinearEquiv.trans (AddMonoidAlgebra.coeffLinearEquiv PfaffianField)

@[simp] theorem laurentAlgEquivR_algebraMap (p : Polynomial PfaffianField) :
    laurentAlgEquivR (algebraMap (Polynomial PfaffianField) R p) = p.toLaurent :=
  (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
    R (LaurentPolynomial PfaffianField)).commutes p

/-- Evaluation at the generic parameter, including negative powers. -/
def laurentEval : LaurentPolynomial PfaffianField →+* RatFunc PfaffianField :=
  LaurentPolynomial.eval₂ (algebraMap PfaffianField (RatFunc PfaffianField))
    genericParameter_isUnit.unit

@[simp] theorem laurentEval_toLaurent (p : Polynomial PfaffianField) :
    laurentEval p.toLaurent = algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) p := by
  simpa only [laurentEval, LaurentPolynomial.eval₂_toLaurent, IsUnit.unit_spec, IsScalarTower.toAlgHom_apply] using
    Polynomial.eval₂_algebraMap_X p
      (IsScalarTower.toAlgHom PfaffianField (Polynomial PfaffianField) (RatFunc PfaffianField))

/-- Evaluating the serialized Laurent polynomial recovers the original fraction. -/
theorem laurentEquivR_eval (r : R) :
    laurentEval (AddMonoidAlgebra.ofCoeff (laurentEquivR r)) = regularToGeneric r := by
  exact RingHom.congr_fun
    (show laurentEval.comp laurentAlgEquivR.toRingHom = regularToGeneric.toRingHom from
      IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
        (RingHom.ext fun p ↦ (congrArg laurentEval (laurentAlgEquivR_algebraMap p)).trans
          ((laurentEval_toLaurent p).trans (regularToGeneric_algebraMap p).symm))) r

private def seriesParameter : (LaurentSeries PfaffianField)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by simp [HahnSeries.single_mul_single]
  inv_val := by simp [HahnSeries.single_mul_single]

private def laurentSeriesEval : LaurentPolynomial PfaffianField →+* LaurentSeries PfaffianField :=
  LaurentPolynomial.eval₂ HahnSeries.C seriesParameter

private theorem laurentSeriesEval_T (n : ℤ) :
    laurentSeriesEval (LaurentPolynomial.T n) = HahnSeries.single n 1 := by
  cases n with
  | ofNat n => simp [laurentSeriesEval, seriesParameter, HahnSeries.single_pow]
  | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        laurentSeriesEval, LaurentPolynomial.eval₂_T_neg_n]
      simp [seriesParameter, HahnSeries.single_pow]

private theorem laurentSeriesEval_coeff (p : LaurentPolynomial PfaffianField) (n : ℤ) :
    (laurentSeriesEval p).coeff n = p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, HahnSeries.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using congrArg₂ (· + ·) hp hq
  | C_mul_T m c =>
      rw [map_mul, laurentSeriesEval_T,
        show laurentSeriesEval (LaurentPolynomial.C c) = HahnSeries.C c from
          LaurentPolynomial.eval₂_C _ _ c]
      simp [HahnSeries.C_apply, HahnSeries.single_mul_single,
        ← LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, HahnSeries.coeff_single, eq_comm]

private theorem laurentSeriesEval_eq :
    ratFuncToLaurent.comp laurentEval = laurentSeriesEval := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
  apply Polynomial.ringHom_ext
  · intro c
    simpa [laurentEval, laurentSeriesEval] using ratFuncToLaurent_pfaffian c
  · simpa [laurentEval, laurentSeriesEval, seriesParameter, IsUnit.unit_spec] using
      ratFuncToLaurent_poly (Polynomial.X : Polynomial PfaffianField)

/-- All Laurent coefficients agree with expansion in the generic function field. -/
theorem laurentEquivR_coeff (r : R) (n : ℤ) :
    laurentEquivR r n = (ratFuncToLaurent (regularToGeneric r)).coeff n := by
  rw [← laurentEquivR_eval r]
  exact (laurentSeriesEval_coeff _ n).symm.trans
    (congrArg (fun f : LaurentSeries PfaffianField ↦ f.coeff n)
      (RingHom.congr_fun laurentSeriesEval_eq _)).symm

open QcrGysinBTMonicProjectiveTrace (BoundedExponent BoundedNumerator)

/-- Reindex the frozen basis by the recorded concrete monic degrees. -/
def regularExponentEquiv : MonicExponent m_R ≃ BoundedExponent fiberMonicDegree :=
  Equiv.piCongrRight fun k ↦ finCongr (m_R_natDegree k)

/-- Pack finite Laurent coordinates, keeping the base exponent first. -/
def serializeCoordinates {d : Fin 4 → ℕ}
    (c : BoundedExponent d → ℤ →₀ PfaffianField) : BoundedNumerator PfaffianField d :=
  Finsupp.equivMapDomain (Equiv.prodComm _ _)
    (Finsupp.uncurry (Finsupp.equivFunOnFinite.symm c))

@[simp] theorem serializeCoordinates_apply {d : Fin 4 → ℕ}
    (c : BoundedExponent d → ℤ →₀ PfaffianField) (n : ℤ) (e : BoundedExponent d) :
    serializeCoordinates c (n, e) = c e n := rfl

/-- Serialize every regular monic-basis coordinate without changing coefficients. -/
def boundedNumeratorOfB (u : B) : BoundedNumerator PfaffianField fiberMonicDegree :=
  serializeCoordinates fun e ↦ laurentEquivR (regularMonicBasis.repr u (regularExponentEquiv.symm e))

/-- The bounded Laurent numerator of an overlap three-form. -/
def boundedRegularNumerator
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    BoundedNumerator PfaffianField fiberMonicDegree :=
  boundedNumeratorOfB (regularNumerator θ)

private def boundedTop (d : Fin 4 → ℕ) (hd : ∀ k, 0 < d k) : BoundedExponent d :=
  fun k ↦ ⟨d k - 1, Nat.sub_lt (hd k) Nat.zero_lt_one⟩

private theorem isTop_iff {d : Fin 4 → ℕ} (hd : ∀ k, 0 < d k) (e : BoundedExponent d) :
    (∀ k, (e k : ℕ) = d k - 1) ↔ e = boundedTop d hd :=
  ⟨fun h ↦ funext fun k ↦ Fin.ext (h k), fun h k ↦ congrArg (fun e ↦ (e k : ℕ)) h⟩

private theorem topMonicCoeff_serializeCoordinates {d : Fin 4 → ℕ}
    (hd : ∀ k, 0 < d k) (c : BoundedExponent d → ℤ →₀ PfaffianField) :
    QcrGysinBTMonicProjectiveTrace.topMonicCoeff (serializeCoordinates c) = c (boundedTop d hd) := by
  classical
  simp only [QcrGysinBTMonicProjectiveTrace.topMonicCoeff, serializeCoordinates,
    Finsupp.sum_equivMapDomain, Equiv.prodComm_apply, Finsupp.sum_uncurry_index, isTop_iff hd]
  have h (e : BoundedExponent d) (f : ℤ →₀ PfaffianField) :
      (f.sum fun z c ↦ if e = boundedTop d hd then Finsupp.single z c else 0) =
        if e = boundedTop d hd then f else 0 := by
    by_cases he : e = boundedTop d hd <;> simp [he]
  change ((Finsupp.equivFunOnFinite.symm c).sum fun e f ↦
    f.sum fun z c ↦ if e = boundedTop d hd then Finsupp.single z c else 0) = _
  simp only [h, Finsupp.sum_ite_self_eq']
  rfl

private theorem regularExponentEquiv_symm_top :
    regularExponentEquiv.symm (boundedTop fiberMonicDegree fiberMonicDegree_pos) =
      topMonicExponent m_R m_R_degree_pos := by
  funext k
  apply Fin.ext
  simp [regularExponentEquiv, boundedTop, topMonicExponent, m_R_natDegree]

/-- The two top-coefficient APIs agree on every element of the regular quotient. -/
theorem topMonicCoeff_boundedNumeratorOfB (u : B) :
    QcrGysinBTMonicProjectiveTrace.topMonicCoeff (boundedNumeratorOfB u) =
      laurentEquivR (regularTopCoeff u) :=
  (topMonicCoeff_serializeCoordinates fiberMonicDegree_pos _).trans
    (congrArg (fun e : MonicExponent m_R ↦ laurentEquivR (regularMonicBasis.repr u e))
      regularExponentEquiv_symm_top)

/-- Serialization preserves the top regular monic coefficient identically. -/
theorem topMonicCoeff_boundedRegularNumerator
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    QcrGysinBTMonicProjectiveTrace.topMonicCoeff (boundedRegularNumerator θ) =
      laurentEquivR (regularTopCoeff (regularNumerator θ)) :=
  topMonicCoeff_boundedNumeratorOfB _

/-- The ordered coefficient volume `D(u₄₀) ∧ D(u₄₁)`. -/
def canonicalPfaffianTwoForm : deRhamModule GenericField PfaffianField 2 := pfaffianTopForm

/-- The form-valued expansion has exactly the serialized scalar coefficients. -/
theorem laurentEquivR_expand (r : R) (n : ℤ) :
    (ratFuncExpand (regularToGeneric r • canonicalRatFuncTopForm)).coeff n =
      (laurentEquivR r n) • canonicalPfaffianTwoForm := by
  rw [ratFuncExpand_coeff, map_smul, ratFuncTopCoord_canonicalRatFuncTopForm,
    smul_eq_mul, mul_one, ← laurentEquivR_coeff]
  rfl

/-- The coefficient at `t⁻¹` is exactly the residue class of the finite trace. -/
theorem coeff_neg_one_boundedRegularNumerator_eq_ratFuncResidueClass
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    QcrGysinBinding.embedP
      ((QcrGysinBTMonicProjectiveTrace.topMonicCoeff (boundedRegularNumerator θ) (-1)) •
        canonicalPfaffianTwoForm) =
      QcrGysinBinding.ratFuncResidueClass (QcrGysinBTFourNormal.finiteCurveTrace θ) := by
  rw [topMonicCoeff_boundedRegularNumerator]
  change QcrGysinBinding.embedP _ =
    QcrGysinBinding.embedP ((ratFuncExpand (QcrGysinBTFourNormal.finiteCurveTrace θ)).coeff (-1))
  rw [← topMonicCoeff_regularNumerator_eq_finiteCurveTrace]
  exact congrArg QcrGysinBinding.embedP (laurentEquivR_expand _ (-1)).symm

/-- The regular invertible projection parameter. -/
def regularParameterUnit : Rˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := R)
    (Polynomial.X : Polynomial PfaffianField)).unit

@[simp] theorem regularParameterUnit_val :
    (regularParameterUnit : R) = algebraMap (Polynomial PfaffianField) R Polynomial.X :=
  IsUnit.unit_spec _

private def regularLaurentEval : LaurentPolynomial PfaffianField →+* R :=
  LaurentPolynomial.eval₂ (algebraMap PfaffianField R) regularParameterUnit

private theorem regularLaurentEval_toLaurent (p : Polynomial PfaffianField) :
    regularLaurentEval p.toLaurent = algebraMap (Polynomial PfaffianField) R p := by
  simpa only [regularLaurentEval, LaurentPolynomial.eval₂_toLaurent, regularParameterUnit_val,
    IsScalarTower.toAlgHom_apply] using
    Polynomial.eval₂_algebraMap_X p (IsScalarTower.toAlgHom PfaffianField (Polynomial PfaffianField) R)

private theorem regularLaurentEval_eq : regularLaurentEval = laurentAlgEquivR.symm.toRingHom :=
  IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
    (RingHom.ext fun p ↦ (regularLaurentEval_toLaurent p).trans
      ((IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
        R (LaurentPolynomial PfaffianField)).symm.commutes p).symm)

/-- Finite Laurent evaluation already recovers the coefficient over the regular ring. -/
theorem laurentEquivR_sum (r : R) :
    (laurentEquivR r).sum (fun z c ↦ algebraMap PfaffianField R c *
      ((regularParameterUnit ^ z : Rˣ) : R)) = r := by
  have h := RingHom.congr_fun regularLaurentEval_eq (laurentAlgEquivR r)
  simpa [regularLaurentEval, LaurentPolynomial.eval₂_eq_smeval,
    LaurentPolynomial.smeval_eq_sum, Algebra.smul_def, laurentEquivR] using h

/-- Chart zero: `x = 1`, `z = t`, and the four normal coordinates are unchanged. -/
def numeratorDehomog0 : MvPolynomial (Fin 6) PfaffianField →+* S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap PfaffianField R))
    (Fin.append ![1, MvPolynomial.C (regularParameterUnit : R)] (MvPolynomial.X : Fin 4 → S))

@[simp] theorem numeratorDehomog0_C (c : PfaffianField) :
    numeratorDehomog0 (MvPolynomial.C c) = MvPolynomial.C (algebraMap PfaffianField R c) :=
  MvPolynomial.eval₂_C _ _ _

@[simp] theorem numeratorDehomog0_X_zero : numeratorDehomog0 (MvPolynomial.X 0) = 1 :=
  (MvPolynomial.eval₂_X _ _ _).trans (Fin.append_left _ _ (0 : Fin 2))

@[simp] theorem numeratorDehomog0_X_one :
    numeratorDehomog0 (MvPolynomial.X 1) = MvPolynomial.C (regularParameterUnit : R) :=
  (MvPolynomial.eval₂_X _ _ _).trans (Fin.append_left _ _ (1 : Fin 2))

@[simp] theorem numeratorDehomog0_Y (k : Fin 4) :
    numeratorDehomog0 (QcrGysinBTGenFracTransform.Y k) = MvPolynomial.X k := by
  simp [numeratorDehomog0, QcrGysinBTGenFracTransform.Y, Fin.append_right]

private theorem regularParameter_pow_clear (b : ℕ) (z : ℤ) (hz : 0 ≤ (b : ℤ) + z) :
    (regularParameterUnit : R) ^ ((b : ℤ) + z).toNat =
      (regularParameterUnit : R) ^ b * ((regularParameterUnit ^ z : Rˣ) : R) := by
  have h := congrArg (fun u : Rˣ ↦ (u : R)) (zpow_add regularParameterUnit (b : ℤ) z)
  rw [← Int.toNat_of_nonneg hz, zpow_natCast] at h
  simpa only [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val] using h

/-- Evaluate a bounded Laurent numerator on the regular affine overlap. -/
def boundedLaurentPolynomial {d : Fin 4 → ℕ} (h : BoundedNumerator PfaffianField d) : S :=
  h.sum fun m c ↦
    MvPolynomial.C (algebraMap PfaffianField R c * ((regularParameterUnit ^ m.1 : Rˣ) : R)) *
      ∏ k, MvPolynomial.X k ^ (m.2 k : ℕ)

private theorem homogeneousMonomial_dehomog0 (d : Fin 4 → ℕ) (a b : ℕ)
    (m : ℤ × BoundedExponent d) (c : PfaffianField) (hz : 0 ≤ (b : ℤ) + m.1) :
    numeratorDehomog0 (QcrGysinBTMonicProjectiveTrace.homogeneousMonomial d a b m c) =
      MvPolynomial.C ((regularParameterUnit : R) ^ b) *
        (MvPolynomial.C (algebraMap PfaffianField R c * ((regularParameterUnit ^ m.1 : Rˣ) : R)) *
          ∏ k, MvPolynomial.X k ^ (m.2 k : ℕ)) := by
  simp only [QcrGysinBTMonicProjectiveTrace.homogeneousMonomial, map_mul, numeratorDehomog0.map_pow,
    map_prod, numeratorDehomog0_C, numeratorDehomog0_X_zero, numeratorDehomog0_X_one,
    numeratorDehomog0_Y, one_pow, mul_one, ← MvPolynomial.C_pow,
    regularParameter_pow_clear b m.1 hz]
  ac_rfl

/-- Dehomogenization clears precisely the chosen `z` pole; the `x` pole disappears. -/
theorem homogeneousNumerator_dehomog0 {d : Fin 4 → ℕ}
    (h : BoundedNumerator PfaffianField d) (a b : ℕ)
    (hz : ∀ m ∈ h.support, 0 ≤ (b : ℤ) + m.1) :
    numeratorDehomog0 (QcrGysinBTMonicProjectiveTrace.homogeneousNumerator h a b) =
      MvPolynomial.C ((regularParameterUnit : R) ^ b) * boundedLaurentPolynomial h := by
  classical
  simp only [QcrGysinBTMonicProjectiveTrace.homogeneousNumerator, boundedLaurentPolynomial,
    Finsupp.sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ homogeneousMonomial_dehomog0 d a b m (h m) (hz m hm)

private theorem boundedLaurentPolynomial_serializeCoordinates {d : Fin 4 → ℕ}
    (c : BoundedExponent d → ℤ →₀ PfaffianField) :
    boundedLaurentPolynomial (serializeCoordinates c) =
      ∑ e, MvPolynomial.C ((c e).sum fun z a ↦
        algebraMap PfaffianField R a * ((regularParameterUnit ^ z : Rˣ) : R)) *
          ∏ k, MvPolynomial.X k ^ (e k : ℕ) := by
  classical
  simp only [boundedLaurentPolynomial, serializeCoordinates, Finsupp.sum_equivMapDomain,
    Equiv.prodComm_apply, Finsupp.sum_uncurry_index]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul]
  rfl

/-- The evaluated serialization is the bounded polynomial representative. -/
theorem boundedLaurentPolynomial_boundedNumeratorOfB (u : B) :
    boundedLaurentPolynomial (boundedNumeratorOfB u) =
      ∑ e : MonicExponent m_R, regularMonicBasis.repr u e • boundedMonomial m_R e := by
  classical
  rw [boundedNumeratorOfB, boundedLaurentPolynomial_serializeCoordinates]
  simp only [laurentEquivR_sum]
  exact Fintype.sum_equiv regularExponentEquiv.symm _ _
    (fun _ ↦ (MvPolynomial.smul_eq_C_mul _ _).symm)

/-- A representative-free normal form for the regular monic quotient. -/
def regularNormalForm (u : B) : S :=
  ∑ e : MonicExponent m_R, regularMonicBasis.repr u e • boundedMonomial m_R e

/-- Every polynomial representative has this same frozen monic normal form. -/
theorem regularNormalForm_monicQuotient (p : S) :
    regularNormalForm (monicQuotient m_R p) = monicNormalForm m_R m_R_monic m_R_degree_pos p := by
  rfl

/-- Chart zero recovers the regular numerator, with one explicit common pole. -/
theorem homogeneousNumerator_boundedRegularNumerator_dehomog0
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    let h := boundedRegularNumerator θ
    let b := QcrGysinBTMonicProjectiveTrace.coordinatePole h
    numeratorDehomog0 (QcrGysinBTMonicProjectiveTrace.homogeneousNumerator h b b) =
      MvPolynomial.C ((regularParameterUnit : R) ^ b) * regularNormalForm (regularNumerator θ) := by
  dsimp only
  rw [homogeneousNumerator_dehomog0 _ _ _
    (fun m hm ↦ (QcrGysinBTMonicProjectiveTrace.coordinatePole_bounds _ m hm).2),
    boundedRegularNumerator, boundedLaurentPolynomial_boundedNumeratorOfB]
  rfl

/-- The same chart identity for any polynomial representative of the glued numerator. -/
theorem homogeneousNumerator_boundedRegularNumerator_dehomog0_of_representative
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : S) (hp : monicQuotient m_R p = regularNumerator θ) :
    let h := boundedRegularNumerator θ
    let b := QcrGysinBTMonicProjectiveTrace.coordinatePole h
    numeratorDehomog0 (QcrGysinBTMonicProjectiveTrace.homogeneousNumerator h b b) =
      MvPolynomial.C ((regularParameterUnit : R) ^ b) *
        monicNormalForm m_R m_R_monic m_R_degree_pos p := by
  simpa only [← hp, regularNormalForm_monicQuotient] using
    homogeneousNumerator_boundedRegularNumerator_dehomog0 θ

private theorem polynomialTopForm_iota :
    polyDeRhamBasis3 polyTopIdx =
      exteriorPower.ιMulti (Polynomial PfaffianField) 3 polyKaehlerBasis := by
  have he : Set.powersetCard.ofFinEmbEquiv.symm polyTopIdx = OrderEmbedding.id (Fin 3) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  rw [polyDeRhamBasis3, exteriorPower.basis_apply, exteriorPower.ιMulti_family, he]
  rfl

private theorem pfaffianTwoForm_iota :
    canonicalPfaffianTwoForm = exteriorPower.ιMulti PfaffianField 2 pfaffianKaehlerBasis := by
  simp only [canonicalPfaffianTwoForm, pfaffianTopForm_eq, ← pfaffianKaehlerBasis_apply]

/-- The frozen top volume has coefficient volume first and `dt` last. -/
theorem canonicalRatFuncTopForm_eq_wedge :
    canonicalRatFuncTopForm =
      deRhamWedge GenericField (RatFunc PfaffianField) 2 1
        (deRhamMap (IsScalarTower.toAlgHom GenericField PfaffianField (RatFunc PfaffianField)) 2
          canonicalPfaffianTwoForm)
        (exteriorPower.ιMulti (RatFunc PfaffianField) 1
          (fun _ ↦ KaehlerDifferential.D GenericField (RatFunc PfaffianField) RatFunc.X)) := by
  rw [canonicalRatFuncTopForm, polynomialTopForm_iota, pfaffianTwoForm_iota,
    QcrGysinBTRegularNumeratorSeal.deRhamMap_iota,
    QcrGysinBTRegularNumeratorSeal.deRhamMap_iota, deRhamWedge_ιMulti]
  congr 1
  apply funext
  refine Fin.addCases (m := 2) (n := 1) ?_ ?_
  · intro j
    simp only [polyKaehlerBasis, Module.Basis.coe_mk, polyKaehlerGens, Fin.append_left]
    rw [pfaffianKaehlerBasis_apply, KaehlerDifferential.map_D, kaehlerMap_D, kaehlerMap_D]
    rfl
  · intro j
    simp only [polyKaehlerBasis, Module.Basis.coe_mk, polyKaehlerGens, Fin.append_right]
    rw [kaehlerMap_D]
    rfl

end QcrGysinBTNumeratorBridge
