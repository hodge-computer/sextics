import Proposal.QcrGysinBTRegularNumerator
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Split evaluation on the regular monic quotient

The canonical base volume in `QcrTraceForm` is ordered as
`D(u₄₀) ∧ D(u₄₁) ∧ D(t)`.

Generic split points separate the actual Laurent monic quotient and each of its
principal localizations. Iterating the split-residue coefficient identity computes
`regularTopCoeff` on every element of that quotient, using the frozen monic basis.

The restriction of overlap three-forms to the smooth quotient charts, their
compatible determinant numerators, and the comparison of their normalized point
values with component differential traces remain to be constructed. This module
therefore does not export `regularNumerator` or
`topMonicCoeff_regularNumerator_eq_finiteCurveTrace`.
-/

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTMonicCover QcrGysinBTRegularNumerator

namespace QcrGysinBTRegularNumeratorClose

/-- A bounded polynomial is determined by its values on a sufficiently large box. -/
theorem polynomial_eq_zero_of_grid {N : Type*} [Field N] {n : ℕ}
    (p : MvPolynomial (Fin n) N) (s : Fin n → Finset N)
    (hd : ∀ i, p.degreeOf i < (s i).card)
    (hp : ∀ x : Fin n → N, (∀ i, x i ∈ s i) → MvPolynomial.eval x p = 0) :
    p = 0 := by
  induction n with
  | zero =>
    apply (MvPolynomial.isEmptyRingEquiv N (Fin 0)).injective
    change MvPolynomial.constantCoeff p = 0
    simpa only [MvPolynomial.eval_zero] using hp 0 (fun i ↦ i.elim0)
  | succ n ih =>
    apply (MvPolynomial.finSuccEquiv N n).injective
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    simp only [map_zero, Polynomial.coeff_zero]
    apply ih _ (fun i ↦ s i.succ) (fun i ↦
      (MvPolynomial.degreeOf_coeff_finSuccEquiv p i k).trans_lt (hd i.succ))
    intro x hx
    suffices hq : ((MvPolynomial.finSuccEquiv N n p).map (MvPolynomial.eval x)) = 0 by
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
        congrArg (fun q : Polynomial N ↦ q.coeff k) hq
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (s 0)
    · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      exact_mod_cast (Polynomial.natDegree_map_le.trans_lt
        (by simpa only [MvPolynomial.natDegree_finSuccEquiv] using hd 0))
    · intro y hy
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      exact hp (Fin.cons y x) (Fin.forall_fin_succ.mpr ⟨hy, hx⟩)

section SplitEvaluation

variable {A N : Type*} [CommRing A] [Field N] [Algebra A N] {n : ℕ}

/-- Evaluate the monic quotient at a tuple of roots. -/
def monicPointEval (m : Fin n → Polynomial A) (p : Fin n → N)
    (hp : ∀ i, Polynomial.aeval (p i) (m i) = 0) : MonicQuot m →ₐ[A] N :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval p) (by
    change Ideal.span (Set.range (mPoly m)) ≤ RingHom.ker (MvPolynomial.aeval p).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.aeval p (Polynomial.aeval (MvPolynomial.X i) (m i)) = 0
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    exact hp i)

theorem monicPointEval_mk (m : Fin n → Polynomial A) (p : Fin n → N)
    (hp : ∀ i, Polynomial.aeval (p i) (m i) = 0) (q : MvPolynomial (Fin n) A) :
    monicPointEval m p hp (monicQuotient m q) = MvPolynomial.aeval p q := rfl

/-- A root grid of full size separates elements of a monic quotient over any
coefficient ring embedded in the splitting field. -/
theorem monicQuot_eq_zero_of_grid (m : Fin n → Polynomial A)
    (hm : ∀ i, (m i).Monic) (hd : ∀ i, 0 < (m i).natDegree)
    (hinj : Function.Injective (algebraMap A N)) (s : Fin n → Finset N)
    (hs : ∀ i y, y ∈ s i → Polynomial.aeval y (m i) = 0)
    (hcard : ∀ i, (m i).natDegree ≤ (s i).card) (x : MonicQuot m)
    (hx : ∀ (p : Fin n → N) (hp : ∀ i, p i ∈ s i),
      monicPointEval m p (fun i ↦ hs i (p i) (hp i)) x = 0) : x = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (monicNormalForm_eq_zero_iff m hm hd q).mp
  apply MvPolynomial.map_injective (algebraMap A N) hinj
  rw [map_zero]
  apply polynomial_eq_zero_of_grid _ s
  · intro i
    simpa only [MvPolynomial.degreeOf, MvPolynomial.degrees_map_of_injective _ hinj] using
      (monicNormalForm_degreeOf_lt m hm hd q i).trans_le (hcard i)
  · intro p hp
    rw [MvPolynomial.eval_map]
    change monicPointEval m p (fun i ↦ hs i (p i) (hp i))
      (monicQuotient m (monicNormalForm m hm hd q)) = 0
    rw [monicQuotient_normalForm]
    exact hx p hp

end SplitEvaluation

section PrincipalSeparation

variable {A N ι : Type*} [CommRing A] [Field N]

/-- A field-valued point extends to a principal open exactly when its denominator
does not vanish. -/
def principalPointEval (d : A) (p : A →+* N) (hp : p d ≠ 0) :
    Localization.Away d →+* N :=
  IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hp)

theorem principalPointEval_algebraMap (d : A) (p : A →+* N) (hp : p d ≠ 0) (a : A) :
    principalPointEval d p hp (algebraMap A (Localization.Away d) a) = p a :=
  IsLocalization.Away.lift_eq _ _ _

/-- Restrict a separating family of field-valued points to a principal open. -/
def principalSplitRestriction (d : A) (p : ι → A →+* N) :
    Localization.Away d →+* ({i // p i d ≠ 0} → N) :=
  RingHom.pi fun i ↦ principalPointEval d (p i.1) i.2

/-- Point separation survives principal localization. Points outside the open
are killed by multiplying once by its denominator. -/
theorem principalSplitRestriction_injective (d : A) (p : ι → A →+* N)
    (hsep : ∀ a : A, (∀ i, p i a = 0) → a = 0) :
    Function.Injective (principalSplitRestriction d p) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers d)
  intro a ha
  apply (IsLocalization.map_eq_zero_iff (Submonoid.powers d) (Localization.Away d) a).mpr
  refine ⟨⟨d, Submonoid.mem_powers d⟩, hsep (d * a) ?_⟩
  intro i
  by_cases hi : p i d = 0
  · rw [map_mul, hi, zero_mul]
  · have hai := congrFun ha ⟨i, hi⟩
    change principalPointEval d (p i) hi (algebraMap A (Localization.Away d) a) = 0 at hai
    rw [principalPointEval_algebraMap] at hai
    rw [map_mul, hai, mul_zero]

end PrincipalSeparation

section SplitCoefficients

variable {N : Type*} [Field N] [DecidableEq N]

theorem nodal_roots_eq (m : Polynomial N) (hm : m.Monic)
    (hsep : m.Separable) (hsplit : m.Splits) :
    Lagrange.nodal m.roots.toFinset id = m := by
  classical
  change (m.roots.toFinset.val.map (fun x ↦ Polynomial.X - Polynomial.C x)).prod = m
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)]
  exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    hsplit.natDegree_eq_card_roots.symm

omit [DecidableEq N] in
/-- One-coordinate residue evaluation on every bounded monomial. -/
theorem split_power_residue {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → N) (hv : Set.InjOn v s) (e : ℕ) (he : e < s.card) :
    (∑ i ∈ s, v i ^ e / (Lagrange.nodal s v).derivative.eval (v i)) =
      if e = s.card - 1 then 1 else 0 := by
  have hrem : (Polynomial.X ^ e : Polynomial N) %ₘ Lagrange.nodal s v =
      Polynomial.X ^ e := by
    apply (Polynomial.modByMonic_eq_self_iff Lagrange.nodal_monic).mpr
    rw [Polynomial.degree_X_pow, Lagrange.degree_nodal]
    exact_mod_cast he
  have h := split_residue_coefficient s v hv (Polynomial.X ^ e)
  rw [hrem, Polynomial.coeff_X_pow] at h
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, eq_comm] using h.symm

end SplitCoefficients

section GenericSplitting

theorem genericParameter_isUnit :
    IsUnit (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X) := by
  apply (@isUnit_iff_ne_zero (RatFunc PfaffianField) inferInstance
    (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)).mpr
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_ne_zero :
    (Polynomial.X : Polynomial PfaffianField) ≠ 0)

/-- The Laurent coefficient ring maps to the frozen generic function field. -/
def regularToGeneric : R →ₐ[PfaffianField] RatFunc PfaffianField :=
  IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial PfaffianField)
    (f := IsScalarTower.toAlgHom PfaffianField (Polynomial PfaffianField)
      (RatFunc PfaffianField))
    genericParameter_isUnit

instance : Algebra R (RatFunc PfaffianField) := regularToGeneric.toRingHom.toAlgebra

theorem regularToGeneric_algebraMap (p : Polynomial PfaffianField) :
    regularToGeneric (algebraMap (Polynomial PfaffianField) R p) =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) p :=
  IsLocalization.Away.lift_eq (Polynomial.X : Polynomial PfaffianField)
    genericParameter_isUnit p

instance : IsScalarTower (Polynomial PfaffianField) R (RatFunc PfaffianField) :=
  IsScalarTower.of_algebraMap_eq fun p ↦ by
    change algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) p =
      regularToGeneric (algebraMap (Polynomial PfaffianField) R p)
    exact (regularToGeneric_algebraMap p).symm

theorem regularToGeneric_injective : Function.Injective regularToGeneric := by
  change Function.Injective regularToGeneric.toRingHom
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers (Polynomial.X : Polynomial PfaffianField))
  intro p hp
  change regularToGeneric (algebraMap (Polynomial PfaffianField) R p) = 0 at hp
  rw [regularToGeneric_algebraMap] at hp
  rw [RatFunc.algebraMap_injective PfaffianField (hp.trans (map_zero _).symm), map_zero]

theorem m_R_map_generic (k : Fin 4) :
    (m_R k).map (algebraMap R (RatFunc PfaffianField)) =
      minpoly (RatFunc PfaffianField) (QcrGysinBTFiberGeometry.fiberCoordinate k) := by
  rw [m_R, Polynomial.map_map, ← IsScalarTower.algebraMap_eq
    (Polynomial PfaffianField) R (RatFunc PfaffianField), fiberMonicModel_map]

/-- One common splitting field for all four separate monic equations. -/
abbrev RegularSplitField := AlgebraicClosure (RatFunc PfaffianField)

theorem regularToSplit_injective :
    Function.Injective (algebraMap R RegularSplitField) := by
  have : IsSimpleRing (RatFunc PfaffianField) :=
    DivisionRing.isSimpleRing (RatFunc PfaffianField)
  have hf : Function.Injective
      (algebraMap (RatFunc PfaffianField) RegularSplitField) :=
    RingHom.injective _
  exact hf.comp regularToGeneric_injective

theorem m_R_map_split (k : Fin 4) :
    (m_R k).map (algebraMap R RegularSplitField) =
      (minpoly (RatFunc PfaffianField) (QcrGysinBTFiberGeometry.fiberCoordinate k)).map
        (algebraMap (RatFunc PfaffianField) RegularSplitField) := by
  rw [← m_R_map_generic, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- The distinct generic roots, in each of the four ordered coordinates. -/
def regularSplitRoots (k : Fin 4) : Finset RegularSplitField := by
  classical
  exact ((m_R k).map (algebraMap R RegularSplitField)).roots.toFinset

theorem regularSplitRoots_card (k : Fin 4) :
    (regularSplitRoots k).card = (m_R k).natDegree := by
  classical
  rw [regularSplitRoots, Multiset.toFinset_card_of_nodup]
  · exact IsAlgClosed.card_roots_map_eq_natDegree_of_injective
      (p := m_R k) regularToSplit_injective
  · rw [m_R_map_split]
    exact Polynomial.nodup_roots (QcrGysinBTFiberGeometry.fiber_minpoly_separable _).map

theorem regularSplitRoots_aeval (k : Fin 4) (y : RegularSplitField)
    (hy : y ∈ regularSplitRoots k) : Polynomial.aeval y (m_R k) = 0 := by
  classical
  have hroot := Polynomial.isRoot_of_mem_roots
    (Multiset.mem_toFinset.mp hy)
  simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def] using hroot

theorem regularSplitRoots_nodal (k : Fin 4) :
    Lagrange.nodal (regularSplitRoots k) id =
      (m_R k).map (algebraMap R RegularSplitField) := by
  classical
  apply nodal_roots_eq _ ((m_R_monic k).map _)
  · rw [m_R_map_split]
    exact (QcrGysinBTFiberGeometry.fiber_minpoly_separable _).map
  · exact IsAlgClosed.splits _

theorem regularSplit_power_residue (k : Fin 4) (e : ℕ) (he : e < (m_R k).natDegree) :
    (∑ y : {y // y ∈ regularSplitRoots k},
      y.1 ^ e / ((m_R k).map (algebraMap R RegularSplitField)).derivative.eval y.1) =
      if e = (m_R k).natDegree - 1 then 1 else 0 := by
  classical
  have h := split_power_residue (regularSplitRoots k) id (fun _ _ _ _ h ↦ h) e
    (by simpa only [regularSplitRoots_card] using he)
  rw [regularSplitRoots_nodal, regularSplitRoots_card] at h
  rw [← h]
  exact (Finset.sum_subtype (regularSplitRoots k) (fun _ ↦ Iff.rfl)
    (fun y : RegularSplitField ↦ y ^ e /
      ((m_R k).map (algebraMap R RegularSplitField)).derivative.eval y)).symm

/-- All tuples of generic roots, including points outside the original curve. -/
abbrev RegularSplitPoint := ∀ k : Fin 4, {y // y ∈ regularSplitRoots k}

instance : Fintype RegularSplitPoint := by
  classical
  infer_instance

def regularSplitPointEval (p : RegularSplitPoint) : B →ₐ[R] RegularSplitField :=
  monicPointEval m_R (fun k ↦ (p k).1)
    (fun k ↦ regularSplitRoots_aeval k (p k).1 (p k).2)

/-- The ordered product of the four separate monic derivatives. -/
def regularSplitJacobian (p : RegularSplitPoint) : RegularSplitField :=
  ∏ k, ((m_R k).map (algebraMap R RegularSplitField)).derivative.eval (p k).1

theorem regularSplitJacobian_ne_zero (p : RegularSplitPoint) :
    regularSplitJacobian p ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  rw [← regularSplitRoots_nodal k]
  exact split_derivative_ne_zero (regularSplitRoots k) id (fun _ _ _ _ h ↦ h)
    (p k).1 (p k).2

/-- The sum of the four-variable split residues as an `R`-linear functional. -/
def regularSplitResidue : B →ₗ[R] RegularSplitField :=
  ∑ p : RegularSplitPoint,
    (regularSplitJacobian p)⁻¹ • (regularSplitPointEval p).toLinearMap

theorem regularSplitResidue_apply (x : B) :
    regularSplitResidue x = ∑ p : RegularSplitPoint,
      regularSplitPointEval p x / regularSplitJacobian p := by
  simp only [regularSplitResidue, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem regularSplitResidue_basis (e : MonicExponent m_R) :
    regularSplitResidue (monicQuotient m_R (boundedMonomial m_R e)) =
      if e = topMonicExponent m_R m_R_degree_pos then 1 else 0 := by
  classical
  rw [regularSplitResidue_apply]
  simp only [regularSplitPointEval, monicPointEval_mk, boundedMonomial, map_prod,
    map_pow, MvPolynomial.aeval_X, regularSplitJacobian]
  simp_rw [← Finset.prod_div_distrib]
  rw [← Fintype.prod_sum (fun k : Fin 4 ↦ fun y : {y // y ∈ regularSplitRoots k} ↦
    y.1 ^ (e k).1 /
      ((m_R k).map (algebraMap R RegularSplitField)).derivative.eval y.1)]
  simp_rw [regularSplit_power_residue _ _ (e _).2]
  by_cases he : e = topMonicExponent m_R m_R_degree_pos
  · subst e
    simp only [topMonicExponent, ite_true, Finset.prod_const_one]
  · rw [ite_eq_right he]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact ite_eq_right (fun h ↦ hk (Fin.ext h))

/-- Iterating the four split-residue coefficient identities computes the top
bounded coefficient of every element of the actual regular monic quotient. -/
theorem regularTopCoeff_eq_splitResidue (x : B) :
    algebraMap R RegularSplitField (regularTopCoeff x) =
      ∑ p : RegularSplitPoint, regularSplitPointEval p x / regularSplitJacobian p := by
  have h : (Algebra.linearMap R RegularSplitField).comp regularTopCoeff =
      regularSplitResidue := by
    apply regularMonicBasis.ext
    intro e
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, regularMonicBasis,
      monicBasis_apply, regularTopCoeff, topMonicCoeff_basis, regularSplitResidue_basis]
    split_ifs <;> simp only [map_one, map_zero]
  exact (LinearMap.congr_fun h x).trans (regularSplitResidue_apply x)

theorem regularSplitPoint_separates (x : B)
    (hx : ∀ p : RegularSplitPoint, regularSplitPointEval p x = 0) : x = 0 := by
  apply monicQuot_eq_zero_of_grid m_R m_R_monic m_R_degree_pos
    regularToSplit_injective regularSplitRoots regularSplitRoots_aeval
    (fun k ↦ (regularSplitRoots_card k).ge)
  intro p hp
  exact hx (fun k ↦ ⟨p k, hp k⟩)

/-- The injective generic evaluation map for the actual Laurent monic quotient. -/
def regularSplitRestriction : B →+* (RegularSplitPoint → RegularSplitField) :=
  RingHom.pi fun p ↦ (regularSplitPointEval p).toRingHom

theorem regularSplitRestriction_injective : Function.Injective regularSplitRestriction := by
  apply (injective_iff_map_eq_zero regularSplitRestriction).mpr
  intro x hx
  exact regularSplitPoint_separates x (fun p ↦ congrFun hx p)

/-- The precise separation map needed on every chart overlap. -/
def regularPrincipalSplitRestriction (d : B) :
    Localization.Away d →+*
      ({p : RegularSplitPoint // regularSplitPointEval p d ≠ 0} → RegularSplitField) :=
  principalSplitRestriction d (fun p ↦ (regularSplitPointEval p).toRingHom)

theorem regularPrincipalSplitRestriction_injective (d : B) :
    Function.Injective (regularPrincipalSplitRestriction d) :=
  principalSplitRestriction_injective d (fun p ↦ (regularSplitPointEval p).toRingHom)
    regularSplitPoint_separates

/-- Equality on a principal open can be checked at exactly the generic split
points at which its denominator is nonzero. -/
theorem regularPrincipalSplit_ext (d : B) (x y : Localization.Away d)
    (h : ∀ (p : RegularSplitPoint) (hp : regularSplitPointEval p d ≠ 0),
      principalPointEval d (regularSplitPointEval p).toRingHom hp x =
        principalPointEval d (regularSplitPointEval p).toRingHom hp y) : x = y :=
  regularPrincipalSplitRestriction_injective d (funext fun p ↦ h p.1 p.2)

end GenericSplitting

/-- The base volume with the exact frozen order `D(u₄₀), D(u₄₁), D(t)`. -/
def canonicalRatFuncTopForm : deRhamModule GenericField (RatFunc PfaffianField) 3 :=
  deRhamMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField)
    (RatFunc PfaffianField)) 3 (polyDeRhamBasis3 polyTopIdx)

theorem ratFuncTopCoord_canonicalRatFuncTopForm :
    ratFuncTopCoord canonicalRatFuncTopForm = 1 := by
  rw [canonicalRatFuncTopForm, ratFuncTopCoord_map_poly]
  simp only [polyTopCoord, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, map_one]

end QcrGysinBTRegularNumeratorClose
