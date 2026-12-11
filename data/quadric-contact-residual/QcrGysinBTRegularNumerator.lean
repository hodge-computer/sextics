import Proposal.QcrGysinBTMonicCover
import Proposal.QcrGysinBTGenFracTransform
import Proposal.QcrGysinBTCoherentGysin
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# QcrGysinBTRegularNumerator

Consolidated module combining: `QcrGysinBTRegularNumerator`, `QcrGysinBTRegularNumeratorClose`, `QcrGysinBTRegularNumeratorSeal`, `QcrGysinBTRegularNumeratorEnd`.
-/

set_option autoImplicit false

section

/-!
# Regular numerator algebra on the projection overlap

The coefficient ring retains only the inverse of the projection parameter.
The separate monic quotient therefore has no additional base denominators.

This module proves the local determinant-numerator descent, constructs the actual
incidence-chart matrices, identifies their normal ideals, and proves the finite
unit-ideal cover and affine linear gluing lemmas. The split Jacobian calculation
and the implication from curve-ideal annihilation to extraneous-point vanishing
are also established.

The restriction of the actual overlap three-forms to these quotient charts,
compatibility of their local numerators, and the iterated split-residue trace
identification remain to be constructed. Consequently `regularNumerator` and
`topMonicCoeff_regularNumerator_eq_finiteCurveTrace` are not exported here.
-/

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTMonicCover
open QcrGysinBTGenFracTransform QcrGysinBTCoherentGysin
open QcrGysinBTCoherentGysinClose

namespace QcrGysinBTRegularNumerator

/-- The projection overlap, before passing to its rational function field. -/
abbrev R := Localization.Away (Polynomial.X : Polynomial PfaffianField)

instance : IsDomain R := IsLocalization.Away.isDomain R
  (Polynomial.X_ne_zero : (Polynomial.X : Polynomial PfaffianField) ≠ 0)

/-- The four normal affine coordinates over the projection overlap. -/
abbrev S := MvPolynomial (Fin 4) R

/-- The integral monic equations after inverting the projection parameter. -/
def m_R (k : Fin 4) : Polynomial R :=
  (fiberMonicModel k).map (algebraMap (Polynomial PfaffianField) R)

theorem m_R_monic (k : Fin 4) : (m_R k).Monic :=
  (fiberMonicModel_monic k).map _

theorem m_R_natDegree (k : Fin 4) : (m_R k).natDegree = fiberMonicDegree k := by
  exact (fiberMonicModel_monic k).natDegree_map _

theorem m_R_degree_pos (k : Fin 4) : 0 < (m_R k).natDegree := by
  rw [m_R_natDegree]
  exact fiberMonicDegree_pos k

/-- The finite monic thickening of the curve on the overlap. -/
abbrev B := MonicQuot m_R

/-- Bounded monomial coordinates over the Laurent coefficient ring. -/
def regularMonicBasis : Module.Basis (MonicExponent m_R) R B :=
  monicBasis m_R m_R_monic m_R_degree_pos

instance : Module.Free R B := Module.Free.of_basis regularMonicBasis

instance : Module.Finite R B := Module.Finite.of_basis regularMonicBasis

theorem regularMonicIdeal_ne_top : Ideal.span (Set.range (mPoly m_R)) ≠ ⊤ :=
  monicIdeal_ne_top m_R m_R_monic m_R_degree_pos

instance : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr regularMonicIdeal_ne_top

/-- The top bounded coefficient, still in the Laurent coefficient ring. -/
def regularTopCoeff : B →ₗ[R] R := topMonicCoeff m_R m_R_monic m_R_degree_pos

/-- The first-denominator embedding for the actual overlap equations. -/
def regularFirstFraction : B →ₗ[S] GenFrac S (mPoly m_R) :=
  monicFirstDenominator m_R m_R_monic

theorem regularFirstFraction_injective : Function.Injective regularFirstFraction :=
  monicFirstDenominator_injective m_R m_R_monic

theorem regularFirstFraction_mem_range_iff (z : GenFrac S (mPoly m_R)) :
    z ∈ LinearMap.range regularFirstFraction ↔ ∀ k, mPoly m_R k • z = 0 :=
  monicFirstDenominator_mem_range_iff m_R m_R_monic z

section MatrixNumerators

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The adjugate relation applies to every element of the normal ideal. -/
theorem determinant_mul_mem_normalIdeal {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (a : A) (ha : a ∈ Ideal.span (Set.range f)) :
    M.det * a ∈ Ideal.span (Set.range m) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  simp only [Finset.mul_sum, mul_left_comm M.det]
  exact Ideal.sum_mem _ (fun i _ ↦ Ideal.mul_mem_left _ _
    (determinant_annihilates_quotient (Ideal.span (Set.range m)) M f m hM
      (fun j ↦ Ideal.subset_span ⟨j, rfl⟩) i))

/-- A top-form coordinate gives a scalar numerator before taking fractions. -/
def ambientMatrixNumerator (f m : Fin 4 → A) (M : Matrix (Fin 4) (Fin 4) A)
    (coord : deRhamModule K A 7 →ₗ[A] A) :
    deRhamModule K A 3 →ₗ[A] A ⧸ Ideal.span (Set.range m) :=
  (Submodule.mkQ (Ideal.span (Set.range m))).comp
    ((M.det • coord).comp ((deRhamWedge K A 3 4).flip (normalWedge f)))

theorem ambientMatrixNumerator_apply (f m : Fin 4 → A)
    (M : Matrix (Fin 4) (Fin 4) A) (coord : deRhamModule K A 7 →ₗ[A] A)
    (theta : deRhamModule K A 3) :
    ambientMatrixNumerator f m M coord theta = Ideal.Quotient.mk _
      (M.det * coord (deRhamWedge K A 3 4 theta (normalWedge f))) := rfl

theorem ambientMatrixNumerator_smul_mem {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (coord : deRhamModule K A 7 →ₗ[A] A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) (theta : deRhamModule K A 3) :
    ambientMatrixNumerator f m M coord (a • theta) = 0 := by
  rw [ambientMatrixNumerator_apply]
  rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, ← mul_assoc]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right _ _ (determinant_mul_mem_normalIdeal M hM a ha))

theorem ambientMatrixNumerator_conormal (f m : Fin 4 → A)
    (M : Matrix (Fin 4) (Fin 4) A) (coord : deRhamModule K A 7 →ₗ[A] A)
    (i : Fin 4) (eta : deRhamModule K A 2) :
    ambientMatrixNumerator f m M coord
      (deRhamWedge K A 1 2 (normalDifferential f i) eta) = 0 := by
  simp only [ambientMatrixNumerator_apply, normalDifferential_wedge_normalWedge,
    map_zero, mul_zero]

theorem liftRelations_le_ker_ambientMatrixNumerator {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (coord : deRhamModule K A 7 →ₗ[A] A) :
    liftRelations f ≤ LinearMap.ker (ambientMatrixNumerator f m M coord) := by
  apply Submodule.span_le.mpr
  rintro theta (⟨a, ha, eta, rfl⟩ | ⟨i, eta, rfl⟩)
  · exact ambientMatrixNumerator_smul_mem M hM coord a ha eta
  · exact ambientMatrixNumerator_conormal f m M coord i eta

/-- The determinant numerator descends to the actual quotient's three-forms.
No relative Jacobian is inverted in this construction. -/
def matrixNumeratorOnQuotient {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (coord : deRhamModule K A 7 →ₗ[A] A) :
    deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3 →ₗ[K]
      A ⧸ Ideal.span (Set.range m) :=
  (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3).liftOfSurjective
    (deRhamMap_quotient_surjective (K := K) (Ideal.span (Set.range f)) 3)
    ⟨(ambientMatrixNumerator f m M coord).restrictScalars K,
      fun _ htheta ↦ liftRelations_le_ker_ambientMatrixNumerator (K := K) M hM coord
        (deRhamMap_quotient_ker_le_liftRelations (K := K) f htheta)⟩

theorem matrixNumeratorOnQuotient_map {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (coord : deRhamModule K A 7 →ₗ[A] A) (theta : deRhamModule K A 3) :
    matrixNumeratorOnQuotient M hM coord
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      ambientMatrixNumerator f m M coord theta :=
  LinearMap.equivOfSurjective_apply
    (deRhamMap_quotient_surjective (K := K) (Ideal.span (Set.range f)) 3) _

/-- The transformed numerator is supported on the original normal ideal. -/
theorem matrixNumeratorOnQuotient_annihilated {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (coord : deRhamModule K A 7 →ₗ[A] A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f))
    (theta : deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3) :
    a • matrixNumeratorOnQuotient M hM coord theta = 0 := by
  obtain ⟨theta, rfl⟩ := deRhamMap_quotient_surjective (K := K)
    (Ideal.span (Set.range f)) 3 theta
  rw [matrixNumeratorOnQuotient_map, ← map_smul]
  exact ambientMatrixNumerator_smul_mem M hM coord a ha theta

/-- The scalar first fraction is precisely the frozen first-power transformation. -/
theorem matrixNumeratorOnQuotient_firstFraction {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (coord : deRhamModule K A 7 →ₗ[A] A) (hreg : IsPermRegular A m)
    (theta : deRhamModule K A 3) :
    regularFirstDenominator hreg (matrixNumeratorOnQuotient M hM coord
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta)) =
      mapNumerator m coord (matrixTopKoszulToFraction M hM
        ((topKoszulBoundaries (T := deRhamModule K A 7) f).mkQ
          (deRhamWedge K A 3 4 theta (normalWedge f)))) := by
  rw [matrixNumeratorOnQuotient_map, ambientMatrixNumerator_apply,
    regularFirstDenominator_mk, matrixTopKoszulToFraction_mk, mapNumerator_genFrac,
    map_smul, smul_eq_mul]

/-- The absolute five-row determinant is the local scalar numerator. -/
theorem matrixNumeratorOnQuotient_chart {f m : Fin 4 → A}
    (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (coord : deRhamModule K A 7 →ₗ[A] A)
    (theta : deRhamModule K A 3) (e : Fin 7 → KaehlerDifferential K A)
    (a : Fin 5 → A) (D : Matrix (Fin 4) (Fin 5) A)
    (base : Matrix (Fin 4) (Fin 2) A)
    (hcoord : coord (exteriorPower.ιMulti A 7 e) = 1)
    (htheta : theta = exteriorPower.ιMulti A 3
      (fun i ↦ chartRowForms e a D base (Fin.castAdd 4 i)))
    (hdf : ∀ i, KaehlerDifferential.D K A (f i) =
      chartRowForms e a D base (Fin.natAdd 3 i)) :
    matrixNumeratorOnQuotient M hM coord
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      Ideal.Quotient.mk _ (M.det * localGysinNumerator a D) := by
  simp only [matrixNumeratorOnQuotient_map, ambientMatrixNumerator_apply,
    localGysinNumerator_formula f theta e a D base htheta hdf, map_smul,
    hcoord, smul_eq_mul, mul_one]

end MatrixNumerators

section AffineDescent

variable {K A V : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable [AddCommGroup V] [Module K V]

/-- Restriction to principal localizations of an affine ring. -/
def principalRestriction (s : Set A) : A →ₗ[K] (∀ a : s, Localization.Away a.1) :=
  LinearMap.pi fun a ↦ (IsScalarTower.toAlgHom K A (Localization.Away a.1)).toLinearMap

theorem principalRestriction_injective (s : Set A) (hs : Ideal.span s = ⊤) :
    Function.Injective (principalRestriction (K := K) s) :=
  Localization.algebraMap_injective_of_span_eq_top s hs

/-- The actual overlap equality in the double principal localization. -/
def PrincipalCompatible (s : Set A)
    (pieces : ∀ a : s, V →ₗ[K] Localization.Away a.1) : Prop :=
  ∀ theta (a b : s),
    IsLocalization.Away.awayToAwayRight (P := Localization.Away (a.1 * b.1))
      a.1 b.1 (pieces a theta) =
    IsLocalization.Away.awayToAwayLeft b.1 a.1 (pieces b theta)

theorem principalFamily_mem_range (s : Set A) (hs : Ideal.span s = ⊤)
    (pieces : ∀ a : s, V →ₗ[K] Localization.Away a.1)
    (hlocal : PrincipalCompatible s pieces) (theta : V) :
    (LinearMap.pi pieces) theta ∈ LinearMap.range (principalRestriction (K := K) s) := by
  obtain ⟨x, hx, _⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs
    (fun a ↦ pieces a theta) (hlocal theta)
  exact ⟨x, funext hx⟩

/-- Compatible local linear numerators glue as a linear map over the base ring. -/
def gluePrincipalLinear (s : Set A) (hs : Ideal.span s = ⊤)
    (pieces : ∀ a : s, V →ₗ[K] Localization.Away a.1)
    (hlocal : PrincipalCompatible s pieces) : V →ₗ[K] A :=
  (LinearMap.pi pieces).codRestrictOfInjective (principalRestriction s)
    (principalRestriction_injective s hs) (principalFamily_mem_range s hs pieces hlocal)

theorem gluePrincipalLinear_local (s : Set A) (hs : Ideal.span s = ⊤)
    (pieces : ∀ a : s, V →ₗ[K] Localization.Away a.1)
    (hlocal : PrincipalCompatible s pieces) (theta : V) (a : s) :
    algebraMap A (Localization.Away a.1) (gluePrincipalLinear s hs pieces hlocal theta) =
      pieces a theta :=
  congrFun (LinearMap.codRestrictOfInjective_comp_apply (LinearMap.pi pieces)
    (principalRestriction s) (principalRestriction_injective s hs)
    (principalFamily_mem_range s hs pieces hlocal) theta) a

theorem gluePrincipalLinear_unique (s : Set A) (hs : Ideal.span s = ⊤)
    (pieces : ∀ a : s, V →ₗ[K] Localization.Away a.1)
    (hlocal : PrincipalCompatible s pieces) (q : V →ₗ[K] A)
    (hq : ∀ theta (a : s), algebraMap A (Localization.Away a.1) (q theta) = pieces a theta) :
    q = gluePrincipalLinear s hs pieces hlocal :=
  LinearMap.ext fun theta ↦ principalRestriction_injective (K := K) s hs
    (funext fun a ↦ (hq theta a).trans
      (gluePrincipalLinear_local s hs pieces hlocal theta a).symm)

/-- Annihilation is preserved by affine descent, including on branch fibres. -/
theorem gluePrincipalLinear_annihilated (s : Set A) (hs : Ideal.span s = ⊤)
    (pieces : ∀ a : s, V →ₗ[K] Localization.Away a.1)
    (hlocal : PrincipalCompatible s pieces) (g : A)
    (hg : ∀ theta (a : s), algebraMap A (Localization.Away a.1) g * pieces a theta = 0)
    (theta : V) : g * gluePrincipalLinear s hs pieces hlocal theta = 0 := by
  apply principalRestriction_injective (K := K) s hs
  refine funext fun a ↦ ?_
  exact (map_mul (algebraMap A (Localization.Away a.1)) g _).trans
    ((congrArg (algebraMap A (Localization.Away a.1) g * ·)
      (gluePrincipalLinear_local s hs pieces hlocal theta a)).trans
        ((hg theta a).trans (map_zero (algebraMap A (Localization.Away a.1))).symm))

end AffineDescent

section IncidenceEquations

open QcrGysinClassFinal QcrGysinClassClosing
open QcrGysinBTFourNormal QcrGysinBTFourNormalClose QcrGysinBTFiberGeometry

/-- The monic relation written in the six original affine coordinates. -/
def affineMonicPolynomial (k : Fin 4) : SpatialPolynomial :=
  Polynomial.eval₂
    (Polynomial.aeval (projectionForms (R := PfaffianField) 1)).toRingHom
    (MvPolynomial.X (Fin.natAdd 2 k)) (fiberMonicModel k)

theorem curveAffineQuotient_projectionEval :
    (curveAffineQuotient 0).toRingHom.comp
      (Polynomial.aeval (projectionForms (R := PfaffianField) 1)).toRingHom =
      algebraMap (Polynomial PfaffianField) curveAffineRing0 :=
  RingHom.ext fun p ↦ (Polynomial.aeval_algHom_apply (curveAffineQuotient 0)
    (projectionForms 1) p).symm

theorem affineMonicPolynomial_mem (k : Fin 4) :
    affineMonicPolynomial k ∈ curveAffineIdeal 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (curveAffineQuotient 0).toRingHom (affineMonicPolynomial k) = 0
  rw [affineMonicPolynomial, Polynomial.hom_eval₂, curveAffineQuotient_projectionEval]
  exact fiberMonicModel_aeval_affine k

/-- The projection parameter as an element of the Laurent ring. -/
def overlapParameter : R := algebraMap (Polynomial PfaffianField) R Polynomial.X

/-- Substitution from the original six coordinates to the overlap coordinates. -/
def overlapPolynomialMap : SpatialPolynomial →+* S :=
  splitProjectionPolynomialMap (algebraMap PfaffianField R) overlapParameter

theorem overlapPolynomialMap_projection :
    overlapPolynomialMap (projectionForms 1) = MvPolynomial.C overlapParameter := by
  simp [overlapPolynomialMap, splitProjectionPolynomialMap, splitProjectionCoordinates,
    projectionForms]
  ring

theorem overlapPolynomialMap_coefficients :
    overlapPolynomialMap.comp
      (Polynomial.aeval (projectionForms (R := PfaffianField) 1)).toRingHom =
      MvPolynomial.C.comp (algebraMap (Polynomial PfaffianField) R) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.aeval_C]
    simp only [overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact congrArg MvPolynomial.C (IsScalarTower.algebraMap_apply
      PfaffianField (Polynomial PfaffianField) R a)
  · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.aeval_X, overlapParameter] using overlapPolynomialMap_projection

theorem overlapPolynomialMap_normalCoordinate (k : Fin 4) :
    overlapPolynomialMap (MvPolynomial.X (Fin.natAdd 2 k)) = MvPolynomial.X k := by
  fin_cases k <;> simp [overlapPolynomialMap, splitProjectionPolynomialMap,
    splitProjectionCoordinates]

theorem overlapPolynomialMap_monic (k : Fin 4) :
    overlapPolynomialMap (affineMonicPolynomial k) = mPoly m_R k := by
  rw [affineMonicPolynomial, Polynomial.hom_eval₂, overlapPolynomialMap_coefficients,
    overlapPolynomialMap_normalCoordinate]
  simp only [mPoly, m_R, Polynomial.aeval_def, Polynomial.eval₂_map,
    MvPolynomial.algebraMap_eq]

/-- The complete index of a frozen smooth incidence chart. -/
structure SmoothIncidenceChart where
  i : Fin 5
  j : Fin 5
  hij : i ≠ j
  r : Fin 6
  hr : r ∈ pivotCurveIndices i j
  v : Fin 6

def chartDenominator (a : SmoothIncidenceChart) : S :=
  overlapPolynomialMap (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)

abbrev SmoothIncidenceRing (a : SmoothIncidenceChart) := Localization.Away (chartDenominator a)

def chartNormalPolynomial (a : SmoothIncidenceChart) : Fin 4 → S :=
  splitFourNormalGenerators (algebraMap PfaffianField R) overlapParameter
    a.i a.j a.hij a.r a.hr

def chartNormals (a : SmoothIncidenceChart) : Fin 4 → SmoothIncidenceRing a :=
  fun k ↦ algebraMap S (SmoothIncidenceRing a) (chartNormalPolynomial a k)

def chartMonics (a : SmoothIncidenceChart) : Fin 4 → SmoothIncidenceRing a :=
  fun k ↦ algebraMap S (SmoothIncidenceRing a) (mPoly m_R k)

theorem chartMonics_saturation (a : SmoothIncidenceChart) (k : Fin 4) :
    ∃ n : ℕ, (overlapPolynomialMap
      (familyB genericParameters a.i a.j * refinementCoefficientPolynomial a.i a.j a.r)) ^ n *
        mPoly m_R k ∈ Ideal.span (Set.range (chartNormalPolynomial a)) := by
  have h : ∃ n : ℕ, (overlapPolynomialMap
      (familyB genericParameters a.i a.j * refinementCoefficientPolynomial a.i a.j a.r)) ^ n *
        overlapPolynomialMap (affineMonicPolynomial k) ∈
          Ideal.span (Set.range (chartNormalPolynomial a)) :=
    split_curveIdeal_saturation (algebraMap PfaffianField R) overlapParameter
      a.i a.j a.hij a.r a.hr (affineMonicPolynomial k) (affineMonicPolynomial_mem k)
  simpa only [overlapPolynomialMap_monic] using h

theorem chartCoefficient_isUnit (a : SmoothIncidenceChart) :
    IsUnit (algebraMap S (SmoothIncidenceRing a) (overlapPolynomialMap
      (familyB genericParameters a.i a.j * refinementCoefficientPolynomial a.i a.j a.r))) := by
  apply IsLocalization.Away.isUnit_of_dvd (chartDenominator a)
  exact ⟨overlapPolynomialMap
    (polynomialJacobianMatrix (ambientJacobianEquations 0 a.i a.j a.hij a.r a.hr) a.v).det,
      map_mul overlapPolynomialMap _ _⟩

theorem chartNormalIdeal_map (a : SmoothIncidenceChart) :
    (Ideal.span (Set.range (chartNormalPolynomial a))).map
      (algebraMap S (SmoothIncidenceRing a)) = Ideal.span (Set.range (chartNormals a)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

theorem chartMonics_mem_normalIdeal (a : SmoothIncidenceChart) (k : Fin 4) :
    chartMonics a k ∈ Ideal.span (Set.range (chartNormals a)) := by
  obtain ⟨n, hn⟩ := chartMonics_saturation a k
  have hmap := Ideal.mem_map_of_mem (algebraMap S (SmoothIncidenceRing a)) hn
  rw [chartNormalIdeal_map, map_mul, map_pow] at hmap
  exact (Ideal.unit_mul_mem_iff_mem (Ideal.span (Set.range (chartNormals a)))
    ((chartCoefficient_isUnit a).pow n)).mp hmap

/-- Every monic equation has an actual four-normal expression on every chart. -/
theorem exists_chartMatrix (a : SmoothIncidenceChart) :
    ∃ M : Matrix (Fin 4) (Fin 4) (SmoothIncidenceRing a),
      M.mulVec (chartNormals a) = chartMonics a := by
  choose M hM using fun k ↦ Ideal.mem_span_range_iff_exists_fun.mp
    (chartMonics_mem_normalIdeal a k)
  exact ⟨M, funext hM⟩

/-- A chosen denominator-free change-of-normal-equations matrix. -/
def chartMatrix (a : SmoothIncidenceChart) : Matrix (Fin 4) (Fin 4) (SmoothIncidenceRing a) :=
  (exists_chartMatrix a).choose

theorem chartMatrix_mulVec (a : SmoothIncidenceChart) :
    (chartMatrix a).mulVec (chartNormals a) = chartMonics a :=
  (exists_chartMatrix a).choose_spec

/-- The curve ideal after substitution into the projection-overlap coordinates. -/
def overlapCurveIdeal : Ideal S := (curveAffineIdeal 0).map overlapPolynomialMap

theorem monicIdeal_le_overlapCurveIdeal :
    Ideal.span (Set.range (mPoly m_R)) ≤ overlapCurveIdeal := by
  apply Ideal.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact (overlapPolynomialMap_monic k) ▸
    Ideal.mem_map_of_mem overlapPolynomialMap (affineMonicPolynomial_mem k)

theorem chartCurvePolynomial_mem (a : SmoothIncidenceChart) (p : SpatialPolynomial)
    (hp : p ∈ curveAffineIdeal 0) :
    algebraMap S (SmoothIncidenceRing a) (overlapPolynomialMap p) ∈
      Ideal.span (Set.range (chartNormals a)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (overlapPolynomialMap
      (familyB genericParameters a.i a.j * refinementCoefficientPolynomial a.i a.j a.r)) ^ n *
        overlapPolynomialMap p ∈ Ideal.span (Set.range (chartNormalPolynomial a)) :=
    split_curveIdeal_saturation (algebraMap PfaffianField R)
      overlapParameter a.i a.j a.hij a.r a.hr p hp
  have hmap := Ideal.mem_map_of_mem (algebraMap S (SmoothIncidenceRing a)) hn
  rw [chartNormalIdeal_map, map_mul, map_pow] at hmap
  exact (Ideal.unit_mul_mem_iff_mem (Ideal.span (Set.range (chartNormals a)))
    ((chartCoefficient_isUnit a).pow n)).mp hmap

/-- The four equations generate the localized scheme-theoretic curve ideal. -/
theorem chartNormals_curveIdeal (a : SmoothIncidenceChart) :
    overlapCurveIdeal.map (algebraMap S (SmoothIncidenceRing a)) =
      Ideal.span (Set.range (chartNormals a)) := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr
      (fun p hp ↦ chartCurvePolynomial_mem a p hp))
  · apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Ideal.mem_map_of_mem (algebraMap S (SmoothIncidenceRing a))
      (Ideal.mem_map_of_mem overlapPolynomialMap
        (ambientJacobianEquations_mem_curveAffineIdeal 0 a.i a.j a.hij a.r a.hr
          (fourNormalIndex k)))

theorem chartMatrix_annihilates_curveIdeal (a : SmoothIncidenceChart) (g : S)
    (hg : g ∈ overlapCurveIdeal) :
    (chartMatrix a).det * algebraMap S (SmoothIncidenceRing a) g ∈
      Ideal.span (Set.range (chartMonics a)) :=
  determinant_mul_mem_normalIdeal (chartMatrix a) (chartMatrix_mulVec a) _
    ((chartNormals_curveIdeal a) ▸
      Ideal.mem_map_of_mem (algebraMap S (SmoothIncidenceRing a)) hg)

theorem affineChartDenominators_span :
    Ideal.span (Set.range fun a : SmoothIncidenceChart ↦ curveAffineQuotient 0
      (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) = ⊤ := by
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨i, j, hij, r, hr, v, hd⟩ := exists_smoothDenominator_notMem 0
    ⟨p, @Ideal.IsMaximal.isPrime curveAffineRing0 inferInstance p hp⟩
  exact hd (hle (Ideal.subset_span ⟨⟨i, j, hij, r, hr, v⟩, rfl⟩))

def affineChartDenominatorIdeal : Ideal SpatialPolynomial :=
  Ideal.span (Set.range fun a : SmoothIncidenceChart ↦
    formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)

theorem affineChartDenominatorIdeal_map :
    affineChartDenominatorIdeal.map (curveAffineQuotient 0).toRingHom = ⊤ := by
  rw [affineChartDenominatorIdeal, Ideal.map_span, ← Set.range_comp]
  exact affineChartDenominators_span

theorem affineChartDenominators_cover :
    affineChartDenominatorIdeal ⊔ curveAffineIdeal 0 = ⊤ := by
  have hker : RingHom.ker (curveAffineQuotient 0).toRingHom = curveAffineIdeal 0 :=
    Ideal.ext fun p ↦ (Ideal.Quotient.eq_zero_iff_mem :
      Ideal.Quotient.mk (curveAffineIdeal 0) p = 0 ↔ p ∈ curveAffineIdeal 0)
  have h := congrArg (Ideal.comap (curveAffineQuotient 0).toRingHom)
    affineChartDenominatorIdeal_map
  simpa only [Ideal.comap_map_of_surjective (curveAffineQuotient 0).toRingHom
    Ideal.Quotient.mk_surjective, Ideal.comap_top, ← RingHom.ker_eq_comap_bot,
    hker] using h

theorem overlapChartDenominators_cover :
    Ideal.span (Set.range chartDenominator) ⊔ overlapCurveIdeal = ⊤ := by
  change Ideal.span (Set.range fun a : SmoothIncidenceChart ↦ overlapPolynomialMap
    (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)) ⊔
      (curveAffineIdeal 0).map overlapPolynomialMap = ⊤
  have h := congrArg (Ideal.map overlapPolynomialMap) affineChartDenominators_cover
  simpa only [Ideal.map_sup, Ideal.map_top, affineChartDenominatorIdeal,
    Ideal.map_span, ← Set.range_comp, Function.comp_def, chartDenominator,
    overlapCurveIdeal] using h

/-- Smooth charts together with the complement of the curve, inside the monic quotient. -/
def quotientChartCover : Set B :=
  Set.range (fun a ↦ monicQuotient m_R (chartDenominator a)) ∪
    monicQuotient m_R '' (overlapCurveIdeal : Set S)

theorem quotientChartCover_span : Ideal.span quotientChartCover = ⊤ := by
  have h := congrArg (Ideal.map (monicQuotient m_R).toRingHom)
    overlapChartDenominators_cover
  rw [Ideal.map_sup, Ideal.map_top, Ideal.map_span, ← Set.range_comp] at h
  rw [quotientChartCover, Ideal.span_union]
  change Ideal.span (Set.range ((monicQuotient m_R).toRingHom ∘ chartDenominator)) ⊔
    overlapCurveIdeal.map (monicQuotient m_R).toRingHom = ⊤
  exact h

theorem exists_finite_quotientChartCover :
    ∃ t : Finset B, (t : Set B) ⊆ quotientChartCover ∧ Ideal.span (t : Set B) = ⊤ := by
  obtain ⟨t, ht, h1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one (Ideal.span quotientChartCover)).mp quotientChartCover_span)
  exact ⟨t, ht, (Ideal.eq_top_iff_one _).mpr h1⟩

/-- A finite power partition of unity in the actual monic quotient. -/
theorem finiteCover_powerPartition (t : Finset B) (ht : Ideal.span (t : Set B) = ⊤)
    (n : ℕ) : ∃ c : t → B, ∑ a : t, c a * (a : B) ^ n = 1 := by
  exact (Submodule.mem_span_range_iff_exists_fun _).mp
    ((Ideal.eq_top_iff_one _).mp
      (Set.image_eq_range _ _ ▸ Ideal.span_pow_eq_top (t : Set B) ht n))

end IncidenceEquations

section SplitValues

open QcrGysinBTFourNormal QcrGysinBTFourNormalClose QcrGysinBTFiberGeometry

variable {N : Type} [Field N]

/-- Differentiate a matrix relation at a point of the original curve. -/
theorem pointJacobian_matrix_relation (p : Fin 4 → N)
    (f g : Fin 4 → MvPolynomial (Fin 4) N)
    (M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) N))
    (hM : M.mulVec f = g) (hf : ∀ i, MvPolynomial.eval p (f i) = 0) :
    fourPointJacobian p g = M.map (MvPolynomial.eval p) * fourPointJacobian p f := by
  ext i j
  have hd := congrArg (fun q : MvPolynomial (Fin 4) N ↦
    MvPolynomial.eval p (MvPolynomial.pderiv j q)) (congrFun hM i)
  simpa only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, map_add,
    map_mul, smul_eq_mul, hf, zero_mul, add_zero, Matrix.mul_apply, Matrix.map_apply,
    fourPointJacobian] using hd.symm

theorem pointJacobian_monic (p : Fin 4 → N) (m : Fin 4 → Polynomial N) :
    fourPointJacobian p (mPoly m) =
      Matrix.diagonal (fun k ↦ Polynomial.aeval (p k) (m k).derivative) := by
  ext i j
  simp only [fourPointJacobian, mPoly, coordinate_deriv, Matrix.diagonal_apply,
    mul_ite, mul_one, mul_zero, eq_comm]

/-- The product of monic derivatives has exactly one matrix determinant factor. -/
theorem monicDerivative_product_eq (p : Fin 4 → N)
    (f : Fin 4 → MvPolynomial (Fin 4) N) (m : Fin 4 → Polynomial N)
    (M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) N))
    (hM : M.mulVec f = mPoly m) (hf : ∀ i, MvPolynomial.eval p (f i) = 0) :
    (∏ k, Polynomial.aeval (p k) (m k).derivative) =
      (M.map (MvPolynomial.eval p)).det * (fourPointJacobian p f).det := by
  have h := congrArg Matrix.det (pointJacobian_matrix_relation p f (mPoly m) M hM hf)
  simpa only [pointJacobian_monic, Matrix.det_diagonal, Matrix.det_mul] using h

/-- Schur elimination gives the normalized residue without an extra determinant. -/
theorem transformedNumerator_div_jacobian (a : Fin 5 → N)
    (D : Matrix (Fin 4) (Fin 5) N) (d : N)
    (hden : d * (D.submatrix id Fin.succ).det ≠ 0) :
    d * localGysinNumerator a D / (d * (D.submatrix id Fin.succ).det) =
      a 0 - ∑ i, schurNormalCoefficients a D i * D i 0 := by
  rw [localGysinNumerator_schur_of_isUnit a D
    (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hden).2), ← mul_assoc]
  exact mul_div_cancel_left₀ _ hden

/-- Curve-ideal annihilation forces vanishing at every extraneous split point. -/
theorem splitValue_zero_off_curve (p : B →+* N) (h : B)
    (hsupport : ∀ g ∈ overlapCurveIdeal, monicQuotient m_R g * h = 0)
    (hoff : ∃ g ∈ overlapCurveIdeal, p (monicQuotient m_R g) ≠ 0) : p h = 0 := by
  obtain ⟨g, hg, hgp⟩ := hoff
  exact (mul_eq_zero.mp ((map_mul p _ _).symm.trans
    ((congrArg p (hsupport g hg)).trans (map_zero p)))).resolve_left hgp

end SplitValues

end QcrGysinBTRegularNumerator

end

end

section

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

end

end

section

/-!
# Regular numerator on the projection overlap

The ordered ambient cotangent coordinates are the three frozen base coordinates
followed by the four normal affine coordinates.

This module constructs the chart numerator maps, proves their curve-ideal support
and vanishing off the curve, identifies the on-curve root grid with component
embeddings, and proves finite-trace descent from prescribed split values. It also
establishes the ambient wedge and chart Jacobian identities. The quotient
numerator value formula, compatibility, and the global numerator remain open;
`regularNumerator` and the final regular-numerator trace theorem are not exported.
-/

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTMonicCover QcrGysinBTRegularNumerator
open QcrGysinBTRegularNumeratorClose QcrGysinClassClosing QcrGysinBTFourNormal
open QcrGysinBTFourNormalClose QcrGysinBTFiberGeometry
open QcrGysinBTCoherentGysin
open scoped TensorProduct

namespace QcrGysinBTRegularNumeratorSeal

/-- The frozen three base differentials, extended to the Laurent coefficient ring. -/
def regularKaehlerBasis : Module.Basis (Fin 3) R (KaehlerDifferential GenericField R) := by
  letI : Algebra.FormallyEtale (Polynomial PfaffianField) R :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers Polynomial.X)
  exact (polyKaehlerBasis.baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
      (Polynomial PfaffianField) R)

/-- Base coordinates first, then `y₀,y₁,y₂,y₃`. -/
def overlapKaehlerBasis : Module.Basis (Fin 7) S (KaehlerDifferential GenericField S) :=
  (polynomialCotangentBasis (σ := Fin 4) regularKaehlerBasis).reindex finSumFinEquiv

/-- The same ordered basis on each smooth incidence chart. -/
def chartKaehlerBasis (a : SmoothIncidenceChart) :
    Module.Basis (Fin 7) (SmoothIncidenceRing a)
      (KaehlerDifferential GenericField (SmoothIncidenceRing a)) := by
  letI : Algebra.FormallyEtale S (SmoothIncidenceRing a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (chartDenominator a))
  exact (overlapKaehlerBasis.baseChange (SmoothIncidenceRing a)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField S
      (SmoothIncidenceRing a))

def chartTopIdx : Set.powersetCard (Fin 7) 7 := ⟨Finset.univ, by simp⟩

/-- Coefficient of `β ∧ dt ∧ dy₀ ∧ dy₁ ∧ dy₂ ∧ dy₃`. -/
def chartTopCoord (a : SmoothIncidenceChart) :
    deRhamModule GenericField (SmoothIncidenceRing a) 7 →ₗ[SmoothIncidenceRing a]
      SmoothIncidenceRing a :=
  ((chartKaehlerBasis a).exteriorPower 7).coord chartTopIdx

theorem chartTopCoord_volume (a : SmoothIncidenceChart) :
    chartTopCoord a (exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a)) =
      1 := by
  have he : Set.powersetCard.ofFinEmbEquiv.symm chartTopIdx = OrderEmbedding.id (Fin 7) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  have hb : (chartKaehlerBasis a).exteriorPower 7 chartTopIdx =
      exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, he]
    rfl
  rw [chartTopCoord, ← hb]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

abbrev ChartCurveRing (a : SmoothIncidenceChart) :=
  SmoothIncidenceRing a ⧸ Ideal.span (Set.range (chartNormals a))

abbrev ChartMonicRing (a : SmoothIncidenceChart) :=
  SmoothIncidenceRing a ⧸ Ideal.span (Set.range (chartMonics a))

abbrev ChartNumeratorRing (a : SmoothIncidenceChart) :=
  Localization.Away (monicQuotient m_R (chartDenominator a))

/-- Scalar determinant descent on the localized four-normal quotient. -/
def chartQuotientNumerator (a : SmoothIncidenceChart) :
    deRhamModule GenericField (ChartCurveRing a) 3 →ₗ[GenericField] ChartMonicRing a :=
  matrixNumeratorOnQuotient (chartMatrix a) (chartMatrix_mulVec a) (chartTopCoord a)

def overlapPolynomialAlgMap : SpatialPolynomial →ₐ[GenericField] S where
  __ := overlapPolynomialMap
  commutes' k := by
    change overlapPolynomialMap (MvPolynomial.C (algebraMap GenericField PfaffianField k)) = _
    simp only [overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rfl

def chartCurvePolynomialMap (a : SmoothIncidenceChart) :
    SpatialPolynomial →ₐ[GenericField] ChartCurveRing a :=
  (Ideal.Quotient.mkₐ GenericField _).comp
    ((IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)).comp
      overlapPolynomialAlgMap)

theorem chartCurvePolynomialMap_ker (a : SmoothIncidenceChart) :
    curveAffineIdeal 0 ≤ RingHom.ker (chartCurvePolynomialMap a).toRingHom := by
  intro p hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (chartCurvePolynomial_mem a p hp)

def chartCurveAffineMap (a : SmoothIncidenceChart) :
    curveAffineRing0 →ₐ[GenericField] ChartCurveRing a :=
  Ideal.Quotient.liftₐ (curveAffineIdeal 0) (chartCurvePolynomialMap a)
    (chartCurvePolynomialMap_ker a)

theorem chartCurveAffineMap_parameter (a : SmoothIncidenceChart) :
    chartCurveAffineMap a curveAffineCoordinate0 =
      algebraMap R (ChartCurveRing a) overlapParameter := by
  change Ideal.Quotient.mk _ (algebraMap S (SmoothIncidenceRing a)
    (overlapPolynomialMap (projectionForms 1))) = _
  rw [overlapPolynomialMap_projection]
  rfl

theorem chartCurveAffineMap_parameter_isUnit (a : SmoothIncidenceChart) :
    IsUnit (chartCurveAffineMap a curveAffineCoordinate0) := by
  rw [chartCurveAffineMap_parameter]
  exact (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial PfaffianField)).map
    (algebraMap R (ChartCurveRing a))

def chartCurveOverlapMap (a : SmoothIncidenceChart) :
    curveOverlapRing →+* ChartCurveRing a :=
  IsLocalization.Away.lift curveAffineCoordinate0
    (g := (chartCurveAffineMap a).toRingHom) (chartCurveAffineMap_parameter_isUnit a)

private def overlapSectionRingEquiv :
    curveOverlapRing ≃+* Sec curveToK (curveOpen0 ⊓ curveOpen1) :=
  @AlgEquiv.toRingEquiv GenericField curveOverlapRing
    (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _ curveOverlapSecEquiv

/-- Restriction of actual overlap sections to the four-normal quotient chart. -/
def chartCurveRestriction (a : SmoothIncidenceChart) :
    Sec curveToK (curveOpen0 ⊓ curveOpen1) →ₐ[GenericField] ChartCurveRing a where
  toRingHom := (chartCurveOverlapMap a).comp overlapSectionRingEquiv.symm.toRingHom
  commutes' k := by
    have hcomm : overlapSectionRingEquiv.symm
        (algebraMap GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) k) =
        curveOverlapStrHom (genericToPfaffian k) := by
      apply overlapSectionRingEquiv.injective
      rw [RingEquiv.apply_symm_apply]
      exact (@AlgEquiv.commutes GenericField curveOverlapRing
        (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _
        curveOverlapSecEquiv k).symm
    change chartCurveOverlapMap a (overlapSectionRingEquiv.symm
      (algebraMap GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) k)) = _
    rw [hcomm]
    exact (IsLocalization.Away.lift_eq curveAffineCoordinate0
      (chartCurveAffineMap_parameter_isUnit a) _).trans ((chartCurveAffineMap a).commutes k)

def chartMonicPolynomialMap (a : SmoothIncidenceChart) :
    S →ₐ[GenericField] ChartNumeratorRing a :=
  (IsScalarTower.toAlgHom GenericField B (ChartNumeratorRing a)).comp
    ((monicQuotient m_R).restrictScalars GenericField)

def chartMonicLocalizationMap (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a →ₐ[GenericField] ChartNumeratorRing a :=
  IsLocalization.Away.liftAlgHom (chartDenominator a)
    (f := chartMonicPolynomialMap a)
    (IsLocalization.Away.algebraMap_isUnit (monicQuotient m_R (chartDenominator a)))

theorem chartMonicLocalizationMap_algebraMap (a : SmoothIncidenceChart) (q : S) :
    chartMonicLocalizationMap a (algebraMap S (SmoothIncidenceRing a) q) =
      algebraMap B (ChartNumeratorRing a) (monicQuotient m_R q) :=
  IsLocalization.Away.lift_eq (chartDenominator a)
    (IsLocalization.Away.algebraMap_isUnit (monicQuotient m_R (chartDenominator a))) q

theorem chartMonicLocalizationMap_monic (a : SmoothIncidenceChart) (k : Fin 4) :
    chartMonicLocalizationMap a (chartMonics a k) = 0 := by
  change chartMonicLocalizationMap a
    (algebraMap S (SmoothIncidenceRing a) (mPoly m_R k)) = 0
  rw [chartMonicLocalizationMap_algebraMap]
  rw [show monicQuotient m_R (mPoly m_R k) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩), map_zero]

def chartMonicQuotientMap (a : SmoothIncidenceChart) :
    ChartMonicRing a →ₐ[GenericField] ChartNumeratorRing a :=
  Ideal.Quotient.liftₐ _ (chartMonicLocalizationMap a) (by
    change Ideal.span (Set.range (chartMonics a)) ≤
      RingHom.ker (chartMonicLocalizationMap a).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact chartMonicLocalizationMap_monic a k)

/-- The local determinant numerator of an actual overlap three-form. -/
def chartLocalNumerator (a : SmoothIncidenceChart) :
    deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField]
      ChartNumeratorRing a :=
  (chartMonicQuotientMap a).toLinearMap.comp
    ((chartQuotientNumerator a).comp (deRhamMap (chartCurveRestriction a) 3))

theorem chartLocalNumerator_annihilated (a : SmoothIncidenceChart) (g : S)
    (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap B (ChartNumeratorRing a) (monicQuotient m_R g) *
      chartLocalNumerator a θ = 0 := by
  have h := matrixNumeratorOnQuotient_annihilated (chartMatrix a)
    (chartMatrix_mulVec a) (chartTopCoord a)
    (algebraMap S (SmoothIncidenceRing a) g)
    ((chartNormals_curveIdeal a) ▸
      Ideal.mem_map_of_mem (algebraMap S (SmoothIncidenceRing a)) hg)
    (deRhamMap (chartCurveRestriction a) 3 θ)
  have hm := congrArg (chartMonicQuotientMap a) h
  change chartMonicQuotientMap a
    (Ideal.Quotient.mk _ (algebraMap S (SmoothIncidenceRing a) g) *
      chartQuotientNumerator a (deRhamMap (chartCurveRestriction a) 3 θ)) =
    chartMonicQuotientMap a 0 at hm
  rw [map_mul, map_zero] at hm
  change chartMonicLocalizationMap a (algebraMap S (SmoothIncidenceRing a) g) *
    chartLocalNumerator a θ = 0 at hm
  rwa [chartMonicLocalizationMap_algebraMap] at hm

/-- The scheme-theoretic condition defining the original curve inside the root grid. -/
def OnCurve (p : RegularSplitPoint) : Prop :=
  ∀ g ∈ overlapCurveIdeal, regularSplitPointEval p (monicQuotient m_R g) = 0

theorem chartLocalNumerator_split_value_off_curve (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0)
    (hp : ¬ OnCurve p) :
    principalPointEval _ (regularSplitPointEval p).toRingHom hd
      (chartLocalNumerator a θ) = 0 := by
  classical
  simp only [OnCurve, not_forall] at hp
  obtain ⟨g, hg, hgp⟩ := hp
  have h := congrArg (principalPointEval _ (regularSplitPointEval p).toRingHom hd)
    (chartLocalNumerator_annihilated a g hg θ)
  rw [map_mul, map_zero, principalPointEval_algebraMap] at h
  exact (mul_eq_zero.mp h).resolve_left hgp

theorem componentSplitCoordinate_mem_roots (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField)
    (k : Fin 4) :
    componentSplitCoordinates (curveTraceDataOfPrime P hP) σ k ∈ regularSplitRoots k := by
  classical
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots ((m_R_monic k).map (algebraMap R RegularSplitField)).ne_zero).mpr
  rw [m_R_map_split]
  simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def] using
    component_minpoly_root P hP σ k

def componentRegularSplitPoint (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    RegularSplitPoint :=
  fun k ↦ ⟨componentSplitCoordinates (curveTraceDataOfPrime P hP) σ k,
    componentSplitCoordinate_mem_roots P hP σ k⟩

theorem regularSplitPointEval_mk (p : RegularSplitPoint) (q : S) :
    regularSplitPointEval p (monicQuotient m_R q) =
      MvPolynomial.aeval (fun k ↦ (p k).1) q := rfl

theorem componentPointMap_regular_parameter (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    componentPointMap (curveTraceDataOfPrime P hP) σ curveAffineCoordinate0 =
      algebraMap R RegularSplitField overlapParameter := by
  have h := congrArg σ (concrete_generic_polynomial P hP Polynomial.X)
  rw [show algebraMap (Polynomial PfaffianField) curveAffineRing0 Polynomial.X =
    curveAffineCoordinate0 from Polynomial.aeval_X _] at h
  change componentPointMap (curveTraceDataOfPrime P hP) σ curveAffineCoordinate0 =
    σ (algebraMap (RatFunc PfaffianField) (curveTraceDataOfPrime P hP).E
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)) at h
  rw [σ.commutes] at h
  exact h.trans (congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (regularToGeneric_algebraMap Polynomial.X)).symm

theorem componentPointMap_regular_coefficients
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    QcrGysinBTFourNormalSeal.curvePointCoefficients
        (componentPointMap (curveTraceDataOfPrime P hP) σ) =
      (algebraMap R RegularSplitField).comp (algebraMap PfaffianField R) := by
  ext c
  have h := congrArg σ (concrete_generic_polynomial P hP (Polynomial.C c))
  rw [show algebraMap (Polynomial PfaffianField) curveAffineRing0 (Polynomial.C c) =
    curveAffineQuotient 0 (MvPolynomial.C c) from Polynomial.aeval_C _ _] at h
  change componentPointMap (curveTraceDataOfPrime P hP) σ
    (curveAffineQuotient 0 (MvPolynomial.C c)) =
    σ (algebraMap (RatFunc PfaffianField) (curveTraceDataOfPrime P hP).E
      (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.C c))) at h
  rw [σ.commutes] at h
  exact h.trans (congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (regularToGeneric_algebraMap (Polynomial.C c))).symm

theorem regularSplitPointEval_overlap (p : RegularSplitPoint) :
    ((regularSplitPointEval p).toRingHom.comp (monicQuotient m_R).toRingHom).comp
        overlapPolynomialMap =
      (MvPolynomial.eval (fun k ↦ (p k).1)).comp
        (splitProjectionPolynomialMap
          ((algebraMap R RegularSplitField).comp (algebraMap PfaffianField R))
          (algebraMap R RegularSplitField overlapParameter)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, overlapPolynomialMap,
      splitProjectionPolynomialMap, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
    change regularSplitPointEval p
      (monicQuotient m_R (MvPolynomial.C (algebraMap PfaffianField R c))) = _
    rw [regularSplitPointEval_mk, MvPolynomial.aeval_C]
  · intro k
    fin_cases k <;>
      simp [RingHom.comp_apply, regularSplitPointEval_mk, overlapPolynomialMap,
        splitProjectionPolynomialMap, splitProjectionCoordinates]

theorem componentRegularSplitPoint_eval_overlap
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    ((regularSplitPointEval (componentRegularSplitPoint P hP σ)).toRingHom.comp
        (monicQuotient m_R).toRingHom).comp overlapPolynomialMap =
      (componentPointMap (curveTraceDataOfPrime P hP) σ).comp
        (curveAffineQuotient 0).toRingHom := by
  rw [regularSplitPointEval_overlap,
    ← componentPointMap_regular_coefficients P hP σ,
    ← componentPointMap_regular_parameter P hP σ]
  exact QcrGysinBTFourNormalSeal.splitProjectionPolynomialMap_eval_componentPoint _ σ

theorem componentRegularSplitPoint_onCurve
    (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    OnCurve (componentRegularSplitPoint P hP σ) := by
  change overlapCurveIdeal ≤ RingHom.ker
    ((regularSplitPointEval (componentRegularSplitPoint P hP σ)).toRingHom.comp
      (monicQuotient m_R).toRingHom)
  apply Ideal.map_le_iff_le_comap.mpr
  intro q hq
  have h := RingHom.congr_fun (componentRegularSplitPoint_eval_overlap P hP σ) q
  exact h.trans (by
    change componentPointMap (curveTraceDataOfPrime P hP) σ (curveAffineQuotient 0 q) = 0
    rw [show curveAffineQuotient 0 q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hq,
      map_zero])

/-- An on-curve grid point evaluates the actual affine curve quotient. -/
def curveAffinePointOfSplit (p : RegularSplitPoint) (hp : OnCurve p) :
    curveAffineRing0 →+* RegularSplitField :=
  Ideal.Quotient.lift (curveAffineIdeal 0)
    (((regularSplitPointEval p).toRingHom.comp (monicQuotient m_R).toRingHom).comp
      overlapPolynomialMap)
    (fun q hq ↦ hp (overlapPolynomialMap q) (Ideal.mem_map_of_mem overlapPolynomialMap hq))

theorem curveAffinePointOfSplit_mk (p : RegularSplitPoint) (hp : OnCurve p)
    (q : SpatialPolynomial) :
    curveAffinePointOfSplit p hp (curveAffineQuotient 0 q) =
      regularSplitPointEval p (monicQuotient m_R (overlapPolynomialMap q)) := rfl

theorem overlapPolynomialMap_C (c : PfaffianField) :
    overlapPolynomialMap (MvPolynomial.C c) = MvPolynomial.C (algebraMap PfaffianField R c) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem curveAffinePointOfSplit_parameter (p : RegularSplitPoint) (hp : OnCurve p) :
    curveAffinePointOfSplit p hp curveAffineCoordinate0 =
      algebraMap R RegularSplitField overlapParameter := by
  change regularSplitPointEval p
    (monicQuotient m_R (overlapPolynomialMap (projectionForms 1))) = _
  rw [overlapPolynomialMap_projection, regularSplitPointEval_mk, MvPolynomial.aeval_C]

theorem curveAffinePointOfSplit_polynomial (p : RegularSplitPoint) (hp : OnCurve p) :
    (curveAffinePointOfSplit p hp).comp
        (algebraMap (Polynomial PfaffianField) curveAffineRing0) =
      (algebraMap (RatFunc PfaffianField) RegularSplitField).comp
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)) := by
  apply Polynomial.ringHom_ext
  · intro c
    change curveAffinePointOfSplit p hp
      (Polynomial.aeval curveAffineCoordinate0 (Polynomial.C c)) = _
    rw [Polynomial.aeval_C]
    change curveAffinePointOfSplit p hp (curveAffineQuotient 0 (MvPolynomial.C c)) = _
    rw [curveAffinePointOfSplit_mk, overlapPolynomialMap_C,
      regularSplitPointEval_mk, MvPolynomial.aeval_C]
    exact congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
      (regularToGeneric_algebraMap (Polynomial.C c))
  · change curveAffinePointOfSplit p hp
      (Polynomial.aeval curveAffineCoordinate0 Polynomial.X) = _
    rw [Polynomial.aeval_X, curveAffinePointOfSplit_parameter]
    exact congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
      (regularToGeneric_algebraMap Polynomial.X)

theorem curveAffinePointOfSplit_fiber_isUnit (p : RegularSplitPoint) (hp : OnCurve p)
    (s : curveFiberSubmonoid) : IsUnit (curveAffinePointOfSplit p hp s.1) := by
  have : IsSimpleRing (RatFunc PfaffianField) :=
    DivisionRing.isSimpleRing (RatFunc PfaffianField)
  obtain ⟨f, hf, hfs⟩ := s.2
  apply isUnit_iff_ne_zero.mpr
  rw [← hfs]
  have h := RingHom.congr_fun (curveAffinePointOfSplit_polynomial p hp) f
  change curveAffinePointOfSplit p hp
    (algebraMap (Polynomial PfaffianField) curveAffineRing0 f) = _ at h
  rw [h]
  exact (map_ne_zero_iff (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (RingHom.injective _)).mpr (RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero hf))

/-- Extension to the actual generic fibre, before taking its residue field. -/
def curveFiberPointOfSplitRing (p : RegularSplitPoint) (hp : OnCurve p) :
    curveFiberAlgebra →+* RegularSplitField :=
  IsLocalization.lift (R := curveAffineRing0) (S := curveFiberAlgebra)
    (M := curveFiberSubmonoid) (g := curveAffinePointOfSplit p hp)
    (curveAffinePointOfSplit_fiber_isUnit p hp)

theorem curveFiberPointOfSplitRing_affine (p : RegularSplitPoint) (hp : OnCurve p)
    (a : curveAffineRing0) :
    curveFiberPointOfSplitRing p hp (curveAffine0ToFiber a) =
      curveAffinePointOfSplit p hp a :=
  IsLocalization.lift_eq (curveAffinePointOfSplit_fiber_isUnit p hp) a

theorem curveFiberPointOfSplitRing_polynomial (p : RegularSplitPoint) (hp : OnCurve p)
    (f : Polynomial PfaffianField) :
    curveFiberPointOfSplitRing p hp (algebraMap (Polynomial PfaffianField) curveFiberAlgebra f) =
      algebraMap (RatFunc PfaffianField) RegularSplitField
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) f) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial PfaffianField) curveAffineRing0 curveFiberAlgebra]
  exact (curveFiberPointOfSplitRing_affine p hp _).trans
    (RingHom.congr_fun (curveAffinePointOfSplit_polynomial p hp) f)

/-- The point of the generic fibre is linear over the full rational function field. -/
def curveFiberPointOfSplit (p : RegularSplitPoint) (hp : OnCurve p) :
    curveFiberAlgebra →ₐ[RatFunc PfaffianField] RegularSplitField where
  toRingHom := curveFiberPointOfSplitRing p hp
  commutes' z := by
    have h : (curveFiberPointOfSplitRing p hp).comp
        (algebraMap (RatFunc PfaffianField) curveFiberAlgebra) =
        algebraMap (RatFunc PfaffianField) RegularSplitField := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial PfaffianField))
      apply RingHom.ext
      intro f
      change curveFiberPointOfSplitRing p hp
        (algebraMap (RatFunc PfaffianField) curveFiberAlgebra
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) f)) = _
      rw [← IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
        (RatFunc PfaffianField) curveFiberAlgebra]
      exact curveFiberPointOfSplitRing_polynomial p hp f
    exact RingHom.congr_fun h z

theorem curveFiberPointOfSplit_ker_isMaximal (p : RegularSplitPoint) (hp : OnCurve p) :
    (RingHom.ker (curveFiberPointOfSplit p hp).toRingHom).IsMaximal :=
  (IsArtinianRing.isPrime_iff_isMaximal _).mp (RingHom.ker_isPrime _)

def splitPointPrime (p : RegularSplitPoint) (hp : OnCurve p) : curveMaximalIdeals :=
  ⟨RingHom.ker (curveFiberPointOfSplit p hp).toRingHom,
    (mem_curveMaximalIdeals _).mpr (curveFiberPointOfSplit_ker_isMaximal p hp)⟩

def splitPointEmbedding (p : RegularSplitPoint) (hp : OnCurve p) :
    (curveTraceDataOfPrime (splitPointPrime p hp).1
      ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)).E →ₐ[RatFunc PfaffianField]
        RegularSplitField :=
  Ideal.kerLiftAlg (curveFiberPointOfSplit p hp)

theorem componentPointMap_quotient (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField)
    (a : curveAffineRing0) :
    componentPointMap (curveTraceDataOfPrime P hP) σ a =
      σ (Ideal.Quotient.mk P (curveAffine0ToFiber a)) := by
  change σ (Ideal.Quotient.mk P (curveOverlapToFiberRing
    (overlapSectionRingEquiv.symm (overlapSectionRingEquiv (curveOverlapMap0 a))))) = _
  rw [RingEquiv.symm_apply_apply, curveOverlapToFiberRing_map0]

theorem componentPointMap_splitPointEmbedding (p : RegularSplitPoint) (hp : OnCurve p)
    (a : curveAffineRing0) :
    componentPointMap
        (curveTraceDataOfPrime (splitPointPrime p hp).1
          ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2))
        (splitPointEmbedding p hp) a = curveAffinePointOfSplit p hp a := by
  rw [componentPointMap_quotient]
  exact curveFiberPointOfSplitRing_affine p hp a

theorem componentRegularSplitPoint_splitPointEmbedding (p : RegularSplitPoint)
    (hp : OnCurve p) :
    componentRegularSplitPoint (splitPointPrime p hp).1
        ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)
        (splitPointEmbedding p hp) = p := by
  funext k
  apply Subtype.ext
  change componentSplitCoordinates _ (splitPointEmbedding p hp) k = (p k).1
  rw [← componentPointMap_coordinates, componentPointMap_splitPointEmbedding,
    curveAffinePointOfSplit_mk, overlapPolynomialMap_normalCoordinate,
    regularSplitPointEval_mk, MvPolynomial.aeval_X]

abbrev SplitComponent := Σ P : curveMaximalIdeals,
  (curveTraceDataOfPrime P.1 ((mem_curveMaximalIdeals _).mp P.2)).E →ₐ[RatFunc PfaffianField]
    RegularSplitField

def componentToCurveSplitPoint (x : SplitComponent) : {p : RegularSplitPoint // OnCurve p} :=
  ⟨componentRegularSplitPoint x.1.1 ((mem_curveMaximalIdeals _).mp x.1.2) x.2,
    componentRegularSplitPoint_onCurve x.1.1 ((mem_curveMaximalIdeals _).mp x.1.2) x.2⟩

def curveSplitPointToComponent (p : {p : RegularSplitPoint // OnCurve p}) : SplitComponent :=
  ⟨splitPointPrime p.1 p.2, splitPointEmbedding p.1 p.2⟩

theorem componentToCurveSplitPoint_rightInverse :
    Function.RightInverse curveSplitPointToComponent componentToCurveSplitPoint := by
  intro p
  apply Subtype.ext
  exact componentRegularSplitPoint_splitPointEmbedding p.1 p.2

theorem componentToCurveSplitPoint_surjective : Function.Surjective componentToCurveSplitPoint :=
  componentToCurveSplitPoint_rightInverse.surjective

def componentFiberPoint (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    curveFiberAlgebra →ₐ[RatFunc PfaffianField] RegularSplitField where
  toRingHom := σ.toRingHom.comp (Ideal.Quotient.mk P)
  commutes' z := σ.commutes z

theorem curveFiberPointOfSplit_component (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    curveFiberPointOfSplit (componentRegularSplitPoint P hP σ)
        (componentRegularSplitPoint_onCurve P hP σ) = componentFiberPoint P hP σ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (R := curveAffineRing0) (S := curveFiberAlgebra)
    curveFiberSubmonoid
  apply RingHom.ext
  intro a
  change curveFiberPointOfSplitRing _ _ (curveAffine0ToFiber a) =
    σ (Ideal.Quotient.mk P (curveAffine0ToFiber a))
  rw [curveFiberPointOfSplitRing_affine, ← componentPointMap_quotient]
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun (componentRegularSplitPoint_eval_overlap P hP σ) q

theorem componentFiberPoint_ker (P : Ideal curveFiberAlgebra) (hP : P.IsMaximal)
    (σ : (curveTraceDataOfPrime P hP).E →ₐ[RatFunc PfaffianField] RegularSplitField) :
    RingHom.ker (componentFiberPoint P hP σ).toRingHom = P := by
  have : IsSimpleRing (curveTraceDataOfPrime P hP).E :=
    DivisionRing.isSimpleRing (curveTraceDataOfPrime P hP).E
  have hσ : Function.Injective σ := RingHom.injective σ.toRingHom
  ext b
  change σ (Ideal.Quotient.mk P b) = 0 ↔ b ∈ P
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hσ (h.trans (map_zero σ).symm))
  · intro h
    have hz : (Ideal.Quotient.mk P b : (curveTraceDataOfPrime P hP).E) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr h
    exact (congrArg σ hz).trans (map_zero σ)

theorem componentToCurveSplitPoint_injective : Function.Injective componentToCurveSplitPoint := by
  rintro ⟨P, σ⟩ ⟨Q, τ⟩ h
  have hp : componentRegularSplitPoint P.1 ((mem_curveMaximalIdeals _).mp P.2) σ =
      componentRegularSplitPoint Q.1 ((mem_curveMaximalIdeals _).mp Q.2) τ :=
    congrArg Subtype.val h
  have hφ : componentFiberPoint P.1 ((mem_curveMaximalIdeals _).mp P.2) σ =
      componentFiberPoint Q.1 ((mem_curveMaximalIdeals _).mp Q.2) τ := by
    rw [← curveFiberPointOfSplit_component, ← curveFiberPointOfSplit_component]
    congr 1
  have hPQ : P = Q := by
    apply Subtype.ext
    have hk := congrArg (fun f : curveFiberAlgebra →ₐ[RatFunc PfaffianField] RegularSplitField ↦
      RingHom.ker f.toRingHom) hφ
    simpa only [componentFiberPoint_ker] using hk
  cases hPQ
  suffices σ = τ by cases this; rfl
  apply AlgHom.ext
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.congr_fun hφ b

theorem componentToCurveSplitPoint_bijective : Function.Bijective componentToCurveSplitPoint :=
  ⟨componentToCurveSplitPoint_injective, componentToCurveSplitPoint_surjective⟩

def componentCurveSplitEquiv : SplitComponent ≃ {p : RegularSplitPoint // OnCurve p} :=
  Equiv.ofBijective componentToCurveSplitPoint componentToCurveSplitPoint_bijective

/-- The frozen base-volume coordinate after extension to the common splitting field. -/
def ratFuncTopCoord_split : deRhamModule GenericField RegularSplitField 3 →ₗ[RegularSplitField]
    RegularSplitField :=
  finiteDiffTraceCoord GenericField (RatFunc PfaffianField) RegularSplitField 3
    ratFuncDeRhamBasis3 polyTopIdx

theorem ratFuncTopCoord_split_map
    (ω : deRhamModule GenericField (RatFunc PfaffianField) 3) :
    ratFuncTopCoord_split
        (deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField)
          RegularSplitField) 3 ω) =
      algebraMap (RatFunc PfaffianField) RegularSplitField (ratFuncTopCoord ω) := by
  have h := finiteDiffTraceCoord_smul_map GenericField (RatFunc PfaffianField)
    RegularSplitField 3 ratFuncDeRhamBasis3 polyTopIdx 1 ω
  simpa only [ratFuncTopCoord_split, one_smul, one_mul, ratFuncDeRhamBasis3_coord_top] using h

theorem ratFuncTopCoord_split_canonicalRatFuncTopForm :
    ratFuncTopCoord_split
        (deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField)
          RegularSplitField) 3 canonicalRatFuncTopForm) = 1 := by
  rw [ratFuncTopCoord_split_map, ratFuncTopCoord_canonicalRatFuncTopForm, map_one]

def splitComponentValue
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (x : SplitComponent) : RegularSplitField :=
  ratFuncTopCoord_split (deRhamMap
    ((x.2.restrictScalars GenericField).comp
      (curveTraceDataOfPrime x.1.1 ((mem_curveMaximalIdeals _).mp x.1.2)).generic) 3 θ)

instance : Fintype SplitComponent := by
  classical
  infer_instance

theorem componentTrace_split_topCoord (D : CurveTraceData)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap (RatFunc PfaffianField) RegularSplitField
        (ratFuncTopCoord (finiteDiffTrace GenericField (RatFunc PfaffianField) D.E 3
          (deRhamMap D.generic 3 θ))) =
      ∑ σ : D.E →ₐ[RatFunc PfaffianField] RegularSplitField,
        ratFuncTopCoord_split
          (deRhamMap ((σ.restrictScalars GenericField).comp D.generic) 3 θ) := by
  classical
  rw [← ratFuncTopCoord_split_map]
  rw [finiteDiffTrace_eq_sum_of_embeddings GenericField (RatFunc PfaffianField)
    D.E RegularSplitField (fun σ ↦ σ)
    (fun _ ↦ _root_.trace_eq_sum_embeddings RegularSplitField) 3]
  simp only [map_sum, deRhamMap_comp, LinearMap.comp_apply]

theorem finiteCurveTrace_split_topCoord
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap (RatFunc PfaffianField) RegularSplitField
        (ratFuncTopCoord (finiteCurveTrace θ)) =
      ∑ x : SplitComponent, splitComponentValue θ x := by
  classical
  simp only [finiteCurveTrace, map_sum, componentTrace_split_topCoord,
    Fintype.sum_sigma, splitComponentValue]
  rfl

theorem ratFuncTopCoord_injective : Function.Injective ratFuncTopCoord := by
  intro ω η h
  apply ratFuncDeRhamBasis3.repr.injective
  apply Finsupp.ext
  intro s
  rw [polyTopIdx_eq s]
  change ratFuncDeRhamBasis3.coord polyTopIdx ω = ratFuncDeRhamBasis3.coord polyTopIdx η
  rwa [ratFuncDeRhamBasis3_coord_top, ratFuncDeRhamBasis3_coord_top]

/-- Split values suffice for the exact coefficient/finite-trace identity.
This isolates the chart calculation from the finite sum and field descent. -/
theorem topMonicCoeff_eq_finiteCurveTrace_of_split_values
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (n : B)
    (hoff : ∀ p : RegularSplitPoint, ¬ OnCurve p → regularSplitPointEval p n = 0)
    (hon : ∀ x : SplitComponent,
      regularSplitPointEval (componentToCurveSplitPoint x).1 n /
          regularSplitJacobian (componentToCurveSplitPoint x).1 = splitComponentValue θ x) :
    regularToGeneric (regularTopCoeff n) • canonicalRatFuncTopForm = finiteCurveTrace θ := by
  classical
  apply ratFuncTopCoord_injective
  rw [map_smul, ratFuncTopCoord_canonicalRatFuncTopForm, smul_eq_mul, mul_one]
  have : IsSimpleRing (RatFunc PfaffianField) :=
    DivisionRing.isSimpleRing (RatFunc PfaffianField)
  apply (algebraMap (RatFunc PfaffianField) RegularSplitField).injective
  change algebraMap R RegularSplitField (regularTopCoeff n) = _
  rw [regularTopCoeff_eq_splitResidue, finiteCurveTrace_split_topCoord]
  have hzero : (∑ p : {p : RegularSplitPoint // ¬ OnCurve p},
      regularSplitPointEval p.1 n / regularSplitJacobian p.1) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hoff p.1 p.2, zero_div]
  have hsum := Fintype.sum_subtype_add_sum_subtype OnCurve
    (fun p : RegularSplitPoint ↦ regularSplitPointEval p n / regularSplitJacobian p)
  rw [hzero, add_zero] at hsum
  rw [← hsum, ← Equiv.sum_comp componentCurveSplitEquiv]
  exact Finset.sum_congr rfl fun x _ ↦ hon x

/-- The determinant calculation for evaluation of a top wedge along a fibre.
The last four rows map to zero in the three-dimensional target cotangent space. -/
theorem residueBlock_det {N : Type*} [CommRing N]
    (U : Matrix (Fin 3) (Fin 3) N) (V : Matrix (Fin 3) (Fin 4) N)
    (H : Matrix (Fin 4) (Fin 3) N) (J : Matrix (Fin 4) (Fin 4) N)
    (X : Matrix (Fin 4) (Fin 3) N) (h : H + J * X = 0) :
    (Matrix.fromBlocks U V H J).det = (U + V * X).det * J.det := by
  have hm : Matrix.fromBlocks U V H J * Matrix.fromBlocks 1 0 X 1 =
      Matrix.fromBlocks (U + V * X) V 0 J := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, h]
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    mul_one, Matrix.det_fromBlocks_zero₂₁] using hd

theorem volumeCoord_iota {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Module.Basis (Fin n) A M)
    (coord : (⋀[A]^n M) →ₗ[A] A)
    (hcoord : coord (exteriorPower.ιMulti A n b) = 1) (v : Fin n → M) :
    coord (exteriorPower.ιMulti A n v) = Matrix.det (Matrix.of (fun i j ↦ b.repr (v i) j)) := by
  let C : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ b.repr (v i) j
  have hv : (fun i ↦ (Pi.basisFun A (Fin n)).constr A b (C i)) = v := by
    funext i
    rw [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun]
    exact b.sum_repr (v i)
  have hw := QcrGysinBTCoherentGysin.wedge_linearCombination b C
  rw [hv] at hw
  rw [hw, map_smul, hcoord, smul_eq_mul, mul_one]

theorem volumeCoord_normal_rows {A N M : Type*} [CommRing A] [CommRing N]
    [AddCommGroup M] [Module A M] (b : Module.Basis (Fin 7) A M)
    (coord : (⋀[A]^7 M) →ₗ[A] A)
    (hcoord : coord (exteriorPower.ιMulti A 7 b) = 1)
    (q : A →+* N) (L : M →ₛₗ[q] (Fin 3 → N))
    (hb : ∀ i : Fin 3, L (b (Fin.castAdd 4 i)) = Pi.single i 1)
    (w : Fin 4 → M) (hw : ∀ i, L (w i) = 0) (v : Fin 3 → M) :
    q (coord (exteriorPower.ιMulti A 7 (Fin.append v w))) =
      Matrix.det (Matrix.of (fun i j ↦ L (v i) j)) *
        Matrix.det (Matrix.of (fun i j ↦ q (b.repr (w i) (Fin.natAdd 3 j)))) := by
  let U : Matrix (Fin 3) (Fin 3) N := Matrix.of fun i j ↦ q (b.repr (v i) (Fin.castAdd 4 j))
  let V : Matrix (Fin 3) (Fin 4) N := Matrix.of fun i j ↦ q (b.repr (v i) (Fin.natAdd 3 j))
  let H : Matrix (Fin 4) (Fin 3) N := Matrix.of fun i j ↦ q (b.repr (w i) (Fin.castAdd 4 j))
  let J : Matrix (Fin 4) (Fin 4) N := Matrix.of fun i j ↦ q (b.repr (w i) (Fin.natAdd 3 j))
  let X : Matrix (Fin 4) (Fin 3) N := Matrix.of fun i j ↦ L (b (Fin.natAdd 3 i)) j
  have hL (z : M) (j : Fin 3) : L z j =
      q (b.repr z (Fin.castAdd 4 j)) +
        ∑ i : Fin 4, q (b.repr z (Fin.natAdd 3 i)) * X i j := by
    have hz := congrArg (fun z : M ↦ L z j) (b.sum_repr z)
    simp only [map_sum, Finset.sum_apply, map_smulₛₗ, Pi.smul_apply, smul_eq_mul] at hz
    rw [Fin.sum_univ_add (a := 3) (b := 4)] at hz
    simp only [hb, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hz
    exact hz.symm
  have hH : H + J * X = 0 := by
    ext i j
    change q (b.repr (w i) (Fin.castAdd 4 j)) +
      ∑ k : Fin 4, q (b.repr (w i) (Fin.natAdd 3 k)) * X k j = 0
    rw [← hL, hw]
    rfl
  have hU : U + V * X = Matrix.of (fun i j ↦ L (v i) j) := by
    ext i j
    exact (hL (v i) j).symm
  let C : Matrix (Fin 7) (Fin 7) N := Matrix.of fun i j ↦ q (b.repr (Fin.append v w i) j)
  have hC : C.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks U V H J := by
    ext i j
    cases i <;> cases j <;> simp only [C, Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right,
      Fin.append_left, Fin.append_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, U, V, H, J]
  rw [volumeCoord_iota b coord hcoord, q.map_det]
  change C.det = _
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 3 ⊕ Fin 4 ≃ Fin 7) C, hC,
    residueBlock_det U V H J X hH, hU]

theorem deRhamMap_iota {K A T : Type} [CommRing K] [CommRing A] [CommRing T]
    [Algebra K A] [Algebra K T] (f : A →ₐ[K] T) (n : ℕ)
    (v : Fin n → KaehlerDifferential K A) :
    deRhamMap f n (exteriorPower.ιMulti A n v) =
      exteriorPower.ιMulti T n (fun i ↦ kaehlerMap f (v i)) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A n v) = _
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1

def splitKaehlerBasis : Module.Basis (Fin 3) RegularSplitField
    (KaehlerDifferential GenericField RegularSplitField) := by
  have : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
  have : Algebra.FormallyEtale (RatFunc PfaffianField) RegularSplitField :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc PfaffianField) RegularSplitField
  have : Algebra.FormallyEtale (Polynomial PfaffianField) RegularSplitField :=
    Algebra.FormallyEtale.comp (Polynomial PfaffianField) (RatFunc PfaffianField) RegularSplitField
  exact (polyKaehlerBasis.baseChange RegularSplitField).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
      (Polynomial PfaffianField) RegularSplitField)

theorem polyKaehlerBasis_exact (i : Fin 3) :
    ∃ z : Polynomial PfaffianField,
      polyKaehlerBasis i = KaehlerDifferential.D GenericField (Polynomial PfaffianField) z := by
  simp only [polyKaehlerBasis, Module.Basis.coe_mk]
  fin_cases i
  · refine ⟨Polynomial.C (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X 40)), ?_⟩
    change KaehlerDifferential.map GenericField GenericField PfaffianField
      (Polynomial PfaffianField) (pfaffianKaehlerBasis 0) = _
    rw [pfaffianKaehlerBasis_apply, KaehlerDifferential.map_D]
    rfl
  · refine ⟨Polynomial.C (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X 41)), ?_⟩
    change KaehlerDifferential.map GenericField GenericField PfaffianField
      (Polynomial PfaffianField) (pfaffianKaehlerBasis 1) = _
    rw [pfaffianKaehlerBasis_apply, KaehlerDifferential.map_D]
    rfl
  · exact ⟨Polynomial.X, rfl⟩

theorem splitKaehlerBasis_apply (i : Fin 3) :
    splitKaehlerBasis i =
      kaehlerMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField)
        RegularSplitField) (polyKaehlerBasis i) := by
  simp only [splitKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  obtain ⟨z, hz⟩ := polyKaehlerBasis_exact i
  rw [hz, KaehlerDifferential.map_D, kaehlerMap_D]
  rfl

theorem splitKaehlerBasis_volume :
    ratFuncTopCoord_split (exteriorPower.ιMulti RegularSplitField 3 splitKaehlerBasis) = 1 := by
  have he : Set.powersetCard.ofFinEmbEquiv.symm polyTopIdx = OrderEmbedding.id (Fin 3) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  have hp : polyDeRhamBasis3 polyTopIdx =
      exteriorPower.ιMulti (Polynomial PfaffianField) 3 polyKaehlerBasis := by
    rw [polyDeRhamBasis3, exteriorPower.basis_apply, exteriorPower.ιMulti_family, he]
    rfl
  have hi : deRhamMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField)
      RegularSplitField) 3 (polyDeRhamBasis3 polyTopIdx) =
      exteriorPower.ιMulti RegularSplitField 3 splitKaehlerBasis := by
    rw [hp, deRhamMap_iota]
    congr 1
    exact funext fun i ↦ (splitKaehlerBasis_apply i).symm
  have hc : (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) RegularSplitField).comp
      (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) (RatFunc PfaffianField)) =
      IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) RegularSplitField := by
    apply AlgHom.ext
    intro x
    exact (IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
      (RatFunc PfaffianField) RegularSplitField x).symm
  rw [← hi, ← hc, deRhamMap_comp, LinearMap.comp_apply]
  exact ratFuncTopCoord_split_canonicalRatFuncTopForm

theorem deRhamWedge_iota {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (v : Fin 3 → KaehlerDifferential K A) (w : Fin 4 → KaehlerDifferential K A) :
    deRhamWedge K A 3 4 (exteriorPower.ιMulti A 3 v) (exteriorPower.ιMulti A 4 w) =
      exteriorPower.ιMulti A 7 (Fin.append v w) := by
  apply Subtype.ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti v w

theorem ambient_split_wedge {A : Type} [CommRing A] [Algebra GenericField A]
    (b : Module.Basis (Fin 7) A (KaehlerDifferential GenericField A))
    (coord : deRhamModule GenericField A 7 →ₗ[A] A)
    (hcoord : coord (exteriorPower.ιMulti A 7 b) = 1)
    (q : A →ₐ[GenericField] RegularSplitField)
    (hb : ∀ i : Fin 3, kaehlerMap q (b (Fin.castAdd 4 i)) = splitKaehlerBasis i)
    (f : Fin 4 → A) (hf : ∀ i, q (f i) = 0)
    (θ : deRhamModule GenericField A 3) :
    q (coord (deRhamWedge GenericField A 3 4 θ (normalWedge f))) =
      Matrix.det (Matrix.of (fun i j ↦
        q (b.repr (KaehlerDifferential.D GenericField A (f i)) (Fin.natAdd 3 j)))) *
        ratFuncTopCoord_split (deRhamMap q 3 θ) := by
  let L : KaehlerDifferential GenericField A →ₛₗ[q.toRingHom] (Fin 3 → RegularSplitField) :=
    { toFun := fun z ↦ splitKaehlerBasis.equivFun (kaehlerMap q z)
      map_add' := fun z w ↦ by rw [map_add, map_add]
      map_smul' := fun a z ↦ by rw [kaehlerMap_smul, map_smul]; rfl }
  have hL (i : Fin 3) : L (b (Fin.castAdd 4 i)) = Pi.single i 1 := by
    funext j
    change splitKaehlerBasis.repr (kaehlerMap q (b (Fin.castAdd 4 i))) j = _
    rw [hb, Module.Basis.repr_self]
    simp only [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hLf (i : Fin 4) : L (KaehlerDifferential.D GenericField A (f i)) = 0 := by
    change splitKaehlerBasis.equivFun (kaehlerMap q (KaehlerDifferential.D GenericField A (f i))) = _
    rw [kaehlerMap_D, hf, map_zero, map_zero]
  have ht : θ ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 3)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    rw [normalWedge, deRhamWedge_iota]
    change q.toRingHom (coord (exteriorPower.ιMulti A 7
      (Fin.append v (fun i ↦ KaehlerDifferential.D GenericField A (f i))))) = _
    rw [volumeCoord_normal_rows b coord hcoord q.toRingHom L hL _ hLf v]
    rw [deRhamMap_iota, volumeCoord_iota splitKaehlerBasis ratFuncTopCoord_split
      splitKaehlerBasis_volume]
    exact mul_comm _ _
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | add z w _ _ hz hw =>
    simp only [map_add, LinearMap.add_apply, hz, hw, mul_add]
  | smul a z _ hz =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      deRhamMap_smul, hz]
    exact mul_left_comm _ _ _

def regularSplitPolynomialPoint (p : RegularSplitPoint) : S →ₐ[GenericField] RegularSplitField where
  toRingHom := (regularSplitPointEval p).toRingHom.comp (monicQuotient m_R).toRingHom
  commutes' k := by
    change regularSplitPointEval p
      (monicQuotient m_R (MvPolynomial.C (algebraMap GenericField R k))) = _
    rw [regularSplitPointEval_mk, MvPolynomial.aeval_C]
    change algebraMap (RatFunc PfaffianField) RegularSplitField
      (regularToGeneric (algebraMap PfaffianField R (genericToPfaffian k))) = _
    rw [regularToGeneric.commutes]
    rfl

def chartPoint (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    SmoothIncidenceRing a →ₐ[GenericField] RegularSplitField :=
  IsLocalization.Away.liftAlgHom (chartDenominator a) (f := regularSplitPolynomialPoint p)
    (isUnit_iff_ne_zero.mpr hd)

theorem chartPoint_algebraMap (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (g : S) :
    chartPoint a p hd (algebraMap S (SmoothIncidenceRing a) g) =
      regularSplitPointEval p (monicQuotient m_R g) :=
  IsLocalization.Away.lift_eq (chartDenominator a) (isUnit_iff_ne_zero.mpr hd) g

theorem chartKaehlerBasis_spatial_repr_D (a : SmoothIncidenceChart) (g : S) (k : Fin 4) :
    (chartKaehlerBasis a).repr (KaehlerDifferential.D GenericField (SmoothIncidenceRing a)
        (algebraMap S (SmoothIncidenceRing a) g)) (Fin.natAdd 3 k) =
      algebraMap S (SmoothIncidenceRing a) (MvPolynomial.pderiv k g) := by
  have : Algebra.FormallyEtale S (SmoothIncidenceRing a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (chartDenominator a))
  change (overlapKaehlerBasis.baseChange (SmoothIncidenceRing a)).repr
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField S
      (SmoothIncidenceRing a)).symm _) (Fin.natAdd 3 k) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul]
  change ((polynomialCotangentBasis regularKaehlerBasis).reindex finSumFinEquiv).repr
    (KaehlerDifferential.D GenericField S g) (Fin.natAdd 3 k) •
      (1 : SmoothIncidenceRing a) = _
  rw [Module.Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_natAdd,
    polynomialCotangentBasis_spatial_repr_D, Algebra.smul_def, mul_one]

theorem chartKaehlerBasis_base (a : SmoothIncidenceChart) (i : Fin 3) :
    chartKaehlerBasis a (Fin.castAdd 4 i) =
      KaehlerDifferential.map GenericField GenericField S (SmoothIncidenceRing a)
        (KaehlerDifferential.map GenericField GenericField R S
          (KaehlerDifferential.map GenericField GenericField (Polynomial PfaffianField) R
            (polyKaehlerBasis i))) := by
  simp only [chartKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, overlapKaehlerBasis,
    Module.Basis.reindex_apply, polynomialCotangentBasis_apply, polynomialCotangentVectors,
    regularKaehlerBasis]
  rw [show (finSumFinEquiv.symm (Fin.castAdd 4 i) : Fin 3 ⊕ Fin 4) = Sum.inl i from
    finSumFinEquiv_symm_apply_castAdd i]
  rfl

theorem chartPoint_polynomial (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0)
    (z : Polynomial PfaffianField) :
    chartPoint a p hd (algebraMap (Polynomial PfaffianField) (SmoothIncidenceRing a) z) =
      algebraMap (Polynomial PfaffianField) RegularSplitField z := by
  rw [IsScalarTower.algebraMap_apply (Polynomial PfaffianField) S (SmoothIncidenceRing a),
    chartPoint_algebraMap]
  change regularSplitPointEval p (monicQuotient m_R
    (MvPolynomial.C (algebraMap (Polynomial PfaffianField) R z))) = _
  rw [regularSplitPointEval_mk, MvPolynomial.aeval_C]
  exact congrArg (algebraMap (RatFunc PfaffianField) RegularSplitField)
    (regularToGeneric_algebraMap z)

theorem chartPoint_base (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (i : Fin 3) :
    kaehlerMap (chartPoint a p hd) (chartKaehlerBasis a (Fin.castAdd 4 i)) =
      splitKaehlerBasis i := by
  rw [chartKaehlerBasis_base, splitKaehlerBasis_apply]
  obtain ⟨z, hz⟩ := polyKaehlerBasis_exact i
  rw [hz, KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
    kaehlerMap_D, kaehlerMap_D,
    ← IsScalarTower.algebraMap_apply (Polynomial PfaffianField) R S,
    ← IsScalarTower.algebraMap_apply (Polynomial PfaffianField) S (SmoothIncidenceRing a),
    chartPoint_polynomial]
  rfl

theorem chartPoint_monic_zero (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (k : Fin 4) :
    chartPoint a p hd (chartMonics a k) = 0 := by
  rw [chartMonics, chartPoint_algebraMap, regularSplitPointEval_mk, mPoly,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  exact regularSplitRoots_aeval k (p k).1 (p k).2

theorem chartPoint_normal_zero (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) (k : Fin 4) :
    chartPoint a p hd (chartNormals a k) = 0 := by
  rw [chartNormals, chartPoint_algebraMap]
  apply hp
  exact Ideal.mem_map_of_mem overlapPolynomialMap
    (ambientJacobianEquations_mem_curveAffineIdeal 0 a.i a.j a.hij a.r a.hr (fourNormalIndex k))

theorem chartPoint_monicJacobian (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    Matrix.det (Matrix.of (fun i j ↦ chartPoint a p hd
        ((chartKaehlerBasis a).repr
          (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartMonics a i))
          (Fin.natAdd 3 j)))) = regularSplitJacobian p := by
  have hm : Matrix.of (fun i j ↦ chartPoint a p hd
        ((chartKaehlerBasis a).repr
          (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartMonics a i))
          (Fin.natAdd 3 j))) =
      Matrix.diagonal (fun k ↦
        ((m_R k).map (algebraMap R RegularSplitField)).derivative.eval (p k).1) := by
    ext i j
    rw [Matrix.of_apply, chartMonics, chartKaehlerBasis_spatial_repr_D, chartPoint_algebraMap,
      regularSplitPointEval_mk]
    simp only [mPoly, Derivation.map_aeval, MvPolynomial.pderiv_X, Pi.single_apply,
      smul_eq_mul, map_mul, apply_ite, map_one, map_zero, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp only [ite_true, mul_one, Polynomial.derivative_map, Polynomial.eval_map]
      simpa only [MvPolynomial.aeval_X, Polynomial.aeval_def] using
        (Polynomial.aeval_algHom_apply
          (MvPolynomial.aeval (fun k ↦ (p k).1) : S →ₐ[R] RegularSplitField)
          (MvPolynomial.X i) (m_R i).derivative).symm
    · simp only [h, ite_false, mul_zero]
  rw [hm, Matrix.det_diagonal]
  rfl

theorem pointDifferential_matrix_relation {A N : Type} [CommRing A] [CommRing N]
    [Algebra GenericField A] (q : A →+* N)
    (b : Module.Basis (Fin 7) A (KaehlerDifferential GenericField A))
    (f m : Fin 4 → A) (M : Matrix (Fin 4) (Fin 4) A)
    (hM : M.mulVec f = m) (hf : ∀ i, q (f i) = 0) :
    Matrix.of (fun (i j : Fin 4) ↦ q (b.repr (KaehlerDifferential.D GenericField A (m i))
        (Fin.natAdd 3 j))) =
      M.map q * Matrix.of (fun (i j : Fin 4) ↦ q
        (b.repr (KaehlerDifferential.D GenericField A (f i)) (Fin.natAdd 3 j))) := by
  ext i j
  have hd := congrArg (fun z : A ↦ q (b.coord (Fin.natAdd 3 j)
    (KaehlerDifferential.D GenericField A z))) (congrFun hM i)
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, map_add, map_smul,
    smul_eq_mul, map_mul, hf, zero_mul, add_zero] at hd
  simpa only [Module.Basis.coord_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply] using hd.symm

theorem chartPoint_determinantJacobian (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    chartPoint a p hd (chartMatrix a).det *
        Matrix.det (Matrix.of (fun i j ↦ chartPoint a p hd
          ((chartKaehlerBasis a).repr
            (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartNormals a i))
            (Fin.natAdd 3 j)))) = regularSplitJacobian p := by
  have h := congrArg Matrix.det (pointDifferential_matrix_relation
    (chartPoint a p hd).toRingHom (chartKaehlerBasis a) (chartNormals a) (chartMonics a)
    (chartMatrix a) (chartMatrix_mulVec a) (chartPoint_normal_zero a p hp hd))
  change Matrix.det (Matrix.of (fun i j ↦ chartPoint a p hd
    ((chartKaehlerBasis a).repr
      (KaehlerDifferential.D GenericField (SmoothIncidenceRing a) (chartMonics a i))
      (Fin.natAdd 3 j)))) = _ at h
  rw [chartPoint_monicJacobian, Matrix.det_mul] at h
  have hdet : ((chartMatrix a).map (chartPoint a p hd).toRingHom).det =
      chartPoint a p hd (chartMatrix a).det :=
    ((chartPoint a p hd).map_det (chartMatrix a)).symm
  rw [hdet] at h
  exact h.symm

def chartCurvePoint (a : SmoothIncidenceChart) (p : RegularSplitPoint) (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    ChartCurveRing a →ₐ[GenericField] RegularSplitField :=
  Ideal.Quotient.liftₐ _ (chartPoint a p hd) (by
    change Ideal.span (Set.range (chartNormals a)) ≤ RingHom.ker (chartPoint a p hd).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact chartPoint_normal_zero a p hp hd k)

theorem principalPointEval_chartMonicLocalizationMap (a : SmoothIncidenceChart)
    (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    (principalPointEval _ (regularSplitPointEval p).toRingHom hd).comp
        (chartMonicLocalizationMap a).toRingHom = (chartPoint a p hd).toRingHom := by
  apply IsLocalization.ringHom_ext (R := S) (S := SmoothIncidenceRing a)
    (Submonoid.powers (chartDenominator a))
  apply RingHom.ext
  intro g
  change principalPointEval _ (regularSplitPointEval p).toRingHom hd
    (chartMonicLocalizationMap a (algebraMap S (SmoothIncidenceRing a) g)) =
    chartPoint a p hd (algebraMap S (SmoothIncidenceRing a) g)
  rw [chartMonicLocalizationMap_algebraMap, principalPointEval_algebraMap,
    chartPoint_algebraMap]
  rfl

end QcrGysinBTRegularNumeratorSeal

end

end

section

/-!
# Gluing the regular numerator and its finite-trace identity

The chart determinant numerators have the prescribed split values, so they agree
on overlaps and glue over the regular Laurent coefficient ring. Their top monic
coefficient therefore recovers the finite curve trace.
-/

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTMonicCover QcrGysinBTRegularNumerator
open QcrGysinBTRegularNumeratorClose QcrGysinClassClosing QcrGysinBTFourNormal
open QcrGysinBTFourNormalClose QcrGysinBTFiberGeometry QcrGysinBTCoherentGysin
open QcrGysinBTCoherentGysinClose
open QcrGysinBTRegularNumeratorSeal

namespace QcrGysinBTRegularNumeratorEnd

private def overlapEquiv : curveOverlapRing ≃+* Sec curveToK (curveOpen0 ⊓ curveOpen1) :=
  @AlgEquiv.toRingEquiv GenericField curveOverlapRing
    (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _ curveOverlapAlgK _ curveOverlapSecEquiv

theorem chartCurvePoint_restriction (a : SmoothIncidenceChart) (p : RegularSplitPoint)
    (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    (chartCurvePoint a p hp hd).comp (chartCurveRestriction a) =
      ((splitPointEmbedding p hp).restrictScalars GenericField).comp
        (curveTraceDataOfPrime (splitPointPrime p hp).1
          ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)).generic := by
  have h : (chartCurvePoint a p hp hd).toRingHom.comp (chartCurveOverlapMap a) =
      (((splitPointEmbedding p hp).restrictScalars GenericField).comp
        (curveTraceDataOfPrime (splitPointPrime p hp).1
          ((mem_curveMaximalIdeals _).mp (splitPointPrime p hp).2)).generic).toRingHom.comp
        overlapEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (R := curveAffineRing0) (S := curveOverlapRing)
      (Submonoid.powers curveAffineCoordinate0)
    apply RingHom.ext
    intro z
    change chartCurvePoint a p hp hd (chartCurveOverlapMap a (curveOverlapMap0 z)) =
      componentPointMap _ (splitPointEmbedding p hp) z
    rw [show chartCurveOverlapMap a (curveOverlapMap0 z) = chartCurveAffineMap a z from
      IsLocalization.Away.lift_eq curveAffineCoordinate0
        (chartCurveAffineMap_parameter_isUnit a) z, componentPointMap_splitPointEmbedding]
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change chartPoint a p hd (algebraMap S (SmoothIncidenceRing a)
      (overlapPolynomialMap z)) = _
    exact chartPoint_algebraMap a p hd _
  apply AlgHom.toRingHom_injective
  apply RingHom.ext
  intro z
  have hz := RingHom.congr_fun h (overlapEquiv.symm z)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at hz
  exact hz

theorem chartLocalNumerator_split_value_on_curve (a : SmoothIncidenceChart)
    (p : RegularSplitPoint) (hp : OnCurve p)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    principalPointEval _ (regularSplitPointEval p).toRingHom hd (chartLocalNumerator a θ) =
      regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩) := by
  obtain ⟨ω, hω⟩ := deRhamMap_quotient_surjective (K := GenericField)
    (Ideal.span (Set.range (chartNormals a))) 3
    (deRhamMap (chartCurveRestriction a) 3 θ)
  simp only [chartLocalNumerator, LinearMap.comp_apply, chartQuotientNumerator,
    ← hω, matrixNumeratorOnQuotient_map, ambientMatrixNumerator_apply]
  change ((principalPointEval _ (regularSplitPointEval p).toRingHom hd).comp
    (chartMonicLocalizationMap a).toRingHom)
    ((chartMatrix a).det * chartTopCoord a
      (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 ω (normalWedge (chartNormals a)))) = _
  rw [principalPointEval_chartMonicLocalizationMap]
  change chartPoint a p hd ((chartMatrix a).det * chartTopCoord a
    (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 ω (normalWedge (chartNormals a)))) = _
  rw [map_mul,
    ambient_split_wedge (chartKaehlerBasis a) (chartTopCoord a) (chartTopCoord_volume a)
      (chartPoint a p hd) (chartPoint_base a p hd) (chartNormals a)
      (chartPoint_normal_zero a p hp hd), ← mul_assoc, chartPoint_determinantJacobian a p hp hd]
  have hv := congrArg (deRhamMap (chartCurvePoint a p hp hd) 3) hω
  simp only [← LinearMap.comp_apply, ← deRhamMap_comp, chartCurvePoint_restriction] at hv
  exact congrArg (fun η ↦ regularSplitJacobian p * ratFuncTopCoord_split η) hv

/-- Values prescribed on the split grid, including the complement of the curve. -/
def splitNumeratorValue
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) : RegularSplitField := by
  classical
  exact if hp : OnCurve p then
    regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩)
  else 0

theorem chartLocalNumerator_split_value (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint)
    (hd : regularSplitPointEval p (monicQuotient m_R (chartDenominator a)) ≠ 0) :
    principalPointEval _ (regularSplitPointEval p).toRingHom hd (chartLocalNumerator a θ) =
      splitNumeratorValue θ p :=
  (Classical.em (OnCurve p)).elim
    (fun hp ↦ (chartLocalNumerator_split_value_on_curve a p hp hd θ).trans
      (show splitNumeratorValue θ p =
        regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩) from
          dite_eq_left hp).symm)
    (fun hp ↦ (chartLocalNumerator_split_value_off_curve a θ p hd hp).trans
      (show splitNumeratorValue θ p = 0 from dite_eq_right hp).symm)

private theorem exists_quotientChartPiece (d : quotientChartCover) :
    ∃ f : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField]
        Localization.Away d.1,
      (∀ p hd θ, principalPointEval d.1 (regularSplitPointEval p).toRingHom hd (f θ) =
        splitNumeratorValue θ p) ∧
      (∀ g ∈ overlapCurveIdeal, ∀ θ,
        algebraMap B (Localization.Away d.1) (monicQuotient m_R g) * f θ = 0) := by
  rcases d with ⟨d, (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)⟩
  · refine ⟨chartLocalNumerator a, ?_, fun g hg θ ↦ chartLocalNumerator_annihilated a g hg θ⟩
    exact fun p hd θ ↦ chartLocalNumerator_split_value a θ p hd
  · refine ⟨0, ?_, by simp⟩
    exact fun p hd θ ↦ (map_zero (principalPointEval _ (regularSplitPointEval p).toRingHom hd)).trans
      (show splitNumeratorValue θ p = 0 from
        dite_eq_right (fun hp : OnCurve p ↦ hd (hp g hg))).symm

/-- The local linear numerator on each member of the unit-ideal cover. -/
def quotientChartPiece (d : quotientChartCover) :
    deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField]
      Localization.Away d.1 :=
  Classical.choose (exists_quotientChartPiece d)

theorem quotientChartPiece_split_value (d : quotientChartCover) (p : RegularSplitPoint)
    (hd : regularSplitPointEval p d.1 ≠ 0)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    principalPointEval d.1 (regularSplitPointEval p).toRingHom hd (quotientChartPiece d θ) =
      splitNumeratorValue θ p :=
  (Classical.choose_spec (exists_quotientChartPiece d)).1 p hd θ

private theorem principalPointEval_comp {d e : B} (p : RegularSplitPoint)
    (hd : regularSplitPointEval p d ≠ 0) (he : regularSplitPointEval p e ≠ 0)
    (f : Localization.Away d →+* Localization.Away e)
    (hf : ∀ x, f (algebraMap B (Localization.Away d) x) =
      algebraMap B (Localization.Away e) x) :
    (principalPointEval e (regularSplitPointEval p).toRingHom he).comp f =
      principalPointEval d (regularSplitPointEval p).toRingHom hd :=
  IsLocalization.ringHom_ext (Submonoid.powers d) (RingHom.ext fun x ↦ by
    simp only [RingHom.comp_apply, hf, principalPointEval_algebraMap])

theorem quotientChartPiece_compatible :
    PrincipalCompatible quotientChartCover quotientChartPiece := by
  refine fun θ a b ↦ regularPrincipalSplit_ext _ _ _ (fun p hp ↦ ?_)
  have hab : regularSplitPointEval p a.1 ≠ 0 ∧ regularSplitPointEval p b.1 ≠ 0 :=
    mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)
  exact calc
    _ = principalPointEval a.1 (regularSplitPointEval p).toRingHom hab.1
        (quotientChartPiece a θ) :=
      RingHom.congr_fun (principalPointEval_comp p hab.1 hp _
        (IsLocalization.Away.awayToAwayRight_eq a.1 b.1)) _
    _ = splitNumeratorValue θ p := quotientChartPiece_split_value a p hab.1 θ
    _ = principalPointEval b.1 (regularSplitPointEval p).toRingHom hab.2
        (quotientChartPiece b θ) := (quotientChartPiece_split_value b p hab.2 θ).symm
    _ = _ := (RingHom.congr_fun (principalPointEval_comp p hab.2 hp _
      (IsLocalization.Away.awayToAwayLeft_eq b.1 a.1)) _).symm

/-- The regular determinant numerator, glued over the Laurent coefficient ring. -/
def regularNumerator :
    deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3 →ₗ[GenericField] B :=
  gluePrincipalLinear quotientChartCover quotientChartCover_span quotientChartPiece
    quotientChartPiece_compatible

theorem regularNumerator_cover_formula
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (d : quotientChartCover) :
    algebraMap B (Localization.Away d.1) (regularNumerator θ) = quotientChartPiece d θ :=
  gluePrincipalLinear_local quotientChartCover quotientChartCover_span quotientChartPiece
    quotientChartPiece_compatible θ d

theorem regularNumerator_annihilated (g : S) (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    monicQuotient m_R g * regularNumerator θ = 0 :=
  gluePrincipalLinear_annihilated quotientChartCover quotientChartCover_span quotientChartPiece
    quotientChartPiece_compatible (monicQuotient m_R g)
    (fun θ d ↦ (Classical.choose_spec (exists_quotientChartPiece d)).2 g hg θ) θ

private theorem exists_quotientChartCover_eval (p : RegularSplitPoint) :
    ∃ d : quotientChartCover, regularSplitPointEval p d.1 ≠ 0 := by
  by_contra! h
  have hker : Ideal.span quotientChartCover ≤ RingHom.ker (regularSplitPointEval p).toRingHom :=
    Ideal.span_le.mpr (fun d hd ↦ h ⟨d, hd⟩)
  exact one_ne_zero ((regularSplitPointEval p).map_one.symm.trans
    (hker (quotientChartCover_span.symm ▸ (show (1 : B) ∈ (⊤ : Ideal B) from trivial))))

theorem regularNumerator_split_value
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) :
    regularSplitPointEval p (regularNumerator θ) = splitNumeratorValue θ p :=
  (exists_quotientChartCover_eval p).elim fun d hd ↦
    (principalPointEval_algebraMap d.1 (regularSplitPointEval p).toRingHom hd _).symm.trans
      ((congrArg (principalPointEval d.1 (regularSplitPointEval p).toRingHom hd)
        (regularNumerator_cover_formula θ d)).trans (quotientChartPiece_split_value d p hd θ))

theorem regularNumerator_off_curve
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) (hp : ¬ OnCurve p) :
    regularSplitPointEval p (regularNumerator θ) = 0 :=
  (regularNumerator_split_value θ p).trans
    (show splitNumeratorValue θ p = 0 from dite_eq_right hp)

theorem regularNumerator_on_curve
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (p : RegularSplitPoint) (hp : OnCurve p) :
    regularSplitPointEval p (regularNumerator θ) =
      regularSplitJacobian p * splitComponentValue θ (curveSplitPointToComponent ⟨p, hp⟩) :=
  (regularNumerator_split_value θ p).trans
    (show splitNumeratorValue θ p = _ from dite_eq_left hp)

theorem regularNumerator_local_formula (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap B (ChartNumeratorRing a) (regularNumerator θ) = chartLocalNumerator a θ :=
  regularPrincipalSplit_ext _ _ _ fun p hd ↦
    (principalPointEval_algebraMap _ (regularSplitPointEval p).toRingHom hd _).trans
      ((regularNumerator_split_value θ p).trans (chartLocalNumerator_split_value a θ p hd).symm)

/-- The top regular monic coefficient is the finite curve trace. -/
theorem topMonicCoeff_regularNumerator_eq_finiteCurveTrace
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    regularToGeneric (regularTopCoeff (regularNumerator θ)) • canonicalRatFuncTopForm =
      QcrGysinBTFourNormal.finiteCurveTrace θ := by
  refine topMonicCoeff_eq_finiteCurveTrace_of_split_values θ (regularNumerator θ)
    (regularNumerator_off_curve θ) (fun x ↦ ?_)
  have hx : curveSplitPointToComponent (componentToCurveSplitPoint x) = x :=
    componentToCurveSplitPoint_injective
      (componentToCurveSplitPoint_rightInverse (componentToCurveSplitPoint x))
  exact (div_eq_iff (regularSplitJacobian_ne_zero _)).2 (by
    rw [regularNumerator_on_curve θ _ (componentToCurveSplitPoint x).2, hx, mul_comm])

end QcrGysinBTRegularNumeratorEnd

end

end
