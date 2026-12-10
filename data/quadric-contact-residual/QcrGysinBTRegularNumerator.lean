import Proposal.QcrGysinBTMonicCover
import Proposal.QcrGysinBTGenFracTransform
import Proposal.QcrGysinBTCoherentGysinClose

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

set_option autoImplicit false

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
