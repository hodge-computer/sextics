import Proposal.QcrGysinBTProjectiveResidue

/-!
# Five-variable Laurent coefficients and projective residue descent

The coefficient calculations below are unconditional. The geometric descent is
parameterized by `StdResidueLocalData`: constructing its expansion map on actual
Kähler forms, and proving its two boundary laws, remain separate obligations.
In particular this module does not identify `traceP5` with a Laurent coefficient
by definition.

An explicit normalized geometric cocycle and the comparison for arbitrary
product cocycles are not constructed here. The names ending in `Of` require
the stated local geometric data and do not assert its existence.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinalGlue QcrGysinBTClosing
open QcrGysinBTTheorem
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5 projStdCover)

namespace QcrGysinBTStdResidue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision
attribute [local irreducible] projectiveExcisionTrace

/-- Exponents in the ordered coordinates `u₁, …, u₅`. -/
abbrev LaurentExponent := Fin 5 → ℤ

/-- The exponent of the volume form's residue coefficient. -/
def residueExponent : LaurentExponent := fun _ ↦ -1

section Coefficients

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Finite Laurent coefficients of a volume form, with coefficients in `V`. -/
abbrev LaurentCoefficients (V : Type*) [Zero V] := LaurentExponent →₀ V

/-- Extract the coefficient of `u₁⁻¹ ⋯ u₅⁻¹`. -/
def laurentResidue : LaurentCoefficients V →ₗ[K] V :=
  Finsupp.lapply residueExponent

@[simp]
theorem laurentResidue_single (m : LaurentExponent) (v : V) :
    laurentResidue (K := K) (Finsupp.single m v) =
      if m = residueExponent then v else 0 := by
  classical
  simp [laurentResidue, Finsupp.single_apply]

/-- Differentiation of Laurent coefficients in one coordinate. -/
def laurentPartial (i : Fin 5) : LaurentCoefficients V →ₗ[K] LaurentCoefficients V :=
  Finsupp.lsum K fun m ↦
    (Finsupp.lsingle (m - Pi.single i 1)).comp ((m i : K) • LinearMap.id)

@[simp]
theorem laurentPartial_single (i : Fin 5) (m : LaurentExponent) (v : V) :
    laurentPartial (K := K) i (Finsupp.single m v) =
      Finsupp.single (m - Pi.single i 1) ((m i : K) • v) := by
  simp [laurentPartial]

/-- The residue coefficient of a Laurent partial derivative is zero. -/
theorem laurentResidue_partial (i : Fin 5) (f : LaurentCoefficients V) :
    laurentResidue (K := K) (laurentPartial (K := K) i f) = 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single m v =>
    rw [laurentPartial_single, laurentResidue_single]
    split_ifs with hm
    · have hi := congrFun hm i
      have hmi : m i = 0 := by
        simpa [residueExponent] using hi
      simp [hmi]
    · rfl

/-- Coefficient form of `d` on a Laurent 4-form, ordered by the missing coordinate. -/
def laurentFourFormDifferential (f : Fin 5 → LaurentCoefficients V) :
    LaurentCoefficients V :=
  ∑ i : Fin 5, (-1 : K) ^ i.val • laurentPartial (K := K) i (f i)

/-- Every exact Laurent volume form has zero residue. -/
theorem laurentResidue_fourFormDifferential (f : Fin 5 → LaurentCoefficients V) :
    laurentResidue (K := K) (laurentFourFormDifferential (K := K) f) = 0 := by
  simp [laurentFourFormDifferential, laurentResidue_partial]

/-- A coefficient expansion regular at `uᵢ = 0` has no residue term. -/
theorem laurentResidue_eq_zero_of_regular (i : Fin 5) (f : LaurentCoefficients V)
    (hf : ∀ m, m i < 0 → f m = 0) :
    laurentResidue (K := K) f = 0 :=
  hf residueExponent (by simp [residueExponent])

/-- Exponent after changing from the chart `X₁ ≠ 0` to `X₀ ≠ 0`,
including the factor `-u₁⁻⁶` in the Jacobian. -/
def chartZeroExponent (a : ℕ) (b : Fin 4 → ℤ) : LaurentExponent :=
  Fin.cons (-((a : ℤ) + ∑ i : Fin 4, b i + 6)) b

/-- The missing-`X₀` chart cannot produce the residue exponent. -/
theorem chartZeroExponent_ne (a : ℕ) (b : Fin 4 → ℤ) :
    chartZeroExponent a b ≠ residueExponent := by
  intro h
  have hb : ∀ i, b i = -1 := fun i ↦ congrFun h i.succ
  have hzero := congrFun h 0
  simp [chartZeroExponent, residueExponent, hb] at hzero
  omega

/-- The actual Jacobian sign is immaterial because the target exponent is absent. -/
theorem laurentResidue_chartZero_monomial (a : ℕ) (b : Fin 4 → ℤ) (v : V) :
    laurentResidue (K := K) (Finsupp.single (chartZeroExponent a b) (-v)) = 0 := by
  simp [chartZeroExponent_ne]

/-- Linear extension of the missing-`X₀` chart's monomial formula. -/
def chartZeroExpansion : ((ℕ × (Fin 4 → ℤ)) →₀ V) →ₗ[K] LaurentCoefficients V :=
  Finsupp.lsum K fun ab ↦
    (Finsupp.lsingle (chartZeroExponent ab.1 ab.2)).comp (-LinearMap.id)

/-- Every finite form expansion from the missing-`X₀` chart has zero residue. -/
theorem laurentResidue_chartZeroExpansion (f : (ℕ × (Fin 4 → ℤ)) →₀ V) :
    laurentResidue (K := K) (chartZeroExpansion (K := K) f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single ab v =>
    simpa [chartZeroExpansion] using
      laurentResidue_chartZero_monomial (K := K) ab.1 ab.2 v

end Coefficients

section AlternatingComponent

variable {K : Type*} [Field K] [CharZero K] {X : Scheme}
variable (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)

/-- Evaluation of one bidegree on one ordered intersection. -/
def altComponent (p q : ℕ) (alpha : Fin (q + 1) → Fin U.m) :
    (cechAltBicomplex sX U).totObj (p + q) →ₗ[K]
      deRhamSec sX (U.inter alpha) p where
  toFun w := (w p q ⟨rfl⟩).1 alpha
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Only the horizontal and vertical incoming components contribute to `(5,5)`. -/
theorem altComponent_diff_five (alpha : Fin 6 → Fin U.m)
    (w : (cechAltBicomplex sX U).totObj 9) :
    altComponent sX U 5 5 alpha ((cechAltBicomplex sX U).totD 9 w) =
      deRhamDiff K _ 4 ((w 4 5 ⟨rfl⟩).1 alpha) +
      (-1 : ℤ) ^ 5 • ∑ j : Fin 6, (-1 : ℤ) ^ j.val •
        deRhamSecRes sX (opensInter_le_face U.open_ alpha j) 5
          ((w 5 4 ⟨rfl⟩).1 (alpha ∘ j.succAbove)) := by
  rfl

/-- A functional on the last intersection kills total boundaries if it kills
exact forms and the restrictions from the six faces. -/
theorem altComponent_residue_boundary (alpha : Fin 6 → Fin U.m)
    (ell : deRhamSec sX (U.inter alpha) 5 →ₗ[K] K)
    (hH : ∀ eta : deRhamSec sX (U.inter alpha) 4,
      ell (deRhamDiff K _ 4 eta) = 0)
    (hV : ∀ (j : Fin 6)
      (eta : deRhamSec sX (U.inter (alpha ∘ j.succAbove)) 5),
      ell (deRhamSecRes sX (opensInter_le_face U.open_ alpha j) 5 eta) = 0)
    (w : (cechAltBicomplex sX U).totObj 9) :
    ell (altComponent sX U 5 5 alpha ((cechAltBicomplex sX U).totD 9 w)) = 0 := by
  rw [altComponent_diff_five]
  simp only [map_add, map_zsmul, map_sum, hH, hV, smul_zero,
    Finset.sum_const_zero, add_zero]

end AlternatingComponent

section FunctionalDescent

variable {K : Type*} [Field K]

/-- Descend a cochain functional that kills incoming boundaries to cohomology. -/
def cochainFunctionalH (C : KComplex K) (n : ℤ) (ell : C.obj n →ₗ[K] K)
    (hell : ∀ x, ell (C.dEq (sub_add_cancel n 1) x) = 0) : C.H n →ₗ[K] K :=
  (C.boundariesInCycles n).liftQ (ell.comp (C.cycles n).subtype) (by
    rintro z hz
    obtain ⟨eta, heta⟩ := hz
    change ell z.val = 0
    exact (congrArg ell heta).symm.trans (hell eta))

@[simp]
theorem cochainFunctionalH_mkH (C : KComplex K) (n : ℤ) (ell : C.obj n →ₗ[K] K)
    (hell : ∀ x, ell (C.dEq (sub_add_cancel n 1) x) = 0)
    (w : C.obj n) (hw : C.d n w = 0) :
    cochainFunctionalH C n ell hell (C.mkH n w hw) = ell w := rfl

end FunctionalDescent

section GeometricDescent

variable {K : Type*} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (hX : Nonempty (FinAffineCover X)) (U : FinAffineCover X)
variable (alpha : Fin 6 → Fin U.m)

/-- Alternating-cover comparison in degree ten. -/
def altCohomEquiv : (cechAltComplex sX U).H 10 ≃ₗ[K] H_dR sX hX 10 :=
  ((cechAltIncl_isQuasiIso sX U).equiv 10).trans (H_dR_equiv sX hX U 10)

/-- Canonical class of an alternating cocycle in degree ten. -/
def altClass (w : (cechAltComplex sX U).obj 10)
    (hw : (cechAltComplex sX U).d 10 w = 0) : H_dR sX hX 10 :=
  altCohomEquiv sX hX U ((cechAltComplex sX U).mkH 10 w hw)

/-- Local expansion and its geometric boundary obligations. No instance of this
structure on projective space is asserted in this module. -/
structure LocalResidueData where
  expand : deRhamSec sX (U.inter alpha) 5 →ₗ[K] LaurentCoefficients K
  exact_zero : ∀ eta : deRhamSec sX (U.inter alpha) 4,
    laurentResidue (K := K) (expand (deRhamDiff K _ 4 eta)) = 0
  face_zero : ∀ (j : Fin 6)
    (eta : deRhamSec sX (U.inter (alpha ∘ j.succAbove)) 5),
    laurentResidue (K := K)
      (expand (deRhamSecRes sX (opensInter_le_face U.open_ alpha j) 5 eta)) = 0

/-- Evaluate the local residue on the top component. -/
def localRawResidue (D : LocalResidueData sX U alpha) :
    (cechAltComplex sX U).obj 10 →ₗ[K] K :=
  (laurentResidue (K := K)).comp (D.expand.comp (altComponent sX U 5 5 alpha))

omit [X.IsSeparated] in
/-- Local exactness and the six face laws kill incoming total boundaries. -/
theorem localRawResidue_boundary (D : LocalResidueData sX U alpha)
    (eta : (cechAltComplex sX U).obj (10 - 1)) :
    localRawResidue sX U alpha D
      ((cechAltComplex sX U).dEq (sub_add_cancel (10 : ℤ) 1) eta) = 0 :=
  altComponent_residue_boundary sX U alpha
    ((laurentResidue (K := K)).comp D.expand) D.exact_zero D.face_zero eta

/-- Descended residue for supplied local geometric data. -/
def localResidue (D : LocalResidueData sX U alpha) : H_dR sX hX 10 →ₗ[K] K :=
  (cochainFunctionalH (cechAltComplex sX U) 10 (localRawResidue sX U alpha D)
    (localRawResidue_boundary sX U alpha D)).comp
      (altCohomEquiv sX hX U).symm.toLinearMap

/-- The descent retains the given Laurent coefficient on every cocycle. -/
theorem localResidue_eval_alt (D : LocalResidueData sX U alpha)
    (w : (cechAltComplex sX U).obj 10)
    (hw : (cechAltComplex sX U).d 10 w = 0) :
    localResidue sX hX U alpha D (altClass sX hX U w hw) =
      laurentResidue (K := K) (D.expand (altComponent sX U 5 5 alpha w)) :=
  congrArg (cochainFunctionalH (cechAltComplex sX U) 10 (localRawResidue sX U alpha D)
    (localRawResidue_boundary sX U alpha D))
      ((altCohomEquiv sX hX U).symm_apply_apply
        ((cechAltComplex sX U).mkH 10 w hw))

end GeometricDescent

attribute [local irreducible] cechAltBicomplex altComponent
attribute [local irreducible] localRawResidue localResidue altCohomEquiv altClass

/-- The actual six-open standard cover. -/
abbrev stdCover := projStdCover GenericField 5

/-- Alternating cochains on that cover, with total differential. -/
abbrev stdAltComplex := cechAltComplex sP5 stdCover

/-- The ordered six-fold intersection. -/
def stdFullIndex : Fin 6 → Fin stdCover.m := id

/-- Comparison of alternating cohomology on the standard cover with canonical cohomology. -/
def stdAltEquiv : stdAltComplex.H 10 ≃ₗ[GenericField] H_dR sP5 hP5 10 :=
  altCohomEquiv sP5 hP5 stdCover

/-- The canonical class of an actual alternating cocycle. -/
def stdAltClass (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0) :
    H_dR sP5 hP5 10 :=
  altClass sP5 hP5 stdCover w hw

/-- Project onto the volume form on the ordered six-fold intersection. -/
def stdTopComponent : stdAltComplex.obj 10 →ₗ[GenericField]
    deRhamSec sP5 (stdCover.inter stdFullIndex) 5 :=
  altComponent sP5 stdCover 5 5 stdFullIndex

/-- Geometric input for residue descent. The expansion map must be constructed on
actual Kähler forms; these fields are obligations, not supplied instances.
The horizontal law concerns exact 5-forms and the face law concerns all six
omitted-index intersections. -/
abbrev StdResidueLocalData := LocalResidueData sP5 stdCover stdFullIndex

/-- Cochain-level residue obtained from a specified geometric expansion. -/
def stdRawResidue (D : StdResidueLocalData) :
    stdAltComplex.obj 10 →ₗ[GenericField] GenericField :=
  localRawResidue sP5 stdCover stdFullIndex D

/-- The two local boundary laws suffice for the total differential. -/
theorem stdRawResidue_boundary (D : StdResidueLocalData)
    (eta : stdAltComplex.obj (10 - 1)) :
    stdRawResidue D (stdAltComplex.dEq (sub_add_cancel (10 : ℤ) 1) eta) = 0 :=
  localRawResidue_boundary sP5 stdCover stdFullIndex D eta

/-- The descended functional for a supplied geometric expansion. This definition
does not choose or assert the existence of such an expansion. -/
def projStdResidueOf (D : StdResidueLocalData) :
    H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  localResidue sP5 hP5 stdCover stdFullIndex D

/-- Evaluate the descended functional on any alternating standard-cover cocycle. -/
theorem projStdResidueOf_eval_alt (D : StdResidueLocalData)
    (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0) :
    projStdResidueOf D (stdAltClass w hw) =
    laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) :=
  localResidue_eval_alt sP5 hP5 stdCover stdFullIndex D w hw

/-- A residue-one cocycle forces nonvanishing on the normalized flag class. -/
theorem projStdResidueOf_flag_ne_zero (D : StdResidueLocalData)
    (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0)
    (hres : laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) = 1) :
    projStdResidueOf D (traceP5.symm 1) ≠ 0 := by
  intro hz
  have h := QcrGysinBTProjectiveResidue.scalarFunctional_eq_mul_traceP5
    (projStdResidueOf D) (stdAltClass w hw)
  rw [projStdResidueOf_eval_alt, hres, hz, zero_mul] at h
  exact one_ne_zero h

/-- The frozen excision comparison applies to any constructed local residue
with a residue-one alternating cocycle. -/
theorem exists_unit_projectiveExcisionTrace_eq_projStdResidueOf
    (D : StdResidueLocalData) (w : stdAltComplex.obj 10)
    (hw : stdAltComplex.d 10 w = 0)
    (hres : laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) = 1) :
    ∃ c : GenericFieldˣ, ∀ z : ExcisionSupport,
      projectiveExcisionTrace z = (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
          (projStdResidueOf D)
          (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
            (sX := sAmbientP5L) rfl hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) 12
            ((projectiveCurveSupportExcision 12).symm z)) :=
  QcrGysinBTProjectiveResidue.exists_unit_projectiveExcisionTrace_eq_scalarFunctional
    (projStdResidueOf D) (projStdResidueOf_flag_ne_zero D w hw hres)

/-- Transport the functional to the new coordinates along inverse pullback.
The pullback of a standard-coordinate class has its original residue. -/
def projChangedStdResidueOf (D : StdResidueLocalData) :
    H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  (projStdResidueOf D).comp projChangeTopEquiv.symm.toLinearMap

theorem projChangedStdResidueOf_pullback (D : StdResidueLocalData)
    (z : H_dR sP5 hP5 10) :
    projChangedStdResidueOf D (H_dR_pullback projChange_comp_sP5 hP5 hP5 10 z) =
      projStdResidueOf D z :=
  congrArg (projStdResidueOf D) (projChangeTopEquiv.symm_apply_apply z)

/-- Künneth evaluation for a pure tensor represented by an alternating cocycle
on the projective factor. This is not an arbitrary product-cochain formula. -/
theorem kunnethPushforward_projStdResidueOf_single_alt
    (D : StdResidueLocalData) (u : H_dR sP hP 2)
    (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
      (projStdResidueOf D)
      (H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L 12
        (HdRTensor.single sP hP sP5 hP5 2 10
          (u ⊗ₜ[GenericField] stdAltClass w hw))) =
      laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) • u := by
  rw [kunnethPushforward_single_tmul, projStdResidueOf_eval_alt]

end QcrGysinBTStdResidue
