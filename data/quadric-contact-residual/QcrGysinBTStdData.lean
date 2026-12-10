import Proposal.QcrGysinBTStdResidue

/-!
# Coordinates for the standard projective residue

The Laurent variables are ordered by `X₁/X₀, …, X₅/X₀`. This module constructs
evaluation of actual sections, the Laurent Kähler basis, the ordered top-form
expansion, and its exact-form boundary law. It also constructs the residue-one
form in the Laurent ring.

The six face-restriction laws, the section-ring equivalence, and a normalized
projective Čech cocycle remain to be constructed. Consequently this module
does not yet supply `StdResidueLocalData` or an unconditional projective residue.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrHypersurfaceResidue QcrGysinBTStdResidue

namespace QcrGysinBTStdData

abbrev LaurentRing := AddMonoidAlgebra GenericField LaurentExponent

/-- A Laurent monomial, together with its explicit inverse. -/
def monomialUnit (m : LaurentExponent) : LaurentRingˣ where
  val := AddMonoidAlgebra.single m 1
  inv := AddMonoidAlgebra.single (-m) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    rfl
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    rfl

/-- Homogeneous coordinates evaluated in the chart `X₀ = 1`. -/
def homogeneousCoordinate : Fin 6 → LaurentRingˣ :=
  Fin.cases 1 (fun i ↦ monomialUnit (Pi.single i 1))

/-- Dehomogenization with all five affine coordinates inverted. -/
def homogeneousEvaluation : MvPolynomial (Fin 6) GenericField →ₐ[GenericField] LaurentRing :=
  MvPolynomial.aeval (fun i ↦ (homogeneousCoordinate i : LaurentRing))

theorem homogeneousEvaluation_simplexProd_isUnit {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    IsUnit (homogeneousEvaluation (simplexProd GenericField 5 α)) := by
  simp only [simplexProd, map_prod, homogeneousEvaluation, MvPolynomial.aeval_X]
  exact isUnit_iff_exists_inv.mpr
    ⟨∏ i, ((homogeneousCoordinate (α i))⁻¹ : LaurentRingˣ), by
      rw [← Finset.prod_mul_distrib]
      simp⟩

/-- Evaluation on the ordinary localization at an intersection's simplex product. -/
def localizedEvaluation {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    Localization.Away (simplexProd GenericField 5 α) →ₐ[GenericField] LaurentRing :=
  IsLocalization.Away.liftAlgHom (simplexProd GenericField 5 α)
    (homogeneousEvaluation_simplexProd_isUnit α)

/-- Evaluation on the degree-zero homogeneous localization. -/
def homogeneousAwayEvaluation {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    ProjSecAway (projZeroEquiv GenericField 5) (simplexProd GenericField 5 α)
      →ₐ[GenericField] LaurentRing where
  toRingHom := (localizedEvaluation α).toRingHom.comp
    (ProjSecAway.valHom (projZeroEquiv GenericField 5) _)
  commutes' c := by
    change localizedEvaluation α
      (ProjSecAway.valHom (projZeroEquiv GenericField 5) _ (algebraMap GenericField _ c)) = _
    have h : ProjSecAway.valHom (projZeroEquiv GenericField 5) (simplexProd GenericField 5 α)
        (algebraMap GenericField _ c) =
        algebraMap (MvPolynomial (Fin 6) GenericField) _ (MvPolynomial.C c) :=
      Localization.mk_one_eq_algebraMap (MvPolynomial.C c)
    rw [h]
    change localizedEvaluation α (algebraMap _ _ (algebraMap GenericField _ c)) = _
    rw [← IsScalarTower.algebraMap_apply GenericField (MvPolynomial (Fin 6) GenericField),
      (localizedEvaluation α).commutes]

/-- The existing Proj section comparison on each standard-cover intersection. -/
def intersectionSectionEquiv {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    ProjSecAway (projZeroEquiv GenericField 5) (simplexProd GenericField 5 α)
      ≃ₐ[GenericField] Sec sP5 ((projStdCover GenericField 5).inter α) :=
  (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    (simplexProd_mem GenericField 5 α) (Nat.succ_pos q)).trans
      (secEquivOfEq sP5 (projStdCover_inter_eq_basicOpen GenericField 5 α).symm)

/-- Laurent evaluation of actual sections on an intersection of standard opens. -/
def intersectionToLaurent {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    Sec sP5 ((projStdCover GenericField 5).inter α) →ₐ[GenericField] LaurentRing :=
  (homogeneousAwayEvaluation α).comp (intersectionSectionEquiv α).symm.toAlgHom

/-- Laurent differentiation, transported from the frozen coefficient calculus. -/
def partialLinear (i : Fin 5) : LaurentRing →ₗ[GenericField] LaurentRing :=
  (AddMonoidAlgebra.coeffLinearEquiv GenericField).symm.toLinearMap.comp
    ((laurentPartial (K := GenericField) i).comp
      (AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap)

@[simp]
theorem partialLinear_single (i : Fin 5) (m : LaurentExponent) (c : GenericField) :
    partialLinear i (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (m - Pi.single i 1) ((m i : GenericField) * c) := by
  change AddMonoidAlgebra.ofCoeff
    (laurentPartial (K := GenericField) i (Finsupp.single m c)) = _
  rw [laurentPartial_single]
  rfl

/-- Each Laurent partial is an actual derivation of the Laurent ring. -/
def partialDerivation (i : Fin 5) : Derivation GenericField LaurentRing LaurentRing where
  toLinearMap := partialLinear i
  map_one_eq_zero' := by
    change partialLinear i (AddMonoidAlgebra.single 0 1) = 0
    simp
  leibniz' f g := by
    change partialLinear i (f * g) = f • partialLinear i g + g • partialLinear i f
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      induction g using AddMonoidAlgebra.induction_on with
      | of n =>
        simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd,
          AddMonoidAlgebra.single_mul_single, one_mul, smul_eq_mul,
          partialLinear_single, mul_one]
        have h₁ : m + (n - Pi.single i 1) = m + n - Pi.single i 1 := by abel
        have h₂ : n + (m - Pi.single i 1) = m + n - Pi.single i 1 := by abel
        rw [h₁, h₂, ← AddMonoidAlgebra.single_add]
        congr 1
        simp [add_comm]
      | add g₁ g₂ ih₁ ih₂ =>
        rw [mul_add, map_add, map_add, smul_add, add_smul, ih₁, ih₂]
        abel
      | smul r g ih =>
        rw [mul_smul_comm, map_smul, map_smul, ih]
        simp only [smul_add, smul_eq_mul, mul_smul_comm, smul_mul_assoc]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, smul_add, add_smul, ih₁, ih₂]
      abel
    | smul r f ih =>
      rw [smul_mul_assoc, map_smul, map_smul, ih]
      simp only [smul_add, smul_eq_mul, mul_smul_comm, smul_mul_assoc]

/-- The ordered dual volume element `∂/∂u₁ ∧ ⋯ ∧ ∂/∂u₅`. -/
def volumeCoefficient : deRhamModule GenericField LaurentRing 5 →ₗ[LaurentRing] LaurentRing :=
  exteriorPower.pairingDual LaurentRing (KaehlerDifferential GenericField LaurentRing) 5
    (exteriorPower.ιMulti LaurentRing 5 (fun i ↦ (partialDerivation i).liftKaehlerDifferential))

/-- Coefficients of an actual top Kähler form on the six-fold intersection. -/
def stdExpansion : deRhamSec sP5 (stdCover.inter stdFullIndex) 5
    →ₗ[GenericField] LaurentCoefficients GenericField :=
  (AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
    ((volumeCoefficient.restrictScalars GenericField).comp
      (deRhamMap (intersectionToLaurent stdFullIndex) 5))

/-- Logarithmic differentiation of Laurent monomials is additive in the exponent. -/
def monomialDlog : LaurentExponent →+ KaehlerDifferential GenericField LaurentRing where
  toFun m := (AddMonoidAlgebra.single (-m) 1 : LaurentRing) •
    KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1)
  map_zero' := by
    simp only [neg_zero, ← AddMonoidAlgebra.one_def, Derivation.map_one_eq_zero]
    exact smul_zero (A := KaehlerDifferential GenericField LaurentRing) (1 : LaurentRing)
  map_add' m n := by
    change (AddMonoidAlgebra.single (-(m + n)) 1 : LaurentRing) •
      KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single (m + n) 1) = _
    have h : (AddMonoidAlgebra.single (m + n) 1 : LaurentRing) =
        AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single n 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [h, Derivation.leibniz]
    rw [smul_add (AddMonoidAlgebra.single (-(m + n)) 1 : LaurentRing)
      ((AddMonoidAlgebra.single m 1 : LaurentRing) •
        KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single n 1))
      ((AddMonoidAlgebra.single n 1 : LaurentRing) •
        KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1))]
    simp only [smul_smul (M := LaurentRing)
      (α := KaehlerDifferential GenericField LaurentRing),
      AddMonoidAlgebra.single_mul_single, one_mul]
    have hm : -(m + n) + m = -n := by abel
    have hn : -(m + n) + n = -m := by abel
    rw [hm, hn, add_comm]

theorem monomialDlog_eq_sum (m : LaurentExponent) :
    monomialDlog m = ∑ i : Fin 5, m i • monomialDlog (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' m]
  simp only [map_sum, map_zsmul]

/-- The differentials in the prescribed order. -/
def coordinateDifferential (i : Fin 5) : KaehlerDifferential GenericField LaurentRing :=
  KaehlerDifferential.D GenericField LaurentRing
    (AddMonoidAlgebra.single (Pi.single i 1) 1)

theorem partial_coordinateDifferential (i j : Fin 5) :
    (partialDerivation i).liftKaehlerDifferential (coordinateDifferential j) =
      if i = j then 1 else 0 := by
  rw [coordinateDifferential, Derivation.liftKaehlerDifferential_comp_D]
  change partialLinear i (AddMonoidAlgebra.single (Pi.single j 1) 1) = _
  rw [partialLinear_single]
  by_cases h : i = j
  · subst j
    simp [← AddMonoidAlgebra.one_def]
  · simp [h]

theorem monomialDlog_mem_coordinate_span (m : LaurentExponent) :
    monomialDlog m ∈ Submodule.span LaurentRing (Set.range coordinateDifferential) := by
  rw [monomialDlog_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact (Submodule.span LaurentRing (Set.range coordinateDifferential)).toAddSubgroup.zsmul_mem
    (Submodule.smul_mem _ (AddMonoidAlgebra.single (-(Pi.single i 1)) 1 : LaurentRing)
      (Submodule.subset_span ⟨i, rfl⟩)) (m i)

theorem monomialDifferential_mem_coordinate_span (m : LaurentExponent) :
    KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1) ∈
      Submodule.span LaurentRing (Set.range coordinateDifferential) := by
  have h : (AddMonoidAlgebra.single m 1 : LaurentRing) • monomialDlog m =
      KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1) := by
    change (AddMonoidAlgebra.single m 1 : LaurentRing) •
      (AddMonoidAlgebra.single (-m) 1 : LaurentRing) •
        KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1) = _
    rw [smul_smul (M := LaurentRing) (α := KaehlerDifferential GenericField LaurentRing),
      AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    exact one_smul LaurentRing _
  rw [← h]
  exact Submodule.smul_mem _ _ (monomialDlog_mem_coordinate_span m)

theorem coordinateDifferential_span :
    Submodule.span LaurentRing (Set.range coordinateDifferential) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation GenericField LaurentRing, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  induction f using AddMonoidAlgebra.induction_on with
  | of m => exact monomialDifferential_mem_coordinate_span m
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | smul r f hf =>
    rw [Derivation.map_smul]
    exact ((Submodule.span LaurentRing (Set.range coordinateDifferential)).restrictScalars
      GenericField).smul_mem r hf

/-- The ordered Laurent Kähler basis `du₁, …, du₅`. -/
def laurentDifferentialBasis :
    Module.Basis (Fin 5) LaurentRing (KaehlerDifferential GenericField LaurentRing) :=
  Module.Basis.mk
    (LinearIndependent.of_pairwise_dual_eq_zero_one coordinateDifferential
      (fun i ↦ (partialDerivation i).liftKaehlerDifferential)
      (fun i j h ↦ by simp only [partial_coordinateDifferential, h, reduceIte])
      (fun i ↦ by simp only [partial_coordinateDifferential, ↓reduceIte]))
    (by rw [coordinateDifferential_span])

@[simp]
theorem laurentDifferentialBasis_apply (i : Fin 5) :
    laurentDifferentialBasis i = coordinateDifferential i :=
  Module.Basis.mk_apply _ _ i

theorem laurentDifferentialBasis_coord (i : Fin 5) :
    laurentDifferentialBasis.coord i = (partialDerivation i).liftKaehlerDifferential := by
  apply laurentDifferentialBasis.ext
  intro j
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, laurentDifferentialBasis_apply,
    partial_coordinateDifferential]
  simp [Finsupp.single_apply, eq_comm]

theorem laurentDifferential_eq_sum (f : LaurentRing) :
    KaehlerDifferential.D GenericField LaurentRing f =
      ∑ i : Fin 5, partialLinear i f • coordinateDifferential i := by
  symm
  simpa only [← Module.Basis.coord_apply, laurentDifferentialBasis_coord,
    laurentDifferentialBasis_apply, Derivation.liftKaehlerDifferential_comp_D, partialDerivation,
    Derivation.mk_coe]
    using laurentDifferentialBasis.sum_repr (KaehlerDifferential.D GenericField LaurentRing f)

/-- The ordered Laurent volume form. -/
def laurentVolume : deRhamModule GenericField LaurentRing 5 :=
  exteriorPower.ιMulti LaurentRing 5 coordinateDifferential

theorem volumeCoefficient_laurentVolume : volumeCoefficient laurentVolume = 1 := by
  rw [volumeCoefficient, laurentVolume, exteriorPower.pairingDual_ιMulti_ιMulti]
  have h : Matrix.of (fun i j : Fin 5 ↦
      (partialDerivation j).liftKaehlerDifferential (coordinateDifferential i)) = 1 := by
    ext i j
    simp [partial_coordinateDifferential, Matrix.one_apply, eq_comm]
  rw [h, Matrix.det_one]

/-- The normalized residue form in Laurent coordinates. -/
def normalizedLaurentForm : deRhamModule GenericField LaurentRing 5 :=
  (AddMonoidAlgebra.single residueExponent 1 : LaurentRing) • laurentVolume

theorem normalizedLaurentForm_residue :
    laurentResidue (K := GenericField)
      (volumeCoefficient normalizedLaurentForm).coeff = 1 := by
  rw [normalizedLaurentForm, map_smul, volumeCoefficient_laurentVolume, smul_eq_mul, mul_one]
  simp

/-- Wedges of the ordered coordinate differentials, in any degree. -/
def coordinateWedge (p : ℕ) (v : Fin p → Fin 5) : deRhamModule GenericField LaurentRing p :=
  exteriorPower.ιMulti LaurentRing p (coordinateDifferential ∘ v)

theorem coordinateWedge_closed (p : ℕ) (v : Fin p → Fin 5) :
    deRhamTotalDiff GenericField LaurentRing (coordinateWedge p v).val = 0 := by
  change deRhamTotalDiff GenericField LaurentRing
    (ExteriorAlgebra.ιMulti LaurentRing p (coordinateDifferential ∘ v)) = 0
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
    rw [show (1 : DeRhamAlg GenericField LaurentRing) = algebraMap LaurentRing _ 1 by simp,
      deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  | succ p ih =>
    have h : ExteriorAlgebra.ιMulti LaurentRing (p + 1) (coordinateDifferential ∘ v) =
        ExteriorAlgebra.ι LaurentRing (coordinateDifferential (v 0)) *
          ExteriorAlgebra.ιMulti LaurentRing p (coordinateDifferential ∘ (fun i ↦ v i.succ)) := by
      simp [ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail]
    rw [h, deRhamTotalDiff_mul, ih]
    change deRhamTotalDiff GenericField LaurentRing
      (ExteriorAlgebra.ι LaurentRing (KaehlerDifferential.D GenericField LaurentRing _)) * _ + _ * 0 = 0
    rw [deRhamTotalDiff_ι_D, zero_mul, mul_zero, add_zero]

theorem diff_smul_coordinateWedge_four (a : LaurentRing) (v : Fin 4 → Fin 5) :
    deRhamDiff GenericField LaurentRing 4 (a • coordinateWedge 4 v) =
      ∑ i : Fin 5, partialLinear i a • coordinateWedge 5 (Fin.cons i v) := by
  apply Subtype.ext
  change deRhamTotalDiff GenericField LaurentRing (a • (coordinateWedge 4 v).val) = _
  rw [Algebra.smul_def a (coordinateWedge 4 v).val,
    deRhamTotalDiff_mul, coordinateWedge_closed, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, laurentDifferential_eq_sum, map_sum, Finset.sum_mul,
    Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (partialLinear i a • ExteriorAlgebra.ι LaurentRing (coordinateDifferential i)) *
    (coordinateWedge 4 v).val = partialLinear i a • (coordinateWedge 5 (Fin.cons i v)).val
  rw [Algebra.smul_def (partialLinear i a) (ExteriorAlgebra.ι LaurentRing (coordinateDifferential i)),
    Algebra.smul_def (partialLinear i a) (coordinateWedge 5 (Fin.cons i v)).val, mul_assoc]
  rfl

/-- A coordinate wedge has a constant determinant coefficient. -/
def coordinateDeterminant (v : Fin 5 → Fin 5) : GenericField :=
  (Matrix.of fun i j : Fin 5 ↦ if j = v i then (1 : GenericField) else 0).det

theorem volumeCoefficient_coordinateWedge (v : Fin 5 → Fin 5) :
    volumeCoefficient (coordinateWedge 5 v) =
      algebraMap GenericField LaurentRing (coordinateDeterminant v) := by
  rw [volumeCoefficient, coordinateWedge, exteriorPower.pairingDual_ιMulti_ιMulti,
    coordinateDeterminant, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  by_cases h : j = v i <;> simp [partial_coordinateDifferential, Matrix.map_apply, h]
  rfl

theorem laurentResidue_partialLinear (i : Fin 5) (f : LaurentRing) :
    laurentResidue (K := GenericField) (partialLinear i f).coeff = 0 :=
  laurentResidue_partial i f.coeff

theorem laurentResidue_partialLinear_mul_constant (i : Fin 5) (f : LaurentRing)
    (c : GenericField) :
    laurentResidue (K := GenericField)
      (partialLinear i f * algebraMap GenericField LaurentRing c).coeff = 0 := by
  rw [mul_comm, ← Algebra.smul_def]
  change laurentResidue (K := GenericField) (c • (partialLinear i f).coeff) = 0
  rw [map_smul, laurentResidue_partialLinear, smul_zero]

/-- Coefficient residue of an actual Laurent Kähler volume form. -/
def laurentFormResidue : deRhamModule GenericField LaurentRing 5 →ₗ[GenericField] GenericField :=
  (laurentResidue (K := GenericField)).comp
    ((AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
      (volumeCoefficient.restrictScalars GenericField))

theorem laurentFormResidue_diff_coordinateWedge (a : LaurentRing) (v : Fin 4 → Fin 5) :
    laurentFormResidue (deRhamDiff GenericField LaurentRing 4 (a • coordinateWedge 4 v)) = 0 := by
  rw [diff_smul_coordinateWedge_four, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change laurentResidue (K := GenericField)
    (volumeCoefficient (partialLinear i a • coordinateWedge 5 (Fin.cons i v))).coeff = 0
  rw [map_smul, volumeCoefficient_coordinateWedge, smul_eq_mul]
  exact laurentResidue_partialLinear_mul_constant i a _

theorem laurentFormResidue_diff (eta : deRhamModule GenericField LaurentRing 4) :
    laurentFormResidue (deRhamDiff GenericField LaurentRing 4 eta) = 0 := by
  rw [← (laurentDifferentialBasis.exteriorPower 4).sum_repr eta, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  have h : laurentDifferentialBasis.exteriorPower 4 s =
      coordinateWedge 4 (Set.powersetCard.ofFinEmbEquiv.symm s) := by
    rw [exteriorPower.basis_apply]
    simp [exteriorPower.ιMulti_family, coordinateWedge, Function.comp_def]
  rw [h]
  exact laurentFormResidue_diff_coordinateWedge _ _

/-- The actual geometric expansion kills exact top forms. -/
theorem stdExpansion_exact_zero
    (eta : deRhamSec sP5 (stdCover.inter stdFullIndex) 4) :
    laurentResidue (K := GenericField)
      (stdExpansion (deRhamDiff GenericField _ 4 eta)) = 0 := by
  change laurentFormResidue
    (deRhamMap (intersectionToLaurent stdFullIndex) 5 (deRhamDiff GenericField _ 4 eta)) = 0
  rw [deRhamMap_diff]
  exact laurentFormResidue_diff _

end QcrGysinBTStdData
