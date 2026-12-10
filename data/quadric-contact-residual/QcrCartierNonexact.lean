import Proposal.QcrTraceFormInstance
import Proposal.QcrCartierLift
import Proposal.QcrFermatCartier
import HodgeComputer.Constructions.CechDeRham.CartierTrace
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Cartier obstructions for the concrete trace forms

The matrix convention is columnwise, as in `QcrCartierLift.HasCartierMatrix`.
An invertible matrix rules out simultaneous exactness when a twisted trace form
is nonzero. Non-exactness of a specified member additionally uses equality of
the dimensions of the spaces of relations, as in `CartierTrace`.

Exact primitives descend from complex to rational coefficients and specialize
outside finitely many primes. The characteristic-zero conclusions remain
conditional on `HasCartierReductions`, in addition to seed nonvanishing.
The geometric curve-trace comparison remains an explicit obligation.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierNonexact

open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrPfaffianSeed QcrTraceForm QcrTraceFormInstance
open scoped BigOperators

section GenericMatrixInput

open QcrCartierLift QcrEtaleCharts QcrMonomials

/-- The canonical proof that two is a unit in the localized coefficient ring. -/
theorem localizedTwo_isUnit {p q : ℕ} (hq : p = 6 * q + 1) :
    IsUnit (2 : Rloc (ZMod p)) := by
  simpa only [map_ofNat] using
    (QcrFermatCartier.two_isUnit hq).map (algebraMap (ZMod p) (Rloc (ZMod p)))

/-- The ambient matrix input, with all arguments of `HasCartierMatrix`
and the characteristic instance supplied explicitly. -/
def GenericInvertibleCartierMatrix : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] (hq : p = 6 * q + 1),
    letI := charP_Rloc p (QcrFermatWilson.six_isUnit hq)
    ∃ C : Matrix (Fin 33) (Fin 33) (Rloc (ZMod p)),
      HasCartierMatrix p (localizedF (ZMod p)) localizedF_homogeneous
        localizedF_smooth tauPolynomial_localizedF (localizedTwo_isUnit hq) C ∧ C.det ≠ 0

/-- The universal smooth-frame denominator stays nonzero in every allowed
characteristic, as witnessed by its Fermat specialization. -/
theorem smoothFrameFactorModP_ne_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) : universalSmoothFrameFactor (ZMod p) ≠ 0 := by
  intro hz
  have he := congrArg (MvPolynomial.eval (fermatPoint (ZMod p))) hz
  rw [universalSmoothFrameFactor_fermat, map_zero] at he
  exact ((QcrFermatWilson.six_isUnit hq).pow _ |>.mul
    ((QcrFermatWilson.six_isUnit hq).pow 4)).ne_zero he

/-- The localized coefficient ring embeds in the actual forty-parameter
function field used by the reduced trace forms. -/
def localizedToGenericModP {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1) :
    Rloc (ZMod p) →+* GenericFieldModP p :=
  IsLocalization.Away.lift (universalSmoothFrameFactor (ZMod p))
    (g := algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p))
    (isUnit_iff_ne_zero.mpr fun hz ↦ smoothFrameFactorModP_ne_zero hq
      (IsFractionRing.injective (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)
        (hz.trans (map_zero _).symm)))

theorem localizedToGenericModP_algebraMap {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (f : MvPolynomial (Fin 40) (ZMod p)) :
    localizedToGenericModP hq (algebraMap _ (Rloc (ZMod p)) f) =
      algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p) f :=
  IsLocalization.Away.lift_eq _ _ f

theorem localizedToGenericModP_injective {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) : Function.Injective (localizedToGenericModP hq) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (Rloc (ZMod p)) (M := Submonoid.powers (universalSmoothFrameFactor (ZMod p)))
    (localizedToGenericModP hq)
  intro f hf
  rw [localizedToGenericModP_algebraMap] at hf
  have hz := IsFractionRing.injective (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)
    (hf.trans (map_zero _).symm)
  rw [hz, map_zero]

/-- Base changing the localized hypersurface gives the same universal
polynomial over the actual generic parameter field. -/
theorem localizedToGenericModP_localizedF {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) :
    MvPolynomial.map (localizedToGenericModP hq) (localizedF (ZMod p)) =
      MvPolynomial.map (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p))
        (universalF (ZMod p)) := by
  rw [localizedF, MvPolynomial.map_map]
  have he : (localizedToGenericModP hq).comp (algebraMap _ (Rloc (ZMod p))) =
      algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p) :=
    RingHom.ext (localizedToGenericModP_algebraMap hq)
  rw [he]

/-- The upstream ambient matrix hypothesis supplies an invertible matrix
over the actual generic parameter field. No additional bad primes are needed
for this scalar extension. Identifying the curve trace is a separate step. -/
theorem GenericInvertibleCartierMatrix.exists_field
    (h : GenericInvertibleCartierMatrix) (p q : ℕ) [Fact p.Prime]
    (hq : p = 6 * q + 1) :
    let F := MvPolynomial.map (localizedToGenericModP hq) (localizedF (ZMod p))
    let hF := localizedF_homogeneous.map (localizedToGenericModP hq)
    ∃ (hs : SmoothWitness F) (hτ : tauPolynomial (GenericFieldModP p) F = F)
      (h2 : IsUnit (2 : GenericFieldModP p))
      (C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p)),
      HasCartierMatrix p F hF hs hτ h2 C ∧ IsUnit C.det := by
  let := charP_Rloc p (QcrFermatWilson.six_isUnit hq)
  obtain ⟨C, hC, hdet⟩ := h p q hq
  let φ := localizedToGenericModP hq
  have hτ : tauPolynomial (GenericFieldModP p)
      (MvPolynomial.map φ (localizedF (ZMod p))) =
      MvPolynomial.map φ (localizedF (ZMod p)) := by
    rw [tauPolynomial_map, tauPolynomial_localizedF]
  have h2 : IsUnit (2 : GenericFieldModP p) := by
    simpa only [map_ofNat] using (localizedTwo_isUnit hq).map φ
  refine ⟨smoothWitness_map φ localizedF_smooth, hτ, h2, C.map φ,
    hC.baseChange φ _ rfl _ _ _ _, ?_⟩
  change IsUnit (φ.mapMatrix C).det
  rw [← φ.map_det]
  exact isUnit_iff_ne_zero.mpr fun hz ↦ hdet
    (localizedToGenericModP_injective hq (hz.trans (map_zero φ).symm))

end GenericMatrixInput

section CoefficientDescent

open scoped TensorProduct

/-- One polynomial denominator clears any finite family in a fraction field. -/
theorem exists_common_polynomial_denominator {R L ι : Type*}
    [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L] [Finite ι]
    (f : ι → L) :
    ∃ D : R, D ≠ 0 ∧ ∃ num : ι → R,
      ∀ i, algebraMap R L (num i) = algebraMap R L D * f i := by
  obtain ⟨D, hD⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) f
  choose num hnum using hD
  exact ⟨D, nonZeroDivisors.ne_zero D.property, num,
    fun i ↦ by simpa only [Algebra.smul_def] using hnum i⟩

/-- A finite family of complex polynomials has a finite-type rational
coefficient algebra in which a chosen denominator has a unit coefficient. -/
theorem exists_finite_coefficient_model {ι σ : Type} [Fintype ι]
    (f : ι → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ) (hD : D ≠ 0) :
    ∃ A : Subalgebra ℚ ℂ, Algebra.FiniteType ℚ A ∧
      ∃ (fA : ι → MvPolynomial σ A) (DA : MvPolynomial σ A) (s : σ →₀ ℕ),
        (∀ i, MvPolynomial.map A.val.toRingHom (fA i) = f i) ∧
        MvPolynomial.map A.val.toRingHom DA = D ∧ IsUnit (DA.coeff s) := by
  classical
  obtain ⟨s, hs⟩ := MvPolynomial.exists_coeff_ne_zero hD
  let S := insert (D.coeff s)⁻¹ (D.coeffs ∪ Finset.univ.biUnion (fun i ↦ (f i).coeffs))
  let A := Algebra.adjoin ℚ (S : Set ℂ)
  have hDA : D ∈ Set.range (MvPolynomial.map A.val.toRingHom) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    refine ⟨⟨c, Algebra.subset_adjoin ?_⟩, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)
  have hfA (i : ι) : f i ∈ Set.range (MvPolynomial.map A.val.toRingHom) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    refine ⟨⟨c, Algebra.subset_adjoin ?_⟩, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩))
  obtain ⟨DA, hDA⟩ := hDA
  choose fA hfA using hfA
  refine ⟨A, Algebra.FiniteType.adjoin_of_finite S.finite_toSet, fA, DA, s, hfA, hDA, ?_⟩
  have hc : (DA.coeff s : ℂ) = D.coeff s := by
    change A.val.toRingHom (DA.coeff s) = D.coeff s
    simpa only [MvPolynomial.coeff_map] using
      congrArg (fun P : MvPolynomial σ ℂ ↦ P.coeff s) hDA
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(D.coeff s)⁻¹, Algebra.subset_adjoin (Finset.mem_insert_self _ _)⟩, ?_⟩
  apply Subtype.ext
  change (DA.coeff s : ℂ) * (D.coeff s)⁻¹ = 1
  rw [hc, mul_inv_cancel₀ hs]

/-- Zariski's lemma provides a finite residue extension for the coefficient
algebra. Any unit coefficient remains nonzero in this residue field. -/
theorem exists_finite_coefficient_residue (A : Subalgebra ℚ ℂ)
    [Algebra.FiniteType ℚ A] :
    ∃ m : Ideal A, m.IsMaximal ∧ Module.Finite ℚ (A ⧸ m) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  exact ⟨m, hm, finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)⟩

/-- Protecting one unit coefficient suffices to protect a polynomial under
every specialization to a nontrivial ring. -/
theorem map_polynomial_ne_zero_of_unit_coeff {A E σ : Type*}
    [CommRing A] [CommRing E] [Nontrivial E]
    (φ : A →+* E) (D : MvPolynomial σ A) (s : σ →₀ ℕ) (hs : IsUnit (D.coeff s)) :
    MvPolynomial.map φ D ≠ 0 := by
  intro hz
  apply (hs.map φ).ne_zero
  simpa [MvPolynomial.coeff_map] using
    congrArg (fun P : MvPolynomial σ E ↦ P.coeff s) hz

variable {k E L : Type*} [Field k] [Field E] [Algebra k E]
variable [Field L] [Algebra k L]

/-- Extending the constants in a purely transcendental function field gives a
domain: it is a localization of the polynomial ring over the new constants. -/
theorem tensorRationalFunctions_isDomain {σ : Type*}
    [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    [IsFractionRing (MvPolynomial σ k) L] : IsDomain (E ⊗[k] L) := by
  let A := MvPolynomial σ k
  let : Algebra (E ⊗[k] A) (E ⊗[k] L) :=
    (Algebra.TensorProduct.map (AlgHom.id k E) (IsScalarTower.toAlgHom k A L)).toAlgebra
  have : IsScalarTower E (E ⊗[k] A) (E ⊗[k] L) :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := E ⊗[k] A) (A := E ⊗[k] L)
      (by intro e; simp [RingHom.algebraMap_toAlgebra])
  have := IsLocalization.tensorProduct_tensorProduct_right k E (nonZeroDivisors A) L
    (by
      apply RingHom.ext
      intro x
      change Algebra.TensorProduct.map (AlgHom.id k E) (IsScalarTower.toAlgHom k A L)
        (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] algebraMap A L x
      simp)
  have : IsDomain (E ⊗[k] A) :=
    (MvPolynomial.algebraTensorAlgEquiv k E).injective.isDomain
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (E ⊗[k] L)
    (M := (nonZeroDivisors A).map (Algebra.TensorProduct.includeRight (R := k) (A := E)))
  exact map_le_nonZeroDivisors_of_injective
    (Algebra.TensorProduct.includeRight (R := k) (A := E) (B := A))
    (Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective) le_rfl

/-- A finite extension of constants makes the preceding domain finite over the
original function field, so every nonzero specialized denominator is invertible. -/
theorem tensorRationalFunctions_isField {σ : Type*} [Module.Finite k E]
    [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    [IsFractionRing (MvPolynomial σ k) L] : IsField (E ⊗[k] L) := by
  have := tensorRationalFunctions_isDomain (k := k) (E := E) (L := L) (σ := σ)
  have : IsDomain (L ⊗[k] E) := (Algebra.TensorProduct.comm k L E).injective.isDomain
  exact (Algebra.TensorProduct.comm k E L).toMulEquiv.isField
    (isField_of_isIntegral_of_isField' (R := L) (S := L ⊗[k] E) (Field.toIsField L))

/-- A polynomial over the specialized constants, viewed in the tensor product
with the original function field. -/
def polynomialToTensor {σ : Type*} [Algebra (MvPolynomial σ k) L]
    [IsScalarTower k (MvPolynomial σ k) L] : MvPolynomial σ E →ₐ[E] E ⊗[k] L :=
  (Algebra.TensorProduct.map (AlgHom.id E E)
    (IsScalarTower.toAlgHom k (MvPolynomial σ k) L)).comp
      (MvPolynomial.algebraTensorAlgEquiv (σ := σ) k E).symm.toAlgHom

/-- No polynomial denominator is lost when passed to the tensor product. -/
theorem polynomialToTensor_injective {σ : Type*} [Algebra (MvPolynomial σ k) L]
    [IsScalarTower k (MvPolynomial σ k) L] [IsFractionRing (MvPolynomial σ k) L] :
    Function.Injective (polynomialToTensor (k := k) (E := E) (L := L) (σ := σ)) :=
  (Module.Flat.lTensor_preserves_injective_linearMap (M := E)
    (IsScalarTower.toAlgHom k (MvPolynomial σ k) L).toLinearMap
    (IsFractionRing.injective (MvPolynomial σ k) L)).comp
      (MvPolynomial.algebraTensorAlgEquiv (σ := σ) k E).symm.injective

/-- In a finite extension of constants, the polynomial embedding sends every
nonzero denominator to a unit. -/
theorem polynomialToTensor_isUnit {σ : Type*} [Module.Finite k E]
    [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    [IsFractionRing (MvPolynomial σ k) L] (D : MvPolynomial σ E) (hD : D ≠ 0) :
    IsUnit (polynomialToTensor (k := k) (L := L) D) := by
  let := (tensorRationalFunctions_isField (k := k) (E := E) (L := L) (σ := σ)).toField
  exact isUnit_iff_ne_zero.mpr fun hz ↦ hD
    (polynomialToTensor_injective (k := k) (E := E) (L := L)
      (hz.trans (map_zero _).symm))

/-- Extend a rational coordinate derivation, acting only on the function-field factor. -/
def tensorCoordinateDerivation (D : Derivation k L L) :
    Derivation E (E ⊗[k] L) (E ⊗[k] L) := by
  refine Derivation.mk' (D.toLinearMap.baseChange E) ?_
  intro x y
  induction x using TensorProduct.inductionOn with
  | tmul e l =>
    induction y using TensorProduct.inductionOn with
    | tmul f m => simp [Derivation.leibniz, mul_comm, TensorProduct.tmul_add]
    | add y z hy hz =>
      simp only [mul_add, map_add, hy, hz, smul_add, add_smul, add_add_add_comm]
  | add x z hx hz =>
    simp only [add_mul, map_add, hx, hz, smul_add, add_smul, add_add_add_comm]

@[simp]
theorem tensorCoordinateDerivation_tmul (D : Derivation k L L) (e : E) (l : L) :
    tensorCoordinateDerivation (E := E) D (e ⊗ₜ[k] l) = e ⊗ₜ[k] D l := rfl

/-- A linear functional on the constant field, applied to the first tensor factor. -/
def tensorCoefficientRetraction (ell : E →ₗ[k] k) : E ⊗[k] L →ₗ[k] L :=
  (TensorProduct.lid k L).toLinearMap.comp (TensorProduct.map ell LinearMap.id)

@[simp]
theorem tensorCoefficientRetraction_tmul (ell : E →ₗ[k] k) (e : E) (l : L) :
    tensorCoefficientRetraction ell (e ⊗ₜ[k] l) = ell e • l := rfl

/-- Coefficient projection commutes with every linear operator on the rational
function factor, in particular with each rational coordinate derivation. -/
theorem tensorCoefficientRetraction_commutes (ell : E →ₗ[k] k) (D : L →ₗ[k] L)
    (x : E ⊗[k] L) :
    tensorCoefficientRetraction ell (TensorProduct.map LinearMap.id D x) =
      D (tensorCoefficientRetraction ell x) := by
  induction x using TensorProduct.inductionOn with
  | tmul e l => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The elementary tensor descent step for the two-coordinate primitive equation.
Finite dimensionality is only needed earlier to put the fractions in this tensor product. -/
theorem tensor_primitive_descends (D₁ D₂ : L →ₗ[k] L) (r : L)
    (g₁ g₂ : E ⊗[k] L)
    (h : TensorProduct.map LinearMap.id D₁ g₂ - TensorProduct.map LinearMap.id D₂ g₁ =
      (1 : E) ⊗ₜ[k] r) :
    ∃ h₁ h₂ : L, D₁ h₂ - D₂ h₁ = r := by
  obtain ⟨ell, hell⟩ := (Algebra.linearMap k E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k E).injective)
  have hell1 : ell 1 = 1 := by
    simpa using LinearMap.congr_fun hell 1
  refine ⟨tensorCoefficientRetraction ell g₁, tensorCoefficientRetraction ell g₂, ?_⟩
  simpa only [map_sub, tensorCoefficientRetraction_commutes,
    tensorCoefficientRetraction_tmul, hell1, one_smul] using
      congrArg (tensorCoefficientRetraction ell) h

end CoefficientDescent

section RationalFunctionCoordinates

open scoped TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Rational polynomials evaluated at the variables of the integral fraction field. -/
def rationalPolynomialToField :
    MvPolynomial (Fin 42) ℚ →ₐ[ℚ] RationalPfaffianField :=
  MvPolynomial.aeval (fun i ↦
    algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (MvPolynomial.X i))

local instance : Algebra (MvPolynomial (Fin 42) ℚ) RationalPfaffianField :=
  rationalPolynomialToField.toAlgebra

local instance : IsScalarTower ℚ (MvPolynomial (Fin 42) ℚ) RationalPfaffianField :=
  IsScalarTower.of_algebraMap_eq (R := ℚ) (S := MvPolynomial (Fin 42) ℚ)
    (A := RationalPfaffianField) (fun r ↦ (rationalPolynomialToField.commutes r).symm)

local instance : IsScalarTower (MvPolynomial (Fin 42) ℤ)
    (MvPolynomial (Fin 42) ℚ) RationalPfaffianField := by
  apply IsScalarTower.of_algebraMap_eq'
  ext i
  · simp
  · change algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (MvPolynomial.X i) =
      rationalPolynomialToField (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i))
    simp [rationalPolynomialToField]

/-- The existing integral fraction field is also the fraction field of rational polynomials. -/
theorem rationalPfaffianField_isFractionRing :
    IsFractionRing (MvPolynomial (Fin 42) ℚ) RationalPfaffianField :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    ((nonZeroDivisors ℤ).map (MvPolynomial.C (σ := Fin 42))) _ _

/-- The finite constant extension in coefficient descent is a field for the
actual `RationalPfaffianField`, not just an abstract rational function field. -/
theorem tensorRationalPfaffianField_isField {E : Type*} [Field E] [Algebra ℚ E]
    [Module.Finite ℚ E] : IsField (E ⊗[ℚ] RationalPfaffianField) := by
  have := rationalPfaffianField_isFractionRing
  exact tensorRationalFunctions_isField (k := ℚ) (E := E) (σ := Fin 42)

/-- Evaluate polynomials after a finite extension of the rational constants. -/
def rationalConstantExtensionPolynomial {E : Type*} [Field E] [Algebra ℚ E] :
    MvPolynomial (Fin 42) E →ₐ[E] E ⊗[ℚ] RationalPfaffianField :=
  polynomialToTensor

theorem rationalConstantExtensionPolynomial_injective {E : Type*}
    [Field E] [Algebra ℚ E] :
    Function.Injective (rationalConstantExtensionPolynomial (E := E)) := by
  have := rationalPfaffianField_isFractionRing
  exact polynomialToTensor_injective

@[simp]
theorem rationalConstantExtensionPolynomial_X {E : Type*} [Field E] [Algebra ℚ E]
    (i : Fin 42) :
    rationalConstantExtensionPolynomial (E := E) (MvPolynomial.X i) =
      (1 : E) ⊗ₜ[ℚ]
        algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (MvPolynomial.X i) := by
  simp [rationalConstantExtensionPolynomial, polynomialToTensor,
    MvPolynomial.algebraTensorAlgEquiv_symm_X, rationalPolynomialToField,
    RingHom.algebraMap_toAlgebra]

theorem rationalConstantExtensionPolynomial_map_int {E : Type*} [Field E] [Algebra ℚ E]
    (P : MvPolynomial (Fin 42) ℤ) :
    rationalConstantExtensionPolynomial (MvPolynomial.map (algebraMap ℤ E) P) =
      (1 : E) ⊗ₜ[ℚ] algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField P := by
  have he : (rationalConstantExtensionPolynomial (E := E)).toRingHom.comp
      (MvPolynomial.map (algebraMap ℤ E)) =
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := E)).toRingHom.comp
          (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField) := by
    ext i
    · simp
    · simp
  exact RingHom.congr_fun he P

end RationalFunctionCoordinates

section ClearedPolynomialDifferentiation

variable {R S : Type*} [CommRing R] [Field S] [Algebra R S]
variable [Algebra (MvPolynomial (Fin 42) R) S]
variable [IsScalarTower R (MvPolynomial (Fin 42) R) S]

/-- Polynomial differentiation with the numerators of the coordinate vector field. -/
def weightedPolynomialDerivative (w : Fin 42 → MvPolynomial (Fin 42) R)
    (P : MvPolynomial (Fin 42) R) : MvPolynomial (Fin 42) R :=
  ∑ i, w i * MvPolynomial.pderiv i P

theorem weightedPolynomialDerivative_map {T : Type*} [CommRing T] (φ : R →+* T)
    (w : Fin 42 → MvPolynomial (Fin 42) R) (P : MvPolynomial (Fin 42) R) :
    MvPolynomial.map φ (weightedPolynomialDerivative w P) =
      weightedPolynomialDerivative (fun i ↦ MvPolynomial.map φ (w i))
        (MvPolynomial.map φ P) := by
  simp only [weightedPolynomialDerivative, map_sum, map_mul, MvPolynomial.pderiv_map]

/-- Clearing the coordinate-vector denominator makes differentiation polynomial. -/
theorem weightedPolynomialDerivative_eq (δ : Derivation R S S)
    (J : S) (w : Fin 42 → MvPolynomial (Fin 42) R)
    (hw : ∀ i, J * δ (algebraMap (MvPolynomial (Fin 42) R) S (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin 42) R) S (w i)) (P : MvPolynomial (Fin 42) R) :
    J * δ (algebraMap (MvPolynomial (Fin 42) R) S P) =
      algebraMap (MvPolynomial (Fin 42) R) S (weightedPolynomialDerivative w P) := by
  have hd := polynomialDerivation_formula (δ.compAlgebraMap (MvPolynomial (Fin 42) R)) P
  change δ (algebraMap (MvPolynomial (Fin 42) R) S P) = _ at hd
  rw [hd, Finset.mul_sum]
  simp only [weightedPolynomialDerivative, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  change J * (algebraMap (MvPolynomial (Fin 42) R) S (MvPolynomial.pderiv i P) *
    δ (algebraMap (MvPolynomial (Fin 42) R) S (MvPolynomial.X i))) = _
  rw [mul_left_comm, hw, mul_comm]

/-- The numerator of the derivative of a polynomial fraction. -/
def weightedFractionNumerator (w : Fin 42 → MvPolynomial (Fin 42) R)
    (D P : MvPolynomial (Fin 42) R) : MvPolynomial (Fin 42) R :=
  D * weightedPolynomialDerivative w P - P * weightedPolynomialDerivative w D

theorem weightedFractionNumerator_map {T : Type*} [CommRing T] (φ : R →+* T)
    (w : Fin 42 → MvPolynomial (Fin 42) R) (D P : MvPolynomial (Fin 42) R) :
    MvPolynomial.map φ (weightedFractionNumerator w D P) =
      weightedFractionNumerator (fun i ↦ MvPolynomial.map φ (w i))
        (MvPolynomial.map φ D) (MvPolynomial.map φ P) := by
  simp only [weightedFractionNumerator, map_sub, map_mul, weightedPolynomialDerivative_map]

theorem weightedFractionNumerator_eq (δ : Derivation R S S)
    (J : S) (w : Fin 42 → MvPolynomial (Fin 42) R)
    (hw : ∀ i, J * δ (algebraMap (MvPolynomial (Fin 42) R) S (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin 42) R) S (w i))
    (D P : MvPolynomial (Fin 42) R)
    (hD : algebraMap (MvPolynomial (Fin 42) R) S D ≠ 0) :
    J * (algebraMap (MvPolynomial (Fin 42) R) S D) ^ 2 *
      δ (algebraMap (MvPolynomial (Fin 42) R) S P /
        algebraMap (MvPolynomial (Fin 42) R) S D) =
      algebraMap (MvPolynomial (Fin 42) R) S (weightedFractionNumerator w D P) := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, weightedFractionNumerator, map_sub, map_mul,
    ← weightedPolynomialDerivative_eq δ J w hw]
  field_simp

/-- A polynomial identity encoding a two-coordinate primitive equation. -/
def clearedPrimitivePolynomial (w₀ w₁ : Fin 42 → MvPolynomial (Fin 42) R)
    (D P Q T : MvPolynomial (Fin 42) R) : MvPolynomial (Fin 42) R :=
  weightedFractionNumerator w₀ D Q - weightedFractionNumerator w₁ D P - T * D ^ 2

theorem clearedPrimitivePolynomial_map {T : Type*} [CommRing T] (φ : R →+* T)
    (w₀ w₁ : Fin 42 → MvPolynomial (Fin 42) R) (D P Q N : MvPolynomial (Fin 42) R) :
    MvPolynomial.map φ (clearedPrimitivePolynomial w₀ w₁ D P Q N) =
      clearedPrimitivePolynomial (fun i ↦ MvPolynomial.map φ (w₀ i))
        (fun i ↦ MvPolynomial.map φ (w₁ i)) (MvPolynomial.map φ D)
        (MvPolynomial.map φ P) (MvPolynomial.map φ Q) (MvPolynomial.map φ N) := by
  simp only [clearedPrimitivePolynomial, map_sub, map_mul, map_pow,
    weightedFractionNumerator_map]

theorem clearedPrimitivePolynomial_eq_zero_iff (δ₀ δ₁ : Derivation R S S)
    (J : S) (hJ : J ≠ 0) (w₀ w₁ : Fin 42 → MvPolynomial (Fin 42) R)
    (hw₀ : ∀ i, J * δ₀ (algebraMap (MvPolynomial (Fin 42) R) S (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin 42) R) S (w₀ i))
    (hw₁ : ∀ i, J * δ₁ (algebraMap (MvPolynomial (Fin 42) R) S (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin 42) R) S (w₁ i))
    (D P Q T : MvPolynomial (Fin 42) R)
    (hD : algebraMap (MvPolynomial (Fin 42) R) S D ≠ 0) (r : S)
    (hr : J * r = algebraMap (MvPolynomial (Fin 42) R) S T) :
    algebraMap (MvPolynomial (Fin 42) R) S (clearedPrimitivePolynomial w₀ w₁ D P Q T) = 0 ↔
      δ₀ (algebraMap (MvPolynomial (Fin 42) R) S Q /
        algebraMap (MvPolynomial (Fin 42) R) S D) -
      δ₁ (algebraMap (MvPolynomial (Fin 42) R) S P /
        algebraMap (MvPolynomial (Fin 42) R) S D) = r := by
  have he : algebraMap (MvPolynomial (Fin 42) R) S
      (clearedPrimitivePolynomial w₀ w₁ D P Q T) =
      J * (algebraMap (MvPolynomial (Fin 42) R) S D) ^ 2 *
        (δ₀ (algebraMap (MvPolynomial (Fin 42) R) S Q /
          algebraMap (MvPolynomial (Fin 42) R) S D) -
        δ₁ (algebraMap (MvPolynomial (Fin 42) R) S P /
          algebraMap (MvPolynomial (Fin 42) R) S D) - r) := by
    simp only [clearedPrimitivePolynomial, map_sub, map_mul, map_pow,
      ← weightedFractionNumerator_eq δ₀ J w₀ hw₀ D Q hD,
      ← weightedFractionNumerator_eq δ₁ J w₁ hw₁ D P hD, ← hr]
    ring
  rw [he, mul_eq_zero, or_iff_right (mul_ne_zero hJ (pow_ne_zero 2 hD)), sub_eq_zero]

end ClearedPolynomialDifferentiation

section RationalTraceCoefficients

/-- The coefficient spread embeds in the integral rational function field. -/
def spreadTraceToRationalField (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0) :
    SpreadTraceRing Δ →+* RationalPfaffianField :=
  IsLocalization.Away.lift (jacDet40 ℤ * Δ)
    (g := algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField)
    (isUnit_iff_ne_zero.mpr fun hz ↦ mul_ne_zero jacDet40_int_ne_zero hΔ
      (IsFractionRing.injective (MvPolynomial (Fin 42) ℤ) RationalPfaffianField
        (hz.trans (map_zero _).symm)))

/-- The rational coefficient lift agrees with the frozen complex-field embedding. -/
theorem rationalToPfaffianField_comp_spread (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0) :
    rationalToPfaffianField.comp (spreadTraceToRationalField Δ hΔ) =
      spreadTraceToField Δ hΔ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ * Δ))
  apply RingHom.ext
  intro P
  change rationalToPfaffianField
    (spreadTraceToRationalField Δ hΔ (algebraMap _ (SpreadTraceRing Δ) P)) =
      spreadTraceToField Δ hΔ (algebraMap _ (SpreadTraceRing Δ) P)
  rw [spreadTraceToRationalField, IsLocalization.Away.lift_eq,
    rationalToPfaffianField_algebraMap, spreadTraceToField, IsLocalization.Away.lift_eq]
  rfl

/-- The rational target coefficient provided by any concrete spread model. -/
def rationalTraceCoeff (M : ConcreteSpreadModel) (a : Fin 33) : RationalPfaffianField :=
  spreadTraceToRationalField M.Δ M.Δ_ne_zero (M.integralCoeff a)

theorem rationalTraceCoeff_compat (M : ConcreteSpreadModel) (a : Fin 33) :
    rationalToPfaffianField (rationalTraceCoeff M a) = concreteTraceCoeff a := by
  change (rationalToPfaffianField.comp (spreadTraceToRationalField M.Δ M.Δ_ne_zero))
    (M.integralCoeff a) = _
  rw [rationalToPfaffianField_comp_spread, M.compat]

end RationalTraceCoefficients

section TwoCoordinateDifferential

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The relative derivation dual to one member of a two-element differential basis. -/
def basisCoordinateDerivation (b : Module.Basis (Fin 2) A (KaehlerDifferential R A))
    (j : Fin 2) : Derivation R A A :=
  (b.coord j).compDer (KaehlerDifferential.D R A)

/-- In a differential basis, the exterior derivative of a one-form is the
difference of its two cross derivatives. -/
theorem deRhamDiff_one_coordinates
    (b : Module.Basis (Fin 2) A (KaehlerDifferential R A)) (v : Fin 2 → A)
    (hb : ∀ j, b j = KaehlerDifferential.D R A (v j))
    (η : deRhamModule R A 1) :
    let f := fun j ↦ b.coord j (exteriorPower.oneEquiv A (KaehlerDifferential R A) η)
    deRhamDiff R A 1 η =
      (basisCoordinateDerivation b 0 (f 1) - basisCoordinateDerivation b 1 (f 0)) •
        exteriorPower.ιMulti A 2 b := by
  intro f
  have hη : η.val = f 0 • ExteriorAlgebra.ι A (b 0) + f 1 • ExteriorAlgebra.ι A (b 1) := by
    rw [← deRhamOneEquiv_coe R A η]
    simpa only [Fin.sum_univ_two, map_add, map_smul, f, Module.Basis.coord_apply] using
      (congrArg (ExteriorAlgebra.ι A)
        (b.sum_repr (exteriorPower.oneEquiv A (KaehlerDifferential R A) η))).symm
  have hD (x : A) : ExteriorAlgebra.ι A (KaehlerDifferential.D R A x) =
      basisCoordinateDerivation b 0 x • ExteriorAlgebra.ι A (b 0) +
        basisCoordinateDerivation b 1 x • ExteriorAlgebra.ι A (b 1) := by
    change ExteriorAlgebra.ι A (KaehlerDifferential.D R A x) =
      b.coord 0 (KaehlerDifferential.D R A x) • ExteriorAlgebra.ι A (b 0) +
        b.coord 1 (KaehlerDifferential.D R A x) • ExteriorAlgebra.ι A (b 1)
    simpa only [Fin.sum_univ_two, map_add, map_smul, Module.Basis.coord_apply] using
      (congrArg (ExteriorAlgebra.ι A) (b.sum_repr (KaehlerDifferential.D R A x))).symm
  have hdiff (x : A) (j : Fin 2) :
      deRhamTotalDiff R A (x • ExteriorAlgebra.ι A (b j)) =
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A x) * ExteriorAlgebra.ι A (b j) := by
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, hb,
      deRhamTotalDiff_ι_D, mul_zero, add_zero]
  apply Subtype.ext
  change deRhamTotalDiff R A η.val =
    (basisCoordinateDerivation b 0 (f 1) - basisCoordinateDerivation b 1 (f 0)) •
      (exteriorPower.ιMulti A 2 b).val
  rw [hη, map_add, hdiff, hdiff, hD, hD]
  simp only [add_mul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero,
    zero_add, add_zero, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (b 1) (b 0)),
    smul_neg, sub_smul, sub_eq_add_neg, add_comm]
  rfl

end TwoCoordinateDifferential

section CoordinateBaseChange

open QcrCartierLift

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra S B]

/-- Coordinate derivations commute with a compatible map carrying one differential basis
to the other. This applies equally to constant extension and reduction of the integral model. -/
theorem basisCoordinateDerivation_baseChange (ψ : R →+* S) (g : A →+* B)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (ψ r))
    (b : Module.Basis (Fin 2) A (KaehlerDifferential R A))
    (c : Module.Basis (Fin 2) B (KaehlerDifferential S B))
    (hb : ∀ j, kaehlerBaseChange ψ g hg (b j) = c j) (x : A) (j : Fin 2) :
    basisCoordinateDerivation c j (g x) = g (basisCoordinateDerivation b j x) := by
  have he := congrArg (kaehlerBaseChange ψ g hg)
    (b.sum_repr (KaehlerDifferential.D R A x))
  rw [kaehlerBaseChange_D] at he
  have hc := congrArg (c.coord j) he
  change c.coord j (KaehlerDifferential.D S B (g x)) =
    g (b.coord j (KaehlerDifferential.D R A x))
  simpa only [map_sum, kaehlerBaseChange_smul, hb, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using hc.symm

end CoordinateBaseChange

section RationalCoordinateDerivations

/-- The integral Jacobian open maps to the rational Pfaffian field. -/
def spreadUToRationalField : SpreadU ℤ →+* RationalPfaffianField :=
  IsLocalization.Away.lift (jacDet40 ℤ)
    (g := algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField)
    (isUnit_iff_ne_zero.mpr fun hz ↦ jacDet40_int_ne_zero
      (IsFractionRing.injective (MvPolynomial (Fin 42) ℤ) RationalPfaffianField
        (hz.trans (map_zero _).symm)))

@[simp]
theorem spreadUToRationalField_algebraMap (P : MvPolynomial (Fin 42) ℤ) :
    spreadUToRationalField (algebraMap _ (SpreadU ℤ) P) =
      algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField P :=
  IsLocalization.Away.lift_eq _ _ P

instance rationalSpreadAlgebra : Algebra (SpreadU ℤ) RationalPfaffianField :=
  spreadUToRationalField.toAlgebra

instance rationalParameterAlgebra :
    Algebra (MvPolynomial (Fin 40) ℤ) RationalPfaffianField :=
  (spreadUToRationalField.comp (algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ))).toAlgebra

instance rationalParameterSpreadTower :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) RationalPfaffianField :=
  IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin 40) ℤ) (S := SpreadU ℤ)
    (A := RationalPfaffianField) (fun _ ↦ rfl)

instance rationalPolynomialSpreadTower :
    IsScalarTower (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) RationalPfaffianField :=
  IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin 42) ℤ) (S := SpreadU ℤ)
    (A := RationalPfaffianField) (fun P ↦ (spreadUToRationalField_algebraMap P).symm)

instance rationalFractionSpread : IsFractionRing (SpreadU ℤ) RationalPfaffianField :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (jacDet40 ℤ)) _ _

instance rationalSpreadFormallyEtale :
    Algebra.FormallyEtale (SpreadU ℤ) RationalPfaffianField :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (SpreadU ℤ))

/-- The rational relative differentials retain the two integral free coordinates. -/
def rationalKaehlerBasis : Module.Basis (Fin 2) RationalPfaffianField
    (KaehlerDifferential (MvPolynomial (Fin 40) ℤ) RationalPfaffianField) :=
  ((spreadKaehlerBasis ℤ).baseChange RationalPfaffianField).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) RationalPfaffianField)

@[simp]
theorem rationalKaehlerBasis_apply (j : Fin 2) :
    rationalKaehlerBasis j = KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ)
      RationalPfaffianField (algebraMap (MvPolynomial (Fin 42) ℤ)
        RationalPfaffianField (MvPolynomial.X (Fin.natAdd 40 j))) := by
  simp [rationalKaehlerBasis, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 42) ℤ)
    (SpreadU ℤ) RationalPfaffianField]

/-- Rational coordinate derivations, with their scalar action explicitly extended to `ℚ`. -/
def rationalCoordinateDerivation (j : Fin 2) :
    Derivation ℚ RationalPfaffianField RationalPfaffianField :=
  { toLinearMap := AddMonoidHom.toRatLinearMap
      (basisCoordinateDerivation rationalKaehlerBasis j).toLinearMap.toAddMonoidHom
    map_one_eq_zero' := (basisCoordinateDerivation rationalKaehlerBasis j).map_one_eq_zero
    leibniz' := (basisCoordinateDerivation rationalKaehlerBasis j).leibniz }

end RationalCoordinateDerivations

section RationalCoordinateCompatibility

open QcrCartierLift

/-- The integral coefficient morphism commutes with change of constants. -/
theorem map_integerPhi (R : Type*) [CommRing R] (i : Fin 40) :
    MvPolynomial.map (Int.castRingHom R) (Phi ℤ i) = Phi R i := by
  have hseed (j : Fin 40) :
      MvPolynomial.map (Int.castRingHom R) (seedCoordinate ℤ j) = seedCoordinate R j := by
    simpa only [seedCoordinate, MvPolynomial.map_X] using
      (QcrPfaffianSeed.map_phiCoords (MvPolynomial.map (Int.castRingHom R))
        (MvPolynomial.X : Fin 42 → MvPolynomial (Fin 42) ℤ) j).symm
  simp only [Phi, map_orbitCoordinates, hseed]

/-- The integer parameter ring maps to the frozen complex generic field. -/
def integerParameterToGeneric : MvPolynomial (Fin 40) ℤ →+* GenericField :=
  (algebraMap ParamPoly GenericField).comp (MvPolynomial.map (Int.castRingHom ℂ))

theorem rationalParameter_compat (P : MvPolynomial (Fin 40) ℤ) :
    rationalToPfaffianField (algebraMap _ RationalPfaffianField P) =
      algebraMap GenericField PfaffianField (integerParameterToGeneric P) := by
  have h : rationalToPfaffianField.comp
      (algebraMap (MvPolynomial (Fin 40) ℤ) RationalPfaffianField) =
      (algebraMap GenericField PfaffianField).comp integerParameterToGeneric := by
    ext i
    · simp
    · change rationalToPfaffianField (spreadUToRationalField
        (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (PhiAlgHom ℤ (MvPolynomial.X i)))) =
        genericToPfaffian (algebraMap ParamPoly GenericField
          (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.X i)))
      rw [spreadUToRationalField_algebraMap, rationalToPfaffianField_algebraMap,
        genericToPfaffian_algebraMap, MvPolynomial.map_X]
      simp only [PhiAlgHom, MvPolynomial.aeval_X, map_integerPhi]
  exact RingHom.congr_fun h P

/-- The rational derivations are the restrictions of the concrete complex coordinate
derivations, on every rational function and not just on polynomial generators. -/
theorem rationalCoordinateDerivation_compat (j : Fin 2) (x : RationalPfaffianField) :
    basisCoordinateDerivation pfaffianKaehlerBasis j (rationalToPfaffianField x) =
      rationalToPfaffianField (rationalCoordinateDerivation j x) := by
  apply basisCoordinateDerivation_baseChange integerParameterToGeneric rationalToPfaffianField
    rationalParameter_compat rationalKaehlerBasis pfaffianKaehlerBasis
  intro i
  rw [rationalKaehlerBasis_apply, kaehlerBaseChange_D,
    rationalToPfaffianField_algebraMap, MvPolynomial.map_X, pfaffianKaehlerBasis_apply]

end RationalCoordinateCompatibility

section LocalizedCoordinateDerivations

open QcrCartierLift

variable (Δ : MvPolynomial (Fin 42) ℤ)

/-- Adding a primitive denominator to the integral Jacobian open. -/
def spreadUToTraceRing : SpreadU ℤ →+* SpreadTraceRing Δ :=
  IsLocalization.Away.awayToAwayRight (jacDet40 ℤ) Δ

@[simp]
theorem spreadUToTraceRing_algebraMap (P : MvPolynomial (Fin 42) ℤ) :
    spreadUToTraceRing Δ (algebraMap _ (SpreadU ℤ) P) =
      algebraMap _ (SpreadTraceRing Δ) P :=
  IsLocalization.Away.awayToAwayRight_eq _ _ P

instance traceRingSpreadAlgebra : Algebra (SpreadU ℤ) (SpreadTraceRing Δ) :=
  (spreadUToTraceRing Δ).toAlgebra

instance traceRingParameterAlgebra : Algebra (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ) :=
  ((spreadUToTraceRing Δ).comp (algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ))).toAlgebra

instance traceRingParameterTower :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ) :=
  IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin 40) ℤ) (S := SpreadU ℤ)
    (A := SpreadTraceRing Δ) (fun _ ↦ rfl)

instance traceRingPolynomialTower :
    IsScalarTower (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ) :=
  IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin 42) ℤ) (S := SpreadU ℤ)
    (A := SpreadTraceRing Δ) (fun P ↦ (spreadUToTraceRing_algebraMap Δ P).symm)

instance traceRingSpreadEtale : Algebra.FormallyEtale (SpreadU ℤ) (SpreadTraceRing Δ) := by
  have := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (jacDet40 ℤ * Δ))
    (Rₘ := SpreadTraceRing Δ)
  exact Algebra.FormallyEtale.of_restrictScalars (R := MvPolynomial (Fin 42) ℤ)

/-- The two free coordinate differentials remain a basis after adjoining denominators. -/
def traceRingKaehlerBasis : Module.Basis (Fin 2) (SpreadTraceRing Δ)
    (KaehlerDifferential (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ)) :=
  ((spreadKaehlerBasis ℤ).baseChange (SpreadTraceRing Δ)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ))

@[simp]
theorem traceRingKaehlerBasis_apply (j : Fin 2) :
    traceRingKaehlerBasis Δ j = KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ)
      (SpreadTraceRing Δ) (algebraMap (MvPolynomial (Fin 42) ℤ)
        (SpreadTraceRing Δ) (MvPolynomial.X (Fin.natAdd 40 j))) := by
  simp [traceRingKaehlerBasis, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 42) ℤ)
    (SpreadU ℤ) (SpreadTraceRing Δ)]

theorem spreadTraceToRationalField_comp_spreadU (hΔ : Δ ≠ 0) :
    (spreadTraceToRationalField Δ hΔ).comp (spreadUToTraceRing Δ) =
      spreadUToRationalField := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ))
  apply RingHom.ext
  intro P
  change spreadTraceToRationalField Δ hΔ
    (spreadUToTraceRing Δ (algebraMap _ (SpreadU ℤ) P)) =
      spreadUToRationalField (algebraMap _ (SpreadU ℤ) P)
  rw [spreadUToTraceRing_algebraMap, spreadUToRationalField_algebraMap,
    spreadTraceToRationalField, IsLocalization.Away.lift_eq]

theorem traceRingParameter_toRational (hΔ : Δ ≠ 0) (P : MvPolynomial (Fin 40) ℤ) :
    spreadTraceToRationalField Δ hΔ (algebraMap _ (SpreadTraceRing Δ) P) =
      algebraMap _ RationalPfaffianField P :=
  RingHom.congr_fun (spreadTraceToRationalField_comp_spreadU Δ hΔ)
    (algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) P)

/-- Rational differentiation is the image of differentiation in a common integral localization. -/
theorem traceRingCoordinateDerivation_toRational (hΔ : Δ ≠ 0) (j : Fin 2)
    (x : SpreadTraceRing Δ) :
    rationalCoordinateDerivation j (spreadTraceToRationalField Δ hΔ x) =
      spreadTraceToRationalField Δ hΔ (basisCoordinateDerivation (traceRingKaehlerBasis Δ) j x) := by
  apply basisCoordinateDerivation_baseChange (RingHom.id (MvPolynomial (Fin 40) ℤ))
    (spreadTraceToRationalField Δ hΔ) (traceRingParameter_toRational Δ hΔ)
    (traceRingKaehlerBasis Δ) rationalKaehlerBasis
  intro i
  rw [traceRingKaehlerBasis_apply, kaehlerBaseChange_D, rationalKaehlerBasis_apply,
    spreadTraceToRationalField, IsLocalization.Away.lift_eq]

end LocalizedCoordinateDerivations

section ReducedCoordinateDerivations

open QcrCartierLift

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

/-- Integer parameters specialized to the actual generic parameter field in characteristic `p`. -/
def integerParameterToGenericModP : MvPolynomial (Fin 40) ℤ →+* GenericFieldModP p :=
  (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)).comp
    (MvPolynomial.map (Int.castRingHom (ZMod p)))

theorem pfaffianKaehlerBasisModP_apply (j : Fin 2) :
    pfaffianKaehlerBasisModP p j = KaehlerDifferential.D (GenericFieldModP p)
      (PfaffianFieldModP p) (algebraMap (MvPolynomial (Fin 42) (ZMod p))
        (PfaffianFieldModP p) (MvPolynomial.X (Fin.natAdd 40 j))) := by
  simp [pfaffianKaehlerBasisModP, Module.Basis.map_apply, jacobianCokernelBasis_apply,
    pfaffianAbsoluteBasisModP_apply, KaehlerDifferential.map_D]
  exact KaehlerDifferential.map_D (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)
    (PfaffianFieldModP p) (PfaffianFieldModP p) _

theorem traceRingParameter_toModP (Δ : MvPolynomial (Fin 42) ℤ)
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) Δ ≠ 0)
    (P : MvPolynomial (Fin 40) ℤ) :
    spreadTraceToModP Δ p Fact.out hΔp (algebraMap _ (SpreadTraceRing Δ) P) =
      algebraMap (GenericFieldModP p) (PfaffianFieldModP p)
        (integerParameterToGenericModP p P) := by
  have h : (spreadTraceToModP Δ p Fact.out hΔp).comp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ)) =
      (algebraMap (GenericFieldModP p) (PfaffianFieldModP p)).comp
        (integerParameterToGenericModP p) := by
    ext i
    · simp
    · change spreadTraceToModP Δ p Fact.out hΔp (spreadUToTraceRing Δ
        (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (PhiAlgHom ℤ (MvPolynomial.X i)))) =
        genericToPfaffianModP p Fact.out
          (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.X i)))
      rw [spreadUToTraceRing_algebraMap, spreadTraceToModP, IsLocalization.Away.lift_eq,
        genericToPfaffianModP, IsFractionRing.lift_algebraMap]
      simp only [RingHom.comp_apply, PhiAlgHom, MvPolynomial.aeval_X,
        MvPolynomial.map_X, map_integerPhi]
      change algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
        (Phi (ZMod p) i) = algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
          (MvPolynomial.aeval (Phi (ZMod p)) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X]
  exact RingHom.congr_fun h P

/-- Integral differentiation commutes with reduction to the actual mod-`p` field. -/
theorem traceRingCoordinateDerivation_toModP (Δ : MvPolynomial (Fin 42) ℤ)
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) Δ ≠ 0)
    (j : Fin 2) (x : SpreadTraceRing Δ) :
    basisCoordinateDerivation (pfaffianKaehlerBasisModP p) j
        (spreadTraceToModP Δ p Fact.out hΔp x) =
      spreadTraceToModP Δ p Fact.out hΔp
        (basisCoordinateDerivation (traceRingKaehlerBasis Δ) j x) := by
  apply basisCoordinateDerivation_baseChange (integerParameterToGenericModP p)
    (spreadTraceToModP Δ p Fact.out hΔp) (traceRingParameter_toModP p Δ hΔp)
    (traceRingKaehlerBasis Δ) (pfaffianKaehlerBasisModP p)
  intro i
  rw [traceRingKaehlerBasis_apply, kaehlerBaseChange_D, pfaffianKaehlerBasisModP_apply,
    spreadTraceToModP, IsLocalization.Away.lift_eq]
  simp only [RingHom.comp_apply, MvPolynomial.map_X]

theorem pfaffianTopFormModP_eq_ιMulti :
    pfaffianTopFormModP p = exteriorPower.ιMulti (PfaffianFieldModP p) 2
      (pfaffianKaehlerBasisModP p) := by
  rw [pfaffianTopFormModP, pfaffianDeRhamBasisModP, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family]
  have hi : Set.powersetCard.ofFinEmbEquiv.symm pfaffianTopIdx =
      OrderEmbedding.id (Fin 2) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  rw [hi]
  rfl

/-- A scalar primitive equation reconstructs a primitive of the actual reduced trace form. -/
theorem traceFormModP_exact_of_coefficient_equation (M : ConcreteSpreadModel)
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
    (f₁ f₂ : PfaffianFieldModP p) (a : Fin 33)
    (h : basisCoordinateDerivation (pfaffianKaehlerBasisModP p) 0 f₂ -
      basisCoordinateDerivation (pfaffianKaehlerBasisModP p) 1 f₁ =
        M.traceCoeffModP p Fact.out hΔp a) :
    ∃ η : deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 1,
      deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 1 η = M.traceFormModP p hΔp a := by
  let η := (exteriorPower.oneEquiv (PfaffianFieldModP p)
    (KaehlerDifferential (GenericFieldModP p) (PfaffianFieldModP p))).symm
      (f₁ • pfaffianKaehlerBasisModP p 0 + f₂ • pfaffianKaehlerBasisModP p 1)
  refine ⟨η, ?_⟩
  have hd := deRhamDiff_one_coordinates (pfaffianKaehlerBasisModP p)
    (fun j ↦ algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
      (MvPolynomial.X (Fin.natAdd 40 j))) (pfaffianKaehlerBasisModP_apply p) η
  simpa [η, Module.Basis.coord_apply, h, ConcreteSpreadModel.traceFormModP,
    pfaffianTopFormModP_eq_ιMulti] using hd

end ReducedCoordinateDerivations

section CommonPrimitiveSpread

@[simp]
theorem spreadTraceToRationalField_algebraMap (Δ : MvPolynomial (Fin 42) ℤ)
    (hΔ : Δ ≠ 0) (P : MvPolynomial (Fin 42) ℤ) :
    spreadTraceToRationalField Δ hΔ (algebraMap _ (SpreadTraceRing Δ) P) =
      algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField P :=
  IsLocalization.Away.lift_eq _ _ P

theorem spreadTraceToRationalField_injective (Δ : MvPolynomial (Fin 42) ℤ)
    (hΔ : Δ ≠ 0) : Function.Injective (spreadTraceToRationalField Δ hΔ) := by
  intro x y hxy
  apply spreadTraceToField_injective Δ hΔ
  have hc := congrArg rationalToPfaffianField hxy
  change (rationalToPfaffianField.comp (spreadTraceToRationalField Δ hΔ)) x =
    (rationalToPfaffianField.comp (spreadTraceToRationalField Δ hΔ)) y at hc
  rw [rationalToPfaffianField_comp_spread] at hc
  exact hc

/-- Enlarge a trace model's denominator by the common denominator of its primitives. -/
def spreadTraceRefine (Δ D : MvPolynomial (Fin 42) ℤ) :
    SpreadTraceRing Δ →+* SpreadTraceRing (Δ * D) :=
  IsLocalization.Away.lift (jacDet40 ℤ * Δ)
    (g := algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing (Δ * D)))
    (IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * (Δ * D))
      ⟨D, (mul_assoc (jacDet40 ℤ) Δ D).symm⟩)

@[simp]
theorem spreadTraceRefine_algebraMap (Δ D P : MvPolynomial (Fin 42) ℤ) :
    spreadTraceRefine Δ D (algebraMap _ (SpreadTraceRing Δ) P) =
      algebraMap _ (SpreadTraceRing (Δ * D)) P :=
  IsLocalization.Away.lift_eq _ _ P

theorem spreadTraceRefine_toRational (Δ D : MvPolynomial (Fin 42) ℤ)
    (hΔ : Δ ≠ 0) (hD : D ≠ 0) (x : SpreadTraceRing Δ) :
    spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD) (spreadTraceRefine Δ D x) =
      spreadTraceToRationalField Δ hΔ x := by
  have h : (spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD)).comp
      (spreadTraceRefine Δ D) = spreadTraceToRationalField Δ hΔ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ * Δ))
    apply RingHom.ext
    intro P
    change spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD)
      (spreadTraceRefine Δ D (algebraMap _ (SpreadTraceRing Δ) P)) =
        spreadTraceToRationalField Δ hΔ (algebraMap _ (SpreadTraceRing Δ) P)
    rw [spreadTraceRefine_algebraMap, spreadTraceToRationalField_algebraMap,
      spreadTraceToRationalField_algebraMap]
  exact RingHom.congr_fun h x

theorem spreadTraceRefine_toModP (Δ D : MvPolynomial (Fin 42) ℤ)
    (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) Δ ≠ 0)
    (hΔDp : MvPolynomial.map (Int.castRingHom (ZMod p)) (Δ * D) ≠ 0)
    (x : SpreadTraceRing Δ) :
    spreadTraceToModP (Δ * D) p Fact.out hΔDp (spreadTraceRefine Δ D x) =
      spreadTraceToModP Δ p Fact.out hΔp x := by
  have h : (spreadTraceToModP (Δ * D) p Fact.out hΔDp).comp
      (spreadTraceRefine Δ D) = spreadTraceToModP Δ p Fact.out hΔp := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (jacDet40 ℤ * Δ))
    apply RingHom.ext
    intro P
    change spreadTraceToModP (Δ * D) p Fact.out hΔDp
      (spreadTraceRefine Δ D (algebraMap _ (SpreadTraceRing Δ) P)) =
        spreadTraceToModP Δ p Fact.out hΔp (algebraMap _ (SpreadTraceRing Δ) P)
    simp only [spreadTraceRefine_algebraMap, spreadTraceToModP, IsLocalization.Away.lift_eq]
  exact RingHom.congr_fun h x

theorem spreadTraceRefine_toField (Δ D : MvPolynomial (Fin 42) ℤ)
    (hΔ : Δ ≠ 0) (hD : D ≠ 0) (x : SpreadTraceRing Δ) :
    spreadTraceToField (Δ * D) (mul_ne_zero hΔ hD) (spreadTraceRefine Δ D x) =
      spreadTraceToField Δ hΔ x := by
  have h := congrArg rationalToPfaffianField (spreadTraceRefine_toRational Δ D hΔ hD x)
  change (rationalToPfaffianField.comp
    (spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD))) (spreadTraceRefine Δ D x) =
      (rationalToPfaffianField.comp (spreadTraceToRationalField Δ hΔ)) x at h
  simpa only [rationalToPfaffianField_comp_spread] using h

/-- An integral geometric trace coefficient agreeing in characteristic zero
agrees with the concrete model in every characteristic where both are defined. -/
theorem traceCoeffModP_eq_of_integral_comparison (M : ConcreteSpreadModel)
    (D : MvPolynomial (Fin 42) ℤ) (hD : D ≠ 0)
    (c : Fin 33 → SpreadTraceRing (M.Δ * D))
    (hc : ∀ a, spreadTraceToField (M.Δ * D) (mul_ne_zero M.Δ_ne_zero hD) (c a) =
      concreteTraceCoeff a)
    (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
    (hΔDp : MvPolynomial.map (Int.castRingHom (ZMod p)) (M.Δ * D) ≠ 0) (a : Fin 33) :
    spreadTraceToModP (M.Δ * D) p Fact.out hΔDp (c a) = M.traceCoeffModP p Fact.out hΔp a := by
  have he : c a = spreadTraceRefine M.Δ D (M.integralCoeff a) := by
    apply spreadTraceToField_injective (M.Δ * D) (mul_ne_zero M.Δ_ne_zero hD)
    rw [hc, spreadTraceRefine_toField M.Δ D M.Δ_ne_zero hD, M.compat]
  rw [he, spreadTraceRefine_toModP M.Δ D p hΔp hΔDp]
  rfl

/-- The coefficient comparison also identifies the reduced differential form. -/
theorem traceFormModP_eq_of_integral_comparison (M : ConcreteSpreadModel)
    (D : MvPolynomial (Fin 42) ℤ) (hD : D ≠ 0)
    (c : Fin 33 → SpreadTraceRing (M.Δ * D))
    (hc : ∀ a, spreadTraceToField (M.Δ * D) (mul_ne_zero M.Δ_ne_zero hD) (c a) =
      concreteTraceCoeff a)
    (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
    (hΔDp : MvPolynomial.map (Int.castRingHom (ZMod p)) (M.Δ * D) ≠ 0) (a : Fin 33) :
    spreadTraceToModP (M.Δ * D) p Fact.out hΔDp (c a) • pfaffianTopFormModP p =
      M.traceFormModP p hΔp a := by
  rw [traceCoeffModP_eq_of_integral_comparison M D hD c hc p hΔp hΔDp]
  rfl

/-- Any finite family of rational primitive coefficients lives in one enlarged trace ring. -/
theorem exists_common_rational_spread {ι : Type*} [Finite ι]
    (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0) (f : ι → RationalPfaffianField) :
    ∃ (D : MvPolynomial (Fin 42) ℤ) (hD : D ≠ 0)
      (g : ι → SpreadTraceRing (Δ * D)),
      ∀ i, spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD) (g i) = f i := by
  obtain ⟨D, hD, num, hnum⟩ := exists_common_polynomial_denominator
    (R := MvPolynomial (Fin 42) ℤ) f
  let S := SpreadTraceRing (Δ * D)
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 42) ℤ) S D) :=
    IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * (Δ * D))
      (dvd_mul_of_dvd_right (dvd_mul_left D Δ) (jacDet40 ℤ))
  let g (i : ι) : S := (↑hu.unit⁻¹ : S) * algebraMap (MvPolynomial (Fin 42) ℤ) S (num i)
  refine ⟨D, hD, g, fun i ↦ ?_⟩
  have hd : algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField D ≠ 0 :=
    fun hz ↦ hD (IsFractionRing.injective (MvPolynomial (Fin 42) ℤ) RationalPfaffianField
      (hz.trans (map_zero _).symm))
  apply mul_left_cancel₀ hd
  have hm : algebraMap (MvPolynomial (Fin 42) ℤ) S D * g i =
      algebraMap (MvPolynomial (Fin 42) ℤ) S (num i) := by
    dsimp only [g]
    have hi : algebraMap (MvPolynomial (Fin 42) ℤ) S D * (↑hu.unit⁻¹ : S) = 1 := by
      simpa only [hu.unit_spec] using Units.mul_inv hu.unit
    rw [← mul_assoc, hi, one_mul]
  have he := congrArg (spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD)) hm
  dsimp only [S] at he
  simp only [map_mul, spreadTraceToRationalField_algebraMap] at he
  exact he.trans (hnum i)

end CommonPrimitiveSpread

/-- A simultaneous rational primitive tuple specializes outside one finite set of primes,
with the original concrete spread model retained on the right-hand side. -/
theorem rational_primitives_specialize (M : ConcreteSpreadModel)
    (f : Fin 33 × Fin 2 → RationalPfaffianField)
    (hf : ∀ a, rationalCoordinateDerivation 0 (f (a, 1)) -
      rationalCoordinateDerivation 1 (f (a, 0)) = rationalTraceCoeff M a) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime]
      [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)], ¬ (p : ℤ) ∣ N →
      ∀ hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0,
        ∀ a : Fin 33, ∃ η : deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 1,
          deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 1 η =
            M.traceFormModP p hΔp a := by
  obtain ⟨D, hD, g, hg⟩ := exists_common_rational_spread M.Δ M.Δ_ne_zero f
  have he (a : Fin 33) :
      basisCoordinateDerivation (traceRingKaehlerBasis (M.Δ * D)) 0 (g (a, 1)) -
        basisCoordinateDerivation (traceRingKaehlerBasis (M.Δ * D)) 1 (g (a, 0)) =
          spreadTraceRefine M.Δ D (M.integralCoeff a) := by
    apply spreadTraceToRationalField_injective (M.Δ * D) (mul_ne_zero M.Δ_ne_zero hD)
    rw [map_sub, ← traceRingCoordinateDerivation_toRational,
      ← traceRingCoordinateDerivation_toRational, hg, hg,
      spreadTraceRefine_toRational M.Δ D M.Δ_ne_zero hD]
    exact hf a
  obtain ⟨N, hN, hgood⟩ := exists_avoidance_int D hD
  refine ⟨N, hN, fun p _ _ hp hΔp a ↦ ?_⟩
  have hΔDp : MvPolynomial.map (Int.castRingHom (ZMod p)) (M.Δ * D) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hΔp (hgood p hp)
  apply traceFormModP_exact_of_coefficient_equation p M hΔp
    (spreadTraceToModP (M.Δ * D) p Fact.out hΔDp (g (a, 0)))
    (spreadTraceToModP (M.Δ * D) p Fact.out hΔDp (g (a, 1))) a
  rw [traceRingCoordinateDerivation_toModP, traceRingCoordinateDerivation_toModP,
    ← map_sub, he, spreadTraceRefine_toModP M.Δ D p hΔp hΔDp]
  rfl

section PrimitiveCoefficients

/-- The two coefficients of a prospective primitive in the fixed relative basis. -/
def primitiveCoefficient (η : deRhamModule GenericField PfaffianField 1) (j : Fin 2) :
    PfaffianField :=
  pfaffianKaehlerBasis.coord j
    (exteriorPower.oneEquiv PfaffianField (KaehlerDifferential GenericField PfaffianField) η)

/-- Exactness of a concrete trace form gives the scalar equation to be descended. -/
theorem primitive_coefficient_equation_of_exact (a : Fin 33)
    (η : deRhamModule GenericField PfaffianField 1)
    (hη : deRhamDiff GenericField PfaffianField 1 η = concreteTraceForm a) :
    basisCoordinateDerivation pfaffianKaehlerBasis 0 (primitiveCoefficient η 1) -
        basisCoordinateDerivation pfaffianKaehlerBasis 1 (primitiveCoefficient η 0) =
      concreteTraceCoeff a := by
  have htop : exteriorPower.ιMulti PfaffianField 2 pfaffianKaehlerBasis =
      pfaffianTopForm := by
    rw [pfaffianTopForm_eq]
    congr 1
    funext j
    exact pfaffianKaehlerBasis_apply j
  have hdiff := deRhamDiff_one_coordinates pfaffianKaehlerBasis
    (fun j ↦ algebraMap PfaffianPoly PfaffianField (MvPolynomial.X (Fin.natAdd 40 j)))
    pfaffianKaehlerBasis_apply η
  dsimp only at hdiff
  rw [htop] at hdiff
  simpa only [map_smul, pfaffianTopCoord_topForm, smul_eq_mul, mul_one,
    primitiveCoefficient, concreteTraceCoeff] using
    congrArg pfaffianTopCoord (hdiff.symm.trans hη)

/-- All 66 primitive coefficients can be spread to a finite-type rational
coefficient algebra, with a denominator protected by a unit coefficient. -/
theorem exists_primitive_coefficient_model
    (η : Fin 33 → deRhamModule GenericField PfaffianField 1) :
    ∃ A : Subalgebra ℚ ℂ, Algebra.FiniteType ℚ A ∧
      ∃ (num : Fin 33 × Fin 2 → MvPolynomial (Fin 42) A)
        (D : MvPolynomial (Fin 42) A) (s : Fin 42 →₀ ℕ),
        IsUnit (D.coeff s) ∧ ∀ i : Fin 33 × Fin 2,
          algebraMap PfaffianPoly PfaffianField (MvPolynomial.map A.val.toRingHom (num i)) =
            algebraMap PfaffianPoly PfaffianField (MvPolynomial.map A.val.toRingHom D) *
              primitiveCoefficient (η i.1) i.2 := by
  obtain ⟨D, hD, num, hnum⟩ := exists_common_polynomial_denominator
    (R := PfaffianPoly) (fun i : Fin 33 × Fin 2 ↦ primitiveCoefficient (η i.1) i.2)
  obtain ⟨A, hA, numA, DA, s, hnumA, hDA, hs⟩ := exists_finite_coefficient_model num D hD
  refine ⟨A, hA, numA, DA, s, hs, fun i ↦ ?_⟩
  rw [hnumA, hDA]
  exact hnum i

/-- The primitive coefficient model has a finite residue field in which its
common denominator remains nonzero. This does not yet assert a derivative identity. -/
theorem exists_primitive_coefficient_specialization
    (η : Fin 33 → deRhamModule GenericField PfaffianField 1) :
    ∃ A : Subalgebra ℚ ℂ, Algebra.FiniteType ℚ A ∧
      ∃ m : Ideal A, m.IsMaximal ∧ Module.Finite ℚ (A ⧸ m) ∧
        ∃ (num : Fin 33 × Fin 2 → MvPolynomial (Fin 42) A)
          (D : MvPolynomial (Fin 42) A),
          MvPolynomial.map (Ideal.Quotient.mk m) D ≠ 0 ∧ ∀ i : Fin 33 × Fin 2,
            algebraMap PfaffianPoly PfaffianField (MvPolynomial.map A.val.toRingHom (num i)) =
              algebraMap PfaffianPoly PfaffianField (MvPolynomial.map A.val.toRingHom D) *
                primitiveCoefficient (η i.1) i.2 := by
  obtain ⟨A, hA, num, D, s, hs, hnum⟩ := exists_primitive_coefficient_model η
  let := hA
  obtain ⟨m, hm, hfinite⟩ := exists_finite_coefficient_residue A
  let := Ideal.Quotient.field m
  exact ⟨A, hA, m, hm, hfinite, num, D,
    map_polynomial_ne_zero_of_unit_coeff (Ideal.Quotient.mk m) D s hs, hnum⟩

theorem exists_integral_coordinate_numerators (M : ConcreteSpreadModel) :
    ∃ J : MvPolynomial (Fin 42) ℤ, J ≠ 0 ∧
      ∃ (W : Fin 2 → Fin 42 → MvPolynomial (Fin 42) ℤ)
        (T : Fin 33 → MvPolynomial (Fin 42) ℤ),
        (∀ j i, algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J *
          rationalCoordinateDerivation j
            (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (MvPolynomial.X i)) =
          algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (W j i)) ∧
        ∀ a, algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J *
          rationalTraceCoeff M a =
            algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (T a) := by
  let f : (Fin 2 × Fin 42) ⊕ Fin 33 → RationalPfaffianField := Sum.elim
    (fun i ↦ rationalCoordinateDerivation i.1
      (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (MvPolynomial.X i.2)))
    (rationalTraceCoeff M)
  obtain ⟨J, hJ, num, hnum⟩ := exists_common_polynomial_denominator
    (R := MvPolynomial (Fin 42) ℤ) f
  exact ⟨J, hJ, fun j i ↦ num (.inl (j, i)), fun a ↦ num (.inr a),
    fun j i ↦ (hnum (.inl (j, i))).symm, fun a ↦ (hnum (.inr a)).symm⟩

theorem polynomial_map_int_comp {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : MvPolynomial (Fin 42) ℤ) :
    MvPolynomial.map φ (MvPolynomial.map (algebraMap ℤ R) P) =
      MvPolynomial.map (algebraMap ℤ S) P := by
  rw [MvPolynomial.map_map]
  rw [show φ.comp (algebraMap ℤ R) = algebraMap ℤ S from Subsingleton.elim _ _]

open scoped TensorProduct in
/-- A specialized cleared equation produces rational primitive coefficients by
projection from the finite constant extension. -/
theorem rational_primitive_of_specialized_polynomial
    {E : Type*} [Field E] [Algebra ℚ E] [Module.Finite ℚ E]
    (J : MvPolynomial (Fin 42) ℤ) (hJ : J ≠ 0)
    (W : Fin 2 → Fin 42 → MvPolynomial (Fin 42) ℤ)
    (hW : ∀ j i, algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J *
      rationalCoordinateDerivation j
        (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (W j i))
    (T : MvPolynomial (Fin 42) ℤ) (r : RationalPfaffianField)
    (hr : algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J * r =
      algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField T)
    (D P Q : MvPolynomial (Fin 42) E) (hD : D ≠ 0)
    (he : clearedPrimitivePolynomial
      (fun i ↦ MvPolynomial.map (algebraMap ℤ E) (W 0 i))
      (fun i ↦ MvPolynomial.map (algebraMap ℤ E) (W 1 i)) D P Q
      (MvPolynomial.map (algebraMap ℤ E) T) = 0) :
    ∃ f₁ f₂ : RationalPfaffianField,
      rationalCoordinateDerivation 0 f₂ - rationalCoordinateDerivation 1 f₁ = r := by
  let S := E ⊗[ℚ] RationalPfaffianField
  let : Field S := tensorRationalPfaffianField_isField.toField
  let e : MvPolynomial (Fin 42) E →ₐ[E] S := rationalConstantExtensionPolynomial
  let : Algebra (MvPolynomial (Fin 42) E) S := e.toAlgebra
  let : IsScalarTower E (MvPolynomial (Fin 42) E) S :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := MvPolynomial (Fin 42) E) (A := S)
      (fun x ↦ (e.commutes x).symm)
  let t : RationalPfaffianField →ₐ[ℚ] S := Algebra.TensorProduct.includeRight
  have hJ' : t (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J) ≠ 0 := by
    exact fun hz ↦ hJ (IsFractionRing.injective (MvPolynomial (Fin 42) ℤ)
      RationalPfaffianField ((t.injective (hz.trans (map_zero t).symm)).trans
        (map_zero (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField)).symm))
  have hD' : algebraMap (MvPolynomial (Fin 42) E) S D ≠ 0 := by
    exact fun hz ↦ hD (rationalConstantExtensionPolynomial_injective
      (hz.trans (map_zero e).symm))
  have hw (j : Fin 2) (i : Fin 42) :
      t (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J) *
        tensorCoordinateDerivation (E := E) (rationalCoordinateDerivation j)
          (algebraMap (MvPolynomial (Fin 42) E) S (MvPolynomial.X i)) =
        algebraMap (MvPolynomial (Fin 42) E) S
          (MvPolynomial.map (algebraMap ℤ E) (W j i)) := by
    change (1 ⊗ₜ[ℚ] _) * tensorCoordinateDerivation (rationalCoordinateDerivation j)
      (rationalConstantExtensionPolynomial (MvPolynomial.X i)) =
        rationalConstantExtensionPolynomial (MvPolynomial.map (algebraMap ℤ E) (W j i))
    rw [rationalConstantExtensionPolynomial_X, tensorCoordinateDerivation_tmul,
      rationalConstantExtensionPolynomial_map_int, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, hW]
  have ht : t (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J) * t r =
      algebraMap (MvPolynomial (Fin 42) E) S (MvPolynomial.map (algebraMap ℤ E) T) := by
    change t _ * t r = rationalConstantExtensionPolynomial _
    rw [← map_mul, hr, rationalConstantExtensionPolynomial_map_int]
    rfl
  have hfrac := (clearedPrimitivePolynomial_eq_zero_iff
    (tensorCoordinateDerivation (rationalCoordinateDerivation 0))
    (tensorCoordinateDerivation (rationalCoordinateDerivation 1))
    (t (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J)) hJ'
    _ _ (hw 0) (hw 1) D P Q _ hD' (t r) ht).mp (by rw [he, map_zero])
  exact tensor_primitive_descends (rationalCoordinateDerivation 0).toLinearMap
    (rationalCoordinateDerivation 1).toLinearMap r (e P / e D) (e Q / e D) hfrac

/-- Simultaneous complex primitives descend to rational primitive coefficients.
The differential equation is transported as a cleared polynomial identity. -/
theorem exists_rational_primitives_of_exact (M : ConcreteSpreadModel)
    (η : Fin 33 → deRhamModule GenericField PfaffianField 1)
    (hη : ∀ a, deRhamDiff GenericField PfaffianField 1 (η a) = concreteTraceForm a) :
    ∃ f : Fin 33 × Fin 2 → RationalPfaffianField, ∀ a,
      rationalCoordinateDerivation 0 (f (a, 1)) -
        rationalCoordinateDerivation 1 (f (a, 0)) = rationalTraceCoeff M a := by
  classical
  obtain ⟨A, _, m, hm, hfinite, num, D, hDm, hnum⟩ :=
    exists_primitive_coefficient_specialization η
  let := hm
  let := Ideal.Quotient.field m
  let := hfinite
  obtain ⟨J, hJ, W, T, hW, hT⟩ := exists_integral_coordinate_numerators M
  let δ (j : Fin 2) : Derivation ℂ PfaffianField PfaffianField :=
    (basisCoordinateDerivation pfaffianKaehlerBasis j).restrictScalars ℂ
  let jC := rationalToPfaffianField
    (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField J)
  have hiC : Int.castRingHom ℂ = algebraMap ℤ ℂ := Subsingleton.elim _ _
  have hjC : jC ≠ 0 := fun hz ↦ hJ
    (IsFractionRing.injective (MvPolynomial (Fin 42) ℤ) RationalPfaffianField
      ((rationalToPfaffianField.injective
        (hz.trans (map_zero rationalToPfaffianField).symm)).trans
          (map_zero (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField)).symm))
  have hwC (j : Fin 2) (i : Fin 42) :
      jC * δ j (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X i)) =
        algebraMap PfaffianPoly PfaffianField
          (MvPolynomial.map (algebraMap ℤ ℂ) (W j i)) := by
    have h := congrArg rationalToPfaffianField (hW j i)
    rw [map_mul, ← rationalCoordinateDerivation_compat] at h
    simpa only [jC, δ, Derivation.restrictScalars_apply,
      rationalToPfaffianField_algebraMap, MvPolynomial.map_X, hiC] using h
  have htC (a : Fin 33) : jC * concreteTraceCoeff a =
      algebraMap PfaffianPoly PfaffianField (MvPolynomial.map (algebraMap ℤ ℂ) (T a)) := by
    have h := congrArg rationalToPfaffianField (hT a)
    simpa only [jC, map_mul, rationalTraceCoeff_compat,
      rationalToPfaffianField_algebraMap, hiC] using h
  have hDA : D ≠ 0 := fun hz ↦ hDm (by rw [hz, map_zero])
  have hDC : algebraMap PfaffianPoly PfaffianField (MvPolynomial.map A.val.toRingHom D) ≠ 0 := by
    exact fun hz ↦ hDA ((MvPolynomial.map_injective A.val.toRingHom Subtype.val_injective)
      ((IsFractionRing.injective PfaffianPoly PfaffianField
        (hz.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hquot (i : Fin 33 × Fin 2) :
      algebraMap PfaffianPoly PfaffianField (MvPolynomial.map A.val.toRingHom (num i)) /
        algebraMap PfaffianPoly PfaffianField (MvPolynomial.map A.val.toRingHom D) =
          primitiveCoefficient (η i.1) i.2 := by
    apply (div_eq_iff hDC).mpr
    exact (hnum i).trans (mul_comm _ _)
  have heA (a : Fin 33) : clearedPrimitivePolynomial
      (fun i ↦ MvPolynomial.map (algebraMap ℤ A) (W 0 i))
      (fun i ↦ MvPolynomial.map (algebraMap ℤ A) (W 1 i))
      D (num (a, 0)) (num (a, 1)) (MvPolynomial.map (algebraMap ℤ A) (T a)) = 0 := by
    apply (MvPolynomial.map_injective A.val.toRingHom Subtype.val_injective)
    apply IsFractionRing.injective PfaffianPoly PfaffianField
    rw [map_zero, map_zero, clearedPrimitivePolynomial_map]
    simp only [polynomial_map_int_comp]
    apply (clearedPrimitivePolynomial_eq_zero_iff (δ 0) (δ 1) jC hjC _ _
      (hwC 0) (hwC 1) _ _ _ _ hDC (concreteTraceCoeff a) (htC a)).mpr
    rw [hquot, hquot]
    exact primitive_coefficient_equation_of_exact a (η a) (hη a)
  have hrat (a : Fin 33) : ∃ f₁ f₂ : RationalPfaffianField,
      rationalCoordinateDerivation 0 f₂ - rationalCoordinateDerivation 1 f₁ =
        rationalTraceCoeff M a := by
    apply rational_primitive_of_specialized_polynomial J hJ W hW (T a)
      (rationalTraceCoeff M a) (hT a)
      (MvPolynomial.map (Ideal.Quotient.mk m) D)
      (MvPolynomial.map (Ideal.Quotient.mk m) (num (a, 0)))
      (MvPolynomial.map (Ideal.Quotient.mk m) (num (a, 1))) hDm
    have he := congrArg (MvPolynomial.map (Ideal.Quotient.mk m)) (heA a)
    simpa only [clearedPrimitivePolynomial_map, polynomial_map_int_comp, map_zero] using he
  choose f₁ f₂ hf using hrat
  refine ⟨fun i ↦ if i.2 = 0 then f₁ i.1 else f₂ i.1, ?_⟩
  intro a
  simpa using hf a

end PrimitiveCoefficients

/-- The cohomology class of any of the 33 concrete trace forms. -/
def concreteTraceFormClass (a : Fin 33) :
    (deRhamComplex GenericField PfaffianField).H 2 :=
  (deRhamComplex GenericField PfaffianField).mkH 2
    (concreteTraceForm a) (concreteTraceForm_closed a)

/-- The distinguished member agrees with the existing target class. -/
theorem concreteTraceFormClass_target :
    concreteTraceFormClass ⟨28, by decide⟩ = concreteOmegaClass := rfl

/-- Vanishing of a trace class is exactly existence of a relative primitive. -/
theorem concreteTraceFormClass_ne_zero_iff_not_exact (a : Fin 33) :
    concreteTraceFormClass a ≠ 0 ↔
      ∀ η : deRhamModule GenericField PfaffianField 1,
        deRhamDiff GenericField PfaffianField 1 η ≠ concreteTraceForm a := by
  let D := deRhamComplex GenericField PfaffianField
  let x : D.obj 2 := concreteTraceForm a
  have hx : D.d 2 x = 0 := concreteTraceForm_closed a
  change D.mkH 2 x hx ≠ 0 ↔ _
  have hmem : x ∈ D.boundaries 2 ↔ ∃ η : D.obj 1, D.d 1 η = x :=
    KComplex.mem_boundaries_succ_iff D 1 x
  rw [ne_eq, KComplex.mkH_eq_zero_iff D 2 x hx, hmem]
  push Not
  rfl

section MatrixObstruction

variable {k W W' : Type*} [Field k]
variable [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- If all Cartier images vanish, an invertible column matrix kills every
twisted member. No independence assumption on the family is needed. -/
theorem twisted_family_eq_zero_of_cartier_eq_zero (n : ℕ)
    (ω : Fin n → W) (ω' : Fin n → W') (cartier : W →ₗ[k] W')
    (C : Matrix (Fin n) (Fin n) k) (hC : IsUnit C.det)
    (hrel : ∀ a, cartier (ω a) = ∑ b, C b a • ω' b)
    (hz : ∀ a, cartier (ω a) = 0) : ∀ a, ω' a = 0 := by
  intro a
  obtain ⟨v, hv⟩ := (cartierMatrixEquiv n C hC).surjective (Pi.single a 1)
  have he := linearCombination_cartier_matrix n ω ω' cartier C hrel v
  have hleft : cartier (Fintype.linearCombination k ω v) = 0 := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, hz, smul_zero,
      Finset.sum_const_zero]
  have hvec : C.mulVec v = Pi.single a 1 := hv
  simpa [hleft, hvec] using he.symm

end MatrixObstruction

section ReducedForms

variable (M : ConcreteSpreadModel) (p : ℕ)
variable [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)

/-- Every member of the reduced family is closed, by relative dimension two. -/
theorem traceFormModP_closed (a : Fin 33) :
    deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 2
      (M.traceFormModP p hΔp a) = 0 :=
  pfaffianDeRhamModP_eq_zero p 3 le_rfl _

variable (d : ℕ)
variable (φ : MvPolynomial (Fin d) (GenericFieldModP p) →ₐ[GenericFieldModP p]
  PfaffianFieldModP p)
variable [HasEtaleFrobSquare (GenericFieldModP p) p φ]
variable (ω' : Fin 33 →
  deRhamModule (GenericFieldModP p) (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)) 2)
variable (C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p)) (hC : IsUnit C.det)
variable (hCartier : ∀ a, etaleCartier (GenericFieldModP p) p d φ 2
  ⟨M.traceFormModP p hΔp a, traceFormModP_closed M p hΔp a⟩ = ∑ b, C b a • ω' b)

include hC hCartier in
/-- The existential obstruction needs only one nonzero twisted member.
It does not require the 33 forms to be linearly independent. -/
theorem exists_traceFormModP_not_exact (hne : ω' ⟨28, by decide⟩ ≠ 0) :
    ∃ a : Fin 33, ∀ η : deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 1,
      deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 1 η ≠
        M.traceFormModP p hΔp a := by
  by_contra hall
  push Not at hall
  apply hne
  apply twisted_family_eq_zero_of_cartier_eq_zero 33 (M.traceFormModP p hΔp) ω'
    (etaleCartierLinear (GenericFieldModP p) p d φ 2) C hC
  · intro a
    exact (etaleCartierLinear_closed (GenericFieldModP p) p d φ 2
      ⟨_, traceFormModP_closed M p hΔp a⟩).trans (hCartier a)
  · intro a
    obtain ⟨η, hη⟩ := hall a
    rw [← hη]
    exact etaleCartierLinear_diff (GenericFieldModP p) p d φ 1 η

include hC hCartier in
/-- The stronger obstruction for index 28 retains the relation-dimension
hypothesis of `not_exact_of_cartier_matrix_of_finrank`. -/
theorem omegaModP_not_exact
    (hdim : Module.finrank (GenericFieldModP p)
        (LinearMap.ker (Fintype.linearCombination (GenericFieldModP p)
          (M.traceFormModP p hΔp))) =
      Module.finrank (GenericFieldModP p)
        (LinearMap.ker (Fintype.linearCombination (GenericFieldModP p) ω')))
    (hne : M.omegaModP p hΔp ≠ 0) :
    ∀ η : deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 1,
      deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 1 η ≠ M.omegaModP p hΔp :=
  not_exact_of_cartier_matrix_of_finrank p d φ 33 (M.traceFormModP p hΔp)
    (traceFormModP_closed M p hΔp) ω' C hC hCartier hdim ⟨28, by decide⟩ hne

end ReducedForms

section AmbientMatrix

open QcrCartierLift QcrEtaleCharts QcrMonomials

universe u
variable {R W : Type u} [CommRing R] [AddCommGroup W] [Module R W]
variable (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
variable (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))

/-- Applying a linear twisted trace to an ambient Cartier matrix preserves
its entries and its column convention. -/
theorem trace_cartierOnH1_matrix
    (trace : H1Omega3 R (frobPoly p F) (frobPoly_homogeneous p hF) →ₗ[R] W)
    (C : Matrix (Fin 33) (Fin 33) R)
    (hC : HasCartierMatrix p F hF hs hτ h2 C) (a : Fin 33) :
    trace (cartierOnH1_frame p F hF hs hτ h2 a) =
      ∑ b, C b a • trace (gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF) b) := by
  rw [hC a, map_sum]
  simp only [map_smul]

end AmbientMatrix

section GeometricTransport

open CategoryTheory AlgebraicGeometry
open QcrCartierLift QcrEtaleCharts QcrMonomials

universe u
variable {R L : Type u} [CommRing R] [Field L] [Algebra R L]
variable (p : ℕ) [CharP R p] [Fact p.Prime]
variable {X Y Z : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of R)}
variable {sY : Y ⟶ Spec (CommRingCat.of R)}
variable {sZ : Z ⟶ Spec (CommRingCat.of R)}
variable {g : X ⟶ Z} (hg : g ≫ sZ = sX)
variable (V : FinAffineCover Z) (hV : ∀ i, IsAffineOpen (g ⁻¹ᵁ V.open_ i))
variable (B : FrobSectionModel p sX sY) {U₀ Uinf : X.Opens}
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L)
variable [HasEtaleFrobSquare R p φ]
variable (chartsZ : ∀ U, CartierFrobChart (R := R) p (Sec sZ U))
variable (chartsX : ∀ U, CartierFrobChart (R := R) p (Sec sX U))
variable (ρ : TwoOpenResidue sX U₀ Uinf 3 (deRhamModule R L 2))
variable (ρ' : TwoOpenResidue sY (B.opens U₀) (B.opens Uinf) 3
  (deRhamModule R (FrobTwist R p L) 2))

include chartsZ in
/-- The geometric Cartier trace theorem transports an actual ambient matrix.
The comparison map identifies the ambient chart cohomology with the twisted
pulled-back Čech class; it must be constructed for the chosen curve. -/
theorem curveTrace_cartier_relation_of_topDegree
    (H : CartierResidueCompatibility p B d φ 2
      (ClosedCartierFamily.ofEtale sX p chartsX 3) ρ ρ')
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (β : Fin 33 → ClosedCechOne sZ V 3)
    (h₀ : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ g ⁻¹ᵁ V.open_ i ⊓ U₀) α) 4))
    (hinf : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ g ⁻¹ᵁ V.open_ i ⊓ Uinf) α) 4))
    [Subsingleton (deRhamSec sX (U₀ ⊓ Uinf) 4)]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (comparison : H1Omega3 R (frobPoly p F) (frobPoly_homogeneous p hF) →ₗ[R]
      (frobCechComplex sX p (V.pullbackOfAffine g hV) 3).H 1)
    (hcomparison : ∀ a, ((β a).pullback hg V hV).cartierH sX p
      (ClosedCartierFamily.ofEtale sX p chartsX 3) =
        comparison (cartierOnH1_frame p F hF hs hτ h2 a))
    (C : Matrix (Fin 33) (Fin 33) R) (hC : HasCartierMatrix p F hF hs hτ h2 C)
    (a : Fin 33) :
    ∃ hc : deRhamDiff R L 2
        (curveTrace sX hU₀ hUinf (V.pullbackOfAffine g hV) 2 ρ
          ((β a).pullback hg V hV).toH_cech) = 0,
      etaleCartier R p d φ 2
        ⟨curveTrace sX hU₀ hUinf (V.pullbackOfAffine g hV) 2 ρ
          ((β a).pullback hg V hV).toH_cech, hc⟩ =
        ∑ b, C b a • B.trace hU₀ hUinf (V.pullbackOfAffine g hV) 3 ρ'
          (comparison (gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF) b)) := by
  obtain ⟨hc, hct⟩ := etaleCartier_curveTrace_pullback_of_topDegree p hg V hV B d φ 2
    chartsZ chartsX ρ ρ' H hU₀ hUinf (β a) h₀ hinf
  refine ⟨hc, ?_⟩
  let trace := B.trace hU₀ hUinf (V.pullbackOfAffine g hV) 3 ρ'
  exact hct.trans ((congrArg trace
    ((β a).cartierH_pullback p hg V hV chartsZ chartsX).symm).trans
    ((congrArg trace (hcomparison a)).trans
      (trace_cartierOnH1_matrix p F hF hs hτ h2 (trace.comp comparison) C hC a)))

end GeometricTransport

section ConcreteMatrixTransport

open QcrCartierLift QcrEtaleCharts QcrMonomials

variable (M : ConcreteSpreadModel) (p : ℕ)
variable [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
variable (d : ℕ)
variable (φ : MvPolynomial (Fin d) (GenericFieldModP p) →ₐ[GenericFieldModP p]
  PfaffianFieldModP p) [HasEtaleFrobSquare (GenericFieldModP p) p φ]

/-- Once the geometric trace is identified with the reduced coefficients,
the ambient matrix gives the identical matrix on the concrete reduced forms.
The hypothesis `htrace` is the concrete identification with the geometric
Cartier trace theorem, not a consequence of the coefficient spread model alone. -/
theorem traceFormModP_cartier_relation
    (F : MvPolynomial (Fin 6) (GenericFieldModP p)) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial (GenericFieldModP p) F = F)
    (h2 : IsUnit (2 : GenericFieldModP p))
    (trace : H1Omega3 (GenericFieldModP p) (frobPoly p F) (frobPoly_homogeneous p hF)
      →ₗ[GenericFieldModP p] deRhamModule (GenericFieldModP p)
        (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)) 2)
    (htrace : ∀ a, etaleCartier (GenericFieldModP p) p d φ 2
      ⟨M.traceFormModP p hΔp a, traceFormModP_closed M p hΔp a⟩ =
        trace (cartierOnH1_frame p F hF hs hτ h2 a))
    (C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p))
    (hC : HasCartierMatrix p F hF hs hτ h2 C) (a : Fin 33) :
    etaleCartier (GenericFieldModP p) p d φ 2
      ⟨M.traceFormModP p hΔp a, traceFormModP_closed M p hΔp a⟩ =
      ∑ b, C b a • trace (gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF) b) :=
  (htrace a).trans (trace_cartierOnH1_matrix p F hF hs hτ h2 trace C hC a)

end ConcreteMatrixTransport

/-- Frobenius base change of the actual two-element Pfaffian differential basis.
This uses tensor base change and does not require a perfect parameter field. -/
def pfaffianTwistedKaehlerBasisModP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Module.Basis (Fin 2) (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p))
      (KaehlerDifferential (GenericFieldModP p)
        (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p))) := by
  letI := FrobTwist.leftAlgebra (GenericFieldModP p) p (PfaffianFieldModP p)
  exact (Algebra.TensorProduct.basis
    (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)) (pfaffianKaehlerBasisModP p)).map
      (FrobTwist.kaehlerBaseChange (GenericFieldModP p) p (PfaffianFieldModP p))

/-- The top exterior-power basis after actual Frobenius base change. -/
def pfaffianTwistedDeRhamBasisModP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Module.Basis (Set.powersetCard (Fin 2) 2)
      (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p))
      (deRhamModule (GenericFieldModP p)
        (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)) 2) :=
  (pfaffianTwistedKaehlerBasisModP p).exteriorPower 2

/-- Frobenius base change of a reduced trace form, including its coefficient. -/
def twistedTraceFormModP (M : ConcreteSpreadModel) (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) (a : Fin 33) :
    deRhamModule (GenericFieldModP p)
      (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)) 2 :=
  FrobTwist.includeLeft (GenericFieldModP p) p (PfaffianFieldModP p)
    (M.traceCoeffModP p Fact.out hΔp a) • pfaffianTwistedDeRhamBasisModP p pfaffianTopIdx

/-- A nonzero coefficient stays nonzero after Frobenius base change. -/
theorem twistedTraceFormModP_ne_zero (M : ConcreteSpreadModel) (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) (a : Fin 33)
    (hne : M.traceCoeffModP p Fact.out hΔp a ≠ 0) :
    twistedTraceFormModP M p hΔp a ≠ 0 := by
  intro hz
  have hc : FrobTwist.includeLeft (GenericFieldModP p) p (PfaffianFieldModP p)
      (M.traceCoeffModP p Fact.out hΔp a) = 0 := by
    simpa [twistedTraceFormModP, Module.Basis.coord_apply] using
      congrArg ((pfaffianTwistedDeRhamBasisModP p).coord pfaffianTopIdx) hz
  have hpow : (M.traceCoeffModP p Fact.out hΔp a) ^ p = 0 := by
    simpa [FrobTwist.includeLeft_apply, FrobTwist.relFrob_tmul] using
      congrArg (FrobTwist.relFrob (GenericFieldModP p) p (PfaffianFieldModP p)) hc
  exact hne (eq_zero_of_pow_eq_zero hpow)

/-- The additional geometric data required at a good prime. In particular,
`relation` still needs a geometric construction for the
coefficient-only `ConcreteSpreadModel`; matrix existence alone does not supply it. -/
structure CartierReduction (M : ConcreteSpreadModel) (p : ℕ)
    [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) where
  dimension : ℕ
  coordinates : MvPolynomial (Fin dimension) (GenericFieldModP p) →ₐ[GenericFieldModP p]
    PfaffianFieldModP p
  square : HasEtaleFrobSquare (GenericFieldModP p) p coordinates
  matrix : Matrix (Fin 33) (Fin 33) (GenericFieldModP p)
  det_isUnit : IsUnit matrix.det
  relation : letI := square
    ∀ a, etaleCartier (GenericFieldModP p) p dimension coordinates 2
      ⟨M.traceFormModP p hΔp a, traceFormModP_closed M p hΔp a⟩ =
        ∑ b, matrix b a • twistedTraceFormModP M p hΔp b

section ReductionConstructor

open QcrCartierLift QcrEtaleCharts QcrMonomials

/-- Construct the reduction data from an ambient matrix after identifying
both the ordinary Cartier trace and the twisted trace with the concrete forms. -/
def CartierReduction.ofAmbient (M : ConcreteSpreadModel) (p : ℕ)
    [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
    (d : ℕ) (φ : MvPolynomial (Fin d) (GenericFieldModP p) →ₐ[GenericFieldModP p]
      PfaffianFieldModP p) [HasEtaleFrobSquare (GenericFieldModP p) p φ]
    (F : MvPolynomial (Fin 6) (GenericFieldModP p)) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (hτ : tauPolynomial (GenericFieldModP p) F = F)
    (h2 : IsUnit (2 : GenericFieldModP p))
    (trace : H1Omega3 (GenericFieldModP p) (frobPoly p F) (frobPoly_homogeneous p hF)
      →ₗ[GenericFieldModP p] deRhamModule (GenericFieldModP p)
        (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)) 2)
    (htrace : ∀ a, etaleCartier (GenericFieldModP p) p d φ 2
      ⟨M.traceFormModP p hΔp a, traceFormModP_closed M p hΔp a⟩ =
        trace (cartierOnH1_frame p F hF hs hτ h2 a))
    (htwist : ∀ a, trace (gammaFrameH1 (frobPoly p F) (frobPoly_homogeneous p hF) a) =
      twistedTraceFormModP M p hΔp a)
    (C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p))
    (hC : HasCartierMatrix p F hF hs hτ h2 C) (hdet : IsUnit C.det) :
    CartierReduction M p hΔp where
  dimension := d
  coordinates := φ
  square := inferInstance
  matrix := C
  det_isUnit := hdet
  relation a := (traceFormModP_cartier_relation M p hΔp d φ F hF hs hτ h2
    trace htrace C hC a).trans
      (Finset.sum_congr rfl fun b _ ↦ congrArg (fun z ↦ C b a • z) (htwist b))

end ReductionConstructor

/-- A geometric reduction with nonzero target form obstructs simultaneous
exactness of the 33 reduced forms. -/
theorem CartierReduction.exists_not_exact {M : ConcreteSpreadModel} {p : ℕ}
    [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    {hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0}
    (D : CartierReduction M p hΔp) (hne : M.omegaModP p hΔp ≠ 0) :
    ∃ a : Fin 33, ∀ η : deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 1,
      deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 1 η ≠
        M.traceFormModP p hΔp a := by
  let := D.square
  exact exists_traceFormModP_not_exact M p hΔp D.dimension D.coordinates
    (twistedTraceFormModP M p hΔp) D.matrix D.det_isUnit D.relation
    (twistedTraceFormModP_ne_zero M p hΔp ⟨28, by decide⟩
      ((M.omegaModP_ne_zero_iff p hΔp).mp hne))

/-- The exact nonvanishing interface exported by the seed-binding work. -/
def ReducedTargetNonvanishing (M : ConcreteSpreadModel) : Prop :=
  ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
    ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
      (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0),
      let _ : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
      M.omegaModP p hΔp ≠ 0

/-- Uniform geometric Cartier compatibility, with one integer excluding all
bad primes. This is stronger than existence of ambient Cartier matrices. -/
def HasCartierReductions (M : ConcreteSpreadModel) : Prop :=
  ∃ N : ℤ, N ≠ 0 ∧ ∀ (p q : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)], p = 6 * q + 1 → ¬ (p : ℤ) ∣ N →
    ∀ hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0,
      Nonempty (CartierReduction M p hΔp)

/-- Simultaneous primitives specialize outside a finite set of primes.
The theorem `exactnessSpecializes` constructs this property for every model. -/
def ExactnessSpecializes (M : ConcreteSpreadModel) : Prop :=
  (∀ a : Fin 33, ∃ η : deRhamModule GenericField PfaffianField 1,
    deRhamDiff GenericField PfaffianField 1 η = concreteTraceForm a) →
  ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)], ¬ (p : ℤ) ∣ N →
    ∀ hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0,
      ∀ a : Fin 33, ∃ η : deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 1,
        deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 1 η = M.traceFormModP p hΔp a

/-- Exact primitives descend to rational coefficients and then specialize
simultaneously outside a finite set of primes. -/
theorem exactnessSpecializes (M : ConcreteSpreadModel) : ExactnessSpecializes M := by
  intro h
  choose η hη using h
  obtain ⟨f, hf⟩ := exists_rational_primitives_of_exact M η hη
  exact rational_primitives_specialize M f hf

/-- A nonzero integer excludes only finitely many primes congruent to one
modulo six. This also supplies the natural number used by the Cartier input. -/
theorem exists_good_prime (N : ℤ) (hN : N ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ p = 6 * q + 1 ∧ ¬ (p : ℤ) ∣ N := by
  obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 6) N.natAbs (by decide)
  refine ⟨p, p / 6, hp, ?_, ?_⟩
  · have hrem : p % 6 = 1 := hmod
    omega
  · intro hdvd
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hN
    simpa using (not_le_of_gt hgt) hle

/-- Characteristic-zero obstruction from seed nonvanishing and geometric
Cartier reductions; specialization of primitives is unconditional. -/
theorem exists_traceForm_not_exact (M : ConcreteSpreadModel)
    (hnonzero : ReducedTargetNonvanishing M) (hCartier : HasCartierReductions M) :
    ∃ a : Fin 33, ∀ η : deRhamModule GenericField PfaffianField 1,
      deRhamDiff GenericField PfaffianField 1 η ≠ concreteTraceForm a := by
  by_contra hall
  push Not at hall
  obtain ⟨Ns, hNs, hs⟩ := hnonzero
  obtain ⟨Nc, hNc, hc⟩ := hCartier
  obtain ⟨Ne, hNe, he⟩ := exactnessSpecializes M hall
  obtain ⟨p, q, hp, hq, havoid⟩ :=
    exists_good_prime (Ns * (Nc * Ne)) (mul_ne_zero hNs (mul_ne_zero hNc hNe))
  have : Fact p.Prime := ⟨hp⟩
  have hps : ¬ (p : ℤ) ∣ Ns := fun h ↦ havoid (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ Nc := fun h ↦
    havoid (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  have hpe : ¬ (p : ℤ) ∣ Ne := fun h ↦
    havoid (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  obtain ⟨hdet, hΔp, hω⟩ := hs p hps
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hdet⟩
  obtain ⟨D⟩ := hc p q hq hpc hΔp
  obtain ⟨a, ha⟩ := D.exists_not_exact hω
  obtain ⟨η, hη⟩ := he p hpe hΔp a
  exact ha η hη

/-- The existential class needed for a trace-residue binding; its index need
not be 28. Only the geometric reduction and seed inputs remain. -/
theorem exists_traceFormClass_ne_zero (M : ConcreteSpreadModel)
    (hnonzero : ReducedTargetNonvanishing M) (hCartier : HasCartierReductions M) :
    ∃ a : Fin 33, concreteTraceFormClass a ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_traceForm_not_exact M hnonzero hCartier
  exact ⟨a, (concreteTraceFormClass_ne_zero_iff_not_exact a).mpr ha⟩

end QcrCartierNonexact
