import HodgeComputer.Constructions.CechDeRham.LaurentCurveTrace
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# The integral Laurent trace over a rational function field

For a domain `D` with fraction field `L`, embed the polynomial and Laurent
rings over both bases into the single field `RatFunc L`. A finite extension of
that field then carries all the compatible actions used in Laurent trace
base change. The constructions here keep these choices local.

The rational-function setup follows `data/four-plus-two-residual/FptGlobalOneForm.lean`
by `benediamond`. Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open scoped Polynomial LaurentPolynomial nonZeroDivisors

namespace HodgeComputer.CechDeRham.IntegralTrace.LaurentRational

universe u

section Embeddings

variable (D L : Type u) [CommRing D] [Field L] [Algebra D L]

/-- Extend polynomial coefficients and then embed in the field of fractions. -/
def polyMap : D[X] →+* RatFunc L :=
  (algebraMap L[X] (RatFunc L)).comp (Polynomial.mapRingHom (algebraMap D L))

theorem polyMap_X : polyMap D L Polynomial.X = algebraMap L[X] (RatFunc L) Polynomial.X := by
  change algebraMap L[X] (RatFunc L) (Polynomial.map (algebraMap D L) Polynomial.X) = _
  rw [Polynomial.map_X]

theorem polyMap_C (d : D) :
    polyMap D L (Polynomial.C d) = algebraMap L (RatFunc L) (algebraMap D L d) := by
  change algebraMap L[X] (RatFunc L) (Polynomial.map (algebraMap D L) (Polynomial.C d)) = _
  rw [Polynomial.map_C, Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- Invert the indeterminate in the canonical polynomial embedding. -/
def laurentMap : D[T;T⁻¹] →+* RatFunc L :=
  IsLocalization.Away.lift Polynomial.X (g := polyMap D L) (by
    rw [polyMap_X, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr Polynomial.X_ne_zero)

theorem laurentMap_toLaurent (p : D[X]) :
    laurentMap D L (Polynomial.toLaurent p) = polyMap D L p := by
  rw [← LaurentPolynomial.algebraMap_eq_toLaurent, laurentMap, IsLocalization.Away.lift,
    IsLocalization.lift_eq]

theorem laurentMap_C (d : D) :
    laurentMap D L (LaurentPolynomial.C d) = algebraMap L (RatFunc L) (algebraMap D L d) := by
  rw [← Polynomial.toLaurent_C, laurentMap_toLaurent, polyMap_C]

theorem laurentMap_T_one :
    laurentMap D L (LaurentPolynomial.T 1) = algebraMap L[X] (RatFunc L) Polynomial.X := by
  rw [← Polynomial.toLaurent_X, laurentMap_toLaurent, polyMap_X]

/-- Polynomial action on the rational function field. -/
abbrev polyAlgebra : Algebra D[X] (RatFunc L) := (polyMap D L).toAlgebra

/-- Laurent action on the rational function field. -/
abbrev laurentAlgebra : Algebra D[T;T⁻¹] (RatFunc L) := (laurentMap D L).toAlgebra

theorem polyLaurentTower :
    letI := polyAlgebra D L
    letI := laurentAlgebra D L
    IsScalarTower D[X] D[T;T⁻¹] (RatFunc L) := by
  let := polyAlgebra D L
  let := laurentAlgebra D L
  exact IsScalarTower.of_algebraMap_eq fun p => (laurentMap_toLaurent D L p).symm

private theorem fraction_of_localized {A B F : Type u} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Field F] [Algebra A B] [Algebra B F] [Algebra A F]
    [IsFractionRing B F] (S : Submonoid A) [IsLocalization S B]
    (hi : Function.Injective (algebraMap A B))
    (h : ∀ x : A, algebraMap A F x = algebraMap B F (algebraMap A B x)) :
    IsFractionRing A F := by
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq h
  have hz := IsLocalization.localization_localization_isLocalization_of_has_all_units
    S B⁰ F (fun _ u => u.mem_nonZeroDivisors)
  have e : B⁰.comap (algebraMap A B) = A⁰ := by
    ext p
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero]
    exact map_ne_zero_iff _ hi
  rw [e] at hz
  exact hz

variable [IsDomain D] [IsFractionRing D L]

/-- Localize the coefficients and then the nonzero polynomials. -/
theorem polyFraction :
    letI := polyAlgebra D L
    IsFractionRing D[X] (RatFunc L) := by
  let := polyAlgebra D L
  let : Algebra D[X] L[X] := Polynomial.algebra D L
  have := Polynomial.isLocalization D⁰ L
  exact fraction_of_localized (B := L[X]) (D⁰.map Polynomial.C)
    (Polynomial.map_injective _ (IsFractionRing.injective D L)) (fun _ => rfl)

/-- Inverting the indeterminate does not change the fraction field. -/
theorem laurentFraction :
    letI := laurentAlgebra D L
    IsFractionRing D[T;T⁻¹] (RatFunc L) := by
  let := polyAlgebra D L
  let := laurentAlgebra D L
  have := polyLaurentTower D L
  have := polyFraction D L
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (Polynomial.X : D[X])) D[T;T⁻¹] (RatFunc L)

end Embeddings

section Towers

variable (K D L M : Type u) [Field K] [CommRing D] [Field L] [Field M]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L]
    [Algebra K M] [Algebra (RatFunc L) M] [IsScalarTower K (RatFunc L) M]

theorem polyTower :
    letI := polyAlgebra D L
    IsScalarTower K D[X] (RatFunc L) := by
  let := polyAlgebra D L
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap K (RatFunc L) x = polyMap D L (Polynomial.C (algebraMap K D x))
  rw [polyMap_C, ← IsScalarTower.algebraMap_apply K D L]
  exact IsScalarTower.algebraMap_apply K L[X] (RatFunc L) x

theorem laurentTower :
    letI := laurentAlgebra D L
    IsScalarTower K D[T;T⁻¹] (RatFunc L) := by
  let := laurentAlgebra D L
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap K (RatFunc L) x = laurentMap D L (algebraMap K D[T;T⁻¹] x)
  rw [LaurentPolynomial.algebraMap_apply, ← Polynomial.toLaurent_C, laurentMap_toLaurent,
    polyMap_C, ← IsScalarTower.algebraMap_apply K D L]
  exact IsScalarTower.algebraMap_apply K L[X] (RatFunc L) x

/-- Polynomial action on a field over `RatFunc L`. -/
abbrev polyExtension : Algebra D[X] M :=
  ((algebraMap (RatFunc L) M).comp (polyMap D L)).toAlgebra

/-- Laurent action on a field over `RatFunc L`. -/
abbrev laurentExtension : Algebra D[T;T⁻¹] M :=
  ((algebraMap (RatFunc L) M).comp (laurentMap D L)).toAlgebra

theorem polyFieldTower :
    letI := polyAlgebra D L
    letI := polyExtension D L M
    IsScalarTower D[X] (RatFunc L) M := by
  let := polyAlgebra D L
  let := polyExtension D L M
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem laurentFieldTower :
    letI := laurentAlgebra D L
    letI := laurentExtension D L M
    IsScalarTower D[T;T⁻¹] (RatFunc L) M := by
  let := laurentAlgebra D L
  let := laurentExtension D L M
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem polyLaurentExtensionTower :
    letI := polyExtension D L M
    letI := laurentExtension D L M
    IsScalarTower D[X] D[T;T⁻¹] M := by
  let := polyExtension D L M
  let := laurentExtension D L M
  exact IsScalarTower.of_algebraMap_eq fun p =>
    congrArg (algebraMap (RatFunc L) M) (laurentMap_toLaurent D L p).symm

theorem polyExtensionTower :
    letI := polyExtension D L M
    IsScalarTower K D[X] M := by
  let := polyAlgebra D L
  let := polyExtension D L M
  have := polyTower K D L
  exact IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply K (RatFunc L) M x).trans
      (congrArg (algebraMap (RatFunc L) M) (IsScalarTower.algebraMap_apply K D[X] (RatFunc L) x))

theorem laurentExtensionTower :
    letI := laurentExtension D L M
    IsScalarTower K D[T;T⁻¹] M := by
  let := laurentAlgebra D L
  let := laurentExtension D L M
  have := laurentTower K D L
  exact IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply K (RatFunc L) M x).trans
      (congrArg (algebraMap (RatFunc L) M)
        (IsScalarTower.algebraMap_apply K D[T;T⁻¹] (RatFunc L) x))

/-- Extending coefficients before the Laurent embedding has no effect. -/
theorem laurentMap_baseChange (x : D[T;T⁻¹]) :
    laurentMap L L (laurentBaseChangeAlgHom K D L x) = laurentMap D L x := by
  suffices h : (laurentMap L L).comp (laurentBaseChangeAlgHom K D L).toRingHom =
      laurentMap D L from RingHom.congr_fun h x
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : D[X]))
  apply Polynomial.ringHom_ext
  · intro d
    change laurentMap L L (laurentBaseChangeAlgHom K D L (Polynomial.toLaurent (Polynomial.C d))) =
      laurentMap D L (Polynomial.toLaurent (Polynomial.C d))
    rw [Polynomial.toLaurent_C, laurentBaseChangeAlgHom_C, laurentMap_C, laurentMap_C,
      Algebra.algebraMap_self_apply]
  · change laurentMap L L (laurentBaseChangeAlgHom K D L (Polynomial.toLaurent Polynomial.X)) =
      laurentMap D L (Polynomial.toLaurent Polynomial.X)
    rw [Polynomial.toLaurent_X, laurentBaseChangeAlgHom_T, laurentMap_T_one, laurentMap_T_one]

end Towers

section Residue

variable {K D : Type u} [Field K] [CharZero K] [CommRing D] [IsDomain D]
  [UniqueFactorizationMonoid D] (L M : Type u) [Field L] [Field M]
  [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
  [Algebra K M] [Algebra (RatFunc L) M] [IsScalarTower K (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M]
  (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
  (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
  [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [Algebra.IsIntegral D[T;T⁻¹] B]
  (hB : ∀ x : D[T;T⁻¹], algebraMap B M (algebraMap D[T;T⁻¹] B x) =
    algebraMap (RatFunc L) M (laurentMap D L x))

/-- The integral differential trace with Laurent residue, using only the
compatibility of the overlap ring with the rational function inclusion. -/
def residue : deRhamModule K B 2 →ₗ[K] deRhamModule K D 1 :=
  letI := polyAlgebra D L
  letI := laurentAlgebra D L
  letI := polyExtension D L M
  letI := laurentExtension D L M
  haveI := polyTower K D L
  haveI := laurentTower K D L
  haveI := polyLaurentTower D L
  haveI := polyFraction D L
  haveI := laurentFraction D L
  haveI := polyExtensionTower K D L M
  haveI := laurentExtensionTower K D L M
  haveI := polyLaurentExtensionTower D L M
  haveI := polyFieldTower D L M
  haveI := laurentFieldTower D L M
  haveI : IsScalarTower D[T;T⁻¹] B M := IsScalarTower.of_algebraMap_eq fun x => (hB x).symm
  laurentTraceResLinear (F := RatFunc L) (M := M) bD B

/-- Localizing the time ring commutes with the integral residue when the two
overlap rings have compatible maps to the same finite extension. -/
theorem residue_baseChange
    (BL : Type u) [CommRing BL] [Algebra K BL] [Algebra L[T;T⁻¹] BL] [Algebra BL M]
    [IsScalarTower K L[T;T⁻¹] BL] [IsScalarTower K BL M] [Algebra.IsIntegral L[T;T⁻¹] BL]
    (hBL : ∀ x : L[T;T⁻¹], algebraMap BL M (algebraMap L[T;T⁻¹] BL x) =
      algebraMap (RatFunc L) M (laurentMap L L x))
    (j : B →ₐ[K] BL)
    (hjM : (IsScalarTower.toAlgHom K BL M).comp j = IsScalarTower.toAlgHom K B M)
    (θ : deRhamModule K B 2) :
    haveI : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    haveI : IsFractionRing L L := IsFractionRing.idem D L
    deRhamMap (IsScalarTower.toAlgHom K D L) 1 (residue L M bD B hB θ) =
      residue L M (baseChangeKaehlerBasis bD) BL hBL (deRhamMap j 2 θ) := by
  have : IsFractionRing L L := IsFractionRing.idem D L
  let := polyAlgebra D L
  let := laurentAlgebra D L
  let := polyExtension D L M
  let := laurentExtension D L M
  have := polyTower K D L
  have := laurentTower K D L
  have := polyLaurentTower D L
  have := polyFraction D L
  have := laurentFraction D L
  have := polyExtensionTower K D L M
  have := laurentExtensionTower K D L M
  have := polyLaurentExtensionTower D L M
  have := polyFieldTower D L M
  have := laurentFieldTower D L M
  have : IsScalarTower D[T;T⁻¹] B M := IsScalarTower.of_algebraMap_eq fun x => (hB x).symm
  let := polyAlgebra L L
  let := laurentAlgebra L L
  let := polyExtension L L M
  let := laurentExtension L L M
  have := polyTower K L L
  have := laurentTower K L L
  have := polyLaurentTower L L
  have := polyFraction L L
  have := laurentFraction L L
  have := polyExtensionTower K L L M
  have := laurentExtensionTower K L L M
  have := polyLaurentExtensionTower L L M
  have := polyFieldTower L L M
  have := laurentFieldTower L L M
  have : IsScalarTower L[T;T⁻¹] BL M := IsScalarTower.of_algebraMap_eq fun x => (hBL x).symm
  have hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] (RatFunc L)).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] (RatFunc L) :=
    AlgHom.ext (laurentMap_baseChange K D L)
  exact laurentTraceRes_baseChange (F := RatFunc L) (M := M) hLF bD B BL j hjM θ

end Residue

end HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
