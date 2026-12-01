import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic

/-!
# The finite pencil on an affine time chart

After adjoining the rational pencil variable, a framed smooth affine time
curve again has a Dedekind coordinate ring. A finite chart map stays finite.
Its generic trace on a reduced source splits into field traces, even if the
finite source has several components. Laurent coefficients of regular
relative differentials give regular time differentials and commute with time
restriction. The comparison uses the fraction field of this same chart.
-/

noncomputable section

open scoped TensorProduct Polynomial nonZeroDivisors
open Algebra

namespace CycleQ2GenericPencilAlgebra

variable (k R : Type*) [Field k] [CommRing R] [Algebra k R]

attribute [local instance] Polynomial.algebra Algebra.TensorProduct.rightAlgebra

abbrev Model := R[X] ⊗[k[X]] RatFunc k

private def modelEquiv : Model k R ≃+* RatFunc k ⊗[k] R :=
  (Algebra.IsPushout.cancelBaseChangeAlg k R k[X] R[X] (RatFunc k)).toRingEquiv.trans
    (Algebra.TensorProduct.comm k R (RatFunc k)).toRingEquiv

abbrev denominators := Algebra.algebraMapSubmonoid R[X] k[X]⁰

theorem model_isLocalization : IsLocalization (denominators k R) (Model k R) := by
  apply (Algebra.isLocalization_iff_isPushout k[X]⁰ (RatFunc k)).mpr
  infer_instance

private theorem denominators_regular [IsDomain R] : denominators k R ≤ R[X]⁰ := by
  rintro _ ⟨f,hf,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero
    ((FaithfulSMul.algebraMap_injective k[X] R[X]).ne (nonZeroDivisors.ne_zero hf))

theorem isDomain [IsDomain R] : IsDomain (RatFunc k ⊗[k] R) := by
  let := model_isLocalization k R
  let := IsLocalization.isDomain_of_le_nonZeroDivisors (Model k R) (denominators_regular k R)
  exact (modelEquiv k R).isDomain_iff.mp inferInstance

theorem isIntegrallyClosed [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed (RatFunc k ⊗[k] R) := by
  let := model_isLocalization k R
  let := isIntegrallyClosed_of_isLocalization (Model k R) _ (denominators_regular k R)
  exact IsIntegrallyClosed.of_equiv (modelEquiv k R)

/-- The generic pencil slice of the source chart, obtained by inverting
the nonzero polynomials in the original pencil coordinate. -/
abbrev source (B : Type*) [CommRing B] [Algebra k[X] B] := B ⊗[k[X]] RatFunc k

variable (B : Type*) [CommRing B] [Algebra R[X] B] [Algebra k[X] B]
  [IsScalarTower k[X] R[X] B]

/-- The actual ring map on the generic pencil chart. -/
def chartMap : RatFunc k ⊗[k] R →+* source k B :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k[X] R[X] B)
    (AlgHom.id k[X] (RatFunc k))).toRingHom.comp (modelEquiv k R).symm.toRingHom

theorem chartMap_tmul (f : RatFunc k) (r : R) :
    chartMap k R B (f ⊗ₜ[k] r) = (algebraMap R[X] B (Polynomial.C r)) ⊗ₜ[k[X]] f := by
  change Algebra.TensorProduct.map _ _
    ((Algebra.IsPushout.cancelBaseChangeAlg k R k[X] R[X] (RatFunc k)).symm
      (r ⊗ₜ[k] f)) = _
  rw [Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul, Algebra.TensorProduct.map_tmul]
  rfl

/-- Finiteness of the original affine pencil morphism is preserved by the
slice, including for source charts with more than one component. -/
theorem chartMap_finite [Module.Finite R[X] B] : (chartMap k R B).Finite :=
  RingHom.Finite.comp (RingHom.Finite.tensorProductMap
    (f := IsScalarTower.toAlgHom k[X] R[X] B) (g := AlgHom.id k[X] (RatFunc k))
    (RingHom.finite_algebraMap.mpr inferInstance) (RingHom.Finite.id _))
    (modelEquiv k R).symm.finite

/-- On a dominant integral component slicing keeps its original function field. -/
theorem source_isFractionRing (L : Type*) [Field L] [IsDomain B]
    [Algebra B L] [Algebra (source k B) L] [IsScalarTower B (source k B) L]
    [IsFractionRing B L] : IsFractionRing (source k B) L := by
  let S := Algebra.algebraMapSubmonoid B k[X]⁰
  let : IsLocalization S (source k B) :=
    (Algebra.isLocalization_iff_isPushout k[X]⁰ (RatFunc k)).mpr inferInstance
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S _ _

end CycleQ2GenericPencilAlgebra

end

section

open scoped TensorProduct KaehlerDifferential
open IsLocalRing KaehlerDifferential

namespace CycleQ2GenericPencil

private theorem local_cotangent_dim_le_one (k S : Type*) [Field k] [CommRing S]
    [IsLocalRing S] [Algebra k S] [Algebra.FormallySmooth k S]
    [Algebra.FormallySmooth k (ResidueField S)] (e : Ω[S⁄k] ≃ₗ[S] S) :
    Module.finrank (ResidueField S) (CotangentSpace S) ≤ 1 := by
  let K := ResidueField S
  have hs : Function.Surjective (algebraMap S K) := Ideal.Quotient.mk_surjective
  have h : ∃ f : (CotangentSpace S) →ₗ[S] K ⊗[S] Ω[S⁄k], Function.Injective f := by
    have inj := (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := k) hs).mpr
      (inferInstance : Subsingleton (Algebra.H1Cotangent k K))
    have eq : RingHom.ker (algebraMap S K) = maximalIdeal S := ker_residue
    change ∃ f : (maximalIdeal S).Cotangent →ₗ[S] K ⊗[S] Ω[S⁄k], Function.Injective f
    rw [← eq]
    exact ⟨kerCotangentToTensor k S K, inj⟩
  obtain ⟨f,hf⟩ := h
  let g : CotangentSpace S →ₗ[K] K ⊗[S] Ω[S⁄k] := f.extendScalarsOfSurjective hs
  let c : K ⊗[S] Ω[S⁄k] ≃ₗ[K] K :=
    (e.baseChange S K _ _) ≪≫ₗ TensorProduct.AlgebraTensorModule.rid S K K
  have t := LinearMap.finrank_le_finrank_of_injective (f := c.toLinearMap.comp g) (c.injective.comp hf)
  simpa [K] using t

/-- A smooth integral affine time chart with a rank-one cotangent frame is
Dedekind. At a nonzero prime the localized cotangent frame bounds the
dimension of the maximal-ideal cotangent space by one. -/
theorem dedekind_of_frame (k A : Type*) [Field k] [CharZero k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [Algebra.FormallySmooth k A]
    (c : Ω[A⁄k] ≃ₗ[A] A) : IsDedekindDomain A := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  apply isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
  refine ⟨inferInstance, ?_⟩
  intro P hP _
  let S := Localization.AtPrime P
  let : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization P.primeCompl
  let : Algebra.FormallySmooth k S := Algebra.FormallySmooth.comp k A S
  let e : Ω[S⁄k] ≃ₗ[S] S := (tensorKaehlerEquivOfFormallyEtale k A S).symm ≪≫ₗ
    c.baseChange A S _ _ ≪≫ₗ TensorProduct.AlgebraTensorModule.rid A S S
  let : Algebra.EssFiniteType k S := Algebra.EssFiniteType.comp k A S
  let : Algebra.EssFiniteType k (ResidueField S) := Algebra.EssFiniteType.comp k S _
  have hu := local_cotangent_dim_le_one k S e
  have hn : ¬ IsField S := by
    rw [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact (Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).not.mpr hP
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  have hn0 := (IsLocalRing.finrank_cotangentSpace_eq_zero_iff (R := S)).not.mpr hn
  exact (Nat.le_one_iff_eq_zero_or_eq_one.mp hu).resolve_left hn0

end CycleQ2GenericPencil

end

noncomputable section

namespace CycleQ2GenericPencilAlgebra

open scoped TensorProduct Polynomial KaehlerDifferential
open Module KaehlerDifferential

attribute [local instance] Algebra.TensorProduct.rightAlgebra Polynomial.algebra

variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsDomain R] [Algebra.FiniteType k R] [Algebra.FormallySmooth k R]

/-- The relative cotangent frame of the time curve survives at the generic pencil coordinate. -/
def timeFrame (c : Ω[R⁄k] ≃ₗ[R] R) :
    Ω[RatFunc k ⊗[k] R⁄RatFunc k] ≃ₗ[RatFunc k ⊗[k] R] RatFunc k ⊗[k] R :=
  (tensorKaehlerEquiv k (RatFunc k) R _).symm ≪≫ₗ c.baseChange R _ _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid R _ _

/-- The base algebra of the finite-pencil trace is Dedekind and has positive
dimension on a nonempty smooth integral framed time chart. -/
theorem chartInputs (c : Ω[R⁄k] ≃ₗ[R] R) :
    IsDedekindDomain (RatFunc k ⊗[k] R) ∧ ¬ IsField (RatFunc k ⊗[k] R) := by
  let A := RatFunc k ⊗[k] R
  let : IsDomain A := isDomain k R
  let e := timeFrame c
  refine ⟨CycleQ2GenericPencil.dedekind_of_frame (RatFunc k) A e, ?_⟩
  intro h
  let : Field A := h.toField
  let : Module.Finite (RatFunc k) A := finite_of_finite_type_of_isJacobsonRing (RatFunc k) A
  let : Algebra.FormallyUnramified (RatFunc k) A := Algebra.FormallyUnramified.of_isSeparable _ _
  have he : e.symm 1 = 0 := Subsingleton.elim _ _
  exact (one_ne_zero : (1 : A) ≠ 0) (by simpa using congrArg e he)

end CycleQ2GenericPencilAlgebra

end

section

open scoped TensorProduct nonZeroDivisors
open Algebra Module

universe u

namespace CycleQ2PencilGenericFactors

/-- The trace on a finite product algebra is the sum of its factor traces. -/
theorem trace_pi {K ι : Type*} [Field K] [Fintype ι]
    (L : ι → Type*) [∀ i, CommRing (L i)] [∀ i, Algebra K (L i)]
    [∀ i, Module.Finite K (L i)] (x : ∀ i, L i) :
    Algebra.trace K (∀ i, L i) x = ∑ i, Algebra.trace K (L i) (x i) := by
  classical
  let b := fun i => Module.finBasis K (L i)
  rw [Algebra.trace_eq_matrix_trace (Pi.basis b)]
  simp_rw [Algebra.trace_eq_matrix_trace (b _) (x _)]
  simp [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
    Fintype.sum_sigma, Pi.basis_repr, Pi.basis_apply]

section
variable {A K B : Type u} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [IsReduced B] [Algebra A B] [Module.Finite A B]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

private instance : IsReduced (K ⊗[A] B) :=
  isReduced_localizationPreserves (Algebra.algebraMapSubmonoid B A⁰) (K ⊗[A] B) inferInstance

private instance : IsArtinianRing (K ⊗[A] B) := IsArtinianRing.of_finite K _

noncomputable abbrev genericFactorsEquiv :
    K ⊗[A] B ≃ₐ[K] ∀ P : MaximalSpectrum (K ⊗[A] B), (K ⊗[A] B) ⧸ P.asIdeal :=
  (IsArtinianRing.equivPi (K ⊗[A] B)).restrictScalars K

/-- The original source sections map into each finite generic quotient field. -/
abbrev sourceToFactor (P : MaximalSpectrum (K ⊗[A] B)) :
    B →ₐ[A] ((K ⊗[A] B) ⧸ P.asIdeal) :=
  ((Ideal.Quotient.mkₐ A P.asIdeal).comp Algebra.TensorProduct.includeRight)

omit [IsFractionRing A K] [IsReduced B] in
theorem integral_sourceToFactor (P : MaximalSpectrum (K ⊗[A] B)) (b : B) :
    IsIntegral A (sourceToFactor P b) :=
  (Algebra.IsIntegral.isIntegral b).map (sourceToFactor P)

/-- An integral representative of the original source section on each
generic component. Its value in the quotient field is unchanged. -/
noncomputable def sourceToNormalization (P : MaximalSpectrum (K ⊗[A] B)) :
    B →ₐ[A] integralClosure A ((K ⊗[A] B) ⧸ P.asIdeal) :=
  (sourceToFactor P).codRestrict _ (integral_sourceToFactor P)

omit [IsFractionRing A K] [IsReduced B] in
theorem sourceToNormalization_val (P : MaximalSpectrum (K ⊗[A] B)) :
    (integralClosure A ((K ⊗[A] B) ⧸ P.asIdeal)).val.comp (sourceToNormalization P) =
      sourceToFactor P := rfl

theorem trace_generic (x : K ⊗[A] B) :
    letI : Fintype (MaximalSpectrum (K ⊗[A] B)) := Fintype.ofFinite _
    Algebra.trace K (K ⊗[A] B) x = ∑ P : MaximalSpectrum (K ⊗[A] B),
      Algebra.trace K ((K ⊗[A] B) ⧸ P.asIdeal) (Ideal.Quotient.mk P.asIdeal x) := by
  classical
  let : Fintype (MaximalSpectrum (K ⊗[A] B)) := Fintype.ofFinite _
  rw [← Algebra.trace_eq_of_algEquiv genericFactorsEquiv x, trace_pi]
  rfl

end
section Affine
open AlgebraicGeometry CategoryTheory

/-- On the inverse image of an affine target open, the generic coefficient
trace of the given finite morphism is the sum of finite field traces. -/
theorem finite_app_trace {X Y : Scheme.{u}} [AlgebraicGeometry.IsReduced X]
    (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) (hU : IsAffineOpen U)
    (K : Type u) [Field K] [Algebra Γ(Y,U) K] [IsFractionRing Γ(Y,U) K] :
    letI : Algebra Γ(Y,U) Γ(X,f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    letI : Module.Finite Γ(Y,U) Γ(X,f ⁻¹ᵁ U) := f.finite_app U hU
    let S := K ⊗[Γ(Y,U)] Γ(X,f ⁻¹ᵁ U)
    letI : IsArtinianRing S := IsArtinianRing.of_finite K S
    letI : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
    ∀ x : S, Algebra.trace K S x = ∑ P : MaximalSpectrum S,
      Algebra.trace K (S ⧸ P.asIdeal) (Ideal.Quotient.mk P.asIdeal x) := by
  let : Algebra Γ(Y,U) Γ(X,f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Module.Finite Γ(Y,U) Γ(X,f ⁻¹ᵁ U) := f.finite_app U hU
  exact trace_generic

end Affine

end CycleQ2PencilGenericFactors

end

/-! Laurent coefficients on a finite pencil's generic coordinate algebra. -/

noncomputable section
namespace CycleQ2GenericPencilResidue

open scoped TensorProduct nonZeroDivisors LaurentSeries RatFunc

variable {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k A] [Algebra k K]

private def mapSeries (f : k →+* K) : LaurentSeries k →+* LaurentSeries K where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_zero' := HahnSeries.map_zero f.toMonoidWithZeroHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

private theorem polynomialExpansion (p : Polynomial k) :
    mapSeries (algebraMap k K) (algebraMap (Polynomial k) (LaurentSeries k) p) =
      algebraMap (Polynomial K) (LaurentSeries K) (p.map (algebraMap k K)) := by
  let u := (mapSeries (algebraMap k K)).comp (algebraMap (Polynomial k) (LaurentSeries k))
  let v := (algebraMap (Polynomial K) (LaurentSeries K)).comp
    (Polynomial.mapRingHom (algebraMap k K))
  suffices h : u = v from DFunLike.congr_fun h p
  apply Polynomial.ringHom_ext
  · intro a
    change mapSeries (algebraMap k K) (algebraMap (Polynomial k) (LaurentSeries k) (Polynomial.C a)) =
      algebraMap (Polynomial K) (LaurentSeries K) ((Polynomial.C a).map (algebraMap k K))
    rw [Polynomial.map_C]
    simp only [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    change mapSeries (algebraMap k K) (HahnSeries.single 0 a) =
      HahnSeries.single 0 (algebraMap k K a)
    exact HahnSeries.map_single (algebraMap k K).toMonoidWithZeroHom.toZeroHom
  · change mapSeries (algebraMap k K) (algebraMap (Polynomial k) (LaurentSeries k) Polynomial.X) =
      algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.X.map (algebraMap k K))
    rw [Polynomial.map_X]
    rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (LaurentSeries k),
      IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K),
      RatFunc.algebraMap_X, RatFunc.algebraMap_X, RatFunc.coe_X, RatFunc.coe_X]
    change mapSeries (algebraMap k K) (HahnSeries.single 1 (1 : k)) = HahnSeries.single 1 (1 : K)
    exact (HahnSeries.map_single (a := (1:ℤ)) (r := (1:k)) (algebraMap k K).toMonoidWithZeroHom.toZeroHom).trans
      (congrArg (HahnSeries.single (1:ℤ)) (map_one (algebraMap k K)))

private theorem map_nonZero : (Polynomial k)⁰ ≤ (Polynomial K)⁰.comap (Polynomial.mapAlg k K) := by
    intro p hp
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr
        (nonZeroDivisors.ne_zero hp))

/-- Extension of coefficients keeps the original pencil variable. -/
def extend : RatFunc k →ₐ[k] RatFunc K :=
  RatFunc.mapAlgHom (Polynomial.mapAlg k K) map_nonZero

/-- The original Laurent expansion commutes with extending the coefficient field. -/
theorem coeff_extend (r : RatFunc k) (n : ℤ) :
    ((extend (K := K) r : RatFunc K) : LaurentSeries K).coeff n =
      algebraMap k K ((r : LaurentSeries k).coeff n) := by
  suffices h : ((extend (K := K) r : RatFunc K) : LaurentSeries K) =
      mapSeries (algebraMap k K) (r : LaurentSeries k) from congrArg (·.coeff n) h
  induction r using RatFunc.induction_on with
  | f p q _ =>
    change algebraMap (RatFunc K) (LaurentSeries K) (RatFunc.map (Polynomial.mapAlg k K) map_nonZero _) = _
    rw [RatFunc.map_apply_div, RatFunc.algebraMap_apply_div, RatFunc.algebraMap_apply_div,
      map_div₀, polynomialExpansion, polynomialExpansion]
    rfl

/-- The usual inclusion of the time chart and generic pencil coordinates into K(x). -/
def intoField (g : A →ₐ[k] K) : A ⊗[k] RatFunc k →ₐ[k] RatFunc K :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k K (RatFunc K)).comp g)
    extend (fun _ _ => Commute.all _ _)

/-- Laurent coefficient of an actual rational pencil function. -/
def rationalCoefficient (n : ℤ) : RatFunc k →ₗ[k] k where
  toFun r := (r : LaurentSeries k).coeff n
  map_add' f h := by simp only [map_add, HahnSeries.coeff_add]
  map_smul' c r := by
    change ((algebraMap (RatFunc k) (LaurentSeries k)) (c • r)).coeff n = c * _
    rw [Algebra.smul_def, map_mul, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
      ← IsScalarTower.algebraMap_apply, Polynomial.algebraMap_hahnSeries_apply,
      Polynomial.coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul]

/-- Apply the pencil coefficient while retaining the original time module. -/
def coefficient {M : Type*} [AddCommMonoid M] [Module k M] (n : ℤ) :
    M ⊗[k] RatFunc k →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap.comp ((rationalCoefficient n).lTensor M)

@[simp] theorem coefficient_tmul {M : Type*} [AddCommMonoid M] [Module k M]
    (n : ℤ) (m : M) (r : RatFunc k) :
    coefficient n (m ⊗ₜ[k] r) = (r : LaurentSeries k).coeff n • m := rfl

/-- Coefficients commute with restriction and with changes of time frames. -/
theorem coefficient_natural {M N : Type*} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] (n : ℤ) (f : M →ₗ[k] N) :
    (coefficient n).comp (f.rTensor (RatFunc k)) = f.comp (coefficient n) := by
  ext m r
  change (r : LaurentSeries k).coeff n • f m = f ((r : LaurentSeries k).coeff n • m)
  exact (f.map_smul _ _).symm

/-- Every Laurent coefficient of a section over the whole base-changed time
chart is the image of a canonical element of the original time algebra. -/
theorem coefficient_in_field (g : A →ₐ[k] K) (u : A ⊗[k] RatFunc k) (n : ℤ) :
    g (coefficient n u) = ((intoField g u : RatFunc K) : LaurentSeries K).coeff n := by
  let lhs : A ⊗[k] RatFunc k →ₗ[k] K := g.toLinearMap.comp (coefficient n)
  let rhs : A ⊗[k] RatFunc k →ₗ[k] K :=
    ((rationalCoefficient (k := K) n).restrictScalars k).comp (intoField g).toLinearMap
  suffices h : lhs = rhs from DFunLike.congr_fun h u
  ext a r
  change g (coefficient n (a ⊗ₜ[k] r)) = ((intoField g (a ⊗ₜ[k] r) : RatFunc K) : LaurentSeries K).coeff n
  simp only [coefficient_tmul, map_smul, intoField, Algebra.TensorProduct.lift_tmul,
    AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [map_mul (algebraMap (RatFunc K) (LaurentSeries K)), RatFunc.algebraMap_eq_C,
    ← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply,
    Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, coeff_extend, Algebra.smul_def, mul_comm]

/-- The embedding of the pencil torus into its function field sends the original
unit coordinate to the rational variable. -/
def fromTorus : LaurentPolynomial K →+* RatFunc K :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem coeff_fromTorus (p : LaurentPolynomial K) (n : ℤ) :
    ((fromTorus p : RatFunc K) : LaurentSeries K).coeff n = p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T i c =>
    rw [show fromTorus (LaurentPolynomial.C c * LaurentPolynomial.T i) =
        RatFunc.C c * (RatFunc.X : RatFunc K)^i by
          simp only [fromTorus, LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val,
            Units.val_mk0]]
    rw [map_mul, ← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply,
      Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow,
      HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single, ← LaurentPolynomial.single_eq_C_mul_T]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : n = i <;> simp [h, eq_comm]

/-- If the generic-pencil trace and the two-chart trace represent the same
rational function, the logarithmic residue on their actual overlap extends
over the original time ring. The residue in the dX/X frame is coefficient 0. -/
theorem torus_residue_regular (g : A →ₐ[k] K) (p : LaurentPolynomial K)
    (u : A ⊗[k] RatFunc k) (h : intoField g u = fromTorus p) :
    g (coefficient 0 u) = p.coeff 0 := by
  rw [coefficient_in_field, h, coeff_fromTorus]

end CycleQ2GenericPencilResidue

end

/-! Regular time one-forms from traces on a generic pencil chart. -/

noncomputable section
namespace CycleQ2GenericPencilResidue

open KaehlerDifferential
open scoped TensorProduct

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {B : Type*} [CommRing B] [Algebra k B] [Algebra (RatFunc k) B] [Algebra A B]
  [IsScalarTower k A B] [IsScalarTower k (RatFunc k) B]
  [Algebra.IsPushout k (RatFunc k) A B]

/-- In the generic pencil algebra B = A ⊗ k(x), extracting the n-th pencil
coefficient of a relative form returns a regular Kähler form on the time chart. -/
def timeCoefficient (n : ℤ) : Ω[B⁄RatFunc k] →ₗ[k] Ω[A⁄k] :=
  (coefficient n).comp ((TensorProduct.comm k (RatFunc k) Ω[A⁄k]).toLinearMap.comp
    (((tensorKaehlerEquivBase k (RatFunc k) A B).symm.restrictScalars k).toLinearMap))

/-- The time coefficient of r(x) times a pulled-back regular time form. -/
theorem timeCoefficient_smul_map (n : ℤ) (r : RatFunc k) (α : Ω[A⁄k]) :
    timeCoefficient n (r • map k (RatFunc k) A B α) = (r : LaurentSeries k).coeff n • α := by
  have ht := tensorKaehlerEquivBase_tmul k (RatFunc k) A B r α
  rw [← ht]
  change coefficient n ((TensorProduct.comm k (RatFunc k) Ω[A⁄k])
    ((tensorKaehlerEquivBase k (RatFunc k) A B).symm ((tensorKaehlerEquivBase k (RatFunc k) A B) _))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.comm_tmul, coefficient_tmul]

/-- A time chart restriction can be applied before or after extracting the
generic-pencil coefficient. Both maps here are the actual Kähler maps. -/
theorem timeCoefficient_natural {A' B' : Type*} [CommRing A'] [CommRing B']
    [Algebra k A'] [Algebra k B'] [Algebra (RatFunc k) B'] [Algebra A' B']
    [IsScalarTower k A' B'] [IsScalarTower k (RatFunc k) B']
    [Algebra.IsPushout k (RatFunc k) A' B']
    [Algebra A A'] [Algebra A B'] [Algebra B B']
    [IsScalarTower k A A'] [IsScalarTower k A B'] [IsScalarTower k B B']
    [IsScalarTower A A' B'] [IsScalarTower A B B'] [IsScalarTower (RatFunc k) B B']
    (n : ℤ) (η : Ω[B⁄RatFunc k]) :
    map k k A A' (timeCoefficient n η) =
      timeCoefficient n (map (RatFunc k) (RatFunc k) B B' η) := by
  let F := RatFunc k
  have square : ∀ α : Ω[A⁄k],
      map F F B B' (map k F A B α) = map k F A' B' (map k k A A' α) := by
    let lhs : Ω[A⁄k] →ₗ[A] Ω[B'⁄F] :=
      ((map F F B B').restrictScalars A).comp (map k F A B)
    let rhs : Ω[A⁄k] →ₗ[A] Ω[B'⁄F] :=
      ((map k F A' B').restrictScalars A).comp (map k k A A')
    suffices h : lhs = rhs from fun α => DFunLike.congr_fun h α
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change map F F B B' (map k F A B (D k A x)) = map k F A' B' (map k k A A' (D k A x))
    simp only [map_D, ← IsScalarTower.algebraMap_apply]
  obtain ⟨z, rfl⟩ := (tensorKaehlerEquivBase k F A B).surjective η
  induction z with
  | tmul r α =>
    rw [tensorKaehlerEquivBase_tmul, timeCoefficient_smul_map,
      (map k k A A').map_smul_of_tower,
      (map F F B B').map_smul_of_tower, square, timeCoefficient_smul_map]
  | add x y hx hy => simp only [map_add, hx, hy]

end CycleQ2GenericPencilResidue

end

noncomputable section
namespace CycleQ2GenericPencilField
open Algebra Polynomial CycleQ2GenericPencilResidue
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Polynomial.algebra Algebra.TensorProduct.rightAlgebra
variable (k R K : Type*) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]

/-- Clearing coefficient denominators and then the polynomial denominator gives the
same rational function field over the original time ring. -/
theorem polynomial_fraction : IsFractionRing R[X] (RatFunc K) := by
  let M : Submonoid R[X] := R⁰.map C
  let : IsLocalization M K[X] := Polynomial.isLocalization R⁰ K
  let N : Submonoid K[X] := K[X]⁰
  let P := IsLocalization.localizationLocalizationSubmodule M N
  let : IsLocalization P (RatFunc K) :=
    IsLocalization.localization_localization_isLocalization M N (RatFunc K)
  exact IsFractionRing.of_semifield_isLocalization P _

open CycleQ2GenericPencilAlgebra (Model model_isLocalization)
private abbrev S := CycleQ2GenericPencilAlgebra.denominators k R

def modelToField : Model k R →+* RatFunc K :=
  let := model_isLocalization k R
  let := polynomial_fraction R K
  IsLocalization.lift (M := S k R) (g := algebraMap R[X] (RatFunc K))
    fun y => by
      have hy : (y : R[X]) ≠ 0 := by
        obtain ⟨p,hp,h⟩ := y.property
        rw [← h]
        exact (FaithfulSMul.algebraMap_injective k[X] R[X]).ne (nonZeroDivisors.ne_zero hp)
      exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R[X] (RatFunc K))).mpr hy)

omit [Algebra k K] [IsScalarTower k R K] in
theorem modelToField_poly (p : R[X]) : modelToField k R K (algebraMap R[X] (Model k R) p) =
    algebraMap R[X] (RatFunc K) p := by
  let := model_isLocalization k R
  exact IsLocalization.lift_eq (M := S k R) (S := Model k R) _ _

omit [Algebra k K] [IsScalarTower k R K] in
theorem model_fraction :
    letI := (modelToField k R K).toAlgebra
    IsFractionRing (Model k R) (RatFunc K) := by
  let := (modelToField k R K).toAlgebra
  let : IsScalarTower R[X] (Model k R) (RatFunc K) :=
    IsScalarTower.of_algebraMap_eq (R := R[X]) (S := Model k R) (A := RatFunc K) (fun p => (modelToField_poly k R K p).symm)
  let := polynomial_fraction R K
  let := model_isLocalization k R
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (S k R) _ _

theorem extend_poly (p : k[X]) :
    extend (K := K) (algebraMap k[X] (RatFunc k) p) =
      algebraMap K[X] (RatFunc K) (p.map (algebraMap k K)) := by
  have hφ : k[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapAlg k K) := by
    rintro q hq
    exact mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr (nonZeroDivisors.ne_zero hq))
  change RatFunc.map (Polynomial.mapAlg k K) hφ (algebraMap k[X] (RatFunc k) p) = _
  have h := RatFunc.map_apply_div (Polynomial.mapAlg k K) hφ p 1
  simpa only [map_one, div_one, Polynomial.mapAlg_eq_map] using h

theorem modelToField_parameter (f : RatFunc k) :
    modelToField k R K (algebraMap (RatFunc k) (Model k R) f) = extend f := by
  suffices h : (modelToField k R K).comp (algebraMap (RatFunc k) (Model k R)) =
      (extend (k := k) (K := K)).toRingHom from DFunLike.congr_fun h f
  apply IsLocalization.ringHom_ext k[X]⁰
  apply RingHom.ext
  intro p
  change modelToField k R K (algebraMap (RatFunc k) (Model k R)
      (algebraMap k[X] (RatFunc k) p)) = extend (algebraMap k[X] (RatFunc k) p)
  rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) (Model k R),
    IsScalarTower.algebraMap_apply k[X] R[X] (Model k R), modelToField_poly, extend_poly]
  change algebraMap K[X] (RatFunc K) ((p.map (algebraMap k R)).map (algebraMap R K)) = _
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k R K]

theorem modelToField_tmul (r : R) (f : RatFunc k) :
    modelToField k R K (Polynomial.C r ⊗ₜ[k[X]] f) = intoField
      (IsScalarTower.toAlgHom k R K) (r ⊗ₜ[k] f) := by
  rw [show ((C r) ⊗ₜ[k[X]] f) =
      (algebraMap R[X] (Model k R) (C r)) * algebraMap (RatFunc k) (Model k R) f by
      change (_ ⊗ₜ _) = (_ ⊗ₜ (1 : RatFunc k)) * ((1 : R[X]) ⊗ₜ _)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl, map_mul, modelToField_poly,
    modelToField_parameter, intoField, Algebra.TensorProduct.lift_tmul]
  change algebraMap K[X] (RatFunc K) ((C r).map (algebraMap R K)) * _ = _
  rw [Polynomial.map_C, RatFunc.algebraMap_C]
  rfl

/-- The same coefficient inclusion used for Laurent residues makes K(t) the
fraction field of the full time chart after base change from k to k(t). -/
theorem intoField_isFractionRing :
    letI := (intoField (IsScalarTower.toAlgHom k R K)).toRingHom.toAlgebra
    IsFractionRing (R ⊗[k] RatFunc k) (RatFunc K) := by
  let := (intoField (IsScalarTower.toAlgHom k R K)).toRingHom.toAlgebra
  let := (modelToField k R K).toAlgebra
  let := model_fraction k R K
  let e := Algebra.IsPushout.cancelBaseChangeAlg k R k[X] R[X] (RatFunc k)
  apply IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv
  intro x
  change intoField _ x = modelToField k R K (e.symm x)
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    rw [show e.symm (r ⊗ₜ[k] f) = C r ⊗ₜ[k[X]] f from
      Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul k R k[X] R[X] (RatFunc k) r f]
    exact (modelToField_tmul k R K r f).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end CycleQ2GenericPencilField

end

noncomputable section
namespace CycleQ2GenericPencilResidue

open KaehlerDifferential
open scoped TensorProduct LaurentSeries KaehlerDifferential

variable {k K A B : Type*} [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra (RatFunc k) B]
  [Algebra A B] [IsScalarTower k A B] [IsScalarTower k (RatFunc k) B]
  [Algebra.IsPushout k (RatFunc k) A B]

/-- Scalar in the regular time frame of a relative one-form on the generic pencil.
The tensor factors keep the time ring first and the pencil parameter second,
as in the common function field map. -/
def framedTimeForm (e : Ω[A⁄k] ≃ₗ[A] A) (η : Ω[B⁄RatFunc k]) : A ⊗[k] RatFunc k :=
  (((e.toLinearMap.restrictScalars k).rTensor (RatFunc k))
    ((TensorProduct.comm k (RatFunc k) Ω[A⁄k])
      ((tensorKaehlerEquivBase k (RatFunc k) A B).symm η)))

/-- In a time frame, taking a Laurent coefficient of an intrinsic differential
agrees with taking the Laurent coefficient of its scalar in the common field. -/
theorem timeCoefficient_in_field (e : Ω[A⁄k] ≃ₗ[A] A) (g : A →ₐ[k] K)
    (η : Ω[B⁄RatFunc k]) (n : ℤ) :
    g (e (timeCoefficient n η)) =
      ((intoField g (framedTimeForm e η) : RatFunc K) : LaurentSeries K).coeff n := by
  rw [← coefficient_in_field]
  apply congrArg g
  exact (DFunLike.congr_fun
    (coefficient_natural n (e.toLinearMap.restrictScalars k)) _).symm

/-- If the traced one-form has the displayed Laurent representative on the pencil
torus, its logarithmic residue is the generic value of the regular time one-form
obtained by coefficient extraction. For an injective time-chart map this regular
one-form is unique. -/
theorem torus_residue_unique_timeForm (e : Ω[A⁄k] ≃ₗ[A] A) (g : A →ₐ[k] K)
    (hg : Function.Injective g) (η : Ω[B⁄RatFunc k]) (p : LaurentPolynomial K)
    (h : intoField g (framedTimeForm e η) = fromTorus p) :
    ∃! α : Ω[A⁄k], g (e α) = p.coeff 0 := by
  have hη : g (e (timeCoefficient 0 η)) = p.coeff 0 := by
    rw [timeCoefficient_in_field, h, coeff_fromTorus]
  exact ⟨timeCoefficient 0 η, hη, fun α hα => e.injective (hg (hα.trans hη.symm))⟩

end CycleQ2GenericPencilResidue
end

#print axioms CycleQ2GenericPencilResidue.torus_residue_unique_timeForm

#print axioms CycleQ2GenericPencilAlgebra.chartInputs
#print axioms CycleQ2GenericPencilAlgebra.chartMap_finite
#print axioms CycleQ2PencilGenericFactors.finite_app_trace
#print axioms CycleQ2GenericPencilResidue.torus_residue_regular
#print axioms CycleQ2GenericPencilResidue.timeCoefficient_natural
#print axioms CycleQ2GenericPencilField.intoField_isFractionRing
