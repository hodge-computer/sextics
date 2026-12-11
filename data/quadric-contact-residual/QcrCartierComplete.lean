import Proposal.QcrCartierClosing
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Normalized projection components and reduced chart regularity

The image of a finite unramified projection algebra in a component field is
normal. Identifying its fraction field allows comparison with the integral
closure, which is needed by the characteristic-positive regularity theorem.

This gives ordinary chart 0 residue vanishing outside finitely many primes.
Both projection charts have integral étale models away from branch polynomials.
The generic fibers of the two charts are identified through inversion, and
differential traces of regular forms have polynomial coefficients in either
chart coordinate. Residue assembly continues in `QcrCartierSealed`.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierComplete

open QcrCartierClosing QcrCartierFinal QcrCartierCurveModP QcrCartierNonexact
open QcrTraceFormInstance QcrTraceForm QcrPfaffianFamily QcrPfaffianSeed QcrCurveIncidence
open HodgeComputer.CechDeRham
open scoped TensorProduct BigOperators AlgebraMonoidAlgebra

section ResidueSum

variable (K F B : Type) [CommRing K] [Field F] [CommRing B]
variable [Algebra K F] [Algebra K B] [Algebra F B] [IsScalarTower K F B]
variable [Algebra.Etale F B] [Module.Finite F B] [IsReduced B]
variable [Fintype (MaximalSpectrum B)]

local instance (P : MaximalSpectrum B) : Field (B ⧸ P.asIdeal) :=
  Ideal.Quotient.field P.asIdeal
local instance : Algebra.FinitePresentation F B := Algebra.Etale.finitePresentation
local instance : Algebra.FiniteType F B := Algebra.FiniteType.of_finitePresentation
local instance : Algebra.EssFiniteType F B := Algebra.EssFiniteType.of_finiteType F B
local instance (P : MaximalSpectrum B) : Algebra.EssFiniteType F (B ⧸ P.asIdeal) :=
  inferInstance
local instance (P : MaximalSpectrum B) : IsScalarTower K F (B ⧸ P.asIdeal) :=
  Ideal.Quotient.isScalarTower K F P.asIdeal
local instance (P : MaximalSpectrum B) : Algebra.IsSeparable F (B ⧸ P.asIdeal) :=
  Algebra.FormallyUnramified.isSeparable F _

private theorem finiteAlgebraDiffTrace_eq_residue_sum
    (r : ℕ) (ω : deRhamModule K B r) :
    finiteAlgebraDiffTrace K F B r ω =
      ∑ P : MaximalSpectrum B, finiteDiffTrace K F (B ⧸ P.asIdeal) r
        (deRhamMap (Ideal.Quotient.mkₐ K P.asIdeal) r ω) := by
  have : IsArtinianRing B := IsArtinianRing.of_finite F B
  exact finiteAlgebraDiffTrace_eq_sum_of_equiv_pi K F B
    (fun P : MaximalSpectrum B ↦ B ⧸ P.asIdeal)
    ((IsArtinianRing.equivPi B).restrictScalars F) r ω

end ResidueSum

section GenericComponent

variable (R F A E : Type) [CommRing R] [IsDomain R] [Field F] [CommRing A] [Field E]
variable [Algebra R F] [IsFractionRing R F] [Algebra R A] [Algebra R E]

/-- The map from a finite projection chart to a field component of its generic fiber. -/
private def genericComponentMap (q : F ⊗[R] A →ₐ[R] E) : A →ₐ[R] E :=
  q.comp Algebra.TensorProduct.includeRight

/-- Surjectivity on the generic fiber identifies the fraction field of the
chart's image; no choice of an integral basis is required. -/
private theorem isFractionRing_genericComponent_range [FaithfulSMul R E]
    (q : F ⊗[R] A →ₐ[R] E) (hq : Function.Surjective q) :
    IsFractionRing (genericComponentMap R F A E q).range E := by
  let f := genericComponentMap R F A E q
  apply IsFractionRing.of_field
  intro z
  obtain ⟨w, rfl⟩ := hq z
  obtain ⟨⟨a, s⟩, hs⟩ :=
    IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R F A 1) w
  have hsE : algebraMap R E s * q w = f a := by
    have h := congrArg q hs
    simpa only [f, genericComponentMap, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply, Submonoid.smul_def, Algebra.smul_def,
      map_mul, q.commutes, TensorProduct.mk_apply] using h
  have hs0 : algebraMap R E s ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R E)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
  refine ⟨f.rangeRestrict a, algebraMap R f.range s, ?_⟩
  change q w = f a / algebraMap R E s
  exact (eq_div_iff hs0).mpr (by simpa only [mul_comm] using hsE)

end GenericComponent

private theorem ratFunc_tensor_etale_of_finite_reduced
    (L A : Type) [Field L] [CharZero L] [CommRing A] [Algebra (Polynomial L) A]
    [Module.Finite (Polynomial L) A] [IsReduced A] :
    Algebra.Etale (RatFunc L) ((RatFunc L) ⊗[Polynomial L] A) := by
  let B := (RatFunc L) ⊗[Polynomial L] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization ((nonZeroDivisors (Polynomial L)).map
      (algebraMap (Polynomial L) A)) B :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors (Polynomial L))
      (RatFunc L)).mpr inferInstance
  have : IsReduced B := isReduced_localizationPreserves
    ((nonZeroDivisors (Polynomial L)).map
      (algebraMap (Polynomial L) A)) B inferInstance
  exact etale_of_finite_reduced_charZero (RatFunc L) B

/-- A finite unramified domain model already is the normalization in its
fraction field, and its normalization is finite étale over the Dedekind base. -/
private theorem integralClosure_etale_of_unramified_range
    (R A E : Type) [CommRing R] [IsDedekindDomain R] [CommRing A] [Field E]
    [Algebra R A] [Algebra R E] [FaithfulSMul R E]
    [Module.Finite R A] [Algebra.FormallyUnramified R A]
    (f : A →ₐ[R] E) [IsFractionRing f.range E] :
    Algebra.Etale R (integralClosure R E) := by
  let D := f.range
  let : CommRing D := inferInstance
  have : Module.Finite R D :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  have : Algebra.FormallyUnramified R D :=
    Algebra.FormallyUnramified.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : IsDedekindDomain D := IsDedekindDomain.of_formallyUnramified R D
  have : IsIntegralClosure D R E := IsIntegralClosure.of_isIntegrallyClosed D R E
  have : Algebra.FinitePresentation R D :=
    (Algebra.FinitePresentation.of_finiteType (R := R) (A := D)).mp inferInstance
  have : Algebra.Etale R D := Algebra.Etale.of_formallyUnramified_of_flat
  exact Algebra.Etale.of_equiv (IsIntegralClosure.equiv R D E (integralClosure R E))

/-- Étaleness of the localized normalization gives the precise local
normalization condition used by the differential-trace regularity theorem. -/
private theorem normalization_etale_atPrime_away
    (R S E : Type) [CommRing R] [CommRing S] [Field E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    (g : R) [IsLocalization.Away g S]
    [Algebra.FormallyEtale S (integralClosure S E)]
    (v : IsDedekindDomain.HeightOneSpectrum (integralClosure R E))
    (hv : g ∉ v.asIdeal.under R) :
    letI : CommRing (integralClosure R E) := inferInstance
    Algebra.FormallyEtale R (Localization.AtPrime v.asIdeal) := by
  let B := integralClosure R E
  let : CommRing B := inferInstance
  let C := integralClosure S E
  let : CommRing C := inferInstance
  have hBC : B ≤ C.restrictScalars R := fun _ hx ↦ hx.tower_top
  let inc : B →ₐ[R] C := Subalgebra.inclusion hBC
  let : Algebra B C := inc.toRingHom.toAlgebra
  let : Module R C := @Algebra.toModule R C _ _ inferInstance
  let : Module B C := @Algebra.toModule B C _ _ inferInstance
  let : SMul R C := @Algebra.toSMul R C _ _ inferInstance
  let : SMul B C := @Algebra.toSMul B C _ _ inferInstance
  let : Module B E := @Algebra.toModule B E _ _ inferInstance
  let : Module C E := @Algebra.toModule C E _ _ inferInstance
  have : IsScalarTower R B C :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := B) (A := C)
      fun r ↦ (inc.commutes r).symm
  have : IsScalarTower B C E :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := C) (A := E) fun _ ↦ rfl
  have huE : IsUnit (algebraMap R E g) := by
    rw [IsScalarTower.algebraMap_apply R S E]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) g).map (algebraMap S E)
  have : IsLocalization.Away (algebraMap R E g) E :=
    IsLocalization.self (Submonoid.powers_le.mpr huE)
  have : IsLocalization.Away (algebraMap R B g) C :=
    IsLocalization.Away.integralClosure (S := E) (Rf := S) (Sf := E) g
  let T := Localization.AtPrime v.asIdeal
  have huT : IsUnit (algebraMap B T (algebraMap R B g)) :=
    IsLocalization.map_units (M := v.asIdeal.primeCompl) T ⟨algebraMap R B g, hv⟩
  let lift : C →+* T := IsLocalization.Away.lift (algebraMap R B g) huT
  let : Algebra C T := lift.toAlgebra
  let : Module B T := @Algebra.toModule B T _ _ inferInstance
  let : Module R T := @Algebra.toModule R T _ _ inferInstance
  let : Module C T := @Algebra.toModule C T _ _ inferInstance
  let : SMul B T := @Algebra.toSMul B T _ _ inferInstance
  let : SMul R T := @Algebra.toSMul R T _ _ inferInstance
  let : SMul C T := @Algebra.toSMul C T _ _ inferInstance
  have : IsScalarTower B C T :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := C) (A := T)
      fun b ↦ (IsLocalization.Away.lift_eq (algebraMap R B g) huT b).symm
  have : IsScalarTower R C T :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := C) (A := T) fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R B T, IsScalarTower.algebraMap_apply B C T,
        ← IsScalarTower.algebraMap_apply R B C]
  have : IsLocalization (v.asIdeal.primeCompl.map (algebraMap B C)) T :=
    IsLocalization.isLocalization_of_submonoid_le C T
      (Submonoid.powers (algebraMap R B g)) v.asIdeal.primeCompl
      (Submonoid.powers_le.mpr hv)
  have : Algebra.FormallyEtale C T :=
    Algebra.FormallyEtale.of_isLocalization (v.asIdeal.primeCompl.map (algebraMap B C))
  have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_isLocalization (.powers g)
  have : Algebra.FormallyEtale R C := Algebra.FormallyEtale.comp R S C
  exact Algebra.FormallyEtale.comp R C T

/-- A component of a generically finite projection inherits normalization
étaleness away from any polynomial on whose complement the projection is étale. -/
private theorem normalization_etale_away_of_genericComponent
    (R F A E : Type) [CommRing R] [IsDedekindDomain R] [Field F] [CommRing A] [Field E]
    [Algebra R F] [IsFractionRing R F] [Algebra R A] [Module.Finite R A]
    [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (g : R) (hg : g ≠ 0)
    (hEt : Algebra.Etale (Localization.Away g) ((Localization.Away g) ⊗[R] A))
    (q : F ⊗[R] A →ₐ[F] E) (hq : Function.Surjective q)
    (v : IsDedekindDomain.HeightOneSpectrum (integralClosure R E))
    (hv : g ∉ v.asIdeal.under R) :
    letI : CommRing (integralClosure R E) := inferInstance
    Algebra.FormallyEtale R (Localization.AtPrime v.asIdeal) := by
  let S := Localization.Away g
  have hM : Submonoid.powers g ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg)
  let : Algebra S F := IsLocalization.localizationAlgebraOfSubmonoidLe S F
    (.powers g) (nonZeroDivisors R) hM
  have : IsScalarTower R S F :=
    IsLocalization.localization_isScalarTower_of_submonoid_le S F
      (.powers g) (nonZeroDivisors R) hM
  have : IsFractionRing S F := IsFractionRing.isFractionRing_of_isLocalization (.powers g) S F hM
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  have : IsDedekindDomain S := IsLocalization.isDedekindDomain R hM S
  let : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
  have : IsScalarTower S F E :=
    IsScalarTower.of_algebraMap_eq (R := S) (S := F) (A := E) fun _ ↦ rfl
  have : IsScalarTower R S E :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := S) (A := E) fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R F E, IsScalarTower.algebraMap_apply R S F]
      rfl
  have : FaithfulSMul S E := (faithfulSMul_iff_algebraMap_injective S E).mpr
    ((algebraMap F E).injective.comp (IsFractionRing.injective S F))
  let A' := S ⊗[R] A
  let e : F ⊗[S] A' ≃ₐ[F] F ⊗[R] A :=
    Algebra.TensorProduct.cancelBaseChange R S F F A
  let q' : F ⊗[S] A' →ₐ[S] E := (q.comp e.toAlgHom).restrictScalars S
  have hq' : Function.Surjective q' := hq.comp e.surjective
  have : IsFractionRing (genericComponentMap S F A' E q').range E :=
    isFractionRing_genericComponent_range S F A' E q' hq'
  have : Algebra.Etale S A' := hEt
  have : Algebra.Etale S (integralClosure S E) :=
    integralClosure_etale_of_unramified_range S A' E (genericComponentMap S F A' E q')
  exact normalization_etale_atPrime_away R S E g v hv

section DifferentialTraceNaturality

variable (K F F' A A' : Type) [CommRing K] [CommRing F] [CommRing F']
variable [CommRing A] [CommRing A']
variable [Algebra K F] [Algebra K F'] [Algebra K A] [Algebra K A']
variable [Algebra F A] [Algebra F' A'] [IsScalarTower K F A] [IsScalarTower K F' A']
variable [Algebra.FormallyEtale F A] [Algebra.FormallyEtale F' A']

/-- Differential trace is natural under compatible isomorphisms of the base
and extension algebras, including inversion of a projection coordinate. -/
theorem finiteAlgebraDiffTrace_map_equiv
    (eF : F ≃ₐ[K] F') (eA : A ≃ₐ[K] A')
    (hc : eA.toAlgHom.comp (IsScalarTower.toAlgHom K F A) =
      (IsScalarTower.toAlgHom K F' A').comp eF.toAlgHom)
    (r : ℕ) (ω : deRhamModule K A r) :
    finiteAlgebraDiffTrace K F' A' r (deRhamMap eA.toAlgHom r ω) =
      deRhamMap eF.toAlgHom r (finiteAlgebraDiffTrace K F A r ω) := by
  have htrace (a : A) : Algebra.trace F' A' (eA a) = eF (Algebra.trace F A a) := by
    have h := Algebra.trace_eq_of_equiv_equiv eF.toRingEquiv eA.toRingEquiv
      (by
        apply RingHom.ext
        intro f
        exact (AlgHom.congr_fun hc f).symm) a
    exact (eF.symm_apply_eq).mp h.symm
  have hmap (η : deRhamModule K F r) :
      deRhamMap eA.toAlgHom r (deRhamMap (IsScalarTower.toAlgHom K F A) r η) =
        deRhamMap (IsScalarTower.toAlgHom K F' A') r (deRhamMap eF.toAlgHom r η) := by
    rw [← deRhamMap_comp_apply, hc, deRhamMap_comp_apply]
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F A r).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul a η =>
    rw [deRhamModuleBaseChange_tmul, deRhamMap_smul, hmap,
      finiteAlgebraDiffTrace_smul_map, finiteAlgebraDiffTrace_smul_map,
      deRhamMap_smul]
    exact congrArg (fun c : F' ↦ c • deRhamMap eF.toAlgHom r η) (htrace a)
  | add x y hx hy => simp only [map_add, hx, hy]

end DifferentialTraceNaturality

private lemma deRhamMap_exteriorMulti {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (r : ℕ)
    (v : Fin r → KaehlerDifferential K A) :
    deRhamMap f r (exteriorPower.ιMulti A r v) =
      exteriorPower.ιMulti B r (fun i ↦ kaehlerMap f (v i)) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A r v) =
    ExteriorAlgebra.ιMulti B r (fun i ↦ kaehlerMap f (v i))
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1

private theorem deRhamMap_factor
    {K A B C D : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (e : A →ₐ[K] B) (res : B →ₐ[K] C) (q : C →ₐ[K] D) (f : A →ₐ[K] D)
    (hc : q.comp (res.comp e) = f) (r : ℕ) (θ : deRhamModule K A r) :
    deRhamMap q r (deRhamMap res r (deRhamMap e r θ)) = deRhamMap f r θ := by
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply, AlgHom.comp_assoc, hc]

private theorem deRhamMap_factor_property
    {K A B C D : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (e : A ≃ₐ[K] B) (res : B →ₐ[K] C) (q : C →ₐ[K] D) (f : A →ₐ[K] D)
    (hc : q.comp (res.comp e.toAlgHom) = f) (r : ℕ)
    (P : deRhamModule K D r → Prop)
    (hP : ∀ θ, P (deRhamMap f r θ)) (θ : deRhamModule K B r) :
    P (deRhamMap q r (deRhamMap res r θ)) := by
  obtain ⟨θ₀, rfl⟩ := (deRhamFormEquiv K _ e r).surjective θ
  change P (deRhamMap q r (deRhamMap res r (deRhamMap e.toAlgHom r θ₀)))
  rw [deRhamMap_factor e.toAlgHom res q f hc]
  exact hP θ₀

private theorem projectionExpand_zero_of_polynomial
    (K L : Type) [CommRing K] [Field L] [Algebra K L]
    (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))
    (η : deRhamModule K (RatFunc L) 3)
    (h : ∃ P : Polynomial L, projectionRatFuncTopCoord K L b η =
      algebraMap (Polynomial L) (RatFunc L) P) (n : ℤ) (hn : n < 0) :
    (projectionRatFuncExpand K L b η).coeff n = 0 := by
  obtain ⟨P, hP⟩ := h
  rw [projectionRatFuncExpand_coeff, hP,
    projectionLaurentCoefficient_polynomial K L P n hn, zero_smul]

private theorem coord_map_eq
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (coord : M →ₗ[R] R) (v : M) (φ : M → M) (σ : R →+* R) (c : R)
    (hspan : ∀ η, η = coord η • v) (hnorm : coord v = 1)
    (hsmul : ∀ a η, φ (a • η) = σ a • φ η) (hv : φ v = c • v) (η : M) :
    coord (φ η) = c * σ (coord η) := by
  calc
    coord (φ η) = coord (φ (coord η • v)) := congrArg (fun ω ↦ coord (φ ω)) (hspan η)
    _ = σ (coord η) * c := by
      rw [hsmul, hv, smul_smul, map_smul, hnorm, smul_eq_mul, mul_one]
    _ = c * σ (coord η) := mul_comm _ _

private theorem basis_singleton_span
    {ι R M : Type} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) (hi : ∀ i, i = i₀) (η : M) :
    η = b.coord i₀ η • b i₀ := by
  classical
  calc
    η = ∑ i, b.repr η i • b i := (b.sum_repr η).symm
    _ = b.coord i₀ η • b i₀ := Finset.sum_eq_single i₀
      (fun i _ h ↦ (h (hi i)).elim) (fun h ↦ (h (Finset.mem_univ i₀)).elim)

-- Share the concrete ring structures instead of repeatedly elaborating their presentations.
local instance : Field PfaffianField := inferInstance
local instance : CommRing PfaffianField := inferInstance
local instance (p : ℕ) [Fact p.Prime] : Field (GenericFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] : Field (PfaffianFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] : CommRing (GenericFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] : CommRing (PfaffianFieldModP p) := inferInstance

local instance (p : ℕ) [Fact p.Prime] : CommRing (Polynomial (PfaffianFieldModP p)) :=
  inferInstance
local instance (p : ℕ) [Fact p.Prime] : Field (RatFunc (PfaffianFieldModP p)) :=
  inferInstance
local instance (p : ℕ) [Fact p.Prime] : CommRing (RatFunc (PfaffianFieldModP p)) :=
  inferInstance
local instance (p : ℕ) [Fact p.Prime] (i : Fin 2) :
    CommRing (Family.AffineRing (parametersModP p) i) := inferInstance
local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Algebra (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) := inferInstance
local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (i : Fin 2) :
    Algebra (GenericFieldModP p) (Family.AffineRing (parametersModP p) i) := inferInstance

local instance (R : Type) [CommRing R] (t : Fin 42 → R) (i : Fin 2) :
    Module (Polynomial R) (Family.AffineRing t i) :=
  @Algebra.toModule (Polynomial R) (Family.AffineRing t i) _ _
    (Family.projectionAlgebra t i)

local instance (p : ℕ) [Fact p.Prime] :
    Algebra (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] :
    IsFractionRing (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] : CharP (PfaffianFieldModP p) p := inferInstance
local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Algebra (GenericFieldModP p) (PfaffianFieldModP p) := inferInstance

local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    SMul (GenericFieldModP p) (PfaffianFieldModP p) :=
  @Algebra.toSMul _ _ _ _ inferInstance
local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    SMul (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) :=
  @Algebra.toSMul _ _ _ _ inferInstance
local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (i : Fin 2) :
    SMul (GenericFieldModP p) (Family.AffineRing (parametersModP p) i) :=
  @Algebra.toSMul _ _ _ _ inferInstance
local instance (R : Type) [CommRing R] (t : Fin 42 → R) (i : Fin 2) :
    SMul (Polynomial R) (Family.AffineRing t i) :=
  @Algebra.toSMul _ _ _ _ inferInstance

set_option allowUnsafeReducibility true in
attribute [local irreducible] Family.curveScheme

-- Avoid unfolding geometric presentations during differential and algebra transport.
attribute [local irreducible] curveToKModP Family.chartOpen Family.affineIdeal
  genericToPfaffianModP pfaffianKaehlerBasisModP genericToPfaffian
  projectionDiscriminantZ dPhi_sub_Z curveSpreadToComplex curveProjectionToComplex
  finiteAlgebraDiffTrace finiteDiffTrace projectionRatFuncTopCoord projectionRatFuncExpand
  TameProjection.ratFuncBasis3 TameProjection.ratFuncTopForm
  deRhamMap deRhamAlgMap deRhamModuleBaseChange chartSecEquiv genericFiberMapModP
  Family.changeChart Family.transition Family.projectionBaseChangeEquivTo Family.structureMap
  Family.projection Family.coordinate

section ReducedComponents

variable (p : ℕ) [Fact p.Prime]

/-- Nonvanishing of the integral projection determinant gives finiteness on
both reduced charts. -/
private theorem finite_chart_of_projection_ne_zero
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (i : Fin 2) : Module.Finite (Polynomial (PfaffianFieldModP p)) (Family.AffineRing (parametersModP p) i) := by
  apply finite_chart_modP p _ i
  have hdet := projectionDiscriminant_naturality (integerParametersModP p)
  simp only [integerParametersModP_X] at hdet
  rw [hdet]
  apply isUnit_iff_ne_zero.mpr
  exact fun h ↦ hP (IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
    (h.trans (map_zero _).symm))

end ReducedComponents

section InverseProjection

variable (L : Type) [Field L]

private def inversePolynomialMap : Polynomial L →ₐ[L] RatFunc L :=
  Polynomial.aeval (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹

private theorem inversePolynomialMap_injective :
    Function.Injective (inversePolynomialMap L) := by
  apply transcendental_iff_injective.mp
  intro h
  have ht : Transcendental L
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) := by
    simpa only [RatFunc.algebraMap_X] using (RatFunc.transcendental_X (K := L))
  exact ht (IsAlgebraic.inv_iff.mp h)

private def inverseRatFuncHom : RatFunc L →ₐ[L] RatFunc L :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (Polynomial L))
    (f := inversePolynomialMap L) fun y ↦
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (inversePolynomialMap_injective L)).mpr
        (nonZeroDivisors.ne_zero y.2))

private theorem inverseRatFuncHom_poly (P : Polynomial L) :
    inverseRatFuncHom L (algebraMap (Polynomial L) (RatFunc L) P) =
      Polynomial.aeval (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ P :=
  IsLocalization.lift_eq _ P

private theorem inverseRatFuncHom_X :
    inverseRatFuncHom L (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) =
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ := by
  rw [inverseRatFuncHom_poly]
  exact Polynomial.aeval_X _

private theorem inverseRatFuncHom_comp :
    (inverseRatFuncHom L).comp (inverseRatFuncHom L) = AlgHom.id L (RatFunc L) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial L))
  apply RingHom.ext
  intro P
  change inverseRatFuncHom L
    (inverseRatFuncHom L (algebraMap (Polynomial L) (RatFunc L) P)) =
      algebraMap (Polynomial L) (RatFunc L) P
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial k c =>
    have hC : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c) =
        algebraMap L (RatFunc L) c := rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hC,
      map_mul, map_mul, map_pow, map_pow, AlgHom.commutes, AlgHom.commutes,
      inverseRatFuncHom_X, map_inv₀, inverseRatFuncHom_X, inv_inv]

/-- Inversion of the projection coordinate, over an arbitrary coefficient field. -/
def projectionInverse : RatFunc L ≃ₐ[L] RatFunc L :=
  AlgEquiv.ofAlgHom (inverseRatFuncHom L) (inverseRatFuncHom L)
    (inverseRatFuncHom_comp L) (inverseRatFuncHom_comp L)

private theorem projectionInverse_poly (P : Polynomial L) :
    projectionInverse L (algebraMap (Polynomial L) (RatFunc L) P) =
      Polynomial.aeval (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ P :=
  inverseRatFuncHom_poly L P

private theorem projectionInverse_X :
    projectionInverse L (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) =
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ :=
  inverseRatFuncHom_X L

private theorem projectionInverse_involutive (r : RatFunc L) :
    projectionInverse L (projectionInverse L r) = r :=
  AlgHom.congr_fun (inverseRatFuncHom_comp L) r

end InverseProjection

attribute [local irreducible] projectionInverse

private theorem deRhamMap_inverse_iota
    (K L : Type) [CommRing K] [Field L] [Algebra K L] (u₀ u₁ : L) :
    deRhamMap ((projectionInverse L).restrictScalars K).toAlgHom 3
      (exteriorPower.ιMulti (RatFunc L) 3
        ![KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₀),
          KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₁),
          KaehlerDifferential.D K (RatFunc L)
            (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)]) =
      -((algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ ^ 2) •
        exteriorPower.ιMulti (RatFunc L) 3
          ![KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₀),
            KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₁),
            KaehlerDifferential.D K (RatFunc L)
              (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)] := by
  let σ := ((projectionInverse L).restrictScalars K).toAlgHom
  let t : RatFunc L := algebraMap (Polynomial L) (RatFunc L) Polynomial.X
  rw [deRhamMap_exteriorMulti]
  let v : Fin 3 → KaehlerDifferential K (RatFunc L) :=
    ![KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₀),
      KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₁),
      KaehlerDifferential.D K (RatFunc L) t]
  have hvec : (fun i ↦ kaehlerMap σ (v i)) =
      Function.update v 2 (-(t⁻¹ ^ 2) • KaehlerDifferential.D K (RatFunc L) t) := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j))) i
    · change kaehlerMap σ (KaehlerDifferential.D K (RatFunc L)
        (algebraMap L (RatFunc L) u₀)) = _
      rw [kaehlerMap_D]
      change KaehlerDifferential.D K (RatFunc L)
        (projectionInverse L (algebraMap L (RatFunc L) u₀)) = _
      rw [AlgEquiv.commutes]
      rfl
    · change kaehlerMap σ (KaehlerDifferential.D K (RatFunc L)
        (algebraMap L (RatFunc L) u₁)) = _
      rw [kaehlerMap_D]
      change KaehlerDifferential.D K (RatFunc L)
        (projectionInverse L (algebraMap L (RatFunc L) u₁)) = _
      rw [AlgEquiv.commutes]
      rfl
    · change kaehlerMap σ (KaehlerDifferential.D K (RatFunc L) t) = _
      rw [kaehlerMap_D]
      change KaehlerDifferential.D K (RatFunc L) (projectionInverse L t) = _
      rw [projectionInverse_X, Derivation.leibniz_inv]
      exact (Function.update_self (2 : Fin 3) _ v).symm
  change exteriorPower.ιMulti (RatFunc L) 3 (fun i ↦ kaehlerMap σ (v i)) =
    -(t⁻¹ ^ 2) • exteriorPower.ιMulti (RatFunc L) 3 v
  rw [hvec, (exteriorPower.ιMulti (RatFunc L) 3).map_update_smul]
  congr 1

private theorem topCoord_inverse_of_basis
    (K L : Type) [CommRing K] [Field L] [Algebra K L]
    (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))
    (basis : Module.Basis (Set.powersetCard (Fin 3) 3) (RatFunc L)
      (deRhamModule K (RatFunc L) 3))
    (hcoord : ∀ η, basis.coord polyTopIdx η = projectionRatFuncTopCoord K L b η)
    (u₀ u₁ : L)
    (hform : basis polyTopIdx = exteriorPower.ιMulti (RatFunc L) 3
      ![KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₀),
        KaehlerDifferential.D K (RatFunc L) (algebraMap L (RatFunc L) u₁),
        KaehlerDifferential.D K (RatFunc L)
          (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)])
    (η : deRhamModule K (RatFunc L) 3) :
    projectionRatFuncTopCoord K L b
      (deRhamMap ((projectionInverse L).restrictScalars K).toAlgHom 3 η) =
      -((algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ ^ 2) *
        projectionInverse L (projectionRatFuncTopCoord K L b η) := by
  have hspan (ω : deRhamModule K (RatFunc L) 3) :
      ω = projectionRatFuncTopCoord K L b ω • basis polyTopIdx := by
    rw [← hcoord]
    exact basis_singleton_span basis polyTopIdx polyTopIdx_eq ω
  have hnorm : projectionRatFuncTopCoord K L b (basis polyTopIdx) = 1 := by
    rw [← hcoord]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hmap : deRhamMap ((projectionInverse L).restrictScalars K).toAlgHom 3
      (basis polyTopIdx) =
      -((algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ ^ 2) • basis polyTopIdx := by
    rw [hform]
    exact deRhamMap_inverse_iota K L u₀ u₁
  exact coord_map_eq _ (basis polyTopIdx)
    (deRhamMap ((projectionInverse L).restrictScalars K).toAlgHom 3)
    (projectionInverse L).toRingHom _ hspan hnorm (deRhamMap_smul _ 3) hmap η

section InverseDifferentials

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

/-- Polynomial trace coefficients in the inverse coordinate have no Laurent
terms above degree `-2` in the original coordinate. -/
theorem projectionExpand_inverse_polynomial
    (η : deRhamModule (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) 3) (P : (Polynomial (PfaffianFieldModP p))) (hP : (projectionRatFuncTopCoord (GenericFieldModP p) (PfaffianFieldModP p) (pfaffianKaehlerBasisModP p)) η = algebraMap (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)) P)
    (n : ℤ) (hn : -2 < n) :
    (projectionRatFuncExpand (GenericFieldModP p) (PfaffianFieldModP p) (pfaffianKaehlerBasisModP p)
      (deRhamMap ((projectionInverse (PfaffianFieldModP p)).restrictScalars (GenericFieldModP p)).toAlgHom 3 η)).coeff n = 0 := by
  have hform := TameProjection.ratFuncTopForm_eq_iota p
  unfold TameProjection.ratFuncTopForm at hform
  simp only [IsScalarTower.algebraMap_apply (MvPolynomial (Fin 42) (ZMod p))
    (PfaffianFieldModP p) (RatFunc (PfaffianFieldModP p))] at hform
  have hinv := topCoord_inverse_of_basis (GenericFieldModP p) (PfaffianFieldModP p)
    (pfaffianKaehlerBasisModP p) (TameProjection.ratFuncBasis3 p)
    (TameProjection.ratFuncBasis3_coord_top p)
    (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) (MvPolynomial.X 40))
    (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) (MvPolynomial.X 41))
    hform η
  rw [projectionRatFuncExpand_coeff, hinv, hP, projectionInverse_poly,
    projectionLaurentCoefficient_atInfinity (GenericFieldModP p) (PfaffianFieldModP p) P n hn, zero_smul]

end InverseDifferentials

section BothProjectionCharts

attribute [local semireducible] Family.affineIdeal

local instance : Algebra CurveSpreadRing PfaffianField := curveSpreadToComplex.toAlgebra

local instance : Module (Polynomial CurveSpreadRing) (RatFunc PfaffianField) :=
  @Algebra.toModule _ _ _ _ inferInstance
local instance : SMul (Polynomial CurveSpreadRing) (RatFunc PfaffianField) :=
  @Algebra.toSMul _ _ _ _ inferInstance

local instance : IsScalarTower (Polynomial CurveSpreadRing)
    (Polynomial PfaffianField) (RatFunc PfaffianField) :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial CurveSpreadRing)
    (S := Polynomial PfaffianField) (A := RatFunc PfaffianField) fun _ ↦ rfl

/-- Both complex projection charts have finite étale generic fibers. -/
private theorem complexProjectionFiber_etale_chart (i : Fin 2) :
    Algebra.Etale (RatFunc PfaffianField)
      ((RatFunc PfaffianField) ⊗[Polynomial PfaffianField]
        Family.AffineRing genericParameters i) := by
  let A := Family.AffineRing genericParameters i
  have : Module.Finite (Polynomial PfaffianField) A := by
    apply Family.finite_of_relations
    intro d hd
    exact generic_homogeneous_mem_projectionBaseIdeal _ (MvPolynomial.isHomogeneous_monomial 1 hd)
  have : IsReduced A := QcrCurveSmooth.curveAffineRing_isReduced i
  exact ratFunc_tensor_etale_of_finite_reduced PfaffianField A

attribute [local irreducible] Family.affineIdeal

private theorem integralProjectionComplex_etale_chart (i : Fin 2) :
    Algebra.Etale (RatFunc PfaffianField)
      ((RatFunc PfaffianField) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters i) := by
  have := complexProjectionFiber_etale_chart i
  exact Algebra.Etale.of_equiv
    (A := (RatFunc PfaffianField) ⊗[Polynomial PfaffianField]
      Family.AffineRing genericParameters i)
    (Family.projectionBaseChangeEquivTo curveSpreadParameters i genericParameters
      curveSpreadToComplex_parameter (RatFunc PfaffianField)).symm

private theorem exists_unramified_projection_spread_chart (i : Fin 2) :
    ∃ g : Polynomial CurveSpreadRing, g ≠ 0 ∧
      Algebra.FormallyUnramified (Localization.Away g)
        ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters i) := by
  let R := Polynomial CurveSpreadRing
  let A := Family.AffineRing curveSpreadParameters i
  let K := FractionRing R
  let C := RatFunc PfaffianField
  let φ : K →+* C := IsFractionRing.lift curveProjectionToComplex_injective
  let : Algebra K C := φ.toAlgebra
  let : Module K C := @Algebra.toModule K C _ _ inferInstance
  let : SMul K C := @Algebra.toSMul K C _ _ inferInstance
  have : IsScalarTower R K C := IsScalarTower.of_algebraMap_eq
    (R := R) (S := K) (A := C) fun x ↦ by
      change algebraMap R C x = IsFractionRing.lift curveProjectionToComplex_injective
        (algebraMap R K x)
      rw [IsFractionRing.lift_algebraMap, curveProjectionToComplex_eq_algebraMap]
  have : Algebra.Etale C (C ⊗[R] A) := integralProjectionComplex_etale_chart i
  let : CommRing (K ⊗[R] A) := inferInstance
  let : Algebra K (K ⊗[R] A) := Algebra.TensorProduct.leftAlgebra
  have : Algebra.FormallyUnramified C (C ⊗[K] (K ⊗[R] A)) :=
    Algebra.FormallyUnramified.of_equiv
      (Algebra.TensorProduct.cancelBaseChange R K C C A).symm
  have : Algebra.FormallyUnramified K (K ⊗[R] A) :=
    Algebra.FormallyUnramified.of_formallyUnramified_tensorProduct_of_faithfullyFlat C
  exact exists_unramified_base_localization R A K

/-- Each of the two integral charts has a finite free étale projection after
inverting one polynomial in its own projection coordinate. -/
private theorem exists_etale_projection_spread_chart (i : Fin 2) :
    ∃ h : Polynomial CurveSpreadRing, h ≠ 0 ∧
      Algebra.Etale (Localization.Away h)
        ((Localization.Away h) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters i) ∧
      Module.Free (Localization.Away h)
        ((Localization.Away h) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters i) := by
  obtain ⟨f, hf, hfree, hfinite⟩ := exists_free_curve_projection_spread i
  obtain ⟨g, hg, hU⟩ := exists_unramified_projection_spread_chart i
  let R := Polynomial CurveSpreadRing
  let A := Family.AffineRing curveSpreadParameters i
  let S := Localization.Away (f * g)
  have hu : IsUnit (algebraMap R S f * algebraMap R S g) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := S) _
  have huf := isUnit_of_mul_isUnit_left hu
  have hug := isUnit_of_mul_isUnit_right hu
  let : Algebra (Localization.Away f) S := (IsLocalization.Away.lift f huf).toAlgebra
  have : IsScalarTower R (Localization.Away f) S :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Localization.Away f) (A := S)
      fun r ↦ (IsLocalization.Away.lift_eq f huf r).symm
  have hF : Module.Free S (S ⊗[R] A) := Module.Free.of_equiv
    (Algebra.TensorProduct.cancelBaseChange R (Localization.Away f) S S A).toLinearEquiv
  have : Module.Flat S (S ⊗[R] A) := Module.Flat.of_free
  have : Algebra.FormallyUnramified S (S ⊗[R] A) :=
    formallyUnramified_baseChange_of_isUnit R A S g hU hug
  have : Algebra.FinitePresentation S (S ⊗[R] A) :=
    (Algebra.FinitePresentation.of_finiteType (R := S) (A := S ⊗[R] A)).mp inferInstance
  have hE : Algebra.Etale S (S ⊗[R] A) := Algebra.Etale.of_formallyUnramified_of_flat
  exact ⟨f * g, mul_ne_zero hf hg, hE, hF⟩

end BothProjectionCharts

/-- The branch polynomial for either chart remains nonzero and has degree
below the characteristic outside the divisors of one nonzero integer. -/
theorem exists_branch_polynomial_good_integer_chart (i : Fin 2) :
    ∃ g : Polynomial CurveSpreadRing, g ≠ 0 ∧
      Algebra.Etale (Localization.Away g)
        ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters i) ∧
      ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
        ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
          (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0),
          letI : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
          let gp := Polynomial.map (curveSpreadToModP p hP) g
          gp ≠ 0 ∧ gp.natDegree < p := by
  obtain ⟨g, hg, hE, _⟩ := exists_etale_projection_spread_chart i
  obtain ⟨N, hN, hgood⟩ := spreadPolynomial_nonvanishing_mod_p projectionDiscriminantZ
    projectionDiscriminantZ_ne_zero g hg
  have hn : (g.natDegree.factorial : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero g.natDegree)
  refine ⟨g, hg, hE, N * (g.natDegree.factorial : ℤ), mul_ne_zero hN hn, fun p _ hp ↦ ?_⟩
  have hpN : ¬ (p : ℤ) ∣ N := fun h ↦ hp (dvd_mul_of_dvd_left h _)
  have hpn : ¬ (p : ℤ) ∣ (g.natDegree.factorial : ℤ) := fun h ↦ hp (dvd_mul_of_dvd_right h _)
  obtain ⟨hdet, hP, hgp⟩ := hgood p hpN
  refine ⟨hdet, hP, ?_⟩
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hdet⟩
  exact ⟨hgp, Polynomial.natDegree_map_le.trans_lt
    (lt_prime_of_not_dvd_factorial g.natDegree p hpn)⟩

attribute [local irreducible] curveSpreadToModP

/-- The étale localization of either integral chart specializes to the
corresponding reduced chart. -/
theorem projectionModP_etale_away_chart
    (i : Fin 2) (g : Polynomial CurveSpreadRing)
    (hg : Algebra.Etale (Localization.Away g)
      ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters i))
    (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0) :
    let S := Localization.Away (Polynomial.map (curveSpreadToModP p hP) g)
    Algebra.Etale S
      (S ⊗[Polynomial (PfaffianFieldModP p)] Family.AffineRing (parametersModP p) i) := by
  let S := Localization.Away (Polynomial.map (curveSpreadToModP p hP) g)
  let : Algebra CurveSpreadRing (PfaffianFieldModP p) := (curveSpreadToModP p hP).toAlgebra
  have : IsScalarTower (Polynomial CurveSpreadRing) (Polynomial (PfaffianFieldModP p)) S :=
    inferInstance
  have hu : IsUnit (algebraMap (Polynomial CurveSpreadRing) S g) := by
    rw [IsScalarTower.algebraMap_apply (Polynomial CurveSpreadRing)
      (Polynomial (PfaffianFieldModP p)) S, polynomial_algebraMap_apply]
    exact IsLocalization.Away.algebraMap_isUnit (S := S) _
  have : Algebra.Etale S
      (S ⊗[Polynomial CurveSpreadRing] Family.AffineRing curveSpreadParameters i) :=
    etale_baseChange_of_isUnit (Polynomial CurveSpreadRing)
      (Family.AffineRing curveSpreadParameters i) S g hg hu
  change Algebra.Etale S
    (S ⊗[Polynomial (PfaffianFieldModP p)] Family.AffineRing (parametersModP p) i)
  exact Algebra.Etale.of_equiv
    (A := S ⊗[Polynomial CurveSpreadRing] Family.AffineRing curveSpreadParameters i)
    (Family.projectionBaseChangeEquivTo curveSpreadParameters i (parametersModP p)
      (curveSpreadToModP_parameter p hP) S)

namespace ProjectionCharts

section

variable (L : Type) [Field L] (params : Fin 42 → L)

/-- The generic fiber of either projection chart, in its own coordinate. -/
private abbrev ProjectionChartFiber (i : Fin 2) := (RatFunc L) ⊗[(Polynomial L)] Family.AffineRing (params) i

local instance projectionChartFiber_commRing (i : Fin 2) : CommRing (ProjectionChartFiber L params i) :=
  inferInstanceAs (CommRing ((RatFunc L) ⊗[(Polynomial L)] Family.AffineRing (params) i))

local instance projectionChartFiber_algebra (i : Fin 2) : Algebra (RatFunc L) (ProjectionChartFiber L params i) :=
  Algebra.TensorProduct.leftAlgebra

local instance (i : Fin 2) : Module (RatFunc L) (ProjectionChartFiber L params i) :=
  @Algebra.toModule (RatFunc L) (ProjectionChartFiber L params i) _ _ (projectionChartFiber_algebra L params i)

private def projectionChartToFiber (i : Fin 2) :
    Family.AffineRing (params) i →ₐ[(Polynomial L)] ProjectionChartFiber L params i := Algebra.TensorProduct.includeRight

private theorem projectionChartToFiber_coordinate (i : Fin 2) :
    projectionChartToFiber L params i (Family.coordinate (params) i) =
      algebraMap (RatFunc L) (ProjectionChartFiber L params i) (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) := by
  have hx : Family.coordinate (params) i =
      algebraMap (Polynomial L) (Family.AffineRing (params) i) Polynomial.X := by
    change Family.coordinate params i = Family.projection params i Polynomial.X
    rw [Family.projection, Polynomial.aeval_X]
  rw [hx, AlgHom.commutes]
  rfl

private theorem projectionChartToFiber_coordinate_isUnit (i : Fin 2) :
    IsUnit (projectionChartToFiber L params i (Family.coordinate (params) i)) := by
  rw [projectionChartToFiber_coordinate]
  apply IsUnit.map
  exact isUnit_iff_ne_zero.mpr fun h ↦ Polynomial.X_ne_zero
    (IsFractionRing.injective (Polynomial L) (RatFunc L) (h.trans (map_zero _).symm))

private def projectionOverlapToFiber (i : Fin 2) :
    Family.OverlapRing (params) i →ₐ[(L)] ProjectionChartFiber L params i :=
  IsLocalization.Away.liftAlgHom (Family.coordinate (params) i)
    (f := (projectionChartToFiber L params i).restrictScalars (L))
    (projectionChartToFiber_coordinate_isUnit L params i)

private theorem projectionOverlapToFiber_localize (i : Fin 2) (a : Family.AffineRing (params) i) :
    projectionOverlapToFiber L params i (Family.localize (params) i a) = projectionChartToFiber L params i a :=
  IsLocalization.Away.lift_eq (Family.coordinate (params) i)
    (g := (projectionChartToFiber L params i).toRingHom)
    (S := Family.OverlapRing (params) i) (projectionChartToFiber_coordinate_isUnit L params i) a

private theorem projectionOverlapToFiber_inverse (i : Fin 2) :
    projectionOverlapToFiber L params i (Family.inverse (params) i) =
      algebraMap (RatFunc L) (ProjectionChartFiber L params i) (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ := by
  let t : (RatFunc L) := algebraMap (Polynomial L) (RatFunc L) Polynomial.X
  have ht : t ≠ 0 := fun h ↦ Polynomial.X_ne_zero
    (IsFractionRing.injective (Polynomial L) (RatFunc L) (h.trans (map_zero _).symm))
  have h := congrArg (projectionOverlapToFiber L params i) (Family.coordinate_mul_inverse (params) i)
  rw [map_mul, map_one, projectionOverlapToFiber_localize,
    projectionChartToFiber_coordinate] at h
  calc
    _ = (algebraMap (RatFunc L) (ProjectionChartFiber L params i) t⁻¹ *
        algebraMap (RatFunc L) (ProjectionChartFiber L params i) t) *
          projectionOverlapToFiber L params i (Family.inverse (params) i) := by
      rw [← map_mul, inv_mul_cancel₀ ht, map_one, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

private def projectionOtherChartToFiber (i : Fin 2) :
    Family.AffineRing (params) (oppositeChart i) →ₐ[(L)] ProjectionChartFiber L params i :=
  (projectionOverlapToFiber L params i).comp (Family.changeChart (params) i)

private theorem projectionOtherChartToFiber_polynomial (i : Fin 2) (P : (Polynomial L)) :
    projectionOtherChartToFiber L params i
      (algebraMap (Polynomial L) (Family.AffineRing (params) (oppositeChart i)) P) =
      algebraMap (RatFunc L) (ProjectionChartFiber L params i) (projectionInverse (L) (algebraMap (Polynomial L) (RatFunc L) P)) := by
  have h : (projectionOtherChartToFiber L params i).comp (Family.projection (params) (oppositeChart i)) =
      ((IsScalarTower.toAlgHom (L) (RatFunc L) (ProjectionChartFiber L params i)).comp
        (projectionInverse (L)).toAlgHom).comp (IsScalarTower.toAlgHom (L) (Polynomial L) (RatFunc L)) := by
    apply Polynomial.algHom_ext
    change projectionOverlapToFiber L params i
      (Family.changeChart (params) i (Family.projection (params) (oppositeChart i) Polynomial.X)) = _
    rw [Family.projection, Polynomial.aeval_X, Family.changeChart_coordinate,
      projectionOverlapToFiber_inverse]
    exact congrArg (algebraMap (RatFunc L) (ProjectionChartFiber L params i)) (projectionInverse_X (L)).symm
  exact AlgHom.congr_fun h P

/-- Change the generic projection coordinate while retaining the coefficient field. -/
private def projectionFiberTransition (i : Fin 2) :
    ProjectionChartFiber L params (oppositeChart i) →ₐ[(L)] ProjectionChartFiber L params i := by
  let B := ProjectionChartFiber L params i
  let fR : (Polynomial L) →+* (RatFunc L) := (projectionInverse (L)).toRingHom.comp (algebraMap (Polynomial L) (RatFunc L))
  have hS : (projectionInverse (L)).toRingHom.comp (algebraMap (Polynomial L) (RatFunc L)) =
      (algebraMap (RatFunc L) (RatFunc L)).comp fR := rfl
  have hT : (projectionOtherChartToFiber L params i).toRingHom.comp
      (algebraMap (Polynomial L) (Family.AffineRing (params) (oppositeChart i))) =
        (algebraMap (RatFunc L) B).comp fR :=
    RingHom.ext (projectionOtherChartToFiber_polynomial L params i)
  let h := (Algebra.TensorProduct.lid (RatFunc L) B).toRingHom.comp
    (Algebra.TensorProduct.mapRingHom fR (projectionInverse (L)).toRingHom
      (projectionOtherChartToFiber L params i).toRingHom hS hT)
  refine { h with commutes' := ?_ }
  intro a
  change Algebra.TensorProduct.lid (RatFunc L) B
    (Algebra.TensorProduct.mapRingHom fR (projectionInverse (L)).toRingHom
      (projectionOtherChartToFiber L params i).toRingHom hS hT
        ((algebraMap (L) (RatFunc L) a) ⊗ₜ[(Polynomial L)] 1)) = algebraMap (L) B a
  rw [Algebra.TensorProduct.mapRingHom_tmul, Algebra.TensorProduct.lid_tmul, map_one]
  change projectionInverse (L) (algebraMap (L) (RatFunc L) a) • (1 : B) = _
  rw [AlgEquiv.commutes, Algebra.smul_def, mul_one]
  rfl

private theorem projectionFiberTransition_tmul (i : Fin 2) (r : (RatFunc L))
    (a : Family.AffineRing (params) (oppositeChart i)) :
    projectionFiberTransition L params i (r ⊗ₜ[(Polynomial L)] a) =
      algebraMap (RatFunc L) (ProjectionChartFiber L params i) (projectionInverse (L) r) *
        projectionOtherChartToFiber L params i a := by
  change Algebra.TensorProduct.lid (RatFunc L) (ProjectionChartFiber L params i)
    (Algebra.TensorProduct.mapRingHom _ _ _ _ _ (r ⊗ₜ[(Polynomial L)] a)) = _
  rw [Algebra.TensorProduct.mapRingHom_tmul, Algebra.TensorProduct.lid_tmul, Algebra.smul_def]
  rfl

private theorem projectionFiberTransition_rat (i : Fin 2) (r : (RatFunc L)) :
    projectionFiberTransition L params i
      (algebraMap (RatFunc L) (ProjectionChartFiber L params (oppositeChart i)) r) =
        algebraMap (RatFunc L) (ProjectionChartFiber L params i) (projectionInverse (L) r) := by
  change projectionFiberTransition L params i (r ⊗ₜ[(Polynomial L)] 1) = _
  rw [projectionFiberTransition_tmul, map_one, mul_one]

private theorem projectionFiberTransition_chart (i : Fin 2)
    (a : Family.AffineRing (params) (oppositeChart i)) :
    projectionFiberTransition L params i (projectionChartToFiber L params (oppositeChart i) a) =
      projectionOtherChartToFiber L params i a := by
  change projectionFiberTransition L params i ((1 : (RatFunc L)) ⊗ₜ[(Polynomial L)] a) = _
  rw [projectionFiberTransition_tmul, map_one, map_one, one_mul]

private theorem projectionFiberTransition_overlap (i : Fin 2) :
    (projectionFiberTransition L params i).comp (projectionOverlapToFiber L params (oppositeChart i)) =
      (projectionOverlapToFiber L params i).comp (Family.transition (params) i) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Family.coordinate (params) (oppositeChart i)))
  apply AlgHom.ext
  intro a
  change projectionFiberTransition L params i
    (projectionOverlapToFiber L params (oppositeChart i) (Family.localize (params) (oppositeChart i) a)) =
      projectionOverlapToFiber L params i (Family.transition (params) i
        (Family.localize (params) (oppositeChart i) a))
  rw [projectionOverlapToFiber_localize, projectionFiberTransition_chart, Family.transition_base]
  rfl

private theorem projectionFiberTransition_other0 (a : Family.AffineRing (params) 0) :
    projectionFiberTransition L params 0 (projectionOtherChartToFiber L params 1 a) =
      projectionChartToFiber L params 0 a := by
  calc
    _ = projectionOverlapToFiber L params 0
        (Family.change0 (params) (Family.change1 (params) (Family.localize (params) 0 a))) := by
      have hb : Family.change1 (params) (Family.localize (params) 0 a) = Family.changeChart (params) 1 a :=
        Family.transition_base (params) 1 a
      rw [hb]
      exact AlgHom.congr_fun (projectionFiberTransition_overlap L params 0) (Family.changeChart (params) 1 a)
    _ = projectionOverlapToFiber L params 0 (Family.localize (params) 0 a) :=
      congrArg (projectionOverlapToFiber L params 0)
        (AlgHom.congr_fun (Family.transition_cycle0 (params)) (Family.localize (params) 0 a))
    _ = _ := projectionOverlapToFiber_localize L params 0 a

private theorem projectionFiberTransition_other1 (a : Family.AffineRing (params) 1) :
    projectionFiberTransition L params 1 (projectionOtherChartToFiber L params 0 a) =
      projectionChartToFiber L params 1 a := by
  calc
    _ = projectionOverlapToFiber L params 1
        (Family.change1 (params) (Family.change0 (params) (Family.localize (params) 1 a))) := by
      have hb : Family.change0 (params) (Family.localize (params) 1 a) = Family.changeChart (params) 0 a :=
        Family.transition_base (params) 0 a
      rw [hb]
      exact AlgHom.congr_fun (projectionFiberTransition_overlap L params 1) (Family.changeChart (params) 0 a)
    _ = projectionOverlapToFiber L params 1 (Family.localize (params) 1 a) :=
      congrArg (projectionOverlapToFiber L params 1)
        (AlgHom.congr_fun (Family.transition_cycle1 (params)) (Family.localize (params) 1 a))
    _ = _ := projectionOverlapToFiber_localize L params 1 a

private theorem projectionFiberTransition_cycle0 :
    (projectionFiberTransition L params 0).comp (projectionFiberTransition L params 1) =
      AlgHom.id (L) (ProjectionChartFiber L params 0) := by
  apply AlgHom.toRingHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro r
    change projectionFiberTransition L params 0 (projectionFiberTransition L params 1
      (algebraMap (RatFunc L) (ProjectionChartFiber L params 0) r)) =
        algebraMap (RatFunc L) (ProjectionChartFiber L params 0) r
    have hinner : projectionFiberTransition L params 1
        (algebraMap (RatFunc L) (ProjectionChartFiber L params 0) r) =
          algebraMap (RatFunc L) (ProjectionChartFiber L params 1) (projectionInverse L r) :=
      projectionFiberTransition_rat L params 1 r
    have houter : projectionFiberTransition L params 0
        (algebraMap (RatFunc L) (ProjectionChartFiber L params 1) (projectionInverse L r)) =
          algebraMap (RatFunc L) (ProjectionChartFiber L params 0) r :=
      (projectionFiberTransition_rat L params 0 (projectionInverse L r)).trans
        (congrArg (algebraMap (RatFunc L) (ProjectionChartFiber L params 0))
          (projectionInverse_involutive L r))
    exact (congrArg (projectionFiberTransition L params 0) hinner).trans houter
  · apply RingHom.ext
    intro a
    change projectionFiberTransition L params 0 (projectionFiberTransition L params 1
      (projectionChartToFiber L params 0 a)) = projectionChartToFiber L params 0 a
    have hinner : projectionFiberTransition L params 1 (projectionChartToFiber L params 0 a) =
        projectionOtherChartToFiber L params 1 a :=
      projectionFiberTransition_chart L params 1 a
    exact (congrArg (projectionFiberTransition L params 0) hinner).trans
      (projectionFiberTransition_other0 L params a)

private theorem projectionFiberTransition_cycle1 :
    (projectionFiberTransition L params 1).comp (projectionFiberTransition L params 0) =
      AlgHom.id (L) (ProjectionChartFiber L params 1) := by
  apply AlgHom.toRingHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro r
    change projectionFiberTransition L params 1 (projectionFiberTransition L params 0
      (algebraMap (RatFunc L) (ProjectionChartFiber L params 1) r)) =
        algebraMap (RatFunc L) (ProjectionChartFiber L params 1) r
    have hinner : projectionFiberTransition L params 0
        (algebraMap (RatFunc L) (ProjectionChartFiber L params 1) r) =
          algebraMap (RatFunc L) (ProjectionChartFiber L params 0) (projectionInverse L r) :=
      projectionFiberTransition_rat L params 0 r
    have houter : projectionFiberTransition L params 1
        (algebraMap (RatFunc L) (ProjectionChartFiber L params 0) (projectionInverse L r)) =
          algebraMap (RatFunc L) (ProjectionChartFiber L params 1) r :=
      (projectionFiberTransition_rat L params 1 (projectionInverse L r)).trans
        (congrArg (algebraMap (RatFunc L) (ProjectionChartFiber L params 1))
          (projectionInverse_involutive L r))
    exact (congrArg (projectionFiberTransition L params 1) hinner).trans houter
  · apply RingHom.ext
    intro a
    change projectionFiberTransition L params 1 (projectionFiberTransition L params 0
      (projectionChartToFiber L params 1 a)) = projectionChartToFiber L params 1 a
    have hinner : projectionFiberTransition L params 0 (projectionChartToFiber L params 1 a) =
        projectionOtherChartToFiber L params 0 a :=
      projectionFiberTransition_chart L params 0 a
    exact (congrArg (projectionFiberTransition L params 1) hinner).trans
      (projectionFiberTransition_other1 L params a)

private def projectionFiberEquiv : ProjectionChartFiber L params 1 ≃ₐ[(L)] ProjectionChartFiber L params 0 :=
  AlgEquiv.ofAlgHom (projectionFiberTransition L params 0) (projectionFiberTransition L params 1)
    (projectionFiberTransition_cycle0 L params) (projectionFiberTransition_cycle1 L params)

private theorem projectionFiber_finrank :
    Module.finrank (RatFunc L) (ProjectionChartFiber L params 1) =
      Module.finrank (RatFunc L) (ProjectionChartFiber L params 0) :=
  Algebra.finrank_eq_of_equiv_equiv (projectionInverse (L)).toRingEquiv
    (projectionFiberEquiv L params).toRingEquiv
    (RingHom.ext fun r ↦ (projectionFiberTransition_rat L params 0 r).symm)

end

end ProjectionCharts

section ProjectionChartFibers

variable (p : ℕ) [Fact p.Prime]

abbrev ProjectionChartFiber (i : Fin 2) :=
  RatFunc (PfaffianFieldModP p) ⊗[Polynomial (PfaffianFieldModP p)]
    Family.AffineRing (parametersModP p) i

instance projectionChartFiber_commRing (i : Fin 2) : CommRing (ProjectionChartFiber p i) :=
  inferInstanceAs (CommRing (RatFunc (PfaffianFieldModP p) ⊗[Polynomial (PfaffianFieldModP p)]
    Family.AffineRing (parametersModP p) i))

instance projectionChartFiber_algebra (i : Fin 2) : Algebra (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) :=
  Algebra.TensorProduct.leftAlgebra

def projectionChartToFiber (i : Fin 2) :
    Family.AffineRing (parametersModP p) i →ₐ[(Polynomial (PfaffianFieldModP p))] ProjectionChartFiber p i :=
  Algebra.TensorProduct.includeRight

def projectionOverlapToFiber (i : Fin 2) :
    Family.OverlapRing (parametersModP p) i →ₐ[(PfaffianFieldModP p)] ProjectionChartFiber p i :=
  ProjectionCharts.projectionOverlapToFiber (PfaffianFieldModP p) (parametersModP p) i

theorem projectionOverlapToFiber_localize (i : Fin 2) (a : Family.AffineRing (parametersModP p) i) :
    projectionOverlapToFiber p i (Family.localize (parametersModP p) i a) = projectionChartToFiber p i a :=
  ProjectionCharts.projectionOverlapToFiber_localize (PfaffianFieldModP p) (parametersModP p) i a

def projectionOtherChartToFiber (i : Fin 2) :
    Family.AffineRing (parametersModP p) (oppositeChart i) →ₐ[(PfaffianFieldModP p)] ProjectionChartFiber p i :=
  ProjectionCharts.projectionOtherChartToFiber (PfaffianFieldModP p) (parametersModP p) i

def projectionFiberTransition (i : Fin 2) :
    ProjectionChartFiber p (oppositeChart i) →ₐ[(PfaffianFieldModP p)] ProjectionChartFiber p i :=
  ProjectionCharts.projectionFiberTransition (PfaffianFieldModP p) (parametersModP p) i

theorem projectionFiberTransition_rat (i : Fin 2) (r : (RatFunc (PfaffianFieldModP p))) :
    projectionFiberTransition p i
      (algebraMap (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p (oppositeChart i)) r) =
        algebraMap (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) (projectionInverse (PfaffianFieldModP p) r) :=
  ProjectionCharts.projectionFiberTransition_rat (PfaffianFieldModP p) (parametersModP p) i r

theorem projectionFiberTransition_chart (i : Fin 2)
    (a : Family.AffineRing (parametersModP p) (oppositeChart i)) :
    projectionFiberTransition p i (projectionChartToFiber p (oppositeChart i) a) =
      projectionOtherChartToFiber p i a :=
  ProjectionCharts.projectionFiberTransition_chart (PfaffianFieldModP p) (parametersModP p) i a

def projectionFiberEquiv : ProjectionChartFiber p 1 ≃ₐ[(PfaffianFieldModP p)] ProjectionChartFiber p 0 :=
  ProjectionCharts.projectionFiberEquiv (PfaffianFieldModP p) (parametersModP p)

theorem projectionFiber_finrank :
    Module.finrank (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p 1) =
      Module.finrank (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p 0) :=
  ProjectionCharts.projectionFiber_finrank (PfaffianFieldModP p) (parametersModP p)

end ProjectionChartFibers

section ChartPolynomialTrace

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (i : Fin 2)

local instance : CommRing (ProjectionChartFiber p i) := inferInstance
local instance : Algebra (GenericFieldModP p) (ProjectionChartFiber p i) := inferInstance
local instance : Algebra (Polynomial (PfaffianFieldModP p)) (ProjectionChartFiber p i) := inferInstance
local instance : Algebra (PfaffianFieldModP p) (ProjectionChartFiber p i) := inferInstance
local instance : Module (GenericFieldModP p) (ProjectionChartFiber p i) :=
  @Algebra.toModule _ _ _ _ inferInstance
local instance : Module (Polynomial (PfaffianFieldModP p)) (ProjectionChartFiber p i) :=
  @Algebra.toModule _ _ _ _ inferInstance
local instance : Module (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) :=
  @Algebra.toModule _ _ _ _ inferInstance
local instance : SMul (GenericFieldModP p) (ProjectionChartFiber p i) :=
  @Algebra.toSMul _ _ _ _ inferInstance
local instance : SMul (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) :=
  @Algebra.toSMul _ _ _ _ inferInstance
local instance : SMul (Polynomial (PfaffianFieldModP p)) (ProjectionChartFiber p i) :=
  @Algebra.toSMul _ _ _ _ inferInstance
local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : CommRing ((ProjectionChartFiber p i) ⧸ P.asIdeal) := inferInstance
local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : Algebra (GenericFieldModP p) ((ProjectionChartFiber p i) ⧸ P.asIdeal) := inferInstance
local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : Algebra (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) := inferInstance
local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : Algebra (Polynomial (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) := inferInstance

local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) :
    Module (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) :=
  @Algebra.toModule _ _ _ _ inferInstance
local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) :
    SMul (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) :=
  @Algebra.toSMul _ _ _ _ inferInstance

local instance : IsScalarTower (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) :=
  IsScalarTower.of_algebraMap_eq (R := (Polynomial (PfaffianFieldModP p))) (S := (RatFunc (PfaffianFieldModP p))) (A := (ProjectionChartFiber p i)) fun _ ↦ rfl

local instance : IsScalarTower (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) :=
  IsScalarTower.of_algebraMap_eq (R := (GenericFieldModP p)) (S := (RatFunc (PfaffianFieldModP p))) (A := (ProjectionChartFiber p i)) fun _ ↦ rfl

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i)]

local instance : Algebra.FinitePresentation (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) := Algebra.Etale.finitePresentation
local instance : Algebra.FiniteType (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) := Algebra.FiniteType.of_finitePresentation
local instance : Algebra.EssFiniteType (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) := Algebra.EssFiniteType.of_finiteType (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i)
local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : Algebra.EssFiniteType (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) :=
  inferInstance

local instance : Module.Free (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) := Module.Free.of_divisionRing _ _

local instance : Module.Finite (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) := Algebra.FormallyUnramified.finite_of_free _ _

local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : Field ((ProjectionChartFiber p i) ⧸ P.asIdeal) :=
  Ideal.Quotient.field P.asIdeal

local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : IsScalarTower (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) :=
  Ideal.Quotient.isScalarTower (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) P.asIdeal

local instance (P : MaximalSpectrum (ProjectionChartFiber p i)) : Algebra.IsSeparable (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) :=
  Algebra.FormallyUnramified.isSeparable (RatFunc (PfaffianFieldModP p)) _

local instance : IsReduced (ProjectionChartFiber p i) := Algebra.FormallyUnramified.isReduced_of_field (RatFunc (PfaffianFieldModP p)) _

local instance : IsArtinianRing (ProjectionChartFiber p i) := IsArtinianRing.of_finite (RatFunc (PfaffianFieldModP p)) _

local instance : Fintype (MaximalSpectrum (ProjectionChartFiber p i)) := Fintype.ofFinite _

/-- Polynomial regularity on an individual separable component of either chart. -/
private theorem projectionChart_component_trace_polynomial
    (g : Polynomial CurveSpreadRing)
    (hg : Algebra.Etale (Localization.Away g)
      ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters i))
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (hgp : Polynomial.map (curveSpreadToModP p hP) g ≠ 0)
    (hgdeg : (Polynomial.map (curveSpreadToModP p hP) g).natDegree < p)
    (hdeg : Module.finrank (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) < p)
    (P : MaximalSpectrum (ProjectionChartFiber p i)) (θ : deRhamModule (GenericFieldModP p) (Family.AffineRing (parametersModP p) i) 3) : ∃ f : (Polynomial (PfaffianFieldModP p)),
    projectionRatFuncTopCoord (GenericFieldModP p) (PfaffianFieldModP p) (pfaffianKaehlerBasisModP p)
      (finiteDiffTrace (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) 3
        (deRhamMap ((Ideal.Quotient.mkₐ (GenericFieldModP p) P.asIdeal).comp
          ((projectionChartToFiber p i).restrictScalars (GenericFieldModP p))) 3 θ)) =
            algebraMap (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)) f := by
  have : Module.Finite (Polynomial (PfaffianFieldModP p)) (Family.AffineRing (parametersModP p) i) := finite_chart_of_projection_ne_zero p hP i
  let E := (ProjectionChartFiber p i) ⧸ P.asIdeal
  let q : (ProjectionChartFiber p i) →ₐ[(RatFunc (PfaffianFieldModP p))] E := Ideal.Quotient.mkₐ (RatFunc (PfaffianFieldModP p)) P.asIdeal
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsScalarTower (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)) E :=
    IsScalarTower.of_algebraMap_eq (R := (Polynomial (PfaffianFieldModP p))) (S := (RatFunc (PfaffianFieldModP p))) (A := E) fun f ↦ by
      change Ideal.Quotient.mk P.asIdeal (algebraMap (Polynomial (PfaffianFieldModP p)) (ProjectionChartFiber p i) f) =
        Ideal.Quotient.mk P.asIdeal (algebraMap (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) (algebraMap (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)) f))
      rw [← IsScalarTower.algebraMap_apply (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i)]
  have hdim : Module.finrank (RatFunc (PfaffianFieldModP p)) E < p :=
    (LinearMap.finrank_le_finrank_of_surjective (f := q.toLinearMap) hq).trans_lt hdeg
  apply TameProjection.topCoord_finiteDiffTrace_mem_polynomial_of_finite p
    (E := E) (A₀ := (Family.AffineRing (parametersModP p) i)) (Polynomial.map (curveSpreadToModP p hP) g) hgp hgdeg hdim
    (normalization_etale_away_of_genericComponent
      (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p))
      (Family.AffineRing (parametersModP p) i) E
      (Polynomial.map (curveSpreadToModP p hP) g) hgp
      (projectionModP_etale_away_chart i g hg p hP) q hq) _ _ θ
  intro f
  change q ((projectionChartToFiber p i) (algebraMap (Polynomial (PfaffianFieldModP p)) (Family.AffineRing (parametersModP p) i) f)) = algebraMap (Polynomial (PfaffianFieldModP p)) E f
  rw [AlgHom.commutes]
  rfl

/-- In either projection coordinate, the trace of a regular chart form has
polynomial top coefficient. -/
theorem projectionChart_trace_polynomial
    (g : Polynomial CurveSpreadRing)
    (hg : Algebra.Etale (Localization.Away g)
      ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters i))
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (hgp : Polynomial.map (curveSpreadToModP p hP) g ≠ 0)
    (hgdeg : (Polynomial.map (curveSpreadToModP p hP) g).natDegree < p)
    (hdeg : Module.finrank (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) < p) (θ : deRhamModule (GenericFieldModP p) (Family.AffineRing (parametersModP p) i) 3) :
    ∃ P : (Polynomial (PfaffianFieldModP p)), projectionRatFuncTopCoord (GenericFieldModP p) (PfaffianFieldModP p) (pfaffianKaehlerBasisModP p)
      (finiteAlgebraDiffTrace (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) 3
        (deRhamMap ((projectionChartToFiber p i).restrictScalars (GenericFieldModP p)) 3 θ)) =
          algebraMap (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)) P := by
  classical
  let coord := projectionRatFuncTopCoord (GenericFieldModP p) (PfaffianFieldModP p) (pfaffianKaehlerBasisModP p)
  let ω := deRhamMap ((projectionChartToFiber p i).restrictScalars (GenericFieldModP p)) 3 θ
  have hcomponent := projectionChart_component_trace_polynomial p i g hg hP hgp hgdeg hdeg
  choose f hf using fun P ↦ hcomponent P θ
  refine ⟨∑ P, f P, (congrArg coord
    (finiteAlgebraDiffTrace_eq_residue_sum (GenericFieldModP p)
      (RatFunc (PfaffianFieldModP p)) (ProjectionChartFiber p i) 3 ω)).trans ?_⟩
  refine (map_sum coord _ _).trans ?_
  refine (Finset.sum_congr rfl ?_).trans (map_sum (algebraMap (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p))) _ _).symm
  intro P _
  exact (congrArg (fun η ↦ coord (finiteDiffTrace (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) ((ProjectionChartFiber p i) ⧸ P.asIdeal) 3 η))
    (deRhamMap_comp_apply (Ideal.Quotient.mkₐ (GenericFieldModP p) P.asIdeal)
      ((projectionChartToFiber p i).restrictScalars (GenericFieldModP p)) 3 θ)).symm.trans (hf P)

end ChartPolynomialTrace

section ChartZeroResidue

attribute [local semireducible] curveToKModP

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

local instance : IsScalarTower (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) :=
  IsScalarTower.of_algebraMap_eq (R := (GenericFieldModP p)) (S := (RatFunc (PfaffianFieldModP p))) (A := CurveFiberModP p) fun _ ↦ rfl

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

variable (g : Polynomial CurveSpreadRing)
variable (hg : Algebra.Etale (Localization.Away g)
  ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
    Family.AffineRing curveSpreadParameters 0))
variable (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
variable (hgp : Polynomial.map (curveSpreadToModP p hP) g ≠ 0)
variable (hgdeg : (Polynomial.map (curveSpreadToModP p hP) g).natDegree < p)
variable (hdeg : Module.finrank (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) < p)

include hg hgp hgdeg hdeg in
/-- The polynomial trace on chart zero has vanishing ordinary residue. -/
private theorem overlapResidueModP_chart0
    (θ : deRhamSec (curveToKModP p) (Family.chartOpen (parametersModP p) 0) 3) :
    overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_left 3 θ) = 0 := by
  let e : (Family.AffineRing (parametersModP p) 0) ≃ₐ[(GenericFieldModP p)] Sec (curveToKModP p) (Family.chartOpen (parametersModP p) 0) :=
    chartSecEquiv (K := (GenericFieldModP p)) (parametersModP p) 0
  rw [overlapResidueModP_eq_coeff]
  have hc : (genericFiberMapModP p).comp
      ((secRes (curveToKModP p) inf_le_left).comp e.toAlgHom) =
        (curveAffineToFiberModP p).restrictScalars (GenericFieldModP p) := by
    apply AlgHom.ext
    intro a
    exact genericFiberMapModP_chart0 p a
  apply deRhamMap_factor_property e (secRes (curveToKModP p) inf_le_left)
    (genericFiberMapModP p) ((curveAffineToFiberModP p).restrictScalars (GenericFieldModP p))
    hc 3
    (fun ω ↦ (projectionRatFuncExpand (GenericFieldModP p) (PfaffianFieldModP p)
      (pfaffianKaehlerBasisModP p)
      (finiteAlgebraDiffTrace (GenericFieldModP p) (RatFunc (PfaffianFieldModP p))
        (CurveFiberModP p) 3 ω)).coeff (-1) = 0)
  intro θ₀
  exact projectionExpand_zero_of_polynomial (GenericFieldModP p) (PfaffianFieldModP p)
    (pfaffianKaehlerBasisModP p) _
    (projectionChart_trace_polynomial p 0 g hg hP hgp hgdeg hdeg θ₀) (-1) (by decide)

end ChartZeroResidue

/-- A single nonzero integer suffices for ordinary residue vanishing on chart 0;
there is no remaining normalization hypothesis in this statement. -/
theorem exists_chart0_residue_good_integer :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
        (he : Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)),
        letI : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
        letI := he
        ∀ θ : deRhamSec (curveToKModP p) (Family.chartOpen (parametersModP p) 0) 3,
          overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_left 3 θ) = 0 := by
  classical
  let g := exists_curve_branch_polynomial_good_integer.choose
  have hg := exists_curve_branch_polynomial_good_integer.choose_spec.2.1
  have hb₀ := exists_curve_branch_polynomial_good_integer.choose_spec.2.2
  let Nb := hb₀.choose
  have hNb := hb₀.choose_spec.1
  have hb := hb₀.choose_spec.2
  let Nd := exists_curveFiber_degree_lt_char_good_integer.choose
  have hNd := exists_curveFiber_degree_lt_char_good_integer.choose_spec.1
  have hd := exists_curveFiber_degree_lt_char_good_integer.choose_spec.2
  refine ⟨Nb * Nd, mul_ne_zero hNb hNd, fun p _ hpN ↦ ?_⟩
  have hpb : ¬ (p : ℤ) ∣ Nb := fun h ↦ hpN (dvd_mul_of_dvd_left h _)
  have hpd : ¬ (p : ℤ) ∣ Nd := fun h ↦ hpN (dvd_mul_of_dvd_right h _)
  let hp := (hb p hpb).choose
  let hP := (hb p hpb).choose_spec.choose
  have hgood := (hb p hpb).choose_spec.choose_spec
  let he := (hd p hpd).1
  have hdeg := (hd p hpd).2
  refine ⟨hp, he, ?_⟩
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
  have := he
  exact overlapResidueModP_chart0 p g hg hP hgood.1 hgood.2.1 hdeg

end QcrCartierComplete
