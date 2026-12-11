import Proposal.QcrMonomials
import Proposal.QcrSymbols
import Proposal.QcrEtaleCharts
import Proposal.QcrHodgeFrame
import Proposal.QcrGriffithsBridge
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import HodgeComputer.Constructions.CechDeRham.Support
import HodgeComputer.Constructions.CechDeRham.PurityLocal
import HodgeComputer.Constructions.CechDeRham.PurityCech
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import HodgeComputer.Constructions.CechDeRham.ResidueTraceBinding
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Concrete Projective Hypersurface Scheme, Codimension-1 Gysin Residue Bridge, and `H`-Action

Constructs the concrete projective 5-space `P5_K = Proj (K[x₀,…,x₅])`, the smooth sextic
hypersurface `genericFourfoldScheme` (`X_K = V(genericF) ⊂ ℙ⁵_K`) over `K = QcrSymbols.GenericField`,
its open divisor complements `X_G = X_K \ V(G)` for nonzero homogeneous `H`-invariant `G`, the
codimension-1 logarithmic de Rham / Poincaré residue Gysin isomorphism, the `H`-action and
`χ`-projector `projH4Chi` on `H^4_{dR}(X_K)`, the concrete `HypersurfaceDeRhamResidueBridge`,
the total de Rham class `alphaA_HdR`, and the `H`-invariant top trace `traceX`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham QcrGriffithsBridge.Euler

namespace QcrHypersurfaceResidue

universe u v

/-! ## Algebraic Codimension-1 Logarithmic de Rham Complex and Poincaré Residue -/

section CodimOneLogAlg

variable {K : Type u} [Field K]

/-- Helper arithmetic identity for `Int.ofNat`. -/
private lemma ofNat_add_one_sub_one (n : ℕ) : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
  change ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)
  omega

/-- Explicit characterization of a `K`-algebra map `f : A →ₐ[K] B` as localization away from `t`. -/
structure IsAlgLocAway {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (t : A) : Prop where
  map_unit : IsUnit (f t)
  surj : ∀ b : B, ∃ (n : ℕ) (a : A), f t ^ n * b = f a
  exists_of_eq : ∀ a₁ a₂ : A, f a₁ = f a₂ → ∃ n : ℕ, t ^ n * a₁ = t ^ n * a₂

/-- Explicit characterization of a `K`-algebra map `g : A →ₐ[K] C` as quotient by `(t)`. -/
structure IsAlgQuotBy {A C : Type u} [CommRing A] [CommRing C] [Algebra K A] [Algebra K C]
    (g : A →ₐ[K] C) (t : A) : Prop where
  surj : Function.Surjective g
  ker_eq : RingHom.ker g.toRingHom = Ideal.span {t}

/-- Local smoothness along a principal equation `t : A`: either `t` is a unit (disjoint from the
divisor), or `t` is a nonzerodivisor and `dt` extends to a finite free `A`-basis of `Ω¹_{A/K}`. -/
structure IsSmoothPrincipal (K : Type u) [Field K] {A : Type u} [CommRing A] [Algebra K A]
    (t : A) : Prop where
  isUnit_or_basis :
    IsUnit t ∨
      (IsSMulRegular A t ∧
        ∃ (d : ℕ) (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A)),
          b 0 = KaehlerDifferential.D K A t)

/-- Convert `IsAlgLocAway f t` into Mathlib's `IsLocalization (Submonoid.powers t) B`
with respect to `f.toRingHom.toAlgebra`. -/
lemma IsAlgLocAway.toIsLocalization {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t) :
    letI : Algebra A B := f.toRingHom.toAlgebra
    IsLocalization (Submonoid.powers t) B := by
  let : Algebra A B := f.toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (f (t ^ n))
    rw [map_pow]
    exact hf.map_unit.pow n
  · intro b
    obtain ⟨n, a, h⟩ := hf.surj b
    refine ⟨⟨a, ⟨t ^ n, n, rfl⟩⟩, ?_⟩
    change b * f (t ^ n) = f a
    rw [map_pow, mul_comm]
    exact h
  · intro a₁ a₂ h
    obtain ⟨n, hn⟩ := hf.exists_of_eq a₁ a₂ h
    exact ⟨⟨t ^ n, n, rfl⟩, hn⟩

/-- Every form in `Ω^p_{B/K}` becomes regular after multiplying by a power of `f t`. -/
lemma IsAlgLocAway.deRham_surj {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (p : ℕ) (ω : deRhamModule K B p) :
    ∃ (n : ℕ) (η : deRhamModule K A p), f t ^ n • ω = deRhamMap f p η := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  have : IsLocalization (Submonoid.powers t) B := hf.toIsLocalization
  have hloc := isLocalizedModule_deRhamModule (K := K) (A := A) (B := B) (Submonoid.powers t) p
  obtain ⟨⟨η, ⟨_, n, rfl⟩⟩, h⟩ := hloc.surj ω
  refine ⟨n, η, ?_⟩
  have h' : (f (t ^ n)) • ω = deRhamMap f p η := by
    have hs : ∀ (a : A) (x : deRhamModule K B p), a • x = f a • x := fun _ _ => rfl
    have hm : deRhamMapA (K := K) (A := A) (B := B) p η = deRhamMap f p η := by
      apply Subtype.ext
      change (deRhamMap (IsScalarTower.toAlgHom K A B) p η).1 = (deRhamMap f p η).1
      have halg : IsScalarTower.toAlgHom K A B = f := by ext a; rfl
      rw [halg]
    rw [← hm, ← hs]
    exact h
  simpa only [map_pow] using h'

/-- Kernel of `deRhamMap f p` consists of `t`-power torsion forms. -/
lemma IsAlgLocAway.deRham_exists_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (p : ℕ) {η₁ η₂ : deRhamModule K A p} (h : deRhamMap f p η₁ = deRhamMap f p η₂) :
    ∃ n : ℕ, t ^ n • η₁ = t ^ n • η₂ := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  have : IsLocalization (Submonoid.powers t) B := hf.toIsLocalization
  have hloc := isLocalizedModule_deRhamModule (K := K) (A := A) (B := B) (Submonoid.powers t) p
  have h' : deRhamMapA (K := K) (A := A) (B := B) p η₁ = deRhamMapA (K := K) (A := A) (B := B) p η₂ := by
    have halg : IsScalarTower.toAlgHom K A B = f := by ext a; rfl
    change deRhamMap (IsScalarTower.toAlgHom K A B) p η₁ = deRhamMap (IsScalarTower.toAlgHom K A B) p η₂
    rw [halg]
    exact h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hloc.exists_of_eq h'
  exact ⟨n, hn⟩

/-- On a ring with a finite free `Ω¹`-basis, any `A`-nonzerodivisor `t` is also a nonzerodivisor
on `deRhamModule K A p`. -/
lemma isSMulRegular_deRhamModule_of_basis {A : Type u} [CommRing A] [Algebra K A]
    {t : A} (ht : IsSMulRegular A t) {n : ℕ}
    (b : Module.Basis (Fin n) A (KaehlerDifferential K A)) (p : ℕ) :
    IsSMulRegular (deRhamModule K A p) t := by
  let bp := b.exteriorPower p
  intro x y hxy
  apply bp.repr.injective
  ext s
  have hs := congrArg (fun z => bp.repr z s) hxy
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hs
  exact ht hs

/-- Under `IsSMulRegular A t` and a finite free `Ω¹`-basis, `deRhamMap f p` is injective. -/
lemma IsAlgLocAway.deRhamMap_injective {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (ht : IsSMulRegular A t) {n : ℕ}
    (b : Module.Basis (Fin n) A (KaehlerDifferential K A)) (p : ℕ) :
    Function.Injective (deRhamMap f p) := by
  intro η₁ η₂ h
  obtain ⟨k, hk⟩ := hf.deRham_exists_of_eq p h
  exact ((isSMulRegular_deRhamModule_of_basis (K := K) ht b p).pow k) hk

/-- For a unit `t`, `IsAlgLocAway f t` implies `deRhamMap f p` is bijective. -/
lemma IsAlgLocAway.deRhamMap_bijective_of_isUnit {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (hu : IsUnit t) (p : ℕ) :
    Function.Bijective (deRhamMap f p) := by
  have huinv1 : (↑hu.unit⁻¹ : A) * t = 1 := by
    have h := Units.inv_mul hu.unit
    rwa [hu.unit_spec] at h
  have huinv : ∀ n : ℕ, (↑(hu.unit⁻¹ ^ n) : A) * t ^ n = 1 := fun n => by
    rw [Units.val_pow_eq_pow_val, ← mul_pow, huinv1, one_pow]
  constructor
  · intro η₁ η₂ h
    obtain ⟨n, hn⟩ := hf.deRham_exists_of_eq p h
    have hinv := congrArg ((↑(hu.unit⁻¹ ^ n) : A) • ·) hn
    simpa only [smul_smul, huinv n, one_smul] using hinv
  · intro ω
    obtain ⟨n, η, hη⟩ := hf.deRham_surj p ω
    refine ⟨(↑(hu.unit⁻¹ ^ n) : A) • η, ?_⟩
    rw [deRhamMap_smul, ← hη, smul_smul, ← map_pow, ← map_mul, huinv n, map_one, one_smul]

/-- Under `IsSmoothPrincipal K t` and `IsAlgLocAway f t`, `deRhamMap f p` is ALWAYS injective! -/
lemma IsAlgLocAway.deRhamMap_injective_of_smooth {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (hs : IsSmoothPrincipal K t) (p : ℕ) :
    Function.Injective (deRhamMap f p) := by
  rcases hs.isUnit_or_basis with hu | ⟨htReg, d, b, _⟩
  · exact (hf.deRhamMap_bijective_of_isUnit hu p).1
  · exact hf.deRhamMap_injective htReg b p

/-- Logarithmic differential `p`-forms along `t` inside `Ω^p_{B/K}`: forms `ω` such that both
`f(t) • ω` and `f(t) • dω` lie in the image of `deRhamMap f`. -/
def logForms {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (t : A) (p : ℕ) : Submodule K (deRhamModule K B p) where
  carrier :=
    {ω | f t • ω ∈ LinearMap.range (deRhamMap f p) ∧
      f t • deRhamDiff K B p ω ∈ LinearMap.range (deRhamMap f (p + 1))}
  zero_mem' := ⟨by rw [smul_zero]; exact Submodule.zero_mem _,
    by rw [map_zero, smul_zero]; exact Submodule.zero_mem _⟩
  add_mem' := fun {ω₁ ω₂} h₁ h₂ =>
    ⟨by rw [smul_add]; exact Submodule.add_mem _ h₁.1 h₂.1,
     by rw [map_add, smul_add]; exact Submodule.add_mem _ h₁.2 h₂.2⟩
  smul_mem' := fun c {ω} h =>
    ⟨by
      have h1 : f t • (c • ω) = c • (f t • ω) := by
        apply Subtype.ext
        change f t • (c • ω.1) = c • (f t • ω.1)
        rw [smul_comm]
      rw [h1]
      exact Submodule.smul_mem _ c h.1,
     by
      rw [map_smul]
      have h2 : f t • (c • deRhamDiff K B p ω) = c • (f t • deRhamDiff K B p ω) := by
        apply Subtype.ext
        change f t • (c • (deRhamDiff K B p ω).1) = c • (f t • (deRhamDiff K B p ω).1)
        rw [smul_comm]
      rw [h2]
      exact Submodule.smul_mem _ c h.2⟩

/-- Exterior derivative preserves `logForms`. -/
lemma deRhamDiff_mem_logForms {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (t : A) (p : ℕ) {ω : deRhamModule K B p} (hω : ω ∈ logForms (K := K) f t p) :
    deRhamDiff K B p ω ∈ logForms (K := K) f t (p + 1) := by
  refine ⟨hω.2, ?_⟩
  have hd : deRhamDiff K B (p + 1) (deRhamDiff K B p ω) = 0 :=
    LinearMap.congr_fun (deRhamDiff_comp_eq_zero K B p) ω
  rw [hd, smul_zero]
  exact Submodule.zero_mem _

/-- Every regular form `deRhamMap f p η` lies in `logForms f t p`. -/
lemma deRhamMap_mem_logForms {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (t : A) (p : ℕ) (η : deRhamModule K A p) :
    deRhamMap f p η ∈ logForms (K := K) f t p := by
  refine ⟨⟨t • η, ?_⟩, ⟨t • deRhamDiff K A p η, ?_⟩⟩
  · exact deRhamMap_smul f p t η
  · rw [deRhamMap_smul, deRhamMap_diff]

/-- Functoriality of `logForms` under any commuting square `(φA, φB)` sending `t₁` to `u * t₂`
for a unit `u : A₂ˣ`. -/
lemma deRhamMap_mem_logForms_of_unit_mul {A₁ B₁ A₂ B₂ : Type u}
    [CommRing A₁] [CommRing B₁] [CommRing A₂] [CommRing B₂]
    [Algebra K A₁] [Algebra K B₁] [Algebra K A₂] [Algebra K B₂]
    {f₁ : A₁ →ₐ[K] B₁} {f₂ : A₂ →ₐ[K] B₂}
    {φA : A₁ →ₐ[K] A₂} {φB : B₁ →ₐ[K] B₂} (hsq : f₂.comp φA = φB.comp f₁)
    {t₁ : A₁} {t₂ : A₂} (u : A₂ˣ) (ht : φA t₁ = (u : A₂) * t₂)
    (p : ℕ) {ω : deRhamModule K B₁ p} (hω : ω ∈ logForms (K := K) f₁ t₁ p) :
    deRhamMap φB p ω ∈ logForms (K := K) f₂ t₂ p := by
  have hsq_apply : ∀ a, f₂ (φA a) = φB (f₁ a) := fun a => AlgHom.congr_fun hsq a
  have hstep : ∀ (r : ℕ) (η : deRhamModule K B₁ r),
      f₁ t₁ • η ∈ LinearMap.range (deRhamMap f₁ r) →
        f₂ t₂ • deRhamMap φB r η ∈ LinearMap.range (deRhamMap f₂ r) := by
    rintro r η ⟨γ, hγ⟩
    refine ⟨(↑u⁻¹ : A₂) • deRhamMap φA r γ, ?_⟩
    rw [deRhamMap_smul, ← deRhamMap_comp_apply, hsq, deRhamMap_comp_apply, hγ,
      deRhamMap_smul, ← hsq_apply, ht, map_mul, smul_smul, ← mul_assoc, ← map_mul,
      Units.inv_mul, map_one, one_mul]
  refine ⟨hstep p ω hω.1, ?_⟩
  rw [← deRhamMap_diff]
  exact hstep (p + 1) (deRhamDiff K B₁ p ω) hω.2

/-- When `t` is a unit, every form in `Ω^p_{B/K}` is regular and logarithmic. -/
lemma logForms_eq_top_of_isUnit {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (hu : IsUnit t) (p : ℕ) :
    logForms (K := K) f t p = ⊤ := by
  rw [eq_top_iff]
  intro ω _
  obtain ⟨η, rfl⟩ := (hf.deRhamMap_bijective_of_isUnit hu p).2 ω
  exact deRhamMap_mem_logForms f t p η

/-- Fundamental identity for a dual functional `φ : Ω¹_{A/K} →ₗ[A] A` with `φ(dt) = 1`:
`dt ∧ ι_φ(x) + ι_φ(dt ∧ x) = x` on the entire exterior algebra `DeRhamAlg K A`. -/
lemma d_mul_interiorContraction_add {A : Type u} [CommRing A] [Algebra K A]
    (t : A) (φ : KaehlerDifferential K A →ₗ[A] A)
    (hφ : φ (KaehlerDifferential.D K A t) = 1) (x : DeRhamAlg K A) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * interiorContraction φ x +
      interiorContraction φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * x) = x := by
  rw [interiorContraction_mul, interiorContraction_ι, hφ, map_one, one_mul, deRhamParity_ι,
    neg_mul]
  abel

/-- Exact `t`-contraction functional extracted from a basis `b` with `b 0 = D t`. -/
def basisDualZero {A : Type u} [CommRing A] [Algebra K A] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A)) :
    KaehlerDifferential K A →ₗ[A] A :=
  b.coord 0

lemma basisDualZero_dt {A : Type u} [CommRing A] [Algebra K A] {t : A} {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A))
    (hb : b 0 = KaehlerDifferential.D K A t) :
    basisDualZero (K := K) b (KaehlerDifferential.D K A t) = 1 := by
  rw [basisDualZero, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- Wedge with `D t` on `deRhamModule K A`. -/
def dtWedge {A : Type u} [CommRing A] [Algebra K A] (t : A) (p : ℕ) :
    deRhamModule K A p →ₗ[A] deRhamModule K A (p + 1) where
  toFun ω :=
    ⟨ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * ω.1, by
      have h1 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) ∈
          ⋀[A]^1 (KaehlerDifferential K A) := by simp
      have hm := SetLike.GradedMul.mul_mem h1 ω.2
      rwa [show 1 + p = p + 1 by omega] at hm⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' a x := Subtype.ext (by
    change ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * (a • x.1) =
      a • (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * x.1)
    rw [mul_smul_comm])

lemma deRhamMap_dtWedge {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (t : A) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap f (p + 1) (dtWedge (K := K) t p ω) = dtWedge (K := K) (f t) p (deRhamMap f p ω) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * ω.1) =
    ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) * (deRhamAlgMap f ω.1)
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D]

/-- Total differential of `t^m • ω` in `DeRhamAlg K A`. -/
lemma deRhamTotalDiff_pow_smul {A : Type u} [CommRing A] [Algebra K A]
    (t : A) (m : ℕ) (x : DeRhamAlg K A) :
    deRhamTotalDiff K A (t ^ m • x) =
      ((m : A) * t ^ (m - 1)) • (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * x) +
        t ^ m • deRhamTotalDiff K A x := by
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
    ← Algebra.smul_def]
  congr 1
  have hD : KaehlerDifferential.D K A (t ^ m) = ((m : A) * t ^ (m - 1)) • KaehlerDifferential.D K A t := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, ih]
      cases k with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        rw [smul_smul, ← add_smul]
        congr 1
        push_cast
        rw [pow_succ]
        ring
  rw [hD, map_smul, smul_mul_assoc]

/-- Key algebraic identity for a form `ω ∈ Ω^p_{B/K}` with pole order `k + 1` whose differential
has at most a simple pole (`f t • dω = deRhamMap f y`): in `Ω^{p+1}_{A/K}`,
`t • dx = (k + 1) • (dt ∧ x) + t^(k + 1) • y`. -/
private lemma pole_diff_identity {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (htReg : IsSMulRegular A t) {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A))
    {p k : ℕ} {ω : deRhamModule K B p} {x : deRhamModule K A p} {y : deRhamModule K A (p + 1)}
    (hx : f t ^ (k + 1) • ω = deRhamMap f p x)
    (hy : f t • deRhamDiff K B p ω = deRhamMap f (p + 1) y) :
    t • deRhamDiff K A p x =
      ((k + 1 : ℕ) : K) • dtWedge (K := K) t p x + t ^ (k + 1) • y := by
  apply hf.deRhamMap_injective htReg b (p + 1)
  have hL : deRhamMap f (p + 1) (t • deRhamDiff K A p x) =
      f t • deRhamDiff K B p (f t ^ (k + 1) • ω) := by
    rw [deRhamMap_smul, deRhamMap_diff, ← hx]
  have hR : deRhamMap f (p + 1) (((k + 1 : ℕ) : K) • dtWedge (K := K) t p x + t ^ (k + 1) • y) =
      ((k + 1 : ℕ) : K) • dtWedge (K := K) (f t) p (f t ^ (k + 1) • ω) +
        f t ^ (k + 1) • (f t • deRhamDiff K B p ω) := by
    rw [map_add, map_smul, deRhamMap_dtWedge, deRhamMap_smul, ← hx, ← hy, map_pow]
  rw [hL, hR]
  apply Subtype.ext
  change f t • deRhamTotalDiff K B (f t ^ (k + 1) • ω.1) =
    ((k + 1 : ℕ) : K) • (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) *
        (f t ^ (k + 1) • ω.1)) +
      f t ^ (k + 1) • (f t • deRhamTotalDiff K B ω.1)
  rw [deRhamTotalDiff_pow_smul, Nat.add_sub_cancel, smul_add]
  congr 1
  · rw [smul_smul, mul_left_comm, ← pow_succ', mul_smul_comm, ← algebraMap_smul B ((k + 1 : ℕ) : K),
      smul_smul, map_natCast]
  · rw [smul_smul, smul_smul, mul_comm]

/-- Decomposition of any form `x ∈ Ω^{p+1}_{A/K}` satisfying `t • dx = (k + 1) • (dt ∧ x) + t^(k+1) • y`
over a characteristic-0 field: `x = dt ∧ η + t • α'` where `η = ι_φ x`! -/
private lemma pole_split_succ [CharZero K] {A : Type u} [CommRing A] [Algebra K A]
    {t : A} {d : ℕ} (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A))
    (hb : b 0 = KaehlerDifferential.D K A t) {p k : ℕ}
    (x : deRhamModule K A (p + 1)) (y : deRhamModule K A (p + 2))
    (h : t • deRhamDiff K A (p + 1) x =
      ((k + 1 : ℕ) : K) • dtWedge (K := K) t (p + 1) x + t ^ (k + 1) • y) :
    let φ := basisDualZero (K := K) b
    let η : deRhamModule K A p := ⟨interiorContraction φ x.1, interiorContraction_mem_exteriorPower φ x.2⟩
    ∃ α' : deRhamModule K A (p + 1), x = dtWedge (K := K) t p η + t • α' := by
  intro φ η
  have hφ : φ (KaehlerDifferential.D K A t) = 1 := basisDualZero_dt b hb
  have hk0 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  let z : deRhamModule K A (p + 2) := deRhamDiff K A (p + 1) x - t ^ k • y
  have hz : ((k + 1 : ℕ) : K) • dtWedge (K := K) t (p + 1) x = t • z := by
    dsimp only [z]
    rw [smul_sub, smul_smul, ← pow_succ', eq_sub_iff_add_eq]
    exact h.symm
  let iz : deRhamModule K A (p + 1) :=
    ⟨interiorContraction φ z.1, interiorContraction_mem_exteriorPower φ z.2⟩
  refine ⟨((k + 1 : ℕ) : K)⁻¹ • iz, ?_⟩
  apply Subtype.ext
  have hcontr := congrArg (fun w : deRhamModule K A (p + 2) => interiorContraction φ w.1) hz
  change interiorContraction φ (((k + 1 : ℕ) : K) •
      (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * x.1)) =
    interiorContraction φ (t • z.1) at hcontr
  rw [← algebraMap_smul A ((k + 1 : ℕ) : K), map_smul, algebraMap_smul, map_smul] at hcontr
  have hid := d_mul_interiorContraction_add t φ hφ x.1
  have h1 : x.1 - ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.1 =
      interiorContraction φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * x.1) :=
    (eq_sub_of_add_eq' hid).symm
  rw [← h1] at hcontr
  have h2 := congrArg (((k + 1 : ℕ) : K)⁻¹ • ·) hcontr
  rw [smul_smul, inv_mul_cancel₀ hk0, one_smul] at h2
  have h3 : ((k + 1 : ℕ) : K)⁻¹ • (t • interiorContraction φ z.1) =
      t • (((k + 1 : ℕ) : K)⁻¹ • iz.1) := by
    rw [smul_comm]
  rw [h3] at h2
  exact eq_add_of_sub_eq' h2

/-- Degree-0 version: if `t • dx = (k + 1) • (dt ∧ x) + t^(k+1) • y` for `x : Ω⁰`, then `x = t • α'`. -/
private lemma pole_split_zero [CharZero K] {A : Type u} [CommRing A] [Algebra K A]
    {t : A} {d : ℕ} (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A))
    (hb : b 0 = KaehlerDifferential.D K A t) {k : ℕ}
    (x : deRhamModule K A 0) (y : deRhamModule K A 1)
    (h : t • deRhamDiff K A 0 x =
      ((k + 1 : ℕ) : K) • dtWedge (K := K) t 0 x + t ^ (k + 1) • y) :
    ∃ α' : deRhamModule K A 0, x = t • α' := by
  let φ := basisDualZero (K := K) b
  have hφ : φ (KaehlerDifferential.D K A t) = 1 := basisDualZero_dt b hb
  have hk0 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  let z : deRhamModule K A 1 := deRhamDiff K A 0 x - t ^ k • y
  have hz : ((k + 1 : ℕ) : K) • dtWedge (K := K) t 0 x = t • z := by
    dsimp only [z]
    rw [smul_sub, smul_smul, ← pow_succ', eq_sub_iff_add_eq]
    exact h.symm
  let iz : deRhamModule K A 0 :=
    ⟨interiorContraction φ z.1, interiorContraction_mem_exteriorPower φ z.2⟩
  refine ⟨((k + 1 : ℕ) : K)⁻¹ • iz, ?_⟩
  apply Subtype.ext
  have hcontr := congrArg (fun w : deRhamModule K A 1 => interiorContraction φ w.1) hz
  change interiorContraction φ (((k + 1 : ℕ) : K) •
      (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * x.1)) =
    interiorContraction φ (t • z.1) at hcontr
  rw [← algebraMap_smul A ((k + 1 : ℕ) : K), map_smul, algebraMap_smul, map_smul] at hcontr
  have hid := d_mul_interiorContraction_add t φ hφ x.1
  rw [interiorContraction_mem_exteriorPower_zero φ x.2, mul_zero, zero_add] at hid
  rw [hid] at hcontr
  have h2 := congrArg (((k + 1 : ℕ) : K)⁻¹ • ·) hcontr
  rw [smul_smul, inv_mul_cancel₀ hk0, one_smul, smul_comm] at h2
  exact h2

/-- Local pole-order reduction for codimension-1 logarithmic forms over a characteristic-0 field:
if `dω ∈ logForms f t (p + 1)`, then `ω` is cohomologous in `Ω•_{B/K}` to a form in
`logForms f t p` (and in degree `p = 0`, `ω` itself already lies in `logForms f t 0`!). -/
theorem logForms_pole_reduction [CharZero K] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (hs : IsSmoothPrincipal K t) :
    (∀ ω : deRhamModule K B 0, deRhamDiff K B 0 ω ∈ logForms (K := K) f t 1 →
      ω ∈ logForms (K := K) f t 0) ∧
    (∀ (p : ℕ) (ω : deRhamModule K B (p + 1)),
      deRhamDiff K B (p + 1) ω ∈ logForms (K := K) f t (p + 2) →
        ∃ ζ : deRhamModule K B p, ω - deRhamDiff K B p ζ ∈ logForms (K := K) f t (p + 1)) := by
  rcases hs.isUnit_or_basis with hu | ⟨htReg, d, b, hb⟩
  · refine ⟨fun ω _ => by rw [logForms_eq_top_of_isUnit hf hu 0]; trivial,
      fun p ω _ => ⟨0, by rw [logForms_eq_top_of_isUnit hf hu (p + 1)]; trivial⟩⟩
  · let uB : Bˣ := hf.map_unit.unit
    have huB : (uB : B) = f t := hf.map_unit.unit_spec
    have hcancel : ∀ {r : ℕ} {v₁ v₂ : deRhamModule K B r}, f t • v₁ = f t • v₂ → v₁ = v₂ := by
      intro r v₁ v₂ h
      have h' := congrArg ((↑uB⁻¹ : B) • ·) h
      simpa only [← huB, smul_smul, Units.inv_mul, one_smul] using h'
    constructor
    · -- Degree 0: reduce pole order all the way to 0!
      intro ω hdω
      obtain ⟨y, hy⟩ := hdω.1
      have hred : ∀ (k : ℕ), f t ^ k • ω ∈ LinearMap.range (deRhamMap f 0) →
          ω ∈ LinearMap.range (deRhamMap f 0) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rintro ⟨x, hx⟩
          have hid := pole_diff_identity hf htReg b hx.symm hy.symm
          obtain ⟨α', hα'⟩ := pole_split_zero b hb x y hid
          apply ih
          refine ⟨α', ?_⟩
          apply hcancel
          rw [← deRhamMap_smul, ← hα', hx, smul_smul, ← pow_succ']
      obtain ⟨k, x, hx⟩ := hf.deRham_surj 0 ω
      obtain ⟨γ, hγ⟩ := hred k ⟨x, hx.symm⟩
      rw [← hγ]
      exact deRhamMap_mem_logForms f t 0 γ
    · -- Degree `p + 1`: reduce pole order down to `≤ 1` modulo exact forms!
      intro p ω hdω
      obtain ⟨y, hy⟩ := hdω.1
      have hdd : ∀ ζ : deRhamModule K B p, deRhamDiff K B (p + 1) (deRhamDiff K B p ζ) = 0 :=
        fun ζ => LinearMap.congr_fun (deRhamDiff_comp_eq_zero K B p) ζ
      have hred : ∀ (k : ℕ) (ω' : deRhamModule K B (p + 1)),
          f t • deRhamDiff K B (p + 1) ω' = deRhamMap f (p + 2) y →
          f t ^ (k + 1) • ω' ∈ LinearMap.range (deRhamMap f (p + 1)) →
          ∃ ζ : deRhamModule K B p,
            f t • (ω' - deRhamDiff K B p ζ) ∈ LinearMap.range (deRhamMap f (p + 1)) := by
        intro k
        induction k with
        | zero =>
          intro ω' _ h1
          exact ⟨0, by simpa using h1⟩
        | succ r ih =>
          intro ω' hdy ⟨x, hx⟩
          have hid := pole_diff_identity hf htReg b hx.symm hdy
          obtain ⟨α', hα'⟩ := pole_split_succ b hb x y hid
          let φ := basisDualZero (K := K) b
          let η : deRhamModule K A p :=
            ⟨interiorContraction φ x.1, interiorContraction_mem_exteriorPower φ x.2⟩
          have hr0 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
          let ζ₁ : deRhamModule K B p :=
            (-((r + 1 : ℕ) : K)⁻¹) • ((↑(uB⁻¹ ^ (r + 1)) : B) • deRhamMap f p η)
          have hζ₁_pow : f t ^ (r + 1) • ζ₁ = (-((r + 1 : ℕ) : K)⁻¹) • deRhamMap f p η := by
            dsimp only [ζ₁]
            rw [smul_comm (f t ^ (r + 1)) (-((r + 1 : ℕ) : K)⁻¹), smul_smul, ← huB,
              Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow, one_smul]
          have hdζ₁_pow : f t ^ (r + 2) • deRhamDiff K B p ζ₁ =
              deRhamMap f (p + 1) (dtWedge (K := K) t p η -
                t • (((r + 1 : ℕ) : K)⁻¹ • deRhamDiff K A p η)) := by
            have hL : f t • deRhamDiff K B p (f t ^ (r + 1) • ζ₁) =
                deRhamMap f (p + 1) (-(t • (((r + 1 : ℕ) : K)⁻¹ • deRhamDiff K A p η))) := by
              rw [hζ₁_pow]
              apply Subtype.ext
              change f t • (deRhamDiff K B p (((-((r + 1 : ℕ) : K)⁻¹) • deRhamMap f p η))).1 =
                (deRhamMap f (p + 1) (-(t • (((r + 1 : ℕ) : K)⁻¹ • deRhamDiff K A p η)))).1
              rw [map_smul, map_neg, deRhamMap_smul, map_smul, ← deRhamMap_diff]
              change f t • ((-((r + 1 : ℕ) : K)⁻¹) • (deRhamMap f (p + 1) (deRhamDiff K A p η)).1) =
                -(f t • (((r + 1 : ℕ) : K)⁻¹ • (deRhamMap f (p + 1) (deRhamDiff K A p η)).1))
              rw [neg_smul, smul_neg]
            have hR : f t • deRhamDiff K B p (f t ^ (r + 1) • ζ₁) =
                -deRhamMap f (p + 1) (dtWedge (K := K) t p η) +
                  f t ^ (r + 2) • deRhamDiff K B p ζ₁ := by
              apply Subtype.ext
              change f t • deRhamTotalDiff K B (f t ^ (r + 1) • ζ₁.1) = _
              rw [deRhamTotalDiff_pow_smul, Nat.add_sub_cancel, smul_add]
              congr 1
              · rw [smul_smul, mul_left_comm, ← pow_succ', mul_smul, ← mul_smul_comm]
                have h1 : f t ^ (r + 1) • ζ₁.1 =
                    (-((r + 1 : ℕ) : K)⁻¹) • (deRhamMap f p η).1 :=
                  congrArg Subtype.val hζ₁_pow
                have hcoeff : ((r + 1 : ℕ) : B) = algebraMap K B ((r + 1 : ℕ) : K) := by
                  simp
                rw [h1, mul_smul_comm, hcoeff, algebraMap_smul, smul_smul, mul_neg,
                  mul_inv_cancel₀ hr0, neg_one_smul]
                change -(ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) * (deRhamMap f p η).1) =
                  -(deRhamMap f (p + 1) (dtWedge (K := K) t p η)).1
                rw [deRhamMap_dtWedge]; rfl
              · rw [smul_smul, ← pow_succ']
                rfl
            have hEq := hR.symm.trans hL
            have hEq' : f t ^ (r + 2) • deRhamDiff K B p ζ₁ =
                deRhamMap f (p + 1) (dtWedge (K := K) t p η) +
                  deRhamMap f (p + 1) (-(t • (((r + 1 : ℕ) : K)⁻¹ • deRhamDiff K A p η))) :=
              eq_add_of_neg_add_eq hEq
            rw [hEq', ← map_add, ← sub_eq_add_neg]
          have hdrop : f t ^ (r + 1) • (ω' - deRhamDiff K B p ζ₁) =
              deRhamMap f (p + 1) (α' + ((r + 1 : ℕ) : K)⁻¹ • deRhamDiff K A p η) := by
            apply hcancel
            rw [smul_smul, ← pow_succ', smul_sub, ← hx, hdζ₁_pow, hα', ← map_sub,
              ← deRhamMap_smul]
            congr 1
            change dtWedge (K := K) t p η + t • α' -
                (dtWedge (K := K) t p η - t • (((r + 1 : ℕ) : K)⁻¹ • deRhamDiff K A p η)) =
              t • (α' + ((r + 1 : ℕ) : K)⁻¹ • deRhamDiff K A p η)
            rw [smul_add]; abel
          have hdy' : f t • deRhamDiff K B (p + 1) (ω' - deRhamDiff K B p ζ₁) =
              deRhamMap f (p + 2) y := by
            rw [map_sub, hdd ζ₁, sub_zero]
            exact hdy
          obtain ⟨ζ₂, hζ₂⟩ := ih (ω' - deRhamDiff K B p ζ₁) hdy' ⟨_, hdrop.symm⟩
          refine ⟨ζ₁ + ζ₂, ?_⟩
          simpa only [map_add, sub_sub] using hζ₂
      obtain ⟨n, x, hx⟩ := hf.deRham_surj (p + 1) ω
      have hpow : f t ^ (n + 1) • ω ∈ LinearMap.range (deRhamMap f (p + 1)) := by
        refine ⟨t • x, ?_⟩
        rw [deRhamMap_smul, ← hx, smul_smul, ← pow_succ']
      obtain ⟨ζ, hζ⟩ := hred n ω hy.symm hpow
      refine ⟨ζ, hζ, ?_⟩
      rw [map_sub, hdd ζ, sub_zero]
      exact hdω.1

/-- Canonical decomposition of any logarithmic `(p + 1)`-form under a smooth basis:
`f t • ω = deRhamMap f (p + 1) (dt ∧ η + t • α')` with `η = ι_φ x`! -/
private lemma logForm_decomp [CharZero K] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t)
    (htReg : IsSMulRegular A t) {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A))
    (hb : b 0 = KaehlerDifferential.D K A t)
    {p : ℕ} {ω : deRhamModule K B (p + 1)} (hω : ω ∈ logForms (K := K) f t (p + 1)) :
    let φ := basisDualZero (K := K) b
    ∃ (x : deRhamModule K A (p + 1)) (α' : deRhamModule K A (p + 1)),
      f t • ω = deRhamMap f (p + 1) x ∧
      x = dtWedge (K := K) t p ⟨interiorContraction φ x.1,
        interiorContraction_mem_exteriorPower φ x.2⟩ + t • α' := by
  obtain ⟨x, hx⟩ := hω.1
  obtain ⟨y, hy⟩ := hω.2
  have hx1 : f t ^ (0 + 1) • ω = deRhamMap f (p + 1) x := by simpa using hx.symm
  have hid := pole_diff_identity hf htReg b hx1 hy.symm
  obtain ⟨α', hα'⟩ := pole_split_succ b hb x y hid
  exact ⟨x, α', hx.symm, hα'⟩

/-- If `g : A →ₐ[K] C` is surjective, then `deRhamMap g p` is surjective in every degree `p`. -/
lemma deRhamMap_surjective_of_surjective {A C : Type u} [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] {g : A →ₐ[K] C} (hg : Function.Surjective g) (p : ℕ) :
    Function.Surjective (deRhamMap g p) := by
  have hkaeh : Function.Surjective (kaehlerMap g) := by
    intro ω
    have hmem : ω ∈ Submodule.span C (Set.range (KaehlerDifferential.D K C)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := hg c
      exact ⟨KaehlerDifferential.D K A a, kaehlerMap_D g a⟩
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add _ _ _⟩
    · rintro c _ _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := hg c
      exact ⟨a • x, kaehlerMap_smul g a x⟩
  intro ⟨y, hy⟩
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree C p] at hy
  suffices h : ∃ x : deRhamModule K A p, (deRhamMap g p x).1 = y by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext hx⟩
  have hmulti : ∀ (m : ℕ) (v : Fin m → KaehlerDifferential K C)
      (u : Fin m → KaehlerDifferential K A), (∀ i, kaehlerMap g (u i) = v i) →
      deRhamAlgMap g (ExteriorAlgebra.ιMulti A m u) = ExteriorAlgebra.ιMulti C m v := by
    intro m
    induction m with
    | zero => intro v u _; simp [ExteriorAlgebra.ιMulti_apply]
    | succ m ih =>
      intro v u hu
      have h1 : ExteriorAlgebra.ιMulti A (m + 1) u =
          ExteriorAlgebra.ι A (u 0) * ExteriorAlgebra.ιMulti A m (Fin.tail u) := by
        simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
      have h2 : ExteriorAlgebra.ιMulti C (m + 1) v =
          ExteriorAlgebra.ι C (v 0) * ExteriorAlgebra.ιMulti C m (Fin.tail v) := by
        simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
      rw [h1, h2, map_mul, deRhamAlgMap_ι, hu 0, ih (Fin.tail v) (Fin.tail u) (fun i => hu i.succ)]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨v, rfl⟩
    choose u hu using fun i : Fin p => hkaeh (v i)
    exact ⟨⟨ExteriorAlgebra.ιMulti A p u, ExteriorAlgebra.ιMulti_range A p ⟨u, rfl⟩⟩,
      hmulti p v u hu⟩
  · exact ⟨0, map_zero _⟩
  · rintro _ _ _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, map_add _ _ _⟩
  · rintro c _ _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := hg c
    exact ⟨a • x, congrArg Subtype.val (deRhamMap_smul g p a x)⟩

/-- If `g : A →ₐ[K] C` kills `t`, then `deRhamMap g` kills `dtWedge t p η`. -/
lemma deRhamMap_dtWedge_eq_zero {A C : Type u} [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] {g : A →ₐ[K] C} {t : A} (hgt : g t = 0)
    (p : ℕ) (η : deRhamModule K A p) :
    deRhamMap g (p + 1) (dtWedge (K := K) t p η) = 0 := by
  rw [deRhamMap_dtWedge, hgt]
  apply Subtype.ext
  change ExteriorAlgebra.ι C (KaehlerDifferential.D K C 0) * _ = 0
  simp

/-- If `t` is a unit and `IsAlgQuotBy g t`, then `C` is a `Subsingleton`. -/
lemma subsingleton_of_isUnit_quot {A C : Type u} [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] {g : A →ₐ[K] C} {t : A} (hg : IsAlgQuotBy g t) (hu : IsUnit t) :
    Subsingleton C := by
  have h1 : g 1 = 0 := by
    have hmem : (1 : A) ∈ RingHom.ker g.toRingHom := by
      rw [hg.ker_eq, Ideal.mem_span_singleton]
      exact hu.dvd
    exact hmem
  rw [map_one] at h1
  exact subsingleton_of_zero_eq_one h1.symm

/-- Canonical local Poincaré residue map `logForms f t (p + 1) →ₗ[K] Ω^p_{C/K}` for any smooth
principal divisor `t : A` with localization `f : A →ₐ[K] B` and quotient `g : A →ₐ[K] C`. -/
def localRes [CharZero K] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : A →ₐ[K] B) (g : A →ₐ[K] C) (t : A)
    (hf : IsAlgLocAway f t) (_hg : IsAlgQuotBy g t) (hs : IsSmoothPrincipal K t) (p : ℕ) :
    logForms (K := K) f t (p + 1) →ₗ[K] deRhamModule K C p := by
  classical
  by_cases hu : IsUnit t
  · exact 0
  · have hbasis : IsSMulRegular A t ∧
        ∃ (d : ℕ) (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A)),
          b 0 = KaehlerDifferential.D K A t :=
      hs.isUnit_or_basis.resolve_left hu
    let htReg := hbasis.1
    let d := hbasis.2.choose
    let b := hbasis.2.choose_spec.choose
    let φ := basisDualZero (K := K) b
    have hinj := hf.deRhamMap_injective htReg b (p + 1)
    let liftX : logForms (K := K) f t (p + 1) → deRhamModule K A (p + 1) :=
      fun ω => ω.2.1.choose
    have hliftX : ∀ ω : logForms (K := K) f t (p + 1),
        deRhamMap f (p + 1) (liftX ω) = f t • ω.1 :=
      fun ω => ω.2.1.choose_spec
    exact
      { toFun := fun ω =>
          deRhamMap g p ⟨interiorContraction φ (liftX ω).1,
            interiorContraction_mem_exteriorPower φ (liftX ω).2⟩
        map_add' := fun ω₁ ω₂ => by
          have hadd : liftX (ω₁ + ω₂) = liftX ω₁ + liftX ω₂ := hinj (by
            rw [hliftX, map_add, hliftX, hliftX]; exact smul_add (f t) ω₁.1 ω₂.1)
          rw [hadd, ← map_add]
          congr 1; apply Subtype.ext; exact map_add (interiorContraction φ) _ _
        map_smul' := fun c ω => by
          have hsmul : liftX (c • ω) = c • liftX ω := hinj (by
            rw [hliftX, map_smul, hliftX]
            apply Subtype.ext
            change f t • (c • ω.1.1) = c • (f t • ω.1.1)
            rw [smul_comm])
          rw [hsmul, RingHom.id_apply, ← map_smul]
          congr 1; apply Subtype.ext
          exact ((interiorContraction φ).restrictScalars K).map_smul c (liftX ω).1 }

/-- **Defining formula for `localRes`:** if `f t • ω = deRhamMap f (p + 1) (dt ∧ η + t • γ)`,
then `localRes f g t hf hg hs p ω = deRhamMap g p η`!
This makes `localRes` completely independent of the choice of basis `b` and invariant under unit
scaling `t ↦ u * t`. -/
theorem localRes_spec [CharZero K] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    {f : A →ₐ[K] B} {g : A →ₐ[K] C} {t : A}
    (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t) (hs : IsSmoothPrincipal K t) (p : ℕ)
    (ω : logForms (K := K) f t (p + 1)) (η : deRhamModule K A p) (γ : deRhamModule K A (p + 1))
    (hω : f t • ω.1 = deRhamMap f (p + 1) (dtWedge (K := K) t p η + t • γ)) :
    localRes f g t hf hg hs p ω = deRhamMap g p η := by
  classical
  have hgt : g t = 0 := by
    have hmem : t ∈ RingHom.ker g.toRingHom := by
      rw [hg.ker_eq]; exact Ideal.subset_span (Set.mem_singleton t)
    exact hmem
  unfold localRes
  split_ifs with hu
  · have : Subsingleton C := subsingleton_of_isUnit_quot hg hu
    have : Subsingleton (DeRhamAlg K C) := by
      refine ⟨fun x y => ?_⟩
      have h1 : (1 : DeRhamAlg K C) = 0 := by
        rw [← map_one (algebraMap C (DeRhamAlg K C)), Subsingleton.elim (1 : C) 0, map_zero]
      rw [← mul_one x, ← mul_one y, h1, mul_zero, mul_zero]
    exact Subsingleton.elim _ _
  · set hbasis := hs.isUnit_or_basis.resolve_left hu
    set htReg := hbasis.1
    set d := hbasis.2.choose
    set b := hbasis.2.choose_spec.choose
    have hb : b 0 = KaehlerDifferential.D K A t := hbasis.2.choose_spec.choose_spec
    set φ := basisDualZero (K := K) b
    have hφ : φ (KaehlerDifferential.D K A t) = 1 := basisDualZero_dt b hb
    have hinj := hf.deRhamMap_injective htReg b (p + 1)
    have hx_eq : ω.2.1.choose = dtWedge (K := K) t p η + t • γ :=
      hinj (ω.2.1.choose_spec.trans hω)
    have hcontr : interiorContraction φ (ω.2.1.choose).1 =
        η.1 - ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * interiorContraction φ η.1 +
          t • interiorContraction φ γ.1 := by
      rw [hx_eq]
      change interiorContraction φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.1 + t • γ.1) = _
      rw [map_add, map_smul]
      congr 1
      exact eq_sub_of_add_eq' (d_mul_interiorContraction_add t φ hφ η.1)
    apply Subtype.ext
    change deRhamAlgMap g (interiorContraction φ (ω.2.1.choose).1) = deRhamAlgMap g η.1
    rw [hcontr, map_add, map_sub, map_mul, deRhamAlgMap_ι, kaehlerMap_D, hgt,
      map_zero, map_zero, zero_mul, sub_zero, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap,
      hgt, map_zero, zero_mul, add_zero]

/-- **Naturality of `localRes`** under any `3 × 2` commuting diagram sending `t₁ ↦ u * t₂`! -/
theorem localRes_natural [CharZero K]
    {A₁ B₁ C₁ A₂ B₂ C₂ : Type u}
    [CommRing A₁] [CommRing B₁] [CommRing C₁] [CommRing A₂] [CommRing B₂] [CommRing C₂]
    [Algebra K A₁] [Algebra K B₁] [Algebra K C₁] [Algebra K A₂] [Algebra K B₂] [Algebra K C₂]
    {f₁ : A₁ →ₐ[K] B₁} {g₁ : A₁ →ₐ[K] C₁} {t₁ : A₁}
    {f₂ : A₂ →ₐ[K] B₂} {g₂ : A₂ →ₐ[K] C₂} {t₂ : A₂}
    (hf₁ : IsAlgLocAway f₁ t₁) (hg₁ : IsAlgQuotBy g₁ t₁) (hs₁ : IsSmoothPrincipal K t₁)
    (hf₂ : IsAlgLocAway f₂ t₂) (hg₂ : IsAlgQuotBy g₂ t₂) (hs₂ : IsSmoothPrincipal K t₂)
    {φA : A₁ →ₐ[K] A₂} {φB : B₁ →ₐ[K] B₂} {φC : C₁ →ₐ[K] C₂}
    (hsqB : f₂.comp φA = φB.comp f₁) (hsqC : g₂.comp φA = φC.comp g₁)
    (u : A₂ˣ) (ht : φA t₁ = (u : A₂) * t₂)
    (p : ℕ) (ω : logForms (K := K) f₁ t₁ (p + 1)) :
    localRes f₂ g₂ t₂ hf₂ hg₂ hs₂ p
        ⟨deRhamMap φB (p + 1) ω.1, deRhamMap_mem_logForms_of_unit_mul hsqB u ht (p + 1) ω.2⟩ =
      deRhamMap φC p (localRes f₁ g₁ t₁ hf₁ hg₁ hs₁ p ω) := by
  rcases hs₁.isUnit_or_basis with hu₁ | ⟨htReg₁, d₁, b₁, hb₁⟩
  · have hu₂ : IsUnit t₂ := by
      have huA : IsUnit (φA t₁) := hu₁.map φA.toRingHom
      rw [ht] at huA
      exact isUnit_of_mul_isUnit_right huA
    have : Subsingleton C₂ := subsingleton_of_isUnit_quot hg₂ hu₂
    have : Subsingleton (DeRhamAlg K C₂) := by
      refine ⟨fun x y => ?_⟩
      have h1 : (1 : DeRhamAlg K C₂) = 0 := by
        rw [← map_one (algebraMap C₂ (DeRhamAlg K C₂)), Subsingleton.elim (1 : C₂) 0, map_zero]
      rw [← mul_one x, ← mul_one y, h1, mul_zero, mul_zero]
    exact Subsingleton.elim _ _
  · obtain ⟨x, α', hx, hdecomp⟩ := logForm_decomp hf₁ htReg₁ b₁ hb₁ ω.2
    let φ₁ := basisDualZero (K := K) b₁
    let η : deRhamModule K A₁ p :=
      ⟨interiorContraction φ₁ x.1, interiorContraction_mem_exteriorPower φ₁ x.2⟩
    have hω₁ : f₁ t₁ • ω.1 = deRhamMap f₁ (p + 1) (dtWedge (K := K) t₁ p η + t₁ • α') := by
      rw [hx, hdecomp]
    rw [localRes_spec hf₁ hg₁ hs₁ p ω η α' hω₁]
    let du : deRhamModule K A₂ (p + 1) :=
      ⟨ExteriorAlgebra.ι A₂ (KaehlerDifferential.D K A₂ (u : A₂)) * (deRhamMap φA p η).1, by
        have h1 : ExteriorAlgebra.ι A₂ (KaehlerDifferential.D K A₂ (u : A₂)) ∈
            ⋀[A₂]^1 (KaehlerDifferential K A₂) := by simp
        have hm := SetLike.GradedMul.mul_mem h1 (deRhamMap φA p η).2
        rwa [show 1 + p = p + 1 by omega] at hm⟩
    let γ₂ : deRhamModule K A₂ (p + 1) :=
      (↑u⁻¹ : A₂) • du + deRhamMap φA (p + 1) α'
    have hω₂ : f₂ t₂ • deRhamMap φB (p + 1) ω.1 =
        deRhamMap f₂ (p + 1) (dtWedge (K := K) t₂ p (deRhamMap φA p η) + t₂ • γ₂) := by
      have h1 : f₂ (φA t₁) • deRhamMap φB (p + 1) ω.1 =
          deRhamMap f₂ (p + 1) (deRhamMap φA (p + 1) (dtWedge (K := K) t₁ p η + t₁ • α')) := by
        rw [← deRhamMap_comp_apply, hsqB, deRhamMap_comp_apply, ← hω₁, deRhamMap_smul]
        congr 1
        exact AlgHom.congr_fun hsqB t₁
      have h2 : deRhamMap φA (p + 1) (dtWedge (K := K) t₁ p η + t₁ • α') =
          (u : A₂) • (dtWedge (K := K) t₂ p (deRhamMap φA p η) + t₂ • γ₂) := by
        rw [map_add, deRhamMap_dtWedge, deRhamMap_smul, ht]
        apply Subtype.ext
        change ExteriorAlgebra.ι A₂ (KaehlerDifferential.D K A₂ ((u : A₂) * t₂)) *
            (deRhamMap φA p η).1 + ((u : A₂) * t₂) • (deRhamMap φA (p + 1) α').1 =
          (u : A₂) • (ExteriorAlgebra.ι A₂ (KaehlerDifferential.D K A₂ t₂) * (deRhamMap φA p η).1 +
            t₂ • ((↑u⁻¹ : A₂) • (ExteriorAlgebra.ι A₂ (KaehlerDifferential.D K A₂ (u : A₂)) *
              (deRhamMap φA p η).1) + (deRhamMap φA (p + 1) α').1))
        rw [Derivation.leibniz, map_add, map_smul, map_smul, add_mul, smul_mul_assoc,
          smul_mul_assoc, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_right_comm (u : A₂) t₂ (↑u⁻¹ : A₂), Units.mul_inv, one_mul]
        abel
      rw [h2, deRhamMap_smul, ht, map_mul, ← smul_smul] at h1
      have h3 := congrArg ((↑(Units.map f₂.toMonoidHom u)⁻¹ : B₂) • ·) h1
      have hinv : (↑(Units.map f₂.toMonoidHom u)⁻¹ : B₂) * f₂ (u : A₂) = 1 :=
        Units.inv_mul (Units.map f₂.toMonoidHom u)
      simpa only [smul_smul, ← mul_assoc, hinv, one_mul, one_smul] using h3
    rw [localRes_spec hf₂ hg₂ hs₂ p _ (deRhamMap φA p η) γ₂ hω₂,
      ← deRhamMap_comp_apply, hsqC, deRhamMap_comp_apply]

/-- **`localRes` anti-commutes with the exterior derivative:** `localRes (d ω) = - d (localRes ω)`. -/
theorem localRes_diff [CharZero K] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    {f : A →ₐ[K] B} {g : A →ₐ[K] C} {t : A}
    (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t) (hs : IsSmoothPrincipal K t) (p : ℕ)
    (ω : logForms (K := K) f t (p + 1)) :
    localRes f g t hf hg hs (p + 1) ⟨deRhamDiff K B (p + 1) ω.1, deRhamDiff_mem_logForms f t (p + 1) ω.2⟩ =
      -deRhamDiff K C p (localRes f g t hf hg hs p ω) := by
  rcases hs.isUnit_or_basis with hu | ⟨htReg, d, b, hb⟩
  · have : Subsingleton C := subsingleton_of_isUnit_quot hg hu
    have : Subsingleton (DeRhamAlg K C) := by
      refine ⟨fun x y => ?_⟩
      have h1 : (1 : DeRhamAlg K C) = 0 := by
        rw [← map_one (algebraMap C (DeRhamAlg K C)), Subsingleton.elim (1 : C) 0, map_zero]
      rw [← mul_one x, ← mul_one y, h1, mul_zero, mul_zero]
    exact Subsingleton.elim _ _
  · obtain ⟨x, α', hx, hdecomp⟩ := logForm_decomp hf htReg b hb ω.2
    let φ := basisDualZero (K := K) b
    let η : deRhamModule K A p :=
      ⟨interiorContraction φ x.1, interiorContraction_mem_exteriorPower φ x.2⟩
    have hω : f t • ω.1 = deRhamMap f (p + 1) (dtWedge (K := K) t p η + t • α') := by
      rw [hx, hdecomp]
    rw [localRes_spec hf hg hs p ω η α' hω]
    have hdω : f t • deRhamDiff K B (p + 1) ω.1 =
        deRhamMap f (p + 2) (dtWedge (K := K) t (p + 1) (-deRhamDiff K A p η) +
          t • deRhamDiff K A (p + 1) α') := by
      have hdtω : dtWedge (K := K) (f t) (p + 1) ω.1 =
          deRhamMap f (p + 2) (dtWedge (K := K) t (p + 1) α') := by
        let uB := hf.map_unit.unit
        have huB : (uB : B) = f t := hf.map_unit.unit_spec
        have hmul : f t • dtWedge (K := K) (f t) (p + 1) ω.1 =
            f t • deRhamMap f (p + 2) (dtWedge (K := K) t (p + 1) α') := by
          rw [← map_smul, hω, ← deRhamMap_dtWedge, ← deRhamMap_smul]
          congr 1; apply Subtype.ext
          change ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) *
              (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.1 + t • α'.1) =
            t • (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * α'.1)
          rw [mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_add, mul_smul_comm]
        have h' := congrArg ((↑uB⁻¹ : B) • ·) hmul
        simpa only [← huB, smul_smul, Units.inv_mul, one_smul] using h'
      have hd1 : deRhamDiff K B (p + 1) (f t • ω.1) =
          dtWedge (K := K) (f t) (p + 1) ω.1 + f t • deRhamDiff K B (p + 1) ω.1 := by
        apply Subtype.ext
        change deRhamTotalDiff K B (f t • ω.1.1) =
          ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) * ω.1.1 +
            f t • deRhamTotalDiff K B ω.1.1
        simpa using deRhamTotalDiff_pow_smul (K := K) (f t) 1 ω.1.1
      have hd2 : deRhamDiff K B (p + 1) (f t • ω.1) =
          deRhamMap f (p + 2) (dtWedge (K := K) t (p + 1) (-deRhamDiff K A p η) +
            dtWedge (K := K) t (p + 1) α' + t • deRhamDiff K A (p + 1) α') := by
        rw [hω, ← deRhamMap_diff]
        congr 1; apply Subtype.ext
        change deRhamTotalDiff K A
            (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.1 + t • α'.1) =
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * (-deRhamTotalDiff K A η.1) +
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * α'.1 +
            t • deRhamTotalDiff K A α'.1
        rw [map_add, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, zero_mul, zero_add,
          deRhamParity_ι, neg_mul]
        have ht1 := deRhamTotalDiff_pow_smul (K := K) t 1 α'.1
        simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul] at ht1
        rw [ht1, mul_neg]
        abel
      rw [hd1, hdtω] at hd2
      have h3 := eq_sub_of_add_eq' hd2
      rw [h3, ← map_sub]
      congr 1
      abel
    rw [localRes_spec hf hg hs (p + 1) _ (-deRhamDiff K A p η) (deRhamDiff K A (p + 1) α') hdω,
      map_neg, deRhamMap_diff]

/-- **`localRes` is surjective** in every degree `p : ℕ`! -/
theorem localRes_surjective [CharZero K] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    {f : A →ₐ[K] B} {g : A →ₐ[K] C} {t : A}
    (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t) (hs : IsSmoothPrincipal K t) (p : ℕ) :
    Function.Surjective (localRes f g t hf hg hs p) := by
  intro β
  obtain ⟨η, rfl⟩ := deRhamMap_surjective_of_surjective hg.surj p β
  let uB : Bˣ := hf.map_unit.unit
  have huB : (uB : B) = f t := hf.map_unit.unit_spec
  let ω : deRhamModule K B (p + 1) := (↑uB⁻¹ : B) • deRhamMap f (p + 1) (dtWedge (K := K) t p η)
  have hftω : f t • ω = deRhamMap f (p + 1) (dtWedge (K := K) t p η) := by
    dsimp only [ω]
    rw [← huB, smul_smul, Units.mul_inv, one_smul]
  have hω_mem : ω ∈ logForms (K := K) f t (p + 1) := by
    refine ⟨⟨dtWedge (K := K) t p η, hftω.symm⟩, ?_⟩
    refine ⟨-dtWedge (K := K) t (p + 1) (deRhamDiff K A p η), ?_⟩
    have hd1 : deRhamDiff K B (p + 1) (f t • ω) =
        dtWedge (K := K) (f t) (p + 1) ω + f t • deRhamDiff K B (p + 1) ω := by
      apply Subtype.ext
      change deRhamTotalDiff K B (f t • ω.1) =
        ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) * ω.1 +
          f t • deRhamTotalDiff K B ω.1
      simpa using deRhamTotalDiff_pow_smul (K := K) (f t) 1 ω.1
    have hdtω0 : dtWedge (K := K) (f t) (p + 1) ω = 0 := by
      apply Subtype.ext
      change ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) *
          ((↑uB⁻¹ : B) • (deRhamMap f (p + 1) (dtWedge (K := K) t p η)).1) = 0
      rw [deRhamMap_dtWedge, mul_smul_comm]
      change (↑uB⁻¹ : B) • (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) *
        (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)) * (deRhamMap f p η).1)) = 0
      rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
    rw [hdtω0, zero_add] at hd1
    rw [← hd1, hftω, ← deRhamMap_diff]
    congr 1; apply Subtype.ext
    change -(ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * deRhamTotalDiff K A η.1) =
      deRhamTotalDiff K A (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.1)
    rw [deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, zero_mul, zero_add, deRhamParity_ι, neg_mul]
  refine ⟨⟨ω, hω_mem⟩, ?_⟩
  exact localRes_spec hf hg hs p ⟨ω, hω_mem⟩ η 0 (by simpa using hftω)

/-- Helper: iterated interior contraction along a list of basis indices. -/
private def foldBasisContr {A : Type u} [CommRing A] [Algebra K A] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A)) :
    List (Fin (d + 1)) → DeRhamAlg K A →ₗ[A] DeRhamAlg K A
  | [] => LinearMap.id
  | j :: js => (foldBasisContr b js).comp (interiorContraction (b.coord j))

/-- Helper: for a basis `b : Basis (Fin (d + 1)) A Ω¹_{A/K}` with `b 0 = D t`, if `η ∈ Ω^p_{A/K}`
has `ι_{b.coord 0} η = 0` and `deRhamMap g p η = 0` (where `ker g = Ideal.span {t}`), then
`η = t • η'` for some `η' ∈ Ω^p_{A/K}`! -/
private lemma exists_t_smul_of_deRhamMap_eq_zero {A C : Type u} [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] {g : A →ₐ[K] C} {t : A} (hg : IsAlgQuotBy g t)
    {d : ℕ} (b : Module.Basis (Fin (d + 1)) A (KaehlerDifferential K A))
    (hb : b 0 = KaehlerDifferential.D K A t) (p : ℕ)
    (η : deRhamModule K A p)
    (hhoriz : interiorContraction (basisDualZero (K := K) b) η.1 = 0)
    (hzero : deRhamMap g p η = 0) :
    ∃ η' : deRhamModule K A p, η = t • η' := by
  have hdesc : ∀ i : Fin d, ∃ ψ : KaehlerDifferential K C →ₗ[C] C,
      ∀ x : KaehlerDifferential K A, ψ (kaehlerMap g x) = g (b.coord i.succ x) := by
    intro i
    let D_A : Derivation K A A := (b.coord i.succ).compDer (KaehlerDifferential.D K A)
    have hD_t : D_A t = 0 := by
      change b.coord i.succ (KaehlerDifferential.D K A t) = 0
      rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]
    have hker : ∀ a : A, g a = 0 → g (D_A a) = 0 := by
      intro a ha
      have hmem : a ∈ Ideal.span {t} := by rw [← hg.ker_eq]; exact ha
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      have hgt : g t = 0 := by
        have hm : t ∈ RingHom.ker g.toRingHom := by
          rw [hg.ker_eq]; exact Ideal.subset_span (Set.mem_singleton t)
        exact hm
      rw [D_A.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hD_t, hgt,
        map_zero, mul_zero, zero_mul, add_zero]
    let D_C_fun : C → C := fun c => g (D_A (hg.surj c).choose)
    have hD_C_eq : ∀ a : A, D_C_fun (g a) = g (D_A a) := by
      intro a
      have hdiff : g ((hg.surj (g a)).choose - a) = 0 := by
        rw [map_sub, (hg.surj (g a)).choose_spec, sub_self]
      have h0 := hker _ hdiff
      rw [map_sub, map_sub, sub_eq_zero] at h0
      exact h0
    let D_C : Derivation K C C :=
      { toFun := D_C_fun
        map_add' := fun c₁ c₂ => by
          obtain ⟨a₁, rfl⟩ := hg.surj c₁
          obtain ⟨a₂, rfl⟩ := hg.surj c₂
          rw [← map_add, hD_C_eq, hD_C_eq, hD_C_eq, map_add, map_add]
        map_smul' := fun k c => by
          obtain ⟨a, rfl⟩ := hg.surj c
          rw [← map_smul, hD_C_eq, hD_C_eq, D_A.map_smul, map_smul, RingHom.id_apply]
        map_one_eq_zero' := by
          change D_C_fun 1 = 0
          rw [← map_one g, hD_C_eq, Derivation.map_one_eq_zero, map_zero]
        leibniz' := fun c₁ c₂ => by
          change D_C_fun (c₁ * c₂) = c₁ • D_C_fun c₂ + c₂ • D_C_fun c₁
          obtain ⟨a₁, rfl⟩ := hg.surj c₁
          obtain ⟨a₂, rfl⟩ := hg.surj c₂
          rw [← map_mul, hD_C_eq, hD_C_eq, hD_C_eq, D_A.leibniz, map_add,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul] }
    refine ⟨D_C.liftKaehlerDifferential, fun x => ?_⟩
    have hmem : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      rw [kaehlerMap_D, Derivation.liftKaehlerDifferential_comp_D]
      exact hD_C_eq a
    · simp
    · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add, map_add, map_add, map_add, hx₁, hx₂]
    · intro a x₁ _ hx₁
      rw [kaehlerMap_smul, map_smul, hx₁, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
  choose ψ hψ using hdesc
  have hcontr_nat : ∀ (i : Fin d) (z : DeRhamAlg K A),
      interiorContraction (ψ i) (deRhamAlgMap g z) =
        deRhamAlgMap g (interiorContraction (b.coord i.succ) z) := fun i z =>
    interiorContraction_natural g (b.coord i.succ) (ψ i) (hψ i) z
  let bp := b.exteriorPower p
  have hι_eval : ∀ (j : Fin (d + 1)) (m : ℕ) (v : Fin (m + 1) → Fin (d + 1)),
      interiorContraction (b.coord j) (ExteriorAlgebra.ιMulti A (m + 1) (b ∘ v)) =
        ∑ k : Fin (m + 1), if v k = j then
          (-1 : ℤ) ^ k.1 • ExteriorAlgebra.ιMulti A m (b ∘ v ∘ k.succAbove)
        else 0 := by
    intro j m
    induction m with
    | zero =>
      intro v
      have h1 : ExteriorAlgebra.ιMulti A 1 (b ∘ v) = ExteriorAlgebra.ι A (b (v 0)) := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1, interiorContraction_ι, Fin.sum_univ_one]
      by_cases h0 : v 0 = j
      · simp only [h0, ↓reduceIte, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, Fin.val_zero, pow_zero, one_zsmul, map_one]
        simp [ExteriorAlgebra.ιMulti_apply]
      · simp only [h0, ↓reduceIte, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm h0), map_zero]
    | succ m' ihm =>
      intro v
      have hsplit : ExteriorAlgebra.ιMulti A (m' + 2) (b ∘ v) =
          ExteriorAlgebra.ι A (b (v 0)) * ExteriorAlgebra.ιMulti A (m' + 1) (b ∘ Fin.tail v) := by
        simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
      rw [hsplit, interiorContraction_mul, interiorContraction_ι, deRhamParity_ι,
        neg_mul, ihm (Fin.tail v), Finset.mul_sum]
      conv_rhs => rw [Fin.sum_univ_succ]
      congr 1
      · by_cases h0 : v 0 = j
        · simp only [h0, ↓reduceIte, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_same, map_one, one_mul, Fin.val_zero, pow_zero, one_zsmul]
          rfl
        · simp only [h0, ↓reduceIte, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm h0), map_zero, zero_mul]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : Fin.tail v k = j
        · have hk' : v k.succ = j := hk
          simp only [hk, hk', ↓reduceIte, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
          rw [mul_smul_comm]
          congr 1
          simp only [ExteriorAlgebra.ιMulti_apply, Fin.tail, List.ofFn_succ,
            List.prod_cons, Function.comp_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
        · have hk' : v k.succ ≠ j := hk
          simp only [hk, hk', ↓reduceIte, mul_zero, neg_zero]
  have hfold_basis : ∀ (L : List (Fin (d + 1))) (r : ℕ) (e : Fin r ↪o Fin (d + 1)),
      L.length = r → L.Pairwise (· < ·) →
      foldBasisContr b L (ExteriorAlgebra.ιMulti A r (b ∘ e)) =
        if L.toFinset = Finset.univ.image e then
          algebraMap A (DeRhamAlg K A) 1
        else 0 := by
    intro L
    induction L with
    | nil =>
      intro r e hr _
      cases r with
      | zero =>
        simp only [List.toFinset_nil, Finset.univ_eq_empty, Finset.image_empty, ↓reduceIte,
          foldBasisContr, LinearMap.id_apply, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero,
          List.prod_nil, map_one]
      | succ _ => simp at hr
    | cons j js ih =>
      intro r e hr hpw
      cases r with
      | zero => simp at hr
      | succ r' =>
        simp only [List.length_cons, Nat.succ.injEq] at hr
        rw [List.pairwise_cons] at hpw
        change foldBasisContr b js
            (interiorContraction (b.coord j) (ExteriorAlgebra.ιMulti A (r' + 1) (b ∘ e))) = _
        rw [hι_eval j r' e, map_sum]
        have hj_not_mem : j ∉ js.toFinset := by
          intro hmem
          exact lt_irrefl j (hpw.1 j (List.mem_toFinset.mp hmem))
        by_cases hEq : (j :: js).toFinset = Finset.univ.image e
        · simp only [hEq, ↓reduceIte]
          have hj_mem : j ∈ Finset.univ.image e := by
            rw [← hEq, List.toFinset_cons]; exact Finset.mem_insert_self j _
          obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hj_mem
          have hk₀0 : k₀ = 0 := by
            by_contra hne
            have h0lt : (0 : Fin (r' + 1)) < k₀ := Fin.pos_of_ne_zero hne
            have he0 : e 0 ∈ (j :: js).toFinset := by
              rw [hEq]; exact Finset.mem_image_of_mem e (Finset.mem_univ 0)
            rw [List.toFinset_cons, Finset.mem_insert] at he0
            rcases he0 with h0j | h0js
            · exact (e.strictMono h0lt).ne (h0j.trans hk₀.symm)
            · exact lt_asymm (hpw.1 (e 0) (List.mem_toFinset.mp h0js)) (hk₀ ▸ e.strictMono h0lt)
          subst hk₀0
          rw [Finset.sum_eq_single (0 : Fin (r' + 1))]
          · simp only [hk₀, ↓reduceIte, Fin.val_zero, pow_zero, one_zsmul]
            let e' : Fin r' ↪o Fin (d + 1) := (Fin.succAboveOrderEmb (0 : Fin (r' + 1))).trans e
            have he'_eq : (e : Fin (r' + 1) → Fin (d + 1)) ∘ (0 : Fin (r' + 1)).succAbove = e' := by
              funext i; rfl
            rw [he'_eq, ih r' e' hr hpw.2]
            have hjs_eq : js.toFinset = Finset.univ.image e' := by
              ext x
              constructor
              · intro hx
                have hx' : x ∈ Finset.univ.image e := by
                  rw [← hEq, List.toFinset_cons]; exact Finset.mem_insert_of_mem hx
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
                have hi0 : i ≠ 0 := fun h => hj_not_mem (hk₀ ▸ h ▸ hx)
                obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
                exact Finset.mem_image_of_mem e' (Finset.mem_univ i')
              · intro hx
                obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hx
                have hx' : e' i' ∈ (j :: js).toFinset := by
                  rw [hEq]; exact Finset.mem_image_of_mem e (Finset.mem_univ i'.succ)
                rw [List.toFinset_cons, Finset.mem_insert] at hx'
                exact hx'.resolve_left fun h => (Fin.succ_ne_zero i') (e.injective (h.trans hk₀.symm))
            simp only [hjs_eq, ↓reduceIte]
          · intro k _ hk_ne
            have hkne : e k ≠ j := fun h => hk_ne (e.injective (h.trans hk₀.symm))
            simp only [hkne, ↓reduceIte, map_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · simp only [hEq, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : e k = j
          · simp only [hk, ↓reduceIte, map_zsmul]
            let e' : Fin r' ↪o Fin (d + 1) := (Fin.succAboveOrderEmb k).trans e
            have he'_eq : (e : Fin (r' + 1) → Fin (d + 1)) ∘ k.succAbove = e' := by
              funext i; rfl
            rw [he'_eq, ih r' e' hr hpw.2]
            have hjs_ne : js.toFinset ≠ Finset.univ.image e' := by
              intro heq'
              apply hEq
              rw [List.toFinset_cons, heq']
              ext x
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro (rfl | ⟨i, rfl⟩)
                · exact ⟨k, hk⟩
                · exact ⟨k.succAbove i, rfl⟩
              · rintro ⟨i, rfl⟩
                by_cases hik : i = k
                · exact Or.inl (hik ▸ hk)
                · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hik
                  exact Or.inr ⟨i', hi' ▸ rfl⟩
            simp only [hjs_ne, ↓reduceIte, smul_zero]
          · simp only [hk, ↓reduceIte, map_zero]
  have hpw_lt : ∀ L : List (Fin (d + 1)), L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·) := by
    intro L hle hnd
    induction L with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rw [List.pairwise_cons] at hle ⊢
      rw [List.nodup_cons] at hnd
      exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)), ih hle.2 hnd.2⟩
  have hfold_η : ∀ s : Set.powersetCard (Fin (d + 1)) p,
      foldBasisContr b (s.1.sort (· ≤ ·)) η.1 = algebraMap A (DeRhamAlg K A) (bp.repr η s) := by
    intro s
    let L := s.1.sort (· ≤ ·)
    have hL_len : L.length = p := by rw [Finset.length_sort, s.2]
    have hL_pw : L.Pairwise (· < ·) :=
      hpw_lt L (s.1.pairwise_sort (· ≤ ·)) (s.1.sort_nodup (· ≤ ·))
    have hL_fin : L.toFinset = s.1 := Finset.sort_toFinset s.1 (· ≤ ·)
    have hval : η.1 = ∑ t : Set.powersetCard (Fin (d + 1)) p, bp.repr η t • (bp t).1 := by
      conv_lhs => rw [← bp.sum_repr η]
      exact map_sum (Submodule.subtype _) _ _
    rw [hval, map_sum]
    have hterm : ∀ t : Set.powersetCard (Fin (d + 1)) p,
        foldBasisContr b L (bp.repr η t • (bp t).1) =
          if s = t then algebraMap A (DeRhamAlg K A) (bp.repr η t) else 0 := by
      intro t
      rw [map_smul]
      have htcard : t.1.card = p := t.2
      have hbt : (bp t).1 = ExteriorAlgebra.ιMulti A p (b ∘ (t.1.orderEmbOfFin htcard)) := by
        change (b.exteriorPower p t).1 = _
        rw [exteriorPower.basis_apply]
        rfl
      have himg : Finset.univ.image (t.1.orderEmbOfFin htcard) = t.1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem t.1 htcard i
        · intro hx
          have hmem : x ∈ Set.range (t.1.orderEmbOfFin htcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          exact hmem
      rw [hbt, hfold_basis L p (t.1.orderEmbOfFin htcard) hL_len hL_pw, hL_fin, himg]
      by_cases hst : s = t
      · subst hst; simp only [↓reduceIte, Algebra.smul_def, map_one, mul_one]
      · have hne : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
        simp only [hne, hst, ↓reduceIte, smul_zero]
    rw [Finset.sum_congr rfl fun t _ => hterm t]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp only [hts.symm, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hzero_coeff : ∀ s : Set.powersetCard (Fin (d + 1)) p, g (bp.repr η s) = 0 := by
    intro s
    let L := s.1.sort (· ≤ ·)
    by_cases h0 : (0 : Fin (d + 1)) ∈ s.1
    · have h0L : (0 : Fin (d + 1)) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h0
      cases hLeq : L with
      | nil => simp [hLeq] at h0L
      | cons j js =>
        have hpw : (j :: js).Pairwise (· < ·) :=
          hLeq ▸ hpw_lt L (s.1.pairwise_sort (· ≤ ·)) (s.1.sort_nodup (· ≤ ·))
        have hj0 : j = 0 := by
          rw [hLeq, List.mem_cons] at h0L
          rcases h0L with h | h
          · exact h.symm
          · exact False.elim (not_lt.mpr (Fin.zero_le j) ((List.pairwise_cons.mp hpw).1 0 h))
        subst hj0
        have hf0 : foldBasisContr b L η.1 = 0 := by
          rw [hLeq]
          change foldBasisContr b js (interiorContraction (basisDualZero (K := K) b) η.1) = 0
          rw [hhoriz, map_zero]
        have halg0 : algebraMap A (DeRhamAlg K A) (bp.repr η s) = 0 :=
          (hfold_η s).symm.trans hf0
        let augA : DeRhamAlg K A →ₐ[A] A := ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩
        have hrepr0 : bp.repr η s = 0 := by
          have := congrArg augA halg0
          rwa [AlgHom.commutes, map_zero] at this
        rw [hrepr0, map_zero]
    · have hcomm : ∀ (M : List (Fin (d + 1))), (∀ j ∈ M, j ≠ 0) →
          ∃ F : DeRhamAlg K C →ₗ[C] DeRhamAlg K C,
            ∀ z : DeRhamAlg K A, deRhamAlgMap g (foldBasisContr b M z) = F (deRhamAlgMap g z) := by
        intro M
        induction M with
        | nil => intro _; exact ⟨LinearMap.id, fun _ => rfl⟩
        | cons j js ih =>
          intro hM
          have hj0 : j ≠ 0 := hM j (List.mem_cons_self ..)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj0
          obtain ⟨F, hF⟩ := ih (fun k hk => hM k (List.mem_cons_of_mem _ hk))
          refine ⟨F.comp (interiorContraction (ψ i)), fun z => ?_⟩
          change deRhamAlgMap g (foldBasisContr b js (interiorContraction (b.coord i.succ) z)) = _
          rw [hF, LinearMap.comp_apply, hcontr_nat i z]
      obtain ⟨F, hF⟩ := hcomm L (fun j hj hjeq => h0 (hjeq ▸ (Finset.mem_sort (· ≤ ·)).mp hj))
      have hz0 : deRhamAlgMap g (foldBasisContr b L η.1) = 0 := by
        rw [hF η.1]
        have hη0 : deRhamAlgMap g η.1 = 0 := congrArg Subtype.val hzero
        rw [hη0, map_zero]
      rw [hfold_η s, deRhamAlgMap_algebraMap] at hz0
      let augC : DeRhamAlg K C →ₐ[C] C := ExteriorAlgebra.lift C ⟨0, fun _ => by simp⟩
      have hrepr0 := congrArg augC hz0
      rwa [AlgHom.commutes, map_zero] at hrepr0
  have hdvd : ∀ s : Set.powersetCard (Fin (d + 1)) p, ∃ c : A, bp.repr η s = t * c := by
    intro s
    have hmem : bp.repr η s ∈ Ideal.span {t} := by
      rw [← hg.ker_eq]; exact hzero_coeff s
    exact Ideal.mem_span_singleton.mp hmem
  choose c hc using hdvd
  refine ⟨∑ s : Set.powersetCard (Fin (d + 1)) p, c s • bp s, ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [← bp.sum_repr η]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, hc s]

/-- **Exactness of `localRes`:** `ker (localRes f g t hf hg hs p) = range (deRhamMap f (p + 1))`
(inside `logForms f t (p + 1)`), and in degree `0`, `logForms f t 0 = range (deRhamMap f 0)`. -/
theorem localRes_exact [CharZero K] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    {f : A →ₐ[K] B} {g : A →ₐ[K] C} {t : A}
    (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t) (hs : IsSmoothPrincipal K t) :
    (∀ ω : logForms (K := K) f t 0, ∃ γ : deRhamModule K A 0, deRhamMap f 0 γ = ω.1) ∧
    (∀ (p : ℕ) (ω : logForms (K := K) f t (p + 1)),
      localRes f g t hf hg hs p ω = 0 ↔
        ∃ γ : deRhamModule K A (p + 1), deRhamMap f (p + 1) γ = ω.1) := by
  rcases hs.isUnit_or_basis with hu | ⟨htReg, d, b, hb⟩
  · constructor
    · intro ω; exact (hf.deRhamMap_bijective_of_isUnit hu 0).2 ω.1
    · intro p ω
      have : Subsingleton C := subsingleton_of_isUnit_quot hg hu
      have : Subsingleton (DeRhamAlg K C) := by
        refine ⟨fun x y => ?_⟩
        have h1 : (1 : DeRhamAlg K C) = 0 := by
          rw [← map_one (algebraMap C (DeRhamAlg K C)), Subsingleton.elim (1 : C) 0, map_zero]
        rw [← mul_one x, ← mul_one y, h1, mul_zero, mul_zero]
      exact ⟨fun _ => (hf.deRhamMap_bijective_of_isUnit hu (p + 1)).2 ω.1,
        fun _ => Subsingleton.elim _ _⟩
  · let uB : Bˣ := hf.map_unit.unit
    have huB : (uB : B) = f t := hf.map_unit.unit_spec
    have hcancel : ∀ {r : ℕ} {v₁ v₂ : deRhamModule K B r}, f t • v₁ = f t • v₂ → v₁ = v₂ := by
      intro r v₁ v₂ h
      have h' := congrArg ((↑uB⁻¹ : B) • ·) h
      simpa only [← huB, smul_smul, Units.inv_mul, one_smul] using h'
    constructor
    · intro ω
      obtain ⟨x, hx⟩ := ω.2.1
      obtain ⟨y, hy⟩ := ω.2.2
      have hx1 : f t ^ (0 + 1) • ω.1 = deRhamMap f 0 x := by simpa using hx.symm
      have hid := pole_diff_identity hf htReg b hx1 hy.symm
      obtain ⟨α', hα'⟩ := pole_split_zero b hb x y hid
      refine ⟨α', ?_⟩
      apply hcancel
      rw [← deRhamMap_smul, ← hα', hx]
    · intro p ω
      constructor
      · intro hres0
        obtain ⟨x, α', hx, hdecomp⟩ := logForm_decomp hf htReg b hb ω.2
        let φ := basisDualZero (K := K) b
        let η : deRhamModule K A p :=
          ⟨interiorContraction φ x.1, interiorContraction_mem_exteriorPower φ x.2⟩
        have hω : f t • ω.1 = deRhamMap f (p + 1) (dtWedge (K := K) t p η + t • α') := by
          rw [hx, hdecomp]
        rw [localRes_spec hf hg hs p ω η α' hω] at hres0
        have hhoriz : interiorContraction φ η.1 = 0 := interiorContraction_comp_self φ x.1
        obtain ⟨η', hη'⟩ := exists_t_smul_of_deRhamMap_eq_zero hg b hb p η hhoriz hres0
        refine ⟨dtWedge (K := K) t p η' + α', ?_⟩
        apply hcancel
        rw [← deRhamMap_smul, hω, smul_add, ← map_smul, ← hη']
      · rintro ⟨γ, hγ⟩
        have hω : f t • ω.1 = deRhamMap f (p + 1) (dtWedge (K := K) t p 0 + t • γ) := by
          rw [map_zero, zero_add, deRhamMap_smul, hγ]
        rw [localRes_spec hf hg hs p ω 0 γ hω, map_zero]

/-! ### General Bicomplex Subcomplex Push-Up Quasi-Isomorphism -/

/-- A first-quadrant sub-bicomplex `S ⊆ B` whose horizontal quotients are acyclic in every column
induces a quasi-isomorphism `S.tot ↪ B.tot`! -/
theorem bicomplex_sub_incl_isQuasiIso [CharZero K] {B : KBicomplex.{u, v} K}
    (S : ∀ p q : ℕ, Submodule K (B.obj p q))
    (hdH : ∀ p q (x : B.obj p q), x ∈ S p q → B.dH p q x ∈ S (p + 1) q)
    (hdV : ∀ p q (x : B.obj p q), x ∈ S p q → B.dV p q x ∈ S p (q + 1))
    (hpush0 : ∀ q (x : B.obj 0 q), B.dH 0 q x ∈ S 1 q → x ∈ S 0 q)
    (hpush : ∀ p q (x : B.obj (p + 1) q), B.dH (p + 1) q x ∈ S (p + 2) q →
      ∃ y : B.obj p q, x - B.dH p q y ∈ S (p + 1) q) :
    let BS : KBicomplex.{u, v} K :=
      { obj := fun p q => S p q
        dH := fun p q =>
          { toFun := fun x => ⟨B.dH p q x.1, hdH p q x.1 x.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        dV := fun p q =>
          { toFun := fun x => ⟨B.dV p q x.1, hdV p q x.1 x.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        dH_dH := fun p q => LinearMap.ext fun x => Subtype.ext (B.dH_dH_apply p q x.1)
        dV_dV := fun p q => LinearMap.ext fun x => Subtype.ext (B.dV_dV_apply p q x.1)
        comm := fun p q => LinearMap.ext fun x => Subtype.ext (B.comm_apply p q x.1) }
    let incl : KChainMap BS.tot B.tot :=
      { f := fun d => match d with
          | Int.ofNat n =>
            { toFun := fun z p q h => (z p q h).1
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          | Int.negSucc _ => 0
        comm := fun d => match d with
          | Int.ofNat n => LinearMap.ext fun z => by
            funext p q h
            cases p <;> cases q
            · exfalso; have h0 := h.down; change 0 + 0 = n + 1 at h0; omega
            · rfl
            · rfl
            · rfl
          | Int.negSucc k => by
            cases k with
            | zero => exact LinearMap.ext fun _ => rfl
            | succ _ => exact LinearMap.ext fun _ => rfl }
    incl.IsQuasiIso := by
  intro BS incl
  have htotDD : ∀ (r : ℕ) (w : B.totObj r), B.totD (r + 1) (B.totD r w) = 0 :=
    fun r w => LinearMap.congr_fun (B.totD_comp_totD r) w
  have hpushTot : ∀ (n : ℕ) (x : B.totObj n),
      (∀ p q (h : PLift (p + q = n + 1)), B.totD n x p q h ∈ S p q) →
      (match n with
       | 0 => ∀ p q (h : PLift (p + q = 0)), x p q h ∈ S p q
       | m + 1 => ∃ y : B.totObj m,
           ∀ p q (h : PLift (p + q = m + 1)), (x - B.totD m y) p q h ∈ S p q) := by
    intro n
    cases n with
    | zero =>
      intro x hdx p q h
      have hp : p = 0 := by have := h.down; omega
      have hq : q = 0 := by have := h.down; omega
      subst hp; subst hq
      apply hpush0 0
      have h1 := hdx 1 0 ⟨rfl⟩
      rwa [KBicomplex.totD_succ_zero] at h1
    | succ m =>
      have hstep : ∀ (k : ℕ) (x : B.totObj (m + 1)),
          (∀ p q (h : PLift (p + q = m + 2)), B.totD (m + 1) x p q h ∈ S p q) →
          ∃ y : B.totObj m, ∀ p q (h : PLift (p + q = m + 1)), q < k →
            (x - B.totD m y) p q h ∈ S p q := by
        intro k
        induction k with
        | zero =>
          intro x _
          exact ⟨0, fun _ _ _ hq => absurd hq (Nat.not_lt_zero _)⟩
        | succ k ih =>
          intro x hdx
          obtain ⟨y₁, hy₁⟩ := ih x hdx
          set x₁ := x - B.totD m y₁
          have hdx₁ : ∀ p q (h : PLift (p + q = m + 2)), B.totD (m + 1) x₁ p q h ∈ S p q := by
            intro p q h
            have heq : B.totD (m + 1) x₁ = B.totD (m + 1) x := by
              change B.totD (m + 1) (x - B.totD m y₁) = _
              rw [map_sub, htotDD m y₁, sub_zero]
            rw [heq]; exact hdx p q h
          by_cases hk : k ≤ m + 1
          · obtain ⟨p₀, hp₀_eq⟩ : ∃ p₀, p₀ = m + 1 - k := ⟨_, rfl⟩
            have hp₀k : p₀ + k = m + 1 := by rw [hp₀_eq]; exact Nat.sub_add_cancel hk
            have hdH_mem : B.dH p₀ k (x₁ p₀ k ⟨hp₀k⟩) ∈ S (p₀ + 1) k := by
              have htot := hdx₁ (p₀ + 1) k ⟨by omega⟩
              cases k with
              | zero =>
                rwa [KBicomplex.totD_succ_zero] at htot
              | succ k' =>
                rw [KBicomplex.totD_succ_succ] at htot
                have hprev : x₁ (p₀ + 1) k' ⟨by omega⟩ ∈ S (p₀ + 1) k' :=
                  hy₁ (p₀ + 1) k' ⟨by omega⟩ (Nat.lt_succ_self k')
                have hdV_mem : ((-1 : ℤ) ^ (p₀ + 1)) • B.dV (p₀ + 1) k' (x₁ (p₀ + 1) k' ⟨by omega⟩) ∈
                    S (p₀ + 1) (k' + 1) := by
                  have hv := hdV (p₀ + 1) k' _ hprev
                  rcases neg_one_pow_eq_or ℤ (p₀ + 1) with h1 | h1
                  · rw [h1, one_zsmul]; exact hv
                  · rw [h1, neg_one_zsmul]; exact Submodule.neg_mem _ hv
                have hsub := Submodule.sub_mem _ htot hdV_mem
                simpa only [add_sub_cancel_right] using hsub
            cases p₀ with
            | zero =>
              have hx_mem : x₁ 0 k ⟨hp₀k⟩ ∈ S 0 k :=
                hpush0 k (x₁ 0 k ⟨hp₀k⟩) hdH_mem
              refine ⟨y₁, fun p q h hq => ?_⟩
              by_cases hqk : q < k
              · exact hy₁ p q h hqk
              · have hqeq : q = k := by omega
                subst hqeq
                have hpeq : p = 0 := by have := h.down; omega
                subst hpeq
                exact hx_mem
            | succ p' =>
              obtain ⟨z, hz⟩ := hpush p' k (x₁ (p' + 1) k ⟨hp₀k⟩) hdH_mem
              have hp'k : p' + k = m := by omega
              let y₂ : B.totObj m := B.totSingle hp'k z
              refine ⟨y₁ + y₂, fun p q h hq => ?_⟩
              have hrew : (x - B.totD m (y₁ + y₂)) p q h = x₁ p q h - B.totD m y₂ p q h := by
                change x p q h - (B.totD m (y₁ + y₂)) p q h = _
                rw [map_add]
                change x p q h - (B.totD m y₁ p q h + B.totD m y₂ p q h) =
                  (x p q h - B.totD m y₁ p q h) - B.totD m y₂ p q h
                abel
              rw [hrew]
              by_cases hqk : q < k
              · have hy₂0 : B.totD m y₂ p q h = 0 := by
                  cases p with
                  | zero =>
                    cases q with
                    | zero => exfalso; have h0 := h.down; change 0 + 0 = m + 1 at h0; omega
                    | succ q' =>
                      rw [KBicomplex.totD_zero_succ]
                      have hne : q' ≠ k := by omega
                      change B.dV 0 q' (B.totSingle hp'k z 0 q' _) = 0
                      simp [KBicomplex.totSingle, hne]
                  | succ p'' =>
                    cases q with
                    | zero =>
                      rw [KBicomplex.totD_succ_zero]
                      have hne : (0 : ℕ) ≠ k := by omega
                      change B.dH p'' 0 (B.totSingle hp'k z p'' 0 _) = 0
                      simp [KBicomplex.totSingle, hne]
                    | succ q' =>
                      rw [KBicomplex.totD_succ_succ]
                      have hne1 : q' + 1 ≠ k := by omega
                      have hne2 : q' ≠ k := by omega
                      change B.dH p'' (q' + 1) (B.totSingle hp'k z p'' (q' + 1) _) +
                        ((-1 : ℤ) ^ (p'' + 1)) • B.dV (p'' + 1) q' (B.totSingle hp'k z (p'' + 1) q' _) = 0
                      simp [KBicomplex.totSingle, hne1, hne2]
                rw [hy₂0, sub_zero]
                exact hy₁ p q h hqk
              · have hqeq : q = k := by omega
                have hpeq : p = p' + 1 := by have := h.down; omega
                have hy₂_val_gen : ∀ (k₀ : ℕ) (hk₀ : p' + k₀ = m) (z₀ : B.obj p' k₀)
                    (h₀ : PLift ((p' + 1) + k₀ = m + 1)),
                    B.totD m (B.totSingle hk₀ z₀) (p' + 1) k₀ h₀ = B.dH p' k₀ z₀ := by
                  intro k₀ hk₀ z₀ h₀
                  cases k₀ with
                  | zero =>
                    rw [KBicomplex.totD_succ_zero]
                    rw [KBicomplex.totSingle_self B hk₀ z₀]
                  | succ k' =>
                    rw [KBicomplex.totD_succ_succ]
                    have h1 : B.totSingle hk₀ z₀ p' (k' + 1) ⟨hk₀⟩ = z₀ :=
                      KBicomplex.totSingle_self B hk₀ z₀
                    have h2 : B.totSingle hk₀ z₀ (p' + 1) k' ⟨by omega⟩ = 0 :=
                      KBicomplex.totSingle_ne_p B hk₀ z₀ _ (by omega)
                    change B.dH p' (k' + 1) (B.totSingle hk₀ z₀ p' (k' + 1) _) +
                      ((-1 : ℤ) ^ (p' + 1)) • B.dV (p' + 1) k' (B.totSingle hk₀ z₀ (p' + 1) k' _) = _
                    rw [h1, h2, map_zero, smul_zero, add_zero]
                subst hqeq
                subst hpeq
                rw [hy₂_val_gen q hp'k z h]
                exact hz
          · refine ⟨y₁, fun p q h _ => hy₁ p q h (by have := h.down; omega)⟩
      intro x hdx
      obtain ⟨y, hy⟩ := hstep (m + 2) x hdx
      exact ⟨y, fun p q h => hy p q h (by have := h.down; omega)⟩
  -- Deduce `incl.IsQuasiIso` in every integer degree `d`!
  have hmem_succ : ∀ (C : KComplex K) (m : ℕ) (x : C.obj (Int.ofNat (m + 1))),
      x ∈ C.boundaries (Int.ofNat (m + 1)) ↔ ∃ y : C.obj (Int.ofNat m), C.d (Int.ofNat m) y = x :=
    fun C m x => C.mem_boundaries_succ_iff (Int.ofNat m) x
  intro d
  cases d with
  | negSucc k =>
    have hsub1 : Subsingleton (BS.tot.H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext
      exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) x.1 y.1
    have hsub2 : Subsingleton (B.tot.H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext
      exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) x.1 y.1
    exact ⟨fun a b _ => @Subsingleton.elim _ hsub1 a b,
      fun b => ⟨0, @Subsingleton.elim _ hsub2 _ b⟩⟩
  | ofNat n =>
    constructor
    · -- Injectivity on `H^n`
      intro a₁ a₂ hEq
      rw [← sub_eq_zero] at hEq ⊢
      rw [← map_sub] at hEq
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (BS.tot.boundariesInCycles (Int.ofNat n)) (a₁ - a₂)
      rw [← hz] at hEq ⊢
      change Submodule.Quotient.mk (p := B.tot.boundariesInCycles (Int.ofNat n))
        ⟨incl.f (Int.ofNat n) z.1, _⟩ = 0 at hEq
      rw [Submodule.Quotient.mk_eq_zero] at hEq ⊢
      cases n with
      | zero =>
        obtain ⟨y, hy⟩ := hEq
        have hy0 : y = 0 := @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) y 0
        subst hy0
        have hz0 : incl.f 0 z.1 = 0 := by
          have h1 : (B.tot.dEq (sub_add_cancel (Int.ofNat 0) 1)) 0 = incl.f 0 z.1 := hy
          simpa using h1.symm
        have hz0' : z.1 = 0 := by
          funext p q h
          exact Subtype.ext (congrFun (congrFun (congrFun hz0 p) q) h)
        refine ⟨0, ?_⟩
        change (BS.tot.dEq (sub_add_cancel (Int.ofNat 0) 1)) 0 = z.1
        rw [map_zero, hz0']
      | succ m =>
        have hEq' : incl.f (Int.ofNat (m + 1)) z.1 ∈ B.tot.boundaries (Int.ofNat (m + 1)) := hEq
        obtain ⟨w, hw⟩ := (hmem_succ B.tot m _).mp hEq'
        change z.1 ∈ BS.tot.boundaries (Int.ofNat (m + 1))
        rw [hmem_succ BS.tot m]
        have hdw : ∀ p q (h : PLift (p + q = m + 1)), B.totD m w p q h ∈ S p q := by
          intro p q h
          have he : B.totD m w p q h = (z.1 p q h).1 := congrFun (congrFun (congrFun hw p) q) h
          rw [he]; exact (z.1 p q h).2
        cases m with
        | zero =>
          have hw_mem := hpushTot 0 w hdw
          let w' : BS.totObj 0 := fun p q h => ⟨w p q h, hw_mem p q h⟩
          refine ⟨w', ?_⟩
          funext p q h
          apply Subtype.ext
          have h1 : (incl.f 1 (BS.totD 0 w')) p q h = (B.totD 0 w) p q h :=
            (congrFun (congrFun (congrFun (incl.comm_apply 0 w') p) q) h).symm
          exact h1.trans (congrFun (congrFun (congrFun hw p) q) h)
        | succ m' =>
          let w0 : B.totObj (m' + 1) := w
          obtain ⟨u, hu⟩ := hpushTot (m' + 1) w0 hdw
          let w' : BS.totObj (m' + 1) := fun p q h => ⟨(w0 - B.totD m' u) p q h, hu p q h⟩
          refine ⟨w', ?_⟩
          funext p q h
          apply Subtype.ext
          have h1 : (incl.f (Int.ofNat (m' + 2)) (BS.totD (m' + 1) w')) p q h =
              (B.totD (m' + 1) (w0 - B.totD m' u)) p q h :=
            (congrFun (congrFun (congrFun (incl.comm_apply (Int.ofNat (m' + 1)) w') p) q) h).symm
          have h2 : B.totD (m' + 1) (w0 - B.totD m' u) = B.totD (m' + 1) w0 := by
            rw [map_sub, htotDD m' u, sub_zero]
          exact h1.trans ((congrFun (congrFun (congrFun h2 p) q) h).trans
            (congrFun (congrFun (congrFun hw p) q) h))
    · -- Surjectivity on `H^n`
      intro c
      induction c using Submodule.Quotient.induction_on with | H z =>
      let z0 : B.totObj n := z.1
      have hz0 : B.totD n z0 = 0 := z.2
      have hdz : ∀ p q (h : PLift (p + q = n + 1)), B.totD n z0 p q h ∈ S p q := by
        intro p q h
        have h0 : B.totD n z0 p q h = 0 := congrFun (congrFun (congrFun hz0 p) q) h
        rw [h0]; exact Submodule.zero_mem _
      cases n with
      | zero =>
        have hz_mem := hpushTot 0 z0 hdz
        let z' : BS.totObj 0 := fun p q h => ⟨z0 p q h, hz_mem p q h⟩
        have hz'_d : BS.tot.d 0 z' = 0 := by
          funext p q h; apply Subtype.ext
          have h1 : (incl.f 1 (BS.totD 0 z')) p q h = (B.totD 0 z0) p q h :=
            (congrFun (congrFun (congrFun (incl.comm_apply 0 z') p) q) h).symm
          exact h1.trans (congrFun (congrFun (congrFun hz0 p) q) h)
        refine ⟨BS.tot.mkH 0 z' hz'_d, ?_⟩
        rfl
      | succ m =>
        obtain ⟨y, hy⟩ := hpushTot (m + 1) z0 hdz
        let z' : BS.totObj (m + 1) := fun p q h => ⟨(z0 - B.totD m y) p q h, hy p q h⟩
        have hz'_d : BS.tot.d (Int.ofNat (m + 1)) z' = 0 := by
          funext p q h; apply Subtype.ext
          have h1 : (incl.f (Int.ofNat (m + 2)) (BS.totD (m + 1) z')) p q h =
              (B.totD (m + 1) (z0 - B.totD m y)) p q h :=
            (congrFun (congrFun (congrFun (incl.comm_apply (Int.ofNat (m + 1)) z') p) q) h).symm
          have h2 : B.totD (m + 1) (z0 - B.totD m y) = 0 := by
            rw [map_sub, htotDD m y, sub_zero]
            exact hz0
          exact h1.trans (congrFun (congrFun (congrFun h2 p) q) h)
        refine ⟨BS.tot.mkH (Int.ofNat (m + 1)) z' hz'_d, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        exact (hmem_succ B.tot m ((z0 - B.totD m y) - z0)).mpr
          ⟨-y, by change B.totD m (-y) = (z0 - B.totD m y) - z0; rw [map_neg]; abel⟩

end CodimOneLogAlg

/-!
## Global Smooth Codimension-1 Divisor Data, Gysin Isomorphism & Poincaré Residue

Packages a global smooth codimension-1 divisor `i : Z ⟶ M` with open complement `j : U ⟶ M`
equipped with a compatible triple of finite affine covers and local defining equations `t_α`, and
constructs:
- `SmoothDivisorData.gysin`: canonical codimension-1 Gysin isomorphism
  `H_dR sZ hZ n ≃ₗ[K] H_dR_support hj hM hU (n + 2)` for every `n : ℕ`,
- `SmoothDivisorData.gysinPushforward`: `H_dR sZ hZ n →ₗ[K] H_dR sM hM (n + 2)`,
- `SmoothDivisorData.residue`: canonical Poincaré residue map
  `H_dR sU hU (n + 1) →ₗ[K] H_dR sZ hZ n`,
- Exactness of the Gysin sequence
  `H^{n+1}(M) → H^{n+1}(U) →^{residue} H^n(Z) →^{gysinPushforward} H^{n+2}(M) → H^{n+2}(U)`,
- Strict naturality of `residue` and `gysinPushforward` under any `SmoothDivisorHom`!
-/

section GlobalSmoothDivisor

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

variable {K : Type u} [Field K]

/-- A global smooth codimension-1 divisor `i : Z ⟶ M` with open complement `j : U ⟶ M`
equipped with a compatible `m`-open affine cover and local defining equations `t α`. -/
structure SmoothDivisorData {M U Z : Scheme.{u}}
    [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)}
    {sU : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ M} {i : Z ⟶ M}
    (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ) where
  covM : FinAffineCover M
  openU : Fin covM.m → U.Opens
  isAffineU : ∀ k, IsAffineOpen (openU k)
  coversU : ⨆ k, openU k = ⊤
  hUle : ∀ k, openU k ≤ j ⁻¹ᵁ covM.open_ k
  openZ : Fin covM.m → Z.Opens
  isAffineZ : ∀ k, IsAffineOpen (openZ k)
  coversZ : ⨆ k, openZ k = ⊤
  hZle : ∀ k, openZ k ≤ i ⁻¹ᵁ covM.open_ k
  t : ∀ {q : ℕ} (α : Fin (q + 1) → Fin covM.m), Sec sM (covM.inter α)
  hLoc : ∀ {q : ℕ} (α : Fin (q + 1) → Fin covM.m),
    IsAlgLocAway
      (secPullback hj (show opensInter openU α ≤ j ⁻¹ᵁ covM.inter α from fun _ hx => by
        rw [Scheme.Hom.mem_preimage, mem_opensInter]
        exact fun k => hUle (α k) ((mem_opensInter openU α _).mp hx k)))
      (t α)
  hQuot : ∀ {q : ℕ} (α : Fin (q + 1) → Fin covM.m),
    IsAlgQuotBy
      (secPullback hi (show opensInter openZ α ≤ i ⁻¹ᵁ covM.inter α from fun _ hx => by
        rw [Scheme.Hom.mem_preimage, mem_opensInter]
        exact fun k => hZle (α k) ((mem_opensInter openZ α _).mp hx k)))
      (t α)
  hSmooth : ∀ {q : ℕ} (α : Fin (q + 1) → Fin covM.m), IsSmoothPrincipal K (t α)
  hFace : ∀ {q : ℕ} (α : Fin (q + 2) → Fin covM.m) (k : Fin (q + 2)),
    ∃ u : (Sec sM (covM.inter α))ˣ,
      secRes sM (opensInter_le_face covM.open_ α k) (t (α ∘ k.succAbove)) =
        (u : Sec sM (covM.inter α)) * t α

namespace SmoothDivisorData

variable {M U Z : Scheme.{u}}
    [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)}
    {sU : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ M} {i : Z ⟶ M}
    {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
    (D : SmoothDivisorData (K := K) hj hi)

/-- Induced `FinAffineCover U` with the same index set `Fin D.covM.m`. -/
def covU : FinAffineCover U where
  m := D.covM.m
  open_ := D.openU
  isAffine := D.isAffineU
  covers := D.coversU

/-- Induced `FinAffineCover Z` with the same index set `Fin D.covM.m`. -/
def covZ : FinAffineCover Z where
  m := D.covM.m
  open_ := D.openZ
  isAffine := D.isAffineZ
  covers := D.coversZ

lemma interU_le {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m) :
    D.covU.inter α ≤ j ⁻¹ᵁ D.covM.inter α := fun _ hx => by
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  exact fun k => D.hUle (α k) ((mem_opensInter D.openU α _).mp hx k)

lemma interZ_le {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m) :
    D.covZ.inter α ≤ i ⁻¹ᵁ D.covM.inter α := fun _ hx => by
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  exact fun k => D.hZle (α k) ((mem_opensInter D.openZ α _).mp hx k)

/-- Ring pullback `O_M(V_α) → O_U(U_α)`. -/
def mapU {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m) :
    Sec sM (D.covM.inter α) →ₐ[K] Sec sU (D.covU.inter α) :=
  secPullback hj (D.interU_le α)

/-- Ring pullback `O_M(V_α) → O_Z(Z_α)`. -/
def mapZ {q : ℕ} (α : Fin (q + 1) → Fin D.covM.m) :
    Sec sM (D.covM.inter α) →ₐ[K] Sec sZ (D.covZ.inter α) :=
  secPullback hi (D.interZ_le α)

lemma mapU_face_sq {q : ℕ} (α : Fin (q + 2) → Fin D.covM.m) (k : Fin (q + 2)) :
    (D.mapU α).comp (secRes sM (opensInter_le_face D.covM.open_ α k)) =
      (secRes sU (opensInter_le_face D.covU.open_ α k)).comp (D.mapU (α ∘ k.succAbove)) := by
  ext a
  change (D.covM.open_ |> fun _ =>
    (M.presheaf.map (homOfLE (opensInter_le_face D.covM.open_ α k)).op ≫
      j.appLE _ _ (D.interU_le α)).hom a) =
    (j.appLE _ _ (D.interU_le (α ∘ k.succAbove)) ≫
      U.presheaf.map (homOfLE (opensInter_le_face D.covU.open_ α k)).op).hom a
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

lemma mapZ_face_sq {q : ℕ} (α : Fin (q + 2) → Fin D.covM.m) (k : Fin (q + 2)) :
    (D.mapZ α).comp (secRes sM (opensInter_le_face D.covM.open_ α k)) =
      (secRes sZ (opensInter_le_face D.covZ.open_ α k)).comp (D.mapZ (α ∘ k.succAbove)) := by
  ext a
  change (M.presheaf.map (homOfLE (opensInter_le_face D.covM.open_ α k)).op ≫
      i.appLE _ _ (D.interZ_le α)).hom a =
    (i.appLE _ _ (D.interZ_le (α ∘ k.succAbove)) ≫
      Z.presheaf.map (homOfLE (opensInter_le_face D.covZ.open_ α k)).op).hom a
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- Pointwise logarithmic sub-module of the `(p, q)` Čech–de Rham cochains on `U`. -/
def logSub (p q : ℕ) : Submodule K ((cechDeRhamBicomplex sU D.covU).obj p q) where
  carrier := {c | ∀ α : Fin (q + 1) → Fin D.covM.m, c α ∈ logForms (K := K) (D.mapU α) (D.t α) p}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun h₁ h₂ α => Submodule.add_mem _ (h₁ α) (h₂ α)
  smul_mem' := fun r _ h α => Submodule.smul_mem _ r (h α)

lemma logSub_dH (p q : ℕ) (c : (cechDeRhamBicomplex sU D.covU).obj p q)
    (hc : c ∈ D.logSub p q) :
    (cechDeRhamBicomplex sU D.covU).dH p q c ∈ D.logSub (p + 1) q :=
  fun α => deRhamDiff_mem_logForms (D.mapU α) (D.t α) p (hc α)

lemma logSub_dV (p q : ℕ) (c : (cechDeRhamBicomplex sU D.covU).obj p q)
    (hc : c ∈ D.logSub p q) :
    (cechDeRhamBicomplex sU D.covU).dV p q c ∈ D.logSub p (q + 1) := by
  intro α
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (secRes sU (opensInter_le_face D.covU.open_ α k)) p (c (α ∘ k.succAbove))) ∈
    logForms (K := K) (D.mapU α) (D.t α) p
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨u, hu⟩ := D.hFace α k
  have hmem := deRhamMap_mem_logForms_of_unit_mul (D.mapU_face_sq α k) u hu p (hc (α ∘ k.succAbove))
  rcases neg_one_pow_eq_or ℤ k.1 with h1 | h1
  · rw [h1, one_zsmul]; exact hmem
  · rw [h1, neg_one_zsmul]; exact Submodule.neg_mem _ hmem

/-- The logarithmic Čech–de Rham bicomplex `C•(U, Ω•_M(log Z))`. -/
def logBicomplex : KBicomplex.{u, u} K where
  obj p q := D.logSub p q
  addCommGroup p q := (D.logSub p q).addCommGroup
  module p q := (D.logSub p q).module
  dH p q :=
    { toFun := fun x => ⟨(cechDeRhamBicomplex sU D.covU).dH p q x.1, D.logSub_dH p q x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  dV p q :=
    { toFun := fun x => ⟨(cechDeRhamBicomplex sU D.covU).dV p q x.1, D.logSub_dV p q x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  dH_dH p q := LinearMap.ext fun x => Subtype.ext ((cechDeRhamBicomplex sU D.covU).dH_dH_apply p q x.1)
  dV_dV p q := LinearMap.ext fun x => Subtype.ext ((cechDeRhamBicomplex sU D.covU).dV_dV_apply p q x.1)
  comm p q := LinearMap.ext fun x => Subtype.ext ((cechDeRhamBicomplex sU D.covU).comm_apply p q x.1)

/-- Total logarithmic Čech–de Rham complex. -/
def logComplex : KComplex.{u, u} K := D.logBicomplex.tot

/-- Inclusion chain map `logComplex → cechDeRhamComplex sU D.covU`. -/
def incl2 : KChainMap D.logComplex (cechDeRhamComplex sU D.covU) where
  f d := match d with
    | Int.ofNat _ =>
      { toFun := fun z p q h => (z p q h).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | Int.negSucc _ => 0
  comm d := match d with
    | Int.ofNat n => LinearMap.ext fun z => by
      funext p q h
      cases p <;> cases q
      · exfalso; have h0 := h.down; change 0 + 0 = n + 1 at h0; omega
      · rfl
      · rfl
      · rfl
    | Int.negSucc k => by
      cases k with
      | zero => exact LinearMap.ext fun _ => rfl
      | succ _ => exact LinearMap.ext fun _ => rfl

/-- Inclusion of regular forms `cechDeRhamComplex sM D.covM → logComplex`. -/
def incl1 : KChainMap (cechDeRhamComplex sM D.covM) D.logComplex :=
  let fNat : ∀ m : ℕ, (cechDeRhamBicomplex sM D.covM).totObj m →ₗ[K] D.logBicomplex.totObj m :=
    fun _ =>
      { toFun := fun c p q h =>
          ⟨fun α => deRhamMap (D.mapU α) p (c p q h α),
           fun α => deRhamMap_mem_logForms (D.mapU α) (D.t α) p (c p q h α)⟩
        map_add' := fun _ _ => by funext p q h; apply Subtype.ext; funext α; exact map_add _ _ _
        map_smul' := fun r _ => by funext p q h; apply Subtype.ext; funext α; exact map_smul _ r _ }
  { f := fun d => match d with
      | Int.ofNat m => fNat m
      | Int.negSucc _ => 0
    comm := fun d => match d with
      | Int.ofNat m => LinearMap.ext fun c => by
        funext p q h; apply Subtype.ext; funext α
        have h1 : (D.logBicomplex.totD m (fNat m c) p q h).1 =
            (cechDeRhamBicomplex sU D.covU).totD m
              (D.incl2.f (Int.ofNat m) (fNat m c)) p q h :=
          (congrFun (congrFun (congrFun (D.incl2.comm_apply (Int.ofNat m) (fNat m c)) p) q) h).symm
        have h2 := congrFun (congrFun (congrFun
          ((pullbackChainMap hj D.covU D.covM id D.hUle).comm_apply (Int.ofNat m) c) p) q) h
        exact congrFun (h1.trans h2) α
      | Int.negSucc k => by
        cases k with
        | zero => exact LinearMap.ext fun _ => by change 0 = fNat 0 0; rw [map_zero]
        | succ _ => exact LinearMap.ext fun _ => rfl }

lemma incl2_comp_incl1 :
    D.incl2.comp D.incl1 = pullbackChainMap hj D.covU D.covM id D.hUle := by
  apply KChainMap.ext; intro d
  cases d with
  | ofNat m => exact LinearMap.ext fun _ => rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

/-- `incl1.f d` is injective in every degree `d : ℤ`! -/
lemma incl1_injective (d : ℤ) : Function.Injective (D.incl1.f d) := by
  cases d with
  | negSucc _ =>
    intro x y _
    exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) x y
  | ofNat m =>
    intro c₁ c₂ hEq
    funext p q h α
    have hα : deRhamMap (D.mapU α) p (c₁ p q h α) = deRhamMap (D.mapU α) p (c₂ p q h α) :=
      congrFun (congrArg Subtype.val (congrFun (congrFun (congrFun hEq p) q) h)) α
    exact (D.hLoc α).deRhamMap_injective_of_smooth (D.hSmooth α) p hα

section CharZeroDivisor

variable [CharZero K]

/-- **`incl2` is a quasi-isomorphism** by local pole-order reduction (`logForms_pole_reduction`)
and `bicomplex_sub_incl_isQuasiIso`! -/
theorem incl2_isQuasiIso : D.incl2.IsQuasiIso := by
  exact bicomplex_sub_incl_isQuasiIso (B := cechDeRhamBicomplex sU D.covU) (S := D.logSub)
    D.logSub_dH D.logSub_dV
    (fun q x hx α => (logForms_pole_reduction (D.hLoc α) (D.hSmooth α)).1 (x α) (hx α))
    (fun p q x hx => by
      have hex : ∀ α : Fin (q + 1) → Fin D.covM.m,
          ∃ ζ : deRhamModule K (Sec sU (D.covU.inter α)) p,
            x α - deRhamDiff K (Sec sU (D.covU.inter α)) p ζ ∈
              logForms (K := K) (D.mapU α) (D.t α) (p + 1) :=
        fun α => (logForms_pole_reduction (D.hLoc α) (D.hSmooth α)).2 p (x α) (hx α)
      choose ζ hζ using hex
      exact ⟨ζ, hζ⟩)

/-- Total-degree Poincaré residue linear map
`logBicomplex.totObj (n + 1) →ₗ[K] (cechDeRhamBicomplex sZ D.covZ).totObj n`. -/
def resObj (n : ℕ) :
    D.logBicomplex.totObj (n + 1) →ₗ[K] (cechDeRhamBicomplex sZ D.covZ).totObj n where
  toFun z p q h α :=
    localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p
      ⟨(z (p + 1) q ⟨by have := h.down; omega⟩).1 α,
       (z (p + 1) q ⟨by have := h.down; omega⟩).2 α⟩
  map_add' z₁ z₂ := by
    funext p q h α
    exact map_add (localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p)
      ⟨(z₁ (p + 1) q ⟨by have := h.down; omega⟩).1 α, _⟩
      ⟨(z₂ (p + 1) q ⟨by have := h.down; omega⟩).1 α, _⟩
  map_smul' r z := by
    funext p q h α
    exact map_smul (localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p) r
      ⟨(z (p + 1) q ⟨by have := h.down; omega⟩).1 α, _⟩

/-- `resObj` kills every regular form `incl1 c`! -/
lemma resObj_comp_incl1 (n : ℕ) (c : (cechDeRhamBicomplex sM D.covM).totObj (n + 1)) :
    D.resObj n (D.incl1.f (Int.ofNat (n + 1)) c) = 0 := by
  funext p q h α
  exact (localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).2 p _ |>.mpr
    ⟨c (p + 1) q ⟨by have := h.down; omega⟩ α, rfl⟩

/-- `resObj 0` kills `d_log 0 b` for every `b : logBicomplex.totObj 0`! -/
lemma resObj_zero_totD (b : D.logBicomplex.totObj 0) :
    D.resObj 0 (D.logBicomplex.totD 0 b) = 0 := by
  funext p q h α
  let α' : Fin (q + 1) → Fin D.covM.m := α
  have hp : p = 0 := by have := h.down; omega
  have hq : q = 0 := by have := h.down; omega
  subst hp; subst hq
  obtain ⟨γ, hγ⟩ := (localRes_exact (D.hLoc α') (D.hQuot α') (D.hSmooth α')).1
    ⟨(b 0 0 ⟨rfl⟩).1 α', (b 0 0 ⟨rfl⟩).2 α'⟩
  refine (localRes_exact (D.hLoc α') (D.hQuot α') (D.hSmooth α')).2 0 _ |>.mpr
    ⟨deRhamDiff K (Sec sM (D.covM.inter α')) 0 γ, ?_⟩
  change deRhamMap (D.mapU α') 1 (deRhamDiff K (Sec sM (D.covM.inter α')) 0 γ) =
    (D.logBicomplex.totD 0 b 1 0 ⟨rfl⟩).1 α'
  rw [KBicomplex.totD_succ_zero]
  change deRhamMap (D.mapU α') 1 (deRhamDiff K (Sec sM (D.covM.inter α')) 0 γ) =
    deRhamDiff K (Sec sU (D.covU.inter α')) 0 ((b 0 0 ⟨rfl⟩).1 α')
  have hγ' : deRhamMap (D.mapU α') 0 γ = (b 0 0 ⟨rfl⟩).1 α' := hγ
  rw [← hγ', deRhamMap_diff]

/-- Helper: `localRes` commutes with the Čech differential `dV`! -/
private lemma localRes_cechDiff (p q : ℕ) (c : D.logBicomplex.obj (p + 1) q)
    (α : Fin (q + 2) → Fin D.covM.m) :
    localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p
        ⟨(D.logBicomplex.dV (p + 1) q c).1 α, (D.logBicomplex.dV (p + 1) q c).2 α⟩ =
      (cechDeRhamBicomplex sZ D.covZ).dV p q
        (fun β => localRes (D.mapU β) (D.mapZ β) (D.t β) (D.hLoc β) (D.hQuot β) (D.hSmooth β) p
          ⟨c.1 β, c.2 β⟩) α := by
  have hsum : (⟨(D.logBicomplex.dV (p + 1) q c).1 α, (D.logBicomplex.dV (p + 1) q c).2 α⟩ :
      logForms (K := K) (D.mapU α) (D.t α) (p + 1)) =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        ⟨deRhamMap (secRes sU (opensInter_le_face D.covU.open_ α k)) (p + 1) (c.1 (α ∘ k.succAbove)),
         by
          obtain ⟨u, hu⟩ := D.hFace α k
          exact deRhamMap_mem_logForms_of_unit_mul (D.mapU_face_sq α k) u hu (p + 1)
            (c.2 (α ∘ k.succAbove))⟩ := by
    apply Subtype.ext
    change ((D.logBicomplex.dV (p + 1) q c).1 α) =
      (Submodule.subtype (logForms (K := K) (D.mapU α) (D.t α) (p + 1))) (∑ k : Fin (q + 2), _)
    rw [map_sum]
    rfl
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨u, hu⟩ := D.hFace α k
  have hz := map_zsmul (localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p)
    ((-1 : ℤ) ^ k.1)
    ⟨deRhamMap (secRes sU (opensInter_le_face D.covU.open_ α k)) (p + 1) (c.1 (α ∘ k.succAbove)),
      deRhamMap_mem_logForms_of_unit_mul (D.mapU_face_sq α k) u hu (p + 1)
        (c.2 (α ∘ k.succAbove))⟩
  have hnat := localRes_natural (D.hLoc (α ∘ k.succAbove)) (D.hQuot (α ∘ k.succAbove))
    (D.hSmooth (α ∘ k.succAbove)) (D.hLoc α) (D.hQuot α) (D.hSmooth α)
    (D.mapU_face_sq α k) (D.mapZ_face_sq α k) u hu p ⟨c.1 (α ∘ k.succAbove), c.2 (α ∘ k.succAbove)⟩
  exact hz.trans (congrArg (((-1 : ℤ) ^ k.1) • ·) hnat)

private def resCochain (p q : ℕ) :
    D.logBicomplex.obj (p + 1) q →ₗ[K] (cechDeRhamBicomplex sZ D.covZ).obj p q where
  toFun c α := localRes (D.mapU α) (D.mapZ α) (D.t α)
    (D.hLoc α) (D.hQuot α) (D.hSmooth α) p ⟨c.1 α, c.2 α⟩
  map_add' x y := by
    funext α
    exact map_add (localRes (D.mapU α) (D.mapZ α) (D.t α)
      (D.hLoc α) (D.hQuot α) (D.hSmooth α) p) ⟨x.1 α, x.2 α⟩ ⟨y.1 α, y.2 α⟩
  map_smul' r x := by
    funext α
    exact map_smul (localRes (D.mapU α) (D.mapZ α) (D.t α)
      (D.hLoc α) (D.hQuot α) (D.hSmooth α) p) r ⟨x.1 α, x.2 α⟩

private lemma resCochain_dH_zero (q : ℕ) (c : D.logBicomplex.obj 0 q) :
    D.resCochain 0 q (D.logBicomplex.dH 0 q c) = 0 := by
  funext α
  obtain ⟨γ, hγ⟩ := (localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).1
    ⟨c.1 α, c.2 α⟩
  refine (localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).2 0 _ |>.mpr
    ⟨deRhamDiff K _ 0 γ, ?_⟩
  change deRhamMap (D.mapU α) 1 (deRhamDiff K _ 0 γ) = deRhamDiff K _ 0 (c.1 α)
  exact (deRhamMap_diff (D.mapU α) 0 γ).trans (congrArg (deRhamDiff K _ 0) hγ)

private lemma resCochain_dH (p q : ℕ) (c : D.logBicomplex.obj (p + 1) q) :
    D.resCochain (p + 1) q (D.logBicomplex.dH (p + 1) q c) =
      -(cechDeRhamBicomplex sZ D.covZ).dH p q (D.resCochain p q c) := by
  funext α
  exact localRes_diff (D.hLoc α) (D.hQuot α) (D.hSmooth α) p ⟨c.1 α, c.2 α⟩

private lemma resCochain_dV (p q : ℕ) (c : D.logBicomplex.obj (p + 1) q) :
    D.resCochain p (q + 1) (D.logBicomplex.dV (p + 1) q c) =
      (cechDeRhamBicomplex sZ D.covZ).dV p q (D.resCochain p q c) := by
  funext α
  exact D.localRes_cechDiff p q c α

/-- **`resObj` anti-commutes with the total differential:**
`resObj (n + 1) (totD (n + 1) z) = - totD_Z n (resObj n z)`! -/
theorem resObj_totD (n : ℕ) (z : D.logBicomplex.totObj (n + 1)) :
    D.resObj (n + 1) (D.logBicomplex.totD (n + 1) z) =
      -(cechDeRhamBicomplex sZ D.covZ).totD n (D.resObj n z) := by
  funext p q h
  change D.resCochain p q (D.logBicomplex.totD (n + 1) z (p + 1) q _) =
    -((cechDeRhamBicomplex sZ D.covZ).totD n (D.resObj n z) p q h)
  cases p with
  | zero =>
    cases q with
    | zero => exfalso; have h0 := h.down; change 0 + 0 = n + 1 at h0; omega
    | succ q =>
      rw [KBicomplex.totD_succ_succ, map_add, map_zsmul,
        resCochain_dH_zero, resCochain_dV, KBicomplex.totD_zero_succ]
      simp only [pow_one, neg_one_zsmul, zero_add]
      rfl
  | succ p =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero, resCochain_dH, KBicomplex.totD_succ_zero]
      rfl
    | succ q =>
      rw [KBicomplex.totD_succ_succ, map_add, map_zsmul,
        resCochain_dH, resCochain_dV, KBicomplex.totD_succ_succ]
      simp only [pow_succ, mul_neg_one, neg_zsmul, neg_add]
      rfl

/-- `resObj n` is surjective in every degree `n : ℕ`! -/
theorem resObj_surjective (n : ℕ) : Function.Surjective (D.resObj n) := by
  intro c
  have hpick : ∀ (p q : ℕ) (h : PLift (p + q = n)) (α : Fin (q + 1) → Fin D.covM.m),
      ∃ ω : logForms (K := K) (D.mapU α) (D.t α) (p + 1),
        localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p ω = c p q h α :=
    fun p q h α => localRes_surjective (D.hLoc α) (D.hQuot α) (D.hSmooth α) p (c p q h α)
  choose ω hω using hpick
  refine ⟨fun p q h => match p with
    | 0 => 0
    | p' + 1 => ⟨fun α => (ω p' q ⟨by have := h.down; omega⟩ α).1,
                 fun α => (ω p' q ⟨by have := h.down; omega⟩ α).2⟩, ?_⟩
  funext p q h α
  exact hω p q h α

/-- Exactness: `b ∈ ker (resObj n)` iff `b = incl1 a` for some `a`! -/
theorem resObj_exact (n : ℕ) (b : D.logBicomplex.totObj (n + 1)) :
    D.resObj n b = 0 ↔ ∃ a : (cechDeRhamBicomplex sM D.covM).totObj (n + 1),
      D.incl1.f (Int.ofNat (n + 1)) a = b := by
  constructor
  · intro hb0
    have hpick : ∀ (p q : ℕ) (h : PLift (p + q = n + 1)) (α : Fin (q + 1) → Fin D.covM.m),
        ∃ γ : deRhamModule K (Sec sM (D.covM.inter α)) p,
          deRhamMap (D.mapU α) p γ = (b p q h).1 α := by
      intro p q h α
      cases p with
      | zero =>
        exact (localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).1 ⟨(b 0 q h).1 α, (b 0 q h).2 α⟩
      | succ p' =>
        have hα0 : localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p'
            ⟨(b (p' + 1) q h).1 α, (b (p' + 1) q h).2 α⟩ = 0 :=
          congrFun (congrFun (congrFun (congrFun hb0 p') q) ⟨by have := h.down; omega⟩) α
        exact ((localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).2 p' _).mp hα0
    choose γ hγ using hpick
    refine ⟨γ, ?_⟩
    funext p q h; apply Subtype.ext; funext α
    exact hγ p q h α
  · rintro ⟨a, rfl⟩
    exact D.resObj_comp_incl1 n a

/-- Degree-0 exactness: every `b : logBicomplex.totObj 0` lies in the range of `incl1.f 0`. -/
theorem incl1_zero_surjective (b : D.logBicomplex.totObj 0) :
    ∃ a : (cechDeRhamBicomplex sM D.covM).totObj 0, D.incl1.f 0 a = b := by
  have hpick : ∀ (p q : ℕ) (h : PLift (p + q = 0)) (α : Fin (q + 1) → Fin D.covM.m),
      ∃ γ : deRhamModule K (Sec sM (D.covM.inter α)) p,
        deRhamMap (D.mapU α) p γ = (b p q h).1 α := by
    intro p q h α
    have hp : p = 0 := by have := h.down; omega
    subst hp
    exact (localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).1 ⟨(b 0 q h).1 α, (b 0 q h).2 α⟩
  choose γ hγ using hpick
  refine ⟨γ, ?_⟩
  funext p q h; apply Subtype.ext; funext α
  exact hγ p q h α

/-- Degree-`k` object of `shift2Z`. -/
def shift2ZObj : ℕ → Type u
  | 0 => PUnit
  | 1 => PUnit
  | n + 2 => (cechDeRhamBicomplex sZ D.covZ).totObj n

instance instAddCommGroupShift2ZObj : ∀ k : ℕ, AddCommGroup (D.shift2ZObj k)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | n + 2 => inferInstanceAs (AddCommGroup ((cechDeRhamBicomplex sZ D.covZ).totObj n))

instance instModuleShift2ZObj : ∀ k : ℕ, Module K (D.shift2ZObj k)
  | 0 => inferInstanceAs (Module K PUnit)
  | 1 => inferInstanceAs (Module K PUnit)
  | n + 2 => inferInstanceAs (Module K ((cechDeRhamBicomplex sZ D.covZ).totObj n))

/-- Shift `cechDeRhamComplex sZ D.covZ` up by 2 (padding degrees `< 2` with `PUnit`). -/
def shift2Z : KComplex.{u, u} K :=
  KComplex.ofNat D.shift2ZObj
    (fun k => match k with
      | 0 => 0
      | 1 => 0
      | n + 2 => (cechDeRhamBicomplex sZ D.covZ).totD n)
    (fun k => match k with
      | 0 => LinearMap.ext fun _ => rfl
      | 1 => LinearMap.comp_zero _
      | n + 2 => (cechDeRhamBicomplex sZ D.covZ).totD_comp_totD n)

/-- Canonical isomorphism `H^{n+2}(shift2Z) ≃ₗ[K] H^n(cechDeRhamComplex sZ D.covZ)`. -/
def shift2ZEquiv (n : ℕ) :
    D.shift2Z.H (Int.ofNat (n + 2)) ≃ₗ[K] (cechDeRhamComplex sZ D.covZ).H (Int.ofNat n) := by
  have hbdry : ∀ z : D.shift2Z.cycles (Int.ofNat (n + 2)),
      z ∈ D.shift2Z.boundariesInCycles (Int.ofNat (n + 2)) ↔
        (⟨z.1, z.2⟩ : (cechDeRhamComplex sZ D.covZ).cycles (Int.ofNat n)) ∈
          (cechDeRhamComplex sZ D.covZ).boundariesInCycles (Int.ofNat n) := by
    intro z
    cases n with
    | zero =>
      have h1 := D.shift2Z.mem_boundaries_succ_iff (Int.ofNat 1) z.1
      refine h1.trans ⟨?_, ?_⟩
      · rintro ⟨_, hy⟩
        refine ⟨0, ?_⟩
        change ((cechDeRhamComplex sZ D.covZ).dEq (sub_add_cancel 0 1)) 0 = z.1
        rw [map_zero]; exact hy
      · rintro ⟨y, hy⟩
        have hy0 : y = 0 := @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) y 0
        subst hy0
        refine ⟨PUnit.unit, ?_⟩
        change 0 = z.1
        have hhy : ((cechDeRhamComplex sZ D.covZ).dEq (sub_add_cancel 0 1)) 0 = z.1 := hy
        rwa [map_zero] at hhy
    | succ m =>
      have h1 := D.shift2Z.mem_boundaries_succ_iff (Int.ofNat (m + 2)) z.1
      have h2 := (cechDeRhamComplex sZ D.covZ).mem_boundaries_succ_iff (Int.ofNat m) z.1
      exact h1.trans h2.symm
  let cycFwd : D.shift2Z.cycles (Int.ofNat (n + 2)) →ₗ[K]
      (cechDeRhamComplex sZ D.covZ).cycles (Int.ofNat n) :=
    { toFun := fun z => ⟨z.1, z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let cycBwd : (cechDeRhamComplex sZ D.covZ).cycles (Int.ofNat n) →ₗ[K]
      D.shift2Z.cycles (Int.ofNat (n + 2)) :=
    { toFun := fun z => ⟨z.1, z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fwd := Submodule.mapQ
    (D.shift2Z.boundariesInCycles (Int.ofNat (n + 2)))
    ((cechDeRhamComplex sZ D.covZ).boundariesInCycles (Int.ofNat n))
    cycFwd (fun z hz => (hbdry z).mp hz)
  let bwd := Submodule.mapQ
    ((cechDeRhamComplex sZ D.covZ).boundariesInCycles (Int.ofNat n))
    (D.shift2Z.boundariesInCycles (Int.ofNat (n + 2)))
    cycBwd (fun z hz => (hbdry ⟨z.1, z.2⟩).mpr hz)
  exact
    { toFun := fwd
      invFun := bwd
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul
      left_inv := fun x => by induction x using Submodule.Quotient.induction_on with | H x => rfl
      right_inv := fun x => by induction x using Submodule.Quotient.induction_on with | H x => rfl }

/-- Canonical residue chain map `Fib(incl1) → shift2Z`, sending `(a, b) ↦ resObj n b` in
degree `n + 2` (and `0` in degrees `< 2`). -/
def fibResMap : KChainMap (KComplex.fib D.incl1) D.shift2Z where
  f d := match d with
    | Int.ofNat (n + 2) =>
      (D.resObj n).comp
        ((D.logComplex.objEq (ofNat_add_one_sub_one (n + 1))).toLinearMap.comp
          (LinearMap.snd K _ _))
    | Int.ofNat 1 => 0
    | Int.ofNat 0 => 0
    | Int.negSucc _ => 0
  comm d := by
    have hobj_trans : ∀ (i j k : ℤ) (h1 : i = j) (h2 : j = k) (x : D.logComplex.obj i),
        D.logComplex.objEq h2 (D.logComplex.objEq h1 x) = D.logComplex.objEq (h1.trans h2) x := by
      intro i j k h1 h2 x; subst h1; subst h2; rfl
    have hdEq_objEq : ∀ (i j k : ℤ) (h1 : i = j) (h2 : j + 1 = k) (h3 : i + 1 = k)
        (x : D.logComplex.obj i),
        D.logComplex.dEq h3 x = D.logComplex.dEq h2 (D.logComplex.objEq h1 x) := by
      intro i j k h1 h2 h3 x; subst h1; subst h2; rfl
    cases d with
    | negSucc k =>
      cases k with
      | zero => exact LinearMap.ext fun _ => rfl
      | succ _ => exact LinearMap.ext fun _ => rfl
    | ofNat m =>
      cases m with
      | zero => exact LinearMap.ext fun _ => rfl
      | succ m' =>
        cases m' with
        | zero =>
          refine LinearMap.ext fun ⟨a, b⟩ => ?_
          change 0 = D.resObj 0 (D.logComplex.objEq (ofNat_add_one_sub_one 1)
            (D.logComplex.objEq (add_sub_cancel_right (Int.ofNat 1) 1).symm
              (D.incl1.f 1 a - D.logComplex.dEq (sub_add_cancel 1 1) b)))
          rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply]
          have hsub := map_sub (D.resObj 0) (D.incl1.f 1 a) (D.logComplex.dEq (sub_add_cancel 1 1) b)
          have h1 : D.resObj 0 (D.incl1.f 1 a) = 0 := D.resObj_comp_incl1 0 a
          have hd : D.logComplex.dEq (sub_add_cancel (Int.ofNat 1) 1) b =
              D.logBicomplex.totD 0 (D.logComplex.objEq (ofNat_add_one_sub_one 0) b) :=
            hdEq_objEq _ (Int.ofNat 0) (Int.ofNat 1) (ofNat_add_one_sub_one 0) rfl _ b
          have h2 : D.resObj 0 (D.logComplex.dEq (sub_add_cancel (Int.ofNat 1) 1) b) = 0 :=
            (congrArg (D.resObj 0) hd).trans
              (D.resObj_zero_totD (D.logComplex.objEq (ofNat_add_one_sub_one 0) b))
          exact (by rw [h1, h2, sub_self] :
            (0 : _) = D.resObj 0 (D.incl1.f 1 a) -
              D.resObj 0 (D.logComplex.dEq (sub_add_cancel 1 1) b)).trans hsub.symm
        | succ n =>
          refine LinearMap.ext fun ⟨a, b⟩ => ?_
          set b0 : D.logBicomplex.totObj (n + 1) :=
            D.logComplex.objEq (ofNat_add_one_sub_one (n + 1)) b
          change (cechDeRhamBicomplex sZ D.covZ).totD n (D.resObj n b0) =
            D.resObj (n + 1) (D.logComplex.objEq (ofNat_add_one_sub_one (n + 2))
              (D.logComplex.objEq (add_sub_cancel_right (Int.ofNat (n + 2)) 1).symm
                (D.incl1.f (Int.ofNat (n + 2)) a -
                  D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) b)))
          rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply]
          have hsub := map_sub (D.resObj (n + 1)) (D.incl1.f (Int.ofNat (n + 2)) a)
            (D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) b)
          have h1 : D.resObj (n + 1) (D.incl1.f (Int.ofNat (n + 2)) a) = 0 :=
            D.resObj_comp_incl1 (n + 1) a
          have hd : D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) b =
              D.logBicomplex.totD (n + 1) b0 :=
            hdEq_objEq _ (Int.ofNat (n + 1)) (Int.ofNat (n + 2))
              (ofNat_add_one_sub_one (n + 1)) rfl _ b
          exact (by rw [h1, hd, D.resObj_totD n b0, zero_sub, neg_neg] :
            (cechDeRhamBicomplex sZ D.covZ).totD n (D.resObj n b0) =
              D.resObj (n + 1) (D.incl1.f (Int.ofNat (n + 2)) a) -
                D.resObj (n + 1) (D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) b)).trans
            hsub.symm

/-- **`fibResMap` is a quasi-isomorphism** in every degree `d : ℤ`! -/
theorem fibResMap_isQuasiIso : D.fibResMap.IsQuasiIso := by
  have hobj_trans : ∀ (i j k : ℤ) (h1 : i = j) (h2 : j = k) (x : D.logComplex.obj i),
      D.logComplex.objEq h2 (D.logComplex.objEq h1 x) = D.logComplex.objEq (h1.trans h2) x := by
    intro i j k h1 h2 x; subst h1; subst h2; rfl
  have hdEq_objEq : ∀ (i j k : ℤ) (h1 : i = j) (h2 : j + 1 = k) (h3 : i + 1 = k)
      (x : D.logComplex.obj i),
      D.logComplex.dEq h3 x = D.logComplex.dEq h2 (D.logComplex.objEq h1 x) := by
    intro i j k h1 h2 h3 x; subst h1; subst h2; rfl
  intro d
  cases d with
  | negSucc k =>
    have h1 : Subsingleton ((KComplex.fib D.incl1).H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext
      refine Prod.ext (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _) ?_
      have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
      exact (D.logComplex.objEq hneg).injective
        (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)
    have h2 : Subsingleton (D.shift2Z.H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext
      exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _
    exact ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _, fun y => ⟨0, @Subsingleton.elim _ h2 _ y⟩⟩
  | ofNat m =>
    cases m with
    | zero =>
      have h1 : Subsingleton ((KComplex.fib D.incl1).H 0) := by
        rw [KComplex.H_subsingleton_iff]
        rintro ⟨a, b⟩ hcyc
        have hb0 : b = 0 := (D.logComplex.objEq (show (0 : ℤ) - 1 = Int.negSucc 0 by omega)).injective
          (by rw [map_zero]; exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)
        have hia : D.incl1.f 0 a - D.logComplex.dEq (sub_add_cancel 0 1) b = 0 :=
          (D.logComplex.objEq (add_sub_cancel_right (0 : ℤ) 1).symm).injective
            (by rw [map_zero]; exact congrArg Prod.snd hcyc)
        have hdb0 : D.logComplex.dEq (sub_add_cancel (0 : ℤ) 1) b = 0 := by
          rw [hb0, map_zero]
        rw [hdb0, sub_zero] at hia
        have ha0 : a = 0 := D.incl1_injective 0 (hia.trans (map_zero _).symm)
        rw [ha0, hb0]
        exact Submodule.zero_mem _
      have h2 : Subsingleton (D.shift2Z.H 0) := by
        refine ⟨fun x y => ?_⟩
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction y using Submodule.Quotient.induction_on with | H y =>
        congr 1; apply Subtype.ext
        exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _
      exact ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _, fun y => ⟨0, @Subsingleton.elim _ h2 _ y⟩⟩
    | succ m' =>
      cases m' with
      | zero =>
        have h1 : Subsingleton ((KComplex.fib D.incl1).H 1) := by
          rw [KComplex.H_subsingleton_iff]
          rintro ⟨a, b⟩ hcyc
          apply ((KComplex.fib D.incl1).mem_boundaries_succ_iff 0 (a, b)).mpr
          set b0 : D.logBicomplex.totObj 0 :=
            D.logComplex.objEq (ofNat_add_one_sub_one 0) b
          have hia : D.incl1.f 1 a = D.logBicomplex.totD 0 b0 := by
            have h0 : D.incl1.f 1 a - D.logComplex.dEq (sub_add_cancel 1 1) b = 0 :=
              (D.logComplex.objEq (add_sub_cancel_right (1 : ℤ) 1).symm).injective
                (by rw [map_zero]; exact congrArg Prod.snd hcyc)
            have hd : D.logComplex.dEq (sub_add_cancel (Int.ofNat 1) 1) b =
                D.logBicomplex.totD 0 b0 :=
              hdEq_objEq _ (Int.ofNat 0) (Int.ofNat 1) (ofNat_add_one_sub_one 0) rfl _ b
            exact sub_eq_zero.mp (hd ▸ h0)
          obtain ⟨a', ha'⟩ := D.incl1_zero_surjective b0
          refine ⟨(a', 0), Prod.ext ?_ ?_⟩
          · apply D.incl1_injective 1
            change D.incl1.f 1 ((cechDeRhamComplex sM D.covM).d 0 a') = D.incl1.f 1 a
            have hc := D.incl1.comm_apply 0 a'
            change D.logBicomplex.totD 0 (D.incl1.f 0 a') = D.incl1.f 1 ((cechDeRhamComplex sM D.covM).d 0 a') at hc
            rw [← hc, ha', hia]
          · change D.logComplex.objEq (add_sub_cancel_right (0 : ℤ) 1).symm
                (D.incl1.f 0 a' - D.logComplex.dEq (sub_add_cancel 0 1) 0) = b
            rw [map_zero, sub_zero, ha']
            exact (D.logComplex.objEq (ofNat_add_one_sub_one 0)).injective (by
              rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply])
        have h2 : Subsingleton (D.shift2Z.H 1) := by
          refine ⟨fun x y => ?_⟩
          induction x using Submodule.Quotient.induction_on with | H x =>
          induction y using Submodule.Quotient.induction_on with | H y =>
          congr 1; apply Subtype.ext
          exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _
        exact ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _, fun y => ⟨0, @Subsingleton.elim _ h2 _ y⟩⟩
      | succ n =>
        constructor
        · -- Injectivity on `H^{n+2}`
          intro x₁ x₂ hEq
          rw [← sub_eq_zero] at hEq ⊢
          rw [← map_sub] at hEq
          obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective
            ((KComplex.fib D.incl1).boundariesInCycles (Int.ofNat (n + 2))) (x₁ - x₂)
          rw [← hz] at hEq ⊢
          rcases z with ⟨⟨a, b⟩, hcyc⟩
          set b0 : D.logBicomplex.totObj (n + 1) :=
            D.logComplex.objEq (ofNat_add_one_sub_one (n + 1)) b
          have hia : D.incl1.f (Int.ofNat (n + 2)) a = D.logBicomplex.totD (n + 1) b0 := by
            have h0 : D.incl1.f (Int.ofNat (n + 2)) a -
                D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) b = 0 :=
              (D.logComplex.objEq (add_sub_cancel_right (Int.ofNat (n + 2)) 1).symm).injective
                (by rw [map_zero]; exact congrArg Prod.snd hcyc)
            have hd : D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) b =
                D.logBicomplex.totD (n + 1) b0 :=
              hdEq_objEq _ (Int.ofNat (n + 1)) (Int.ofNat (n + 2))
                (ofNat_add_one_sub_one (n + 1)) rfl _ b
            exact sub_eq_zero.mp (hd ▸ h0)
          have hbdryZ0 : D.resObj n b0 ∈ D.shift2Z.boundaries (Int.ofNat (n + 2)) :=
            (D.shift2Z.mkH_eq_zero_iff (Int.ofNat (n + 2)) _ _).mp hEq
          have hbdryZ := (D.shift2Z.mem_boundaries_succ_iff (Int.ofNat (n + 1)) (D.resObj n b0)).mp hbdryZ0
          rw [Submodule.Quotient.mk_eq_zero]
          apply ((KComplex.fib D.incl1).mem_boundaries_succ_iff (Int.ofNat (n + 1)) (a, b)).mpr
          cases n with
          | zero =>
            obtain ⟨_, hc'⟩ := hbdryZ
            have hres0 : D.resObj 0 b0 = 0 := hc'.symm
            obtain ⟨a', ha'⟩ := (D.resObj_exact 0 b0).mp hres0
            have ha'1 : D.incl1.f 1 a' = b0 := ha'
            refine ⟨(a', 0), Prod.ext ?_ ?_⟩
            · apply D.incl1_injective 2
              change D.incl1.f 2 ((cechDeRhamComplex sM D.covM).d 1 a') = D.incl1.f 2 a
              have hc := D.incl1.comm_apply 1 a'
              change D.logBicomplex.totD 1 (D.incl1.f 1 a') =
                D.incl1.f 2 ((cechDeRhamComplex sM D.covM).d 1 a') at hc
              exact hc.symm.trans ((congrArg (D.logBicomplex.totD 1) ha'1).trans hia.symm)
            · change D.logComplex.objEq (add_sub_cancel_right (1 : ℤ) 1).symm
                  (D.incl1.f 1 a' - D.logComplex.dEq (sub_add_cancel 1 1) 0) = b
              rw [map_zero, sub_zero, ha'1]
              exact (D.logComplex.objEq (ofNat_add_one_sub_one 1)).injective (by
                rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply])
          | succ m =>
            obtain ⟨c', hc'⟩ := hbdryZ
            obtain ⟨b', hb'⟩ := D.resObj_surjective m c'
            have hc'' : (cechDeRhamBicomplex sZ D.covZ).totD m c' = D.resObj (m + 1) b0 := hc'
            have hres0 : D.resObj (m + 1) (b0 + D.logBicomplex.totD (m + 1) b') = 0 := by
              rw [map_add, D.resObj_totD m b', hb', hc'', add_neg_cancel]
            obtain ⟨a', ha'⟩ := (D.resObj_exact (m + 1) _).mp hres0
            let b'C : D.logComplex.obj (Int.ofNat (m + 1)) := b'
            let b'T : D.logComplex.obj (Int.ofNat (m + 2) - 1) :=
              D.logComplex.objEq (ofNat_add_one_sub_one (m + 1)).symm b'C
            have hdb' : D.logComplex.dEq (sub_add_cancel (Int.ofNat (m + 2)) 1) b'T =
                D.logBicomplex.totD (m + 1) b' := by
              rw [hdEq_objEq _ (Int.ofNat (m + 1)) (Int.ofNat (m + 2))
                (ofNat_add_one_sub_one (m + 1)) rfl _ b'T]
              change D.logBicomplex.totD (m + 1)
                (D.logComplex.objEq (ofNat_add_one_sub_one (m + 1))
                  (D.logComplex.objEq (ofNat_add_one_sub_one (m + 1)).symm b'C)) = _
              rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply]
            refine ⟨(a', b'T), Prod.ext ?_ ?_⟩
            · apply D.incl1_injective (Int.ofNat (m + 3))
              change D.incl1.f (Int.ofNat (m + 3)) ((cechDeRhamComplex sM D.covM).d (Int.ofNat (m + 2)) a') =
                D.incl1.f (Int.ofNat (m + 3)) a
              have hc := D.incl1.comm_apply (Int.ofNat (m + 2)) a'
              change D.logBicomplex.totD (m + 2) (D.incl1.f (Int.ofNat (m + 2)) a') =
                D.incl1.f (Int.ofNat (m + 3)) ((cechDeRhamComplex sM D.covM).d (Int.ofNat (m + 2)) a') at hc
              exact hc.symm.trans ((congrArg (D.logBicomplex.totD (m + 2)) ha').trans
                ((map_add (D.logBicomplex.totD (m + 2)) b0 (D.logBicomplex.totD (m + 1) b')).trans
                  ((congrArg (D.logBicomplex.totD (m + 2) b0 + ·)
                    (LinearMap.congr_fun (D.logBicomplex.totD_comp_totD (m + 1)) b')).trans
                    ((add_zero _).trans hia.symm))))
            · change D.logComplex.objEq (add_sub_cancel_right (Int.ofNat (m + 2)) 1).symm
                  (D.incl1.f (Int.ofNat (m + 2)) a' -
                    D.logComplex.dEq (sub_add_cancel (Int.ofNat (m + 2)) 1) b'T) = b
              have hsub : D.incl1.f (Int.ofNat (m + 2)) a' -
                  D.logComplex.dEq (sub_add_cancel (Int.ofNat (m + 2)) 1) b'T =
                  (b0 : D.logComplex.obj (Int.ofNat (m + 2))) :=
                sub_eq_of_eq_add (ha'.trans (congrArg (b0 + ·) hdb'.symm))
              rw [hsub]
              exact (D.logComplex.objEq (ofNat_add_one_sub_one (m + 2))).injective (by
                rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply])
        · -- Surjectivity on `H^{n+2}`
          intro cCls
          induction cCls using Submodule.Quotient.induction_on with | H c =>
          obtain ⟨b0, hb0⟩ := D.resObj_surjective n c.1
          have hc2 : (cechDeRhamBicomplex sZ D.covZ).totD n c.1 = 0 := c.2
          have hresdb : D.resObj (n + 1) (D.logBicomplex.totD (n + 1) b0) = 0 := by
            rw [D.resObj_totD n b0, hb0, hc2, neg_zero]
          obtain ⟨a, ha⟩ := (D.resObj_exact (n + 1) _).mp hresdb
          have hda : (cechDeRhamComplex sM D.covM).d (Int.ofNat (n + 2)) a = 0 := by
            apply D.incl1_injective (Int.ofNat (n + 3))
            have hc := D.incl1.comm_apply (Int.ofNat (n + 2)) a
            change D.logBicomplex.totD (n + 2) (D.incl1.f (Int.ofNat (n + 2)) a) =
              D.incl1.f (Int.ofNat (n + 3)) ((cechDeRhamComplex sM D.covM).d (Int.ofNat (n + 2)) a) at hc
            rw [map_zero, ← hc, ha]
            exact LinearMap.congr_fun (D.logBicomplex.totD_comp_totD (n + 1)) b0
          let b0C : D.logComplex.obj (Int.ofNat (n + 1)) := b0
          let bT : D.logComplex.obj (Int.ofNat (n + 2) - 1) :=
            D.logComplex.objEq (ofNat_add_one_sub_one (n + 1)).symm b0C
          have hdbT : D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) bT =
              D.logBicomplex.totD (n + 1) b0 := by
            rw [hdEq_objEq _ (Int.ofNat (n + 1)) (Int.ofNat (n + 2))
              (ofNat_add_one_sub_one (n + 1)) rfl _ bT]
            change D.logBicomplex.totD (n + 1)
              (D.logComplex.objEq (ofNat_add_one_sub_one (n + 1))
                (D.logComplex.objEq (ofNat_add_one_sub_one (n + 1)).symm b0C)) = _
            rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply]
          have hcyc : (KComplex.fib D.incl1).d (Int.ofNat (n + 2)) (a, bT) = 0 := by
            refine Prod.ext hda ?_
            change D.logComplex.objEq (add_sub_cancel_right (Int.ofNat (n + 2)) 1).symm
              (D.incl1.f (Int.ofNat (n + 2)) a -
                D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) bT) = 0
            have hsub : D.incl1.f (Int.ofNat (n + 2)) a -
                D.logComplex.dEq (sub_add_cancel (Int.ofNat (n + 2)) 1) bT = 0 :=
              sub_eq_zero.mpr (ha.trans hdbT.symm)
            rw [hsub, map_zero]
          refine ⟨(KComplex.fib D.incl1).mkH (Int.ofNat (n + 2)) (a, bT) hcyc, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk c
          congr 1; apply Subtype.ext
          change D.resObj n (D.logComplex.objEq (ofNat_add_one_sub_one (n + 1))
            (D.logComplex.objEq (ofNat_add_one_sub_one (n + 1)).symm b0C)) = c.1
          rw [hobj_trans, KComplex.objEq_refl, LinearEquiv.refl_apply, hb0]

/-- Chain quasi-isomorphism `Fib(incl1) → supportComplex hj D.covM D.covU id D.hUle`. -/
def fibIncl2Map :
    KChainMap (KComplex.fib D.incl1) (supportComplex hj D.covM D.covU id D.hUle) :=
  KComplex.fibMap (KChainMap.id (cechDeRhamComplex sM D.covM)) D.incl2
    (by rw [KChainMap.comp_id]; exact D.incl2_comp_incl1.symm)

theorem fibIncl2Map_isQuasiIso : D.fibIncl2Map.IsQuasiIso :=
  KComplex.fibMap_isQuasiIso (KChainMap.id _) D.incl2
    (by rw [KChainMap.comp_id]; exact D.incl2_comp_incl1.symm)
    (fun _ => by rw [KChainMap.mapH_id]; exact Function.bijective_id)
    D.incl2_isQuasiIso

/-- **Codimension-1 Gysin isomorphism**
`H^n_{dR}(Z/K) ≃ₗ[K] H^{n+2}_{Z}(M/K)` (with `hM`, `hU`, `hZ` arbitrary cover witnesses). -/
def gysin (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℕ) :
    H_dR sZ hZ (Int.ofNat n) ≃ₗ[K] H_dR_support hj hM hU (Int.ofNat (n + 2)) :=
  (H_dR_equiv sZ hZ D.covZ (Int.ofNat n)).symm.trans <|
    (D.shift2ZEquiv n).symm.trans <|
      (D.fibResMap_isQuasiIso.equiv (Int.ofNat (n + 2))).symm.trans <|
        (D.fibIncl2Map_isQuasiIso.equiv (Int.ofNat (n + 2))).trans <|
          H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))

/-- **Gysin pushforward** `H^n_{dR}(Z/K) →ₗ[K] H^{n+2}_{dR}(M/K)`. -/
def gysinPushforward (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℕ) :
    H_dR sZ hZ (Int.ofNat n) →ₗ[K] H_dR sM hM (Int.ofNat (n + 2)) :=
  (H_dR_support_to_H_dR hj hM hU (Int.ofNat (n + 2))).comp (D.gysin hM hU hZ n).toLinearMap

/-- **Connecting map** `H^{n+1}_{dR}(U/K) →ₗ[K] H^{n+2}_{Z}(M/K)` in the support sequence. -/
def supportConnecting (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (n : ℕ) :
    H_dR sU hU (Int.ofNat (n + 1)) →ₗ[K] H_dR_support hj hM hU (Int.ofNat (n + 2)) :=
  (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))).toLinearMap ∘ₗ
    (KComplex.fibConnecting (pullbackChainMap hj D.covU D.covM id D.hUle) (Int.ofNat (n + 2))) ∘ₗ
      ((cechDeRhamComplex sU D.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm).toLinearMap ∘ₗ
        (H_dR_equiv sU hU D.covU (Int.ofNat (n + 1))).symm.toLinearMap

/-- **Global Poincaré Residue** `H^{n+1}_{dR}(U/K) →ₗ[K] H^n_{dR}(Z/K)`. -/
def residue (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℕ) :
    H_dR sU hU (Int.ofNat (n + 1)) →ₗ[K] H_dR sZ hZ (Int.ofNat n) :=
  (D.gysin hM hU hZ n).symm.toLinearMap.comp (D.supportConnecting hM hU n)

include D in
/-- Support cohomology vanishes in degrees `0` and `1` for any smooth codimension-1 divisor! -/
theorem support_subsingleton_zero (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) :
    Subsingleton (H_dR_support hj hM hU 0) := by
  have e : D.shift2Z.H 0 ≃ₗ[K] H_dR_support hj hM hU 0 :=
    (D.fibResMap_isQuasiIso.equiv 0).symm.trans <|
      (D.fibIncl2Map_isQuasiIso.equiv 0).trans <|
        H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle 0
  have hsub : Subsingleton (D.shift2Z.H 0) := by
    refine ⟨fun x y => ?_⟩
    induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    congr 1; apply Subtype.ext
    exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _
  exact ⟨fun x y => e.symm.injective (@Subsingleton.elim _ hsub _ _)⟩

include D in
theorem support_subsingleton_one (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) :
    Subsingleton (H_dR_support hj hM hU 1) := by
  have e : D.shift2Z.H 1 ≃ₗ[K] H_dR_support hj hM hU 1 :=
    (D.fibResMap_isQuasiIso.equiv 1).symm.trans <|
      (D.fibIncl2Map_isQuasiIso.equiv 1).trans <|
        H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle 1
  have hsub : Subsingleton (D.shift2Z.H 1) := by
    refine ⟨fun x y => ?_⟩
    induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    congr 1; apply Subtype.ext
    exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _
  exact ⟨fun x y => e.symm.injective (@Subsingleton.elim _ hsub _ _)⟩

include D in
/-- Pullback `H^0(M) → H^0(U)` is bijective for any smooth codimension-1 divisor! -/
theorem pullback_bijective_zero (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) :
    Function.Bijective (H_dR_pullback hj hU hM 0) :=
  H_dR_pullback_bijective_of_support_vanish hj hM hU 0
    (D.support_subsingleton_zero hM hU) (D.support_subsingleton_one hM hU)

include D in
/-- Pullback `H^1(M) → H^1(U)` is injective for any smooth codimension-1 divisor! -/
theorem pullback_injective_one (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) :
    Function.Injective (H_dR_pullback hj hU hM 1) := by
  intro x₁ x₂ hEq
  rw [← sub_eq_zero] at hEq ⊢
  rw [← map_sub] at hEq
  rw [H_dR_pullback_eq_pullbackChainMap hj hU hM D.covU D.covM id D.hUle 1] at hEq
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hEq
  have h0 : (pullbackChainMap hj D.covU D.covM id D.hUle).mapH 1
      ((H_dR_equiv sM hM D.covM 1).symm (x₁ - x₂)) = 0 :=
    (H_dR_equiv sU hU D.covU 1).injective (hEq.trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := (KComplex.fib_exact_at_A _ 1 _).mp h0
  have hz0 : z = 0 :=
    (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle 1).injective
      (@Subsingleton.elim _ (D.support_subsingleton_one hM hU) _ _)
  rw [hz0, map_zero] at hz
  exact (H_dR_equiv sM hM D.covM 1).symm.injective (hz.symm.trans (map_zero _).symm)

/-- **Exactness at `H^{n+1}(U)`:** `residue n α = 0` iff `α` pulls back from `H^{n+1}(M)`! -/
theorem residue_eq_zero_iff (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) (hZ : Nonempty (FinAffineCover Z))
    (n : ℕ) (α : H_dR sU hU (Int.ofNat (n + 1))) :
    D.residue hM hU hZ n α = 0 ↔
      ∃ γ : H_dR sM hM (Int.ofNat (n + 1)), H_dR_pullback hj hU hM (Int.ofNat (n + 1)) γ = α := by
  have hconn : D.residue hM hU hZ n α = 0 ↔ D.supportConnecting hM hU n α = 0 := by
    change (D.gysin hM hU hZ n).symm (D.supportConnecting hM hU n α) = 0 ↔ _
    exact (D.gysin hM hU hZ n).symm.map_eq_zero_iff
  rw [hconn]
  have hfib : D.supportConnecting hM hU n α = 0 ↔
      KComplex.fibConnecting (pullbackChainMap hj D.covU D.covM id D.hUle) (Int.ofNat (n + 2))
        ((cechDeRhamComplex sU D.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm
          ((H_dR_equiv sU hU D.covU (Int.ofNat (n + 1))).symm α)) = 0 :=
    (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))).map_eq_zero_iff
  rw [hfib, KComplex.fib_exact_at_B]
  have hcomm_H : ∀ (i j : ℤ) (hij : i = j) (u : (cechDeRhamComplex sM D.covM).H i),
      (pullbackChainMap hj D.covU D.covM id D.hUle).mapH j ((cechDeRhamComplex sM D.covM).H_equiv hij u) =
        (cechDeRhamComplex sU D.covU).H_equiv hij ((pullbackChainMap hj D.covU D.covM id D.hUle).mapH i u) := by
    intro i j hij u; subst hij; rfl
  constructor
  · rintro ⟨a, ha⟩
    let a' := (cechDeRhamComplex sM D.covM).H_equiv (ofNat_add_one_sub_one (n + 1)) a
    refine ⟨H_dR_equiv sM hM D.covM (Int.ofNat (n + 1)) a', ?_⟩
    rw [H_dR_pullback_eq_pullbackChainMap hj hU hM D.covU D.covM id D.hUle (Int.ofNat (n + 1))]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply (H_dR_equiv sU hU D.covU (Int.ofNat (n + 1))).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply ((cechDeRhamComplex sU D.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm).injective
    rw [← hcomm_H (Int.ofNat (n + 1)) (Int.ofNat (n + 2) - 1) (ofNat_add_one_sub_one (n + 1)).symm a']
    have ha'_eq : (cechDeRhamComplex sM D.covM).H_equiv (ofNat_add_one_sub_one (n + 1)).symm a' = a := by
      have hinv : ∀ (i j : ℤ) (hij : i = j) (u : (cechDeRhamComplex sM D.covM).H i),
          (cechDeRhamComplex sM D.covM).H_equiv hij.symm
            ((cechDeRhamComplex sM D.covM).H_equiv hij u) = u := by
        intro i j hij u; subst hij; rfl
      exact hinv _ _ (ofNat_add_one_sub_one (n + 1)) a
    rw [ha'_eq, ha]
  · rintro ⟨γ, hγ⟩
    let a := (cechDeRhamComplex sM D.covM).H_equiv (ofNat_add_one_sub_one (n + 1)).symm
      ((H_dR_equiv sM hM D.covM (Int.ofNat (n + 1))).symm γ)
    refine ⟨a, ?_⟩
    rw [hcomm_H (Int.ofNat (n + 1)) (Int.ofNat (n + 2) - 1) (ofNat_add_one_sub_one (n + 1)).symm]
    congr 1
    rw [H_dR_pullback_eq_pullbackChainMap hj hU hM D.covU D.covM id D.hUle (Int.ofNat (n + 1))] at hγ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hγ
    rw [← hγ, LinearEquiv.symm_apply_apply]

/-- **Exactness at `H^n(Z)`:** `gysinPushforward n β = 0` iff `β = residue n α` for some `α`! -/
theorem gysinPushforward_eq_zero_iff (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) (hZ : Nonempty (FinAffineCover Z))
    (n : ℕ) (β : H_dR sZ hZ (Int.ofNat n)) :
    D.gysinPushforward hM hU hZ n β = 0 ↔
      ∃ α : H_dR sU hU (Int.ofNat (n + 1)), D.residue hM hU hZ n α = β := by
  let z0 : (KComplex.fib (pullbackChainMap hj D.covU D.covM id D.hUle)).H (Int.ofNat (n + 2)) :=
    (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))).symm
      (D.gysin hM hU hZ n β)
  have hz0 : H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2)) z0 =
      D.gysin hM hU hZ n β := LinearEquiv.apply_symm_apply _ _
  have hpush : D.gysinPushforward hM hU hZ n β =
      H_dR_equiv sM hM D.covM (Int.ofNat (n + 2))
        ((KComplex.fibProj (pullbackChainMap hj D.covU D.covM id D.hUle)).mapH (Int.ofNat (n + 2)) z0) := by
    change H_dR_support_to_H_dR hj hM hU (Int.ofNat (n + 2)) (D.gysin hM hU hZ n β) = _
    rw [← hz0]
    exact H_dR_support_to_H_dR_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2)) z0
  rw [hpush, (H_dR_equiv sM hM D.covM (Int.ofNat (n + 2))).map_eq_zero_iff,
    KComplex.fib_exact_at_fib]
  constructor
  · rintro ⟨b, hb⟩
    let α : H_dR sU hU (Int.ofNat (n + 1)) :=
      H_dR_equiv sU hU D.covU (Int.ofNat (n + 1))
        ((cechDeRhamComplex sU D.covU).H_equiv (ofNat_add_one_sub_one (n + 1)) b)
    refine ⟨α, ?_⟩
    apply (D.gysin hM hU hZ n).injective
    change (D.gysin hM hU hZ n) ((D.gysin hM hU hZ n).symm (D.supportConnecting hM hU n α)) = _
    rw [LinearEquiv.apply_symm_apply, ← hz0]
    change H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))
        (KComplex.fibConnecting (pullbackChainMap hj D.covU D.covM id D.hUle) (Int.ofNat (n + 2))
          ((cechDeRhamComplex sU D.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm
            ((H_dR_equiv sU hU D.covU (Int.ofNat (n + 1))).symm α))) = _
    congr 1
    have hb' : (cechDeRhamComplex sU D.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm
        ((H_dR_equiv sU hU D.covU (Int.ofNat (n + 1))).symm α) = b := by
      dsimp only [α]
      rw [LinearEquiv.symm_apply_apply]
      have hinv : ∀ (i j : ℤ) (hij : i = j) (u : (cechDeRhamComplex sU D.covU).H i),
          (cechDeRhamComplex sU D.covU).H_equiv hij.symm
            ((cechDeRhamComplex sU D.covU).H_equiv hij u) = u := by
        intro i j hij u; subst hij; rfl
      exact hinv _ _ (ofNat_add_one_sub_one (n + 1)) b
    rw [hb', hb]
  · rintro ⟨α, hα⟩
    refine ⟨(cechDeRhamComplex sU D.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm
        ((H_dR_equiv sU hU D.covU (Int.ofNat (n + 1))).symm α), ?_⟩
    apply (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))).injective
    rw [hz0, ← hα]
    exact (LinearEquiv.apply_symm_apply (D.gysin hM hU hZ n) (D.supportConnecting hM hU n α)).symm

/-- **Exactness at `H^{n+2}(M)`:** `H_dR_pullback hj γ = 0` iff `γ = gysinPushforward n β`! -/
theorem pullback_eq_zero_iff_range_gysin (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) (hZ : Nonempty (FinAffineCover Z))
    (n : ℕ) (γ : H_dR sM hM (Int.ofNat (n + 2))) :
    H_dR_pullback hj hU hM (Int.ofNat (n + 2)) γ = 0 ↔
      ∃ β : H_dR sZ hZ (Int.ofNat n), D.gysinPushforward hM hU hZ n β = γ := by
  rw [H_dR_pullback_eq_pullbackChainMap hj hU hM D.covU D.covM id D.hUle (Int.ofNat (n + 2))]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [(H_dR_equiv sU hU D.covU (Int.ofNat (n + 2))).map_eq_zero_iff, KComplex.fib_exact_at_A]
  constructor
  · rintro ⟨z, hz⟩
    let β : H_dR sZ hZ (Int.ofNat n) :=
      (D.gysin hM hU hZ n).symm
        (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2)) z)
    refine ⟨β, ?_⟩
    change H_dR_support_to_H_dR hj hM hU (Int.ofNat (n + 2)) (D.gysin hM hU hZ n β) = γ
    dsimp only [β]
    rw [LinearEquiv.apply_symm_apply,
      H_dR_support_to_H_dR_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2)) z,
      hz, LinearEquiv.apply_symm_apply]
  · rintro ⟨β, rfl⟩
    let z := (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))).symm
      (D.gysin hM hU hZ n β)
    refine ⟨z, ?_⟩
    apply (H_dR_equiv sM hM D.covM (Int.ofNat (n + 2))).injective
    rw [LinearEquiv.apply_symm_apply,
      ← H_dR_support_to_H_dR_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2)) z]
    change H_dR_support_to_H_dR hj hM hU (Int.ofNat (n + 2))
        (H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2)) z) =
      H_dR_support_to_H_dR hj hM hU (Int.ofNat (n + 2)) (D.gysin hM hU hZ n β)
    congr 1
    exact LinearEquiv.apply_symm_apply _ _

/-- If `H^{n+1}(U) = 0` and `H^{n+2}(U) = 0`, then `gysinPushforward n : H^n(Z) → H^{n+2}(M)`
is BIJECTIVE! -/
theorem gysinPushforward_bijective_of_U_vanish (hM : Nonempty (FinAffineCover M))
    (hU : Nonempty (FinAffineCover U)) (hZ : Nonempty (FinAffineCover Z)) (n : ℕ)
    (h1 : Subsingleton (H_dR sU hU (Int.ofNat (n + 1))))
    (h2 : Subsingleton (H_dR sU hU (Int.ofNat (n + 2)))) :
    Function.Bijective (D.gysinPushforward hM hU hZ n) := by
  constructor
  · intro β₁ β₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    obtain ⟨α, hα⟩ := (D.gysinPushforward_eq_zero_iff hM hU hZ n (β₁ - β₂)).mp hEq
    have hα0 : α = 0 := @Subsingleton.elim _ h1 α 0
    rw [← hα, hα0, map_zero]
  · intro γ
    have h0 : H_dR_pullback hj hU hM (Int.ofNat (n + 2)) γ = 0 :=
      @Subsingleton.elim _ h2 _ 0
    exact (D.pullback_eq_zero_iff_range_gysin hM hU hZ n γ).mp h0

end CharZeroDivisor

end SmoothDivisorData

/-- A morphism of smooth codimension-1 divisor data from `(M₂, U₂, Z₂)` to `(M₁, U₁, Z₁)`
compatible with a cover refinement `ρ` and scaling local equations by units `u`. -/
structure SmoothDivisorHom
    {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme.{u}}
    [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
    [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
    {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
    {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
    {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
    {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
    {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
    (D₁ : SmoothDivisorData (K := K) hj₁ hi₁)
    (D₂ : SmoothDivisorData (K := K) hj₂ hi₂)
    {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
    (hfM : fM ≫ sM₁ = sM₂) (hfU : fU ≫ sU₁ = sU₂) (hfZ : fZ ≫ sZ₁ = sZ₂) where
  hsqU : fU ≫ j₁ = j₂ ≫ fM
  hsqZ : fZ ≫ i₁ = i₂ ≫ fM
  ρ : Fin D₂.covM.m → Fin D₁.covM.m
  hρM : ∀ k, D₂.covM.open_ k ≤ fM ⁻¹ᵁ D₁.covM.open_ (ρ k)
  hρU : ∀ k, D₂.openU k ≤ fU ⁻¹ᵁ D₁.openU (ρ k)
  hρZ : ∀ k, D₂.openZ k ≤ fZ ⁻¹ᵁ D₁.openZ (ρ k)
  hUnit : ∀ {q : ℕ} (α : Fin (q + 1) → Fin D₂.covM.m),
    ∃ u : (Sec sM₂ (D₂.covM.inter α))ˣ,
      secPullback hfM (show D₂.covM.inter α ≤ fM ⁻¹ᵁ D₁.covM.inter (ρ ∘ α) from fun _ hx => by
          rw [Scheme.Hom.mem_preimage, mem_opensInter]
          exact fun k => hρM (α k) ((mem_opensInter D₂.covM.open_ α _).mp hx k))
        (D₁.t (ρ ∘ α)) =
      (u : Sec sM₂ (D₂.covM.inter α)) * D₂.t α

namespace SmoothDivisorHom

variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme.{u}}
    [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
    [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
    {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
    {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
    {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
    {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
    {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
    {D₁ : SmoothDivisorData (K := K) hj₁ hi₁}
    {D₂ : SmoothDivisorData (K := K) hj₂ hi₂}
    {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
    {hfM : fM ≫ sM₁ = sM₂} {hfU : fU ≫ sU₁ = sU₂} {hfZ : fZ ≫ sZ₁ = sZ₂}
    (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)

lemma interM_le {q : ℕ} (α : Fin (q + 1) → Fin D₂.covM.m) :
    D₂.covM.inter α ≤ fM ⁻¹ᵁ D₁.covM.inter (F.ρ ∘ α) := fun _ hx => by
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  exact fun k => F.hρM (α k) ((mem_opensInter D₂.covM.open_ α _).mp hx k)

lemma interU_le {q : ℕ} (α : Fin (q + 1) → Fin D₂.covM.m) :
    D₂.covU.inter α ≤ fU ⁻¹ᵁ D₁.covU.inter (F.ρ ∘ α) := fun _ hx => by
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  exact fun k => F.hρU (α k) ((mem_opensInter D₂.openU α _).mp hx k)

lemma interZ_le {q : ℕ} (α : Fin (q + 1) → Fin D₂.covM.m) :
    D₂.covZ.inter α ≤ fZ ⁻¹ᵁ D₁.covZ.inter (F.ρ ∘ α) := fun _ hx => by
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  exact fun k => F.hρZ (α k) ((mem_opensInter D₂.openZ α _).mp hx k)

lemma sqU_alg {q : ℕ} (α : Fin (q + 1) → Fin D₂.covM.m) :
    (D₂.mapU α).comp (secPullback hfM (F.interM_le α)) =
      (secPullback hfU (F.interU_le α)).comp (D₁.mapU (F.ρ ∘ α)) := by
  ext a
  change (fM.appLE _ _ (F.interM_le α) ≫ j₂.appLE _ _ (D₂.interU_le α)).hom a =
    (j₁.appLE _ _ (D₁.interU_le (F.ρ ∘ α)) ≫ fU.appLE _ _ (F.interU_le α)).hom a
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have haux : ∀ (g₁ g₂ : U₂ ⟶ M₁) (hg : g₁ = g₂)
      (h1 : D₂.covU.inter α ≤ g₁ ⁻¹ᵁ D₁.covM.inter (F.ρ ∘ α))
      (h2 : D₂.covU.inter α ≤ g₂ ⁻¹ᵁ D₁.covM.inter (F.ρ ∘ α)),
      (g₁.appLE _ _ h1).hom a = (g₂.appLE _ _ h2).hom a := by
    intro g₁ g₂ hg h1 h2; subst hg; rfl
  exact haux (j₂ ≫ fM) (fU ≫ j₁) F.hsqU.symm _ _

lemma sqZ_alg {q : ℕ} (α : Fin (q + 1) → Fin D₂.covM.m) :
    (D₂.mapZ α).comp (secPullback hfM (F.interM_le α)) =
      (secPullback hfZ (F.interZ_le α)).comp (D₁.mapZ (F.ρ ∘ α)) := by
  ext a
  change (fM.appLE _ _ (F.interM_le α) ≫ i₂.appLE _ _ (D₂.interZ_le α)).hom a =
    (i₁.appLE _ _ (D₁.interZ_le (F.ρ ∘ α)) ≫ fZ.appLE _ _ (F.interZ_le α)).hom a
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have haux : ∀ (g₁ g₂ : Z₂ ⟶ M₁) (hg : g₁ = g₂)
      (h1 : D₂.covZ.inter α ≤ g₁ ⁻¹ᵁ D₁.covM.inter (F.ρ ∘ α))
      (h2 : D₂.covZ.inter α ≤ g₂ ⁻¹ᵁ D₁.covM.inter (F.ρ ∘ α)),
      (g₁.appLE _ _ h1).hom a = (g₂.appLE _ _ h2).hom a := by
    intro g₁ g₂ hg h1 h2; subst hg; rfl
  exact haux (i₂ ≫ fM) (fZ ≫ i₁) F.hsqZ.symm _ _

/-- Induced pullback chain map on the logarithmic complex `D₁.logComplex → D₂.logComplex`. -/
def logPullback : KChainMap D₁.logComplex D₂.logComplex :=
  let fNat : ∀ m : ℕ, D₁.logBicomplex.totObj m →ₗ[K] D₂.logBicomplex.totObj m :=
    fun _ =>
      { toFun := fun z p q h =>
          ⟨fun α => deRhamMap (secPullback hfU (F.interU_le α)) p ((z p q h).1 (F.ρ ∘ α)),
           fun α => by
            obtain ⟨u, hu⟩ := F.hUnit α
            exact deRhamMap_mem_logForms_of_unit_mul (F.sqU_alg α) u hu p
              ((z p q h).2 (F.ρ ∘ α))⟩
        map_add' := fun _ _ => by funext p q h; apply Subtype.ext; funext α; exact map_add _ _ _
        map_smul' := fun r _ => by funext p q h; apply Subtype.ext; funext α; exact map_smul _ r _ }
  { f := fun d => match d with
      | Int.ofNat m => fNat m
      | Int.negSucc _ => 0
    comm := fun d => match d with
      | Int.ofNat m => LinearMap.ext fun z => by
        funext p q h; apply Subtype.ext; funext α
        have h1 : (D₂.logBicomplex.totD m (fNat m z) p q h).1 =
            (cechDeRhamBicomplex sU₂ D₂.covU).totD m
              (D₂.incl2.f (Int.ofNat m) (fNat m z)) p q h :=
          (congrFun (congrFun (congrFun (D₂.incl2.comm_apply (Int.ofNat m) (fNat m z)) p) q) h).symm
        have h2 := congrFun (congrFun (congrFun
          ((pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).comm_apply (Int.ofNat m)
            (D₁.incl2.f (Int.ofNat m) z)) p) q) h
        have h3 : (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).f (Int.ofNat (m + 1))
              ((cechDeRhamBicomplex sU₁ D₁.covU).totD m (D₁.incl2.f (Int.ofNat m) z)) p q h =
            (fNat (m + 1) (D₁.logBicomplex.totD m z) p q h).1 := by
          have hc := D₁.incl2.comm_apply (Int.ofNat m) z
          change (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).f (Int.ofNat (m + 1))
              ((cechDeRhamComplex sU₁ D₁.covU).d (Int.ofNat m) (D₁.incl2.f (Int.ofNat m) z)) p q h = _
          rw [hc]
          rfl
        exact congrFun (h1.trans (h2.trans h3)) α
      | Int.negSucc k => by
        cases k with
        | zero => exact LinearMap.ext fun _ => by change 0 = fNat 0 0; rw [map_zero]
        | succ _ => exact LinearMap.ext fun _ => rfl }

/-- Induced pullback chain map on `shift2Z`. -/
def shift2ZPullback : KChainMap D₁.shift2Z D₂.shift2Z where
  f d := match d with
    | Int.ofNat (n + 2) => (pullbackChainMap hfZ D₂.covZ D₁.covZ F.ρ F.hρZ).f (Int.ofNat n)
    | Int.ofNat 1 => 0
    | Int.ofNat 0 => 0
    | Int.negSucc _ => 0
  comm d := match d with
    | Int.ofNat (n + 2) => (pullbackChainMap hfZ D₂.covZ D₁.covZ F.ρ F.hρZ).comm (Int.ofNat n)
    | Int.ofNat 1 => LinearMap.ext fun _ => by
      change 0 = (pullbackChainMap hfZ D₂.covZ D₁.covZ F.ρ F.hρZ).f 0 0
      rw [map_zero]
    | Int.ofNat 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc k => by
      cases k with
      | zero => exact LinearMap.ext fun _ => rfl
      | succ _ => exact LinearMap.ext fun _ => rfl

lemma incl2_natural :
    D₂.incl2.comp F.logPullback =
      (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).comp D₁.incl2 := by
  apply KChainMap.ext; intro d
  cases d with
  | ofNat _ => exact LinearMap.ext fun _ => rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma incl1_natural :
    D₂.incl1.comp (pullbackChainMap hfM D₂.covM D₁.covM F.ρ F.hρM) =
      F.logPullback.comp D₁.incl1 := by
  apply KChainMap.ext; intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h; apply Subtype.ext; funext α
    change deRhamMap (D₂.mapU α) p (deRhamMap (secPullback hfM (F.interM_le α)) p _) =
      deRhamMap (secPullback hfU (F.interU_le α)) p (deRhamMap (D₁.mapU (F.ρ ∘ α)) p _)
    rw [← deRhamMap_comp_apply, F.sqU_alg α, deRhamMap_comp_apply]
    rfl

lemma pullback_sqU :
    (pullbackChainMap hj₂ D₂.covU D₂.covM id D₂.hUle).comp
        (pullbackChainMap hfM D₂.covM D₁.covM F.ρ F.hρM) =
      (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).comp
        (pullbackChainMap hj₁ D₁.covU D₁.covM id D₁.hUle) := by
  rw [← D₂.incl2_comp_incl1, ← D₁.incl2_comp_incl1, KChainMap.comp_assoc, F.incl1_natural,
    ← KChainMap.comp_assoc, F.incl2_natural, KChainMap.comp_assoc]

lemma shift2ZEquiv_natural (n : ℕ) (x : D₁.shift2Z.H (Int.ofNat (n + 2))) :
    D₂.shift2ZEquiv n (F.shift2ZPullback.mapH (Int.ofNat (n + 2)) x) =
      (pullbackChainMap hfZ D₂.covZ D₁.covZ F.ρ F.hρZ).mapH (Int.ofNat n) (D₁.shift2ZEquiv n x) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  rfl

section CharZeroHom

variable [CharZero K]

lemma fibResMap_natural :
    D₂.fibResMap.comp (KComplex.fibMap (pullbackChainMap hfM D₂.covM D₁.covM F.ρ F.hρM)
        F.logPullback F.incl1_natural) =
      F.shift2ZPullback.comp D₁.fibResMap := by
  have hobj_nat : ∀ (i j : ℤ) (hij : i = j) (x : D₁.logComplex.obj i),
      F.logPullback.f j (D₁.logComplex.objEq hij x) =
        D₂.logComplex.objEq hij (F.logPullback.f i x) := by
    intro i j hij x; subst hij; rfl
  apply KChainMap.ext; intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    cases m with
    | zero => exact LinearMap.ext fun _ => rfl
    | succ m' =>
      cases m' with
      | zero => exact LinearMap.ext fun _ => rfl
      | succ n =>
        refine LinearMap.ext fun ⟨a, b⟩ => ?_
        funext p q h α
        let α' : Fin (q + 1) → Fin D₂.covM.m := α
        let b₁ : D₁.logBicomplex.totObj (n + 1) :=
          D₁.logComplex.objEq (ofNat_add_one_sub_one (n + 1)) b
        let b₂ : D₂.logBicomplex.totObj (n + 1) :=
          D₂.logComplex.objEq (ofNat_add_one_sub_one (n + 1)) (F.logPullback.f _ b)
        have hb2 : b₂ = F.logPullback.f (Int.ofNat (n + 1)) b₁ :=
          (hobj_nat (Int.ofNat (n + 2) - 1) (Int.ofNat (n + 1)) (ofNat_add_one_sub_one (n + 1)) b).symm
        change localRes (D₂.mapU α') (D₂.mapZ α') (D₂.t α') (D₂.hLoc α') (D₂.hQuot α') (D₂.hSmooth α') p
            ⟨(b₂ (p + 1) q ⟨by have := h.down; omega⟩).1 α', _⟩ =
          deRhamMap (secPullback hfZ (F.interZ_le α')) p
            (localRes (D₁.mapU (F.ρ ∘ α')) (D₁.mapZ (F.ρ ∘ α')) (D₁.t (F.ρ ∘ α'))
              (D₁.hLoc (F.ρ ∘ α')) (D₁.hQuot (F.ρ ∘ α')) (D₁.hSmooth (F.ρ ∘ α')) p
              ⟨(b₁ (p + 1) q ⟨by have := h.down; omega⟩).1 (F.ρ ∘ α'), _⟩)
        have harg : (⟨(b₂ (p + 1) q ⟨by have := h.down; omega⟩).1 α',
            (b₂ (p + 1) q ⟨by have := h.down; omega⟩).2 α'⟩ :
            logForms (K := K) (D₂.mapU α') (D₂.t α') (p + 1)) =
            ⟨deRhamMap (secPullback hfU (F.interU_le α')) (p + 1)
                ((b₁ (p + 1) q ⟨by have := h.down; omega⟩).1 (F.ρ ∘ α')),
             by
              obtain ⟨u, hu⟩ := F.hUnit α'
              exact deRhamMap_mem_logForms_of_unit_mul (F.sqU_alg α') u hu (p + 1)
                ((b₁ (p + 1) q ⟨by have := h.down; omega⟩).2 (F.ρ ∘ α'))⟩ := by
          apply Subtype.ext
          rw [hb2]; rfl
        rw [harg]
        obtain ⟨u, hu⟩ := F.hUnit α'
        exact localRes_natural
          (D₁.hLoc (F.ρ ∘ α')) (D₁.hQuot (F.ρ ∘ α')) (D₁.hSmooth (F.ρ ∘ α'))
          (D₂.hLoc α') (D₂.hQuot α') (D₂.hSmooth α')
          (F.sqU_alg α') (F.sqZ_alg α') u hu p
          ⟨(b₁ (p + 1) q ⟨by have := h.down; omega⟩).1 (F.ρ ∘ α'),
           (b₁ (p + 1) q ⟨by have := h.down; omega⟩).2 (F.ρ ∘ α')⟩

include F in
/-- **Naturality of `residue`** under any `SmoothDivisorHom`! -/
theorem residue_natural
    (hM₁ : Nonempty (FinAffineCover M₁)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hZ₁ : Nonempty (FinAffineCover Z₁))
    (hM₂ : Nonempty (FinAffineCover M₂)) (hU₂ : Nonempty (FinAffineCover U₂))
    (hZ₂ : Nonempty (FinAffineCover Z₂))
    (n : ℕ) (α : H_dR sU₁ hU₁ (Int.ofNat (n + 1))) :
    H_dR_pullback hfZ hZ₂ hZ₁ (Int.ofNat n) (D₁.residue hM₁ hU₁ hZ₁ n α) =
      D₂.residue hM₂ hU₂ hZ₂ n (H_dR_pullback hfU hU₂ hU₁ (Int.ofNat (n + 1)) α) := by
  let pM := pullbackChainMap hfM D₂.covM D₁.covM F.ρ F.hρM
  let pU := pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU
  let pZ := pullbackChainMap hfZ D₂.covZ D₁.covZ F.ρ F.hρZ
  let pFibLog := KComplex.fibMap pM F.logPullback F.incl1_natural
  let pFibSup := KComplex.fibMap pM pU F.pullback_sqU
  have hfib_sq : D₂.fibIncl2Map.comp pFibLog = pFibSup.comp D₁.fibIncl2Map := by
    apply KChainMap.ext; intro d
    refine LinearMap.ext fun z => Prod.ext rfl ?_
    exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) F.incl2_natural) z.2
  -- Rewrite `H_dR_pullback` on `Z` and `U` using `pZ` and `pU`
  rw [H_dR_pullback_eq_pullbackChainMap hfZ hZ₂ hZ₁ D₂.covZ D₁.covZ F.ρ F.hρZ (Int.ofNat n),
    H_dR_pullback_eq_pullbackChainMap hfU hU₂ hU₁ D₂.covU D₁.covU F.ρ F.hρU (Int.ofNat (n + 1))]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply (H_dR_equiv sZ₂ hZ₂ D₂.covZ (Int.ofNat n)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  -- Let `x₁` be the preimage in `(Fib D₁.incl1).H (n + 2)` of `supportConnecting α`.
  let u₁ := (cechDeRhamComplex sU₁ D₁.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm
    ((H_dR_equiv sU₁ hU₁ D₁.covU (Int.ofNat (n + 1))).symm α)
  let s₁ := KComplex.fibConnecting (pullbackChainMap hj₁ D₁.covU D₁.covM id D₁.hUle)
    (Int.ofNat (n + 2)) u₁
  let w₁ := (D₁.fibIncl2Map_isQuasiIso.equiv (Int.ofNat (n + 2))).symm s₁
  have hw₁ : D₁.fibIncl2Map.mapH (Int.ofNat (n + 2)) w₁ = s₁ :=
    LinearEquiv.apply_symm_apply (D₁.fibIncl2Map_isQuasiIso.equiv (Int.ofNat (n + 2))) s₁
  -- Compute LHS: `pZ (shift2ZEquiv (fibResMap w₁))`
  have hLHS : pZ.mapH (Int.ofNat n)
      ((H_dR_equiv sZ₁ hZ₁ D₁.covZ (Int.ofNat n)).symm (D₁.residue hM₁ hU₁ hZ₁ n α)) =
      D₂.shift2ZEquiv n (D₂.fibResMap.mapH (Int.ofNat (n + 2)) (pFibLog.mapH (Int.ofNat (n + 2)) w₁)) := by
    have h1 : (H_dR_equiv sZ₁ hZ₁ D₁.covZ (Int.ofNat n)).symm (D₁.residue hM₁ hU₁ hZ₁ n α) =
        D₁.shift2ZEquiv n (D₁.fibResMap.mapH (Int.ofNat (n + 2)) w₁) := by
      dsimp only [SmoothDivisorData.residue, SmoothDivisorData.gysin,
        SmoothDivisorData.supportConnecting, LinearEquiv.trans_symm, LinearEquiv.symm_symm]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]
      rfl
    rw [h1, ← F.shift2ZEquiv_natural n, ← LinearMap.comp_apply, ← KChainMap.mapH_comp,
      ← F.fibResMap_natural, KChainMap.mapH_comp, LinearMap.comp_apply]
  -- Compute RHS: `shift2ZEquiv (fibResMap (w₂))` where `D₂.fibIncl2Map w₂ = s₂ = pFibSup s₁ = D₂.fibIncl2Map (pFibLog w₁)`!
  let u₂ := (cechDeRhamComplex sU₂ D₂.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm
    (pU.mapH (Int.ofNat (n + 1)) ((H_dR_equiv sU₁ hU₁ D₁.covU (Int.ofNat (n + 1))).symm α))
  have hu₂ : u₂ = pU.mapH (Int.ofNat (n + 2) - 1) u₁ := by
    have hcomm_H : ∀ (i j : ℤ) (hij : i = j) (v : (cechDeRhamComplex sU₁ D₁.covU).H i),
        pU.mapH j ((cechDeRhamComplex sU₁ D₁.covU).H_equiv hij v) =
          (cechDeRhamComplex sU₂ D₂.covU).H_equiv hij (pU.mapH i v) := by
      intro i j hij v; subst hij; rfl
    exact (hcomm_H (Int.ofNat (n + 1)) (Int.ofNat (n + 2) - 1) (ofNat_add_one_sub_one (n + 1)).symm _).symm
  let s₂ := KComplex.fibConnecting (pullbackChainMap hj₂ D₂.covU D₂.covM id D₂.hUle)
    (Int.ofNat (n + 2)) u₂
  have hs₂ : s₂ = pFibSup.mapH (Int.ofNat (n + 2)) s₁ := by
    dsimp only [s₂, s₁, pFibSup]
    rw [hu₂]
    exact (LinearMap.congr_fun (KComplex.fibMap_connecting pM pU F.pullback_sqU (Int.ofNat (n + 2))) u₁).symm
  have hstep : D₂.fibIncl2Map.mapH (Int.ofNat (n + 2)) (pFibLog.mapH (Int.ofNat (n + 2)) w₁) =
      pFibSup.mapH (Int.ofNat (n + 2)) (D₁.fibIncl2Map.mapH (Int.ofNat (n + 2)) w₁) :=
    (LinearMap.congr_fun (KChainMap.mapH_comp D₂.fibIncl2Map pFibLog (Int.ofNat (n + 2))) w₁).symm.trans <|
      (LinearMap.congr_fun (congrArg (fun φ => φ.mapH (Int.ofNat (n + 2))) hfib_sq) w₁).trans <|
        LinearMap.congr_fun (KChainMap.mapH_comp pFibSup D₁.fibIncl2Map (Int.ofNat (n + 2))) w₁
  have hw₂ : (D₂.fibIncl2Map_isQuasiIso.equiv (Int.ofNat (n + 2))).symm s₂ =
      pFibLog.mapH (Int.ofNat (n + 2)) w₁ := by
    apply (D₂.fibIncl2Map_isQuasiIso.equiv (Int.ofNat (n + 2))).injective
    exact (LinearEquiv.apply_symm_apply (D₂.fibIncl2Map_isQuasiIso.equiv (Int.ofNat (n + 2))) s₂).trans
      (hs₂.trans ((congrArg (pFibSup.mapH (Int.ofNat (n + 2))) hw₁.symm).trans hstep.symm))
  have hRHS : (H_dR_equiv sZ₂ hZ₂ D₂.covZ (Int.ofNat n)).symm
      (D₂.residue hM₂ hU₂ hZ₂ n
        (H_dR_equiv sU₂ hU₂ D₂.covU (Int.ofNat (n + 1))
          (pU.mapH (Int.ofNat (n + 1)) ((H_dR_equiv sU₁ hU₁ D₁.covU (Int.ofNat (n + 1))).symm α)))) =
      D₂.shift2ZEquiv n (D₂.fibResMap.mapH (Int.ofNat (n + 2))
        (pFibLog.mapH (Int.ofNat (n + 2)) w₁)) := by
    simp only [SmoothDivisorData.residue, SmoothDivisorData.gysin,
      SmoothDivisorData.supportConnecting, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply]
    have hcomp :
        (KComplex.fibConnecting (pullbackChainMap hj₂ D₂.covU D₂.covM id D₂.hUle) (Int.ofNat (n + 2)) ∘ₗ
          ((cechDeRhamComplex sU₂ D₂.covU).H_equiv (ofNat_add_one_sub_one (n + 1)).symm).toLinearMap ∘ₗ
          (H_dR_equiv sU₂ hU₂ D₂.covU (Int.ofNat (n + 1))).symm.toLinearMap)
          (H_dR_equiv sU₂ hU₂ D₂.covU (Int.ofNat (n + 1))
            (pU.mapH (Int.ofNat (n + 1)) ((H_dR_equiv sU₁ hU₁ D₁.covU (Int.ofNat (n + 1))).symm α))) =
          s₂ := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rfl
    exact congrArg (D₂.shift2ZEquiv n)
      (congrArg (D₂.fibResMap.mapH (Int.ofNat (n + 2)))
        ((congrArg (D₂.fibIncl2Map_isQuasiIso.equiv (Int.ofNat (n + 2))).symm hcomp).trans hw₂))
  rw [hLHS, hRHS]

include F in
/-- **Naturality of `gysinPushforward`** under any `SmoothDivisorHom`! -/
theorem gysinPushforward_natural
    (hM₁ : Nonempty (FinAffineCover M₁)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hZ₁ : Nonempty (FinAffineCover Z₁))
    (hM₂ : Nonempty (FinAffineCover M₂)) (hU₂ : Nonempty (FinAffineCover U₂))
    (hZ₂ : Nonempty (FinAffineCover Z₂))
    (n : ℕ) (β : H_dR sZ₁ hZ₁ (Int.ofNat n)) :
    H_dR_pullback hfM hM₂ hM₁ (Int.ofNat (n + 2)) (D₁.gysinPushforward hM₁ hU₁ hZ₁ n β) =
      D₂.gysinPushforward hM₂ hU₂ hZ₂ n (H_dR_pullback hfZ hZ₂ hZ₁ (Int.ofNat n) β) := by
  let pM := pullbackChainMap hfM D₂.covM D₁.covM F.ρ F.hρM
  let pU := pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU
  let pZ := pullbackChainMap hfZ D₂.covZ D₁.covZ F.ρ F.hρZ
  let pFibLog := KComplex.fibMap pM F.logPullback F.incl1_natural
  let pFibSup := KComplex.fibMap pM pU F.pullback_sqU
  have hfib_sq : D₂.fibIncl2Map.comp pFibLog = pFibSup.comp D₁.fibIncl2Map := by
    apply KChainMap.ext; intro d
    refine LinearMap.ext fun z => Prod.ext rfl ?_
    exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) F.incl2_natural) z.2
  let w₁ : (KComplex.fib D₁.incl1).H (Int.ofNat (n + 2)) :=
    (D₁.fibResMap_isQuasiIso.equiv (Int.ofNat (n + 2))).symm
      ((D₁.shift2ZEquiv n).symm ((H_dR_equiv sZ₁ hZ₁ D₁.covZ (Int.ofNat n)).symm β))
  let w₂ : (KComplex.fib D₂.incl1).H (Int.ofNat (n + 2)) :=
    (D₂.fibResMap_isQuasiIso.equiv (Int.ofNat (n + 2))).symm
      ((D₂.shift2ZEquiv n).symm
        ((H_dR_equiv sZ₂ hZ₂ D₂.covZ (Int.ofNat n)).symm (H_dR_pullback hfZ hZ₂ hZ₁ (Int.ofNat n) β)))
  have hw₂_eq : w₂ = pFibLog.mapH (Int.ofNat (n + 2)) w₁ := by
    apply (D₂.fibResMap_isQuasiIso.equiv (Int.ofNat (n + 2))).injective
    apply (D₂.shift2ZEquiv n).injective
    dsimp only [w₂]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      H_dR_pullback_eq_pullbackChainMap hfZ hZ₂ hZ₁ D₂.covZ D₁.covZ F.ρ F.hρZ (Int.ofNat n)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change pZ.mapH (Int.ofNat n) ((H_dR_equiv sZ₁ hZ₁ D₁.covZ (Int.ofNat n)).symm β) =
      D₂.shift2ZEquiv n (D₂.fibResMap.mapH (Int.ofNat (n + 2)) (pFibLog.mapH (Int.ofNat (n + 2)) w₁))
    rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, F.fibResMap_natural,
      KChainMap.mapH_comp, LinearMap.comp_apply, F.shift2ZEquiv_natural n]
    congr 1
    dsimp only [w₁]
    change (H_dR_equiv sZ₁ hZ₁ D₁.covZ (Int.ofNat n)).symm β =
      D₁.shift2ZEquiv n ((D₁.fibResMap_isQuasiIso.equiv (Int.ofNat (n + 2)))
        ((D₁.fibResMap_isQuasiIso.equiv (Int.ofNat (n + 2))).symm
          ((D₁.shift2ZEquiv n).symm ((H_dR_equiv sZ₁ hZ₁ D₁.covZ (Int.ofNat n)).symm β))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hpush₁ : D₁.gysinPushforward hM₁ hU₁ hZ₁ n β =
      H_dR_equiv sM₁ hM₁ D₁.covM (Int.ofNat (n + 2))
        ((KComplex.fibProj (pullbackChainMap hj₁ D₁.covU D₁.covM id D₁.hUle)).mapH (Int.ofNat (n + 2))
          (D₁.fibIncl2Map.mapH (Int.ofNat (n + 2)) w₁)) :=
    H_dR_support_to_H_dR_equiv hj₁ hM₁ hU₁ D₁.covM D₁.covU id D₁.hUle (Int.ofNat (n + 2)) _
  have hpush₂ : D₂.gysinPushforward hM₂ hU₂ hZ₂ n (H_dR_pullback hfZ hZ₂ hZ₁ (Int.ofNat n) β) =
      H_dR_equiv sM₂ hM₂ D₂.covM (Int.ofNat (n + 2))
        ((KComplex.fibProj (pullbackChainMap hj₂ D₂.covU D₂.covM id D₂.hUle)).mapH (Int.ofNat (n + 2))
          (D₂.fibIncl2Map.mapH (Int.ofNat (n + 2)) w₂)) :=
    H_dR_support_to_H_dR_equiv hj₂ hM₂ hU₂ D₂.covM D₂.covU id D₂.hUle (Int.ofNat (n + 2)) _
  rw [hpush₁, hpush₂, hw₂_eq,
    H_dR_pullback_eq_pullbackChainMap hfM hM₂ hM₁ D₂.covM D₁.covM F.ρ F.hρM (Int.ofNat (n + 2))]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  have hstep : D₂.fibIncl2Map.mapH (Int.ofNat (n + 2)) (pFibLog.mapH (Int.ofNat (n + 2)) w₁) =
      pFibSup.mapH (Int.ofNat (n + 2)) (D₁.fibIncl2Map.mapH (Int.ofNat (n + 2)) w₁) :=
    (LinearMap.congr_fun (KChainMap.mapH_comp D₂.fibIncl2Map pFibLog (Int.ofNat (n + 2))) w₁).symm.trans <|
      (LinearMap.congr_fun (congrArg (fun φ => φ.mapH (Int.ofNat (n + 2))) hfib_sq) w₁).trans <|
        LinearMap.congr_fun (KChainMap.mapH_comp pFibSup D₁.fibIncl2Map (Int.ofNat (n + 2))) w₁
  exact (KComplex.fibMap_proj_mapH pM pU F.pullback_sqU (Int.ofNat (n + 2))
      (D₁.fibIncl2Map.mapH (Int.ofNat (n + 2)) w₁)).symm.trans
    (congrArg ((KComplex.fibProj (pullbackChainMap hj₂ D₂.covU D₂.covM id D₂.hUle)).mapH
      (Int.ofNat (n + 2))) hstep.symm)

end CharZeroHom

/-- Polymorphic helper: for a self-morphism `F` of a smooth divisor `D`, if `gysinPushforward n`
is surjective and `fZ* = id` on `H^n(Z)`, then `fM* = id` on `H^{n+2}(M)`! -/
theorem pullback_eq_id_of_self_gysin_surj
    {M U Z : Scheme.{u}} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ M} {i : Z ⟶ M} {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
    {D : SmoothDivisorData (K := K) hj hi}
    {fM : M ⟶ M} {fU : U ⟶ U} {fZ : Z ⟶ Z}
    {hfM : fM ≫ sM = sM} {hfU : fU ≫ sU = sU} {hfZ : fZ ≫ sZ = sZ}
    (F : SmoothDivisorHom D D hfM hfU hfZ) [CharZero K]
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℕ)
    (hsurj : Function.Surjective (D.gysinPushforward hM hU hZ n))
    (hfZ_id : H_dR_pullback hfZ hZ hZ (Int.ofNat n) = LinearMap.id) :
    H_dR_pullback hfM hM hM (Int.ofNat (n + 2)) = LinearMap.id := by
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [F.gysinPushforward_natural hM hU hZ hM hU hZ n x, hfZ_id, LinearMap.id_apply, LinearMap.id_apply]

end SmoothDivisorHom

end GlobalSmoothDivisor

/-!
## `Proj` Bridge, Affine `H_dR` Comparison, and Algebraic Poincaré Lemma

Provides:
1. `ProjBridge`: `ProjSecAway`, `sProj`, `projBasicOpenSecEquiv`, `projAwayMapAlg`,
   `projBasicOpenSecEquiv_res`, `projAwayMapGraded`, `projBasicOpenSecEquiv_map`,
   `irrelevant_le_map_of_graded_bij`, `awayEquivOfEq`, `awayι_comp_map_of_eq`.
2. `H_dR_of_isAffine`: canonical natural isomorphism `H_dR sX hX n ≃ₗ[K] (deRhamComplex K (Sec sX ⊤)).H n`
   for any affine `K`-scheme `X`, plus `deRhamComplexMap` and `deRhamComplexEquiv`.
3. Algebraic Poincaré Lemma for `MvPolynomial (Fin m) K` (`CharZero K`):
   - `deRham_mvPolynomial_H0 : (deRhamComplex K (MvPolynomial (Fin m) K)).H 0 ≃ₗ[K] K`
   - `deRham_mvPolynomial_H_succ_subsingleton : Subsingleton ((deRhamComplex K (MvPolynomial (Fin m) K)).H (Int.ofNat (n + 1)))`.
-/

section ProjBridgeAndPoincare

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

/-! ### `Proj` Ring-to-Section Bridge -/

/-- The `R`-algebra `HomogeneousLocalization.Away 𝒜 f`, carrying a canonical `Algebra R` instance
induced by `e₀ : R ≃+* 𝒜 0`. -/
def ProjSecAway {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (_e₀ : R ≃+* 𝒜 0) (f : A) : Type u :=
  HomogeneousLocalization.Away 𝒜 f

instance ProjSecAway.commRing {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    CommRing (ProjSecAway e₀ f) :=
  inferInstanceAs (CommRing (HomogeneousLocalization.Away 𝒜 f))

instance ProjSecAway.algebra {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    Algebra R (ProjSecAway e₀ f) :=
  ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp e₀.toRingHom).toAlgebra

def ProjSecAway.mk {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) : ProjSecAway e₀ f :=
  HomogeneousLocalization.Away.mk 𝒜 hf n a ha

def ProjSecAway.valHom {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (_e₀ : R ≃+* 𝒜 0) (f : A) :
    ProjSecAway _e₀ f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

/-- Structure morphism `sProj e₀ : Proj 𝒜 ⟶ Spec R` induced by `e₀ : R ≃+* 𝒜 0`. -/
def sProj {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) :
    Proj 𝒜 ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e₀.toRingHom)

private lemma fromZeroRingHom_comp_awayToSection {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f =
      (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) := by
  have h1 : (Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜 =
      Proj.basicOpenToSpec 𝒜 f ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f))) := by
    have h2 := Proj.awayι_toSpecZero 𝒜 f hf hm
    rw [Proj.awayι, Category.assoc, Iso.inv_comp_eq, Proj.basicOpenIsoSpec_hom] at h2
    exact h2
  have happ := congrArg (fun φ : (Proj.basicOpen 𝒜 f).toScheme ⟶ Spec (CommRingCat.of (𝒜 0)) =>
      φ.appTop) h1
  have hL : ((Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜).appTop =
      (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) ≫
        (Proj.basicOpen 𝒜 f).topIso.inv := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hR : (Proj.basicOpenToSpec 𝒜 f ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)))).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv := by
    rw [Scheme.Hom.comp_appTop,
        show (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)))).appTop =
          (Scheme.ΓSpecIso _).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
            (Scheme.ΓSpecIso _).inv by
          rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality],
        Category.assoc, Category.assoc,
        show (Proj.basicOpenToSpec 𝒜 f).appTop = (Proj.basicOpenToSpec 𝒜 f).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
    simp only [Iso.inv_hom_id_assoc]
  rw [hL, hR, ← Category.assoc, ← Category.assoc] at happ
  have happ' := (cancel_mono (Proj.basicOpen 𝒜 f).topIso.inv).mp happ
  rw [Iso.eq_inv_comp]
  simpa only [Category.assoc] using happ'.symm

/-- Canonical `R`-algebra isomorphism `ProjSecAway e₀ f ≃ₐ[R] Sec (sProj e₀) (Proj.basicOpen 𝒜 f)`. -/
def projBasicOpenSecEquiv {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    ProjSecAway e₀ f ≃ₐ[R] Sec (sProj e₀) (Proj.basicOpen 𝒜 f) where
  toFun z := (Proj.basicOpenIsoAway 𝒜 f hf hm).hom.hom z
  invFun s := (Proj.basicOpenIsoAway 𝒜 f hf hm).inv.hom s
  left_inv z := by
    change ((Proj.basicOpenIsoAway 𝒜 f hf hm).hom ≫ (Proj.basicOpenIsoAway 𝒜 f hf hm).inv).hom z = z
    rw [Iso.hom_inv_id]; rfl
  right_inv s := by
    change ((Proj.basicOpenIsoAway 𝒜 f hf hm).inv ≫ (Proj.basicOpenIsoAway 𝒜 f hf hm).hom).hom s = s
    rw [Iso.inv_hom_id]; rfl
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _
  commutes' r := by
    change (CommRingCat.ofHom e₀.toRingHom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f).hom r =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (sProj e₀).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _)).hom r
    rw [fromZeroRingHom_comp_awayToSection hf hm]
    have hcomm : (CommRingCat.ofHom e₀.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv) ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (sProj e₀).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) := by
      rw [Scheme.ΓSpecIso_inv_naturality, Category.assoc]
      congr 1
    exact congrArg (fun ψ => ψ.hom r) hcomm

/-- `R`-algebra localization map `ProjSecAway e₀ f →ₐ[R] ProjSecAway e₀ x` for `x = f * g`. -/
def projAwayMapAlg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m' : ℕ} {f g x : A} (hg : g ∈ 𝒜 m') (hx : x = f * g) :
    ProjSecAway e₀ f →ₐ[R] ProjSecAway e₀ x where
  toRingHom := HomogeneousLocalization.awayMap 𝒜 hg hx
  commutes' r := HomogeneousLocalization.awayMap_fromZeroRingHom 𝒜 hg hx (e₀ r)

lemma projBasicOpenSecEquiv_res {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m m' : ℕ} {f g x : A} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hg : g ∈ 𝒜 m') (hx : x = f * g)
    (hxf : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 f)
    (z : ProjSecAway e₀ f) :
    secRes (sProj e₀) hxf (projBasicOpenSecEquiv e₀ hf hm z) =
      projBasicOpenSecEquiv e₀ (hx ▸ SetLike.mul_mem_graded hf hg)
        (Nat.lt_of_lt_of_le hm (Nat.le_add_right m m'))
        (projAwayMapAlg e₀ hg hx z) := by
  have h := Proj.awayMap_awayToSection 𝒜 hg hx
  exact congrArg (fun φ => φ.hom z) h.symm

/-- `R`-algebra map induced by a graded ring hom `φ : 𝒜 →+*ᵍ ℬ` commuting with `e₀`. -/
def projAwayMapGraded {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type*} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    (f : A) :
    ProjSecAway e₀A f →ₐ[R] ProjSecAway e₀B (φ f) where
  toRingHom := HomogeneousLocalization.Away.map φ f
  commutes' r := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.map φ (Submonoid.powers_le.mpr (Submonoid.mem_powers (φ f)))
        (HomogeneousLocalization.mk ⟨0, e₀A r, 1, Submonoid.one_mem _⟩)).val =
      (HomogeneousLocalization.mk ⟨0, e₀B r, 1, Submonoid.one_mem _⟩).val
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact hφe r
    · ext; exact map_one φ

lemma projBasicOpenSecEquiv_map {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type u} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    (hs : Proj.map φ hφ ≫ sProj e₀A = sProj e₀B)
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hle : Proj.basicOpen ℬ (φ f) ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (z : ProjSecAway e₀A f) :
    secPullback hs hle (projBasicOpenSecEquiv e₀A hf hm z) =
      projBasicOpenSecEquiv e₀B (φ.map_mem hf) hm (projAwayMapGraded e₀A e₀B φ hφe f z) := by
  have h := Proj.awayToSection_comp_appLE φ hφ hf
  exact congrArg (fun ψ => ψ.hom z) h

/-- Surjective graded ring homs satisfy the irrelevant ideal condition for `Proj.map`. -/
lemma irrelevant_le_map_of_graded_surj {A B : Type u} [CommRing A] [CommRing B]
    {σA σB : Type*} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hsurj : Function.Surjective φ) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
  classical
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  have hdecomp : x = ∑ i ∈ (DirectSum.decompose 𝒜 x).support, (DirectSum.decompose 𝒜 x i : A) :=
    (DirectSum.sum_support_decompose 𝒜 x).symm
  have h0 : φ (DirectSum.decompose 𝒜 x 0 : A) = 0 := by
    have hy0 : GradedRing.proj ℬ 0 (φ x) = 0 := (HomogeneousIdeal.mem_irrelevant_iff ℬ (φ x)).mp hy
    have hsum : φ x = ∑ j ∈ (DirectSum.decompose 𝒜 x).support, φ (DirectSum.decompose 𝒜 x j : A) := by
      conv_lhs => rw [hdecomp]
      exact map_sum φ _ _
    have hproj : GradedRing.proj ℬ 0 (φ x) = φ (DirectSum.decompose 𝒜 x 0 : A) := by
      rw [hsum, map_sum]
      by_cases hmem : 0 ∈ (DirectSum.decompose 𝒜 x).support
      · rw [Finset.sum_eq_single 0]
        · have hmem0 : φ (DirectSum.decompose 𝒜 x 0 : A) ∈ ℬ 0 :=
            φ.map_mem (DirectSum.decompose 𝒜 x 0).2
          change (DirectSum.decompose ℬ (φ (DirectSum.decompose 𝒜 x 0 : A)) 0 : B) = _
          rw [DirectSum.decompose_of_mem_same ℬ hmem0]
        · intro j _ hj0
          have hmemj : φ (DirectSum.decompose 𝒜 x j : A) ∈ ℬ j :=
            φ.map_mem (DirectSum.decompose 𝒜 x j).2
          change (DirectSum.decompose ℬ (φ (DirectSum.decompose 𝒜 x j : A)) 0 : B) = 0
          rw [DirectSum.decompose_of_mem_ne ℬ hmemj hj0]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · have hz0 : (DirectSum.decompose 𝒜 x) 0 = 0 :=
            DFinsupp.notMem_support_iff.mp hmem
          have hz : (DirectSum.decompose 𝒜 x 0 : A) = 0 := congrArg Subtype.val hz0
          rw [hz, map_zero]
        · intro j hj
          have hj0 : j ≠ 0 := fun h => hmem (h ▸ hj)
          have hmemj : φ (DirectSum.decompose 𝒜 x j : A) ∈ ℬ j :=
            φ.map_mem (DirectSum.decompose 𝒜 x j).2
          change (DirectSum.decompose ℬ (φ (DirectSum.decompose 𝒜 x j : A)) 0 : B) = 0
          rw [DirectSum.decompose_of_mem_ne ℬ hmemj hj0]
    exact hproj.symm.trans hy0
  have hx' : x - (DirectSum.decompose 𝒜 x 0 : A) ∈ HomogeneousIdeal.irrelevant 𝒜 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, map_sub]
    have hsame : GradedRing.proj 𝒜 0 (DirectSum.decompose 𝒜 x 0 : A) = (DirectSum.decompose 𝒜 x 0 : A) := by
      change (DirectSum.decompose 𝒜 (DirectSum.decompose 𝒜 x 0 : A) 0 : A) = _
      rw [DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 x 0).2]
    rw [hsame]; exact sub_self _
  have hfx' : φ (x - (DirectSum.decompose 𝒜 x 0 : A)) = φ x := by
    rw [map_sub, h0, sub_zero]
  rw [← hfx']
  exact Ideal.mem_map_of_mem φ.toRingHom hx'

/-- Any surjective graded hom `φ : 𝒜 →+*ᵍ ℬ` commuting with `e₀` satisfies
`Proj.map φ hφ ≫ sProj e₀A = sProj e₀B`! -/
lemma projMap_comp_sProj {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type u} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    {I : Type*} (gen : I → A) (hgen_deg : ∀ i, gen i ∈ 𝒜 1)
    (hcov : ⨆ i : I, Proj.basicOpen ℬ (φ (gen i)) = ⊤) :
    Proj.map φ hφ ≫ sProj e₀A = sProj e₀B := by
  let hcover : (Proj ℬ).OpenCover :=
    { I₀ := ULift.{u} I
      X := fun i => Spec (CommRingCat.of (HomogeneousLocalization.Away ℬ (φ (gen i.down))))
      f := fun i => Proj.awayι ℬ (φ (gen i.down)) (φ.map_mem (hgen_deg i.down)) Nat.zero_lt_one
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => Proj.instIsOpenImmersionAwayι ℬ _ _ _⟩
        have hx : x ∈ ⨆ i : I, Proj.basicOpen ℬ (φ (gen i)) := by rw [hcov]; trivial
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        have hrange : (Proj.awayι ℬ (φ (gen i)) (φ.map_mem (hgen_deg i)) Nat.zero_lt_one).opensRange =
            Proj.basicOpen ℬ (φ (gen i)) := Proj.opensRange_awayι ℬ _ _ _
        rw [← hrange] at hi
        exact ⟨ULift.up i, hi⟩ }
  apply hcover.hom_ext
  intro i
  change Proj.awayι ℬ (φ (gen i.down)) (φ.map_mem (hgen_deg i.down)) Nat.zero_lt_one ≫
      (Proj.map φ hφ ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e₀A.toRingHom)) =
    Proj.awayι ℬ (φ (gen i.down)) (φ.map_mem (hgen_deg i.down)) Nat.zero_lt_one ≫
      (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom e₀B.toRingHom))
  rw [← Category.assoc, Proj.awayι_comp_map φ hφ Nat.zero_lt_one (gen i.down) (hgen_deg i.down),
      Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  exact (projAwayMapGraded e₀A e₀B φ hφe (gen i.down)).commutes c

/-! ### Functoriality of `deRhamComplex` & Affine `H_dR` Comparison -/

variable {K : Type u} [Field K]

/-- Cochain map `deRhamComplex K A → deRhamComplex K B` induced by `f : A →ₐ[K] B`. -/
def deRhamComplexMap {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) : KChainMap (deRhamComplex K A) (deRhamComplex K B) :=
  HodgeComputer.CechDeRham.deRhamComplexMap f

lemma deRhamComplexMap_id {A : Type u} [CommRing A] [Algebra K A] :
    deRhamComplexMap (K := K) (AlgHom.id K A) = KChainMap.id (deRhamComplex K A) :=
  HodgeComputer.CechDeRham.deRhamComplexMap_id

lemma deRhamComplexMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] (g : B →ₐ[K] C) (f : A →ₐ[K] B) :
    deRhamComplexMap (g.comp f) = (deRhamComplexMap g).comp (deRhamComplexMap f) :=
  HodgeComputer.CechDeRham.deRhamComplexMap_comp g f

/-- Cohomology isomorphism `(deRhamComplex K A).H n ≃ₗ[K] (deRhamComplex K B).H n` induced by `A ≃ₐ[K] B`. -/
def deRhamComplexEquiv {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) (n : ℤ) :
    (deRhamComplex K A).H n ≃ₗ[K] (deRhamComplex K B).H n :=
  { toFun := (deRhamComplexMap e.toAlgHom).mapH n
    invFun := (deRhamComplexMap e.symm.toAlgHom).mapH n
    map_add' := ((deRhamComplexMap e.toAlgHom).mapH n).map_add
    map_smul' := ((deRhamComplexMap e.toAlgHom).mapH n).map_smul
    left_inv := fun x => by
      have h : (deRhamComplexMap e.symm.toAlgHom).comp (deRhamComplexMap e.toAlgHom) =
          KChainMap.id (deRhamComplex K A) := by
        rw [← deRhamComplexMap_comp, AlgEquiv.symm_comp, deRhamComplexMap_id]
      have hx := LinearMap.congr_fun (KChainMap.mapH_comp (deRhamComplexMap e.symm.toAlgHom)
        (deRhamComplexMap e.toAlgHom) n) x
      exact hx.symm.trans (by rw [h, KChainMap.mapH_id, LinearMap.id_apply])
    right_inv := fun y => by
      have h : (deRhamComplexMap e.toAlgHom).comp (deRhamComplexMap e.symm.toAlgHom) =
          KChainMap.id (deRhamComplex K B) := by
        rw [← deRhamComplexMap_comp, AlgEquiv.comp_symm, deRhamComplexMap_id]
      have hy := LinearMap.congr_fun (KChainMap.mapH_comp (deRhamComplexMap e.toAlgHom)
        (deRhamComplexMap e.symm.toAlgHom) n) y
      exact hy.symm.trans (by rw [h, KChainMap.mapH_id, LinearMap.id_apply]) }

/-- Canonical isomorphism `(deRhamComplex K (Sec sX ⊤)).H n ≃ₗ[K] H_dR sX hX n` for any affine
`K`-scheme `X`. -/
def H_dR_of_isAffine {X : Scheme.{u}} [IsAffine X] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) :
    (deRhamComplex K (Sec sX ⊤)).H n ≃ₗ[K] H_dR sX hX n :=
  ((cechDeRhamAug_isQuasiIso sX (FinAffineCover.ofAffine X)).equiv n).trans
    (H_dR_equiv sX hX (FinAffineCover.ofAffine X) n)

/-- Naturality of `H_dR_of_isAffine` under any morphism `f : X ⟶ Y` of affine `K`-schemes! -/
lemma H_dR_of_isAffine_natural {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (x : (deRhamComplex K (Sec sY ⊤)).H n) :
    H_dR_pullback hf hX hY n (H_dR_of_isAffine sY hY n x) =
      H_dR_of_isAffine sX hX n
        ((deRhamComplexMap (secPullback hf (le_preimage_top f ⊤))).mapH n x) := by
  let idx : Fin (FinAffineCover.ofAffine X).m → Fin (FinAffineCover.ofAffine Y).m :=
    fun _ => ⟨0, Nat.zero_lt_one⟩
  have hsq : (pullbackChainMap hf (FinAffineCover.ofAffine X) (FinAffineCover.ofAffine Y)
      idx (fun _ => le_preimage_top f ⊤)).comp (cechDeRhamAug sY (FinAffineCover.ofAffine Y)) =
      (cechDeRhamAug sX (FinAffineCover.ofAffine X)).comp
        (deRhamComplexMap (secPullback hf (le_preimage_top f ⊤))) := by
    apply KChainMap.ext; intro d
    cases d with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat m =>
      refine LinearMap.ext fun ω => ?_
      funext p q h α
      cases q with
      | succ _ =>
        change deRhamMap _ p 0 = 0
        exact map_zero _
      | zero =>
        have hpm : p = m := by have := h.down; omega
        subst hpm
        let ω' : deRhamModule K (Sec sY ⊤) p := ω
        change deRhamMap (secPullback hf _) p (deRhamMap (secRes sY _) p ω') =
          deRhamMap (secRes sX _) p (deRhamMap (secPullback hf _) p ω')
        rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
        refine congrArg (fun φ => deRhamMap φ p ω') ?_
        ext a
        change (Y.presheaf.map _ ≫ f.appLE _ _ _).hom a = (f.appLE _ _ _ ≫ X.presheaf.map _).hom a
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY (FinAffineCover.ofAffine X)
    (FinAffineCover.ofAffine Y) idx (fun _ => le_preimage_top f ⊤) n]
  dsimp only [H_dR_of_isAffine]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  congr 1
  change (pullbackChainMap hf (FinAffineCover.ofAffine X) (FinAffineCover.ofAffine Y)
      idx (fun _ => le_preimage_top f ⊤)).mapH n
      ((cechDeRhamAug sY (FinAffineCover.ofAffine Y)).mapH n x) =
    (cechDeRhamAug sX (FinAffineCover.ofAffine X)).mapH n
      ((deRhamComplexMap (secPullback hf (le_preimage_top f ⊤))).mapH n x)
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, hsq, KChainMap.mapH_comp, LinearMap.comp_apply]

/-- Any two morphisms in `(Opens Y)ᵒᵖ` with the same endpoints agree, so compositions of
presheaf restriction maps depend only on the endpoints. -/
private lemma presheaf_map_comp_eq {Y : Scheme.{u}} {U₁ U₂ U₃ : Y.Opens}
    (f : op U₁ ⟶ op U₂) (g : op U₂ ⟶ op U₃) (h : op U₁ ⟶ op U₃) :
    Y.presheaf.map f ≫ Y.presheaf.map g = Y.presheaf.map h :=
  (Y.presheaf.map_comp f g).symm.trans (congrArg Y.presheaf.map (Subsingleton.elim _ _))

private lemma presheaf_map_comp3_eq {Y : Scheme.{u}} {U₁ U₂ U₃ U₄ : Y.Opens}
    (f : op U₁ ⟶ op U₂) (g : op U₂ ⟶ op U₃) (h : op U₃ ⟶ op U₄) (k : op U₁ ⟶ op U₄) :
    Y.presheaf.map f ≫ Y.presheaf.map g ≫ Y.presheaf.map h = Y.presheaf.map k := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg Y.presheaf.map (Subsingleton.elim _ _)

private lemma presheaf_map_comp_eq2 {Y : Scheme.{u}} {U₁ U₂ U₃ U₄ : Y.Opens}
    (f : op U₁ ⟶ op U₂) (g : op U₂ ⟶ op U₄) (f' : op U₁ ⟶ op U₃) (g' : op U₃ ⟶ op U₄) :
    Y.presheaf.map f ≫ Y.presheaf.map g = Y.presheaf.map f' ≫ Y.presheaf.map g' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg Y.presheaf.map (Subsingleton.elim _ _)

/-- Canonical `K`-algebra isomorphism `Sec sX ⊤ ≃ₐ[K] Sec sY U` for an affine open `U` of `Y`
with `X = U.toScheme`. -/
def secTopOpenEquiv {Y : Scheme.{u}} (sY : Y ⟶ Spec (CommRingCat.of K)) (U : Y.Opens) :
    Sec (U.ι ≫ sY) ⊤ ≃ₐ[K] Sec sY U where
  toFun s := U.topIso.hom.hom s
  invFun s := U.topIso.inv.hom s
  left_inv s := by
    change (U.topIso.hom ≫ U.topIso.inv).hom s = s
    rw [Iso.hom_inv_id]; rfl
  right_inv s := by
    change (U.topIso.inv ≫ U.topIso.hom).hom s = s
    rw [Iso.inv_hom_id]; rfl
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _
  commutes' c := by
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (U.ι ≫ sY).appLE ⊤ ⊤ (le_preimage_top _ _) ≫ U.topIso.hom).hom c =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sY.appLE ⊤ U (le_preimage_top _ _)).hom c
    refine congrArg (fun φ : CommRingCat.of K ⟶ Γ(Y, U) => φ.hom c) ?_
    congr 1
    change (sY.app ⊤ ≫ Y.presheaf.map _ ≫ Y.presheaf.map _) ≫ Y.presheaf.map _ =
      sY.app ⊤ ≫ Y.presheaf.map _
    rw [Category.assoc, Category.assoc]
    congr 1
    exact presheaf_map_comp3_eq _ _ _ _

/-! ### Algebraic Poincaré Lemma for `MvPolynomial (Fin m) K` (`CharZero K`) -/

section AlgebraicPoincare

private lemma exterior_ι_swap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

private lemma kaehler_D_mvPoly (m : ℕ) (f : MvPolynomial (Fin m) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin m) K) f =
      ∑ i : Fin m, MvPolynomial.pderiv i f • KaehlerDifferential.mvPolynomialBasis K (Fin m) i := by
  let b := KaehlerDifferential.mvPolynomialBasis K (Fin m)
  conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D K (MvPolynomial (Fin m) K) f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [KaehlerDifferential.mvPolynomialBasis_repr_apply]

/-- Euler functional `Ω¹_{K[v_1,…,v_m]/K} →ₗ[K[v]] K[v]` sending `D (X i) ↦ X i`. -/
private def mvPolyEuler (m : ℕ) :
    KaehlerDifferential K (MvPolynomial (Fin m) K) →ₗ[MvPolynomial (Fin m) K]
      MvPolynomial (Fin m) K :=
  (KaehlerDifferential.mvPolynomialBasis K (Fin m)).constr (MvPolynomial (Fin m) K)
    (fun i => MvPolynomial.X i)

private lemma mvPolyEuler_D_X (m : ℕ) (i : Fin m) :
    mvPolyEuler (K := K) m (KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X i)) =
      MvPolynomial.X i := by
  have hb : KaehlerDifferential.mvPolynomialBasis K (Fin m) i =
      KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X i) :=
    KaehlerDifferential.mvPolynomialBasis_apply K (Fin m) i
  rw [← hb, mvPolyEuler, Module.Basis.constr_basis]

private lemma mvPolyEuler_D_monomial (m : ℕ) (μ : Fin m →₀ ℕ) (c : K) :
    mvPolyEuler (K := K) m (KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.monomial μ c)) =
      ((μ.sum fun _ k => k : ℕ) : K) • MvPolynomial.monomial μ c := by
  let b := KaehlerDifferential.mvPolynomialBasis K (Fin m)
  rw [kaehler_D_mvPoly (K := K) m, map_sum]
  have hterm : ∀ i : Fin m,
      mvPolyEuler (K := K) m (MvPolynomial.pderiv i (MvPolynomial.monomial μ c) • b i) =
        ((μ i : ℕ) : K) • MvPolynomial.monomial μ c := by
    intro i
    rw [map_smul, KaehlerDifferential.mvPolynomialBasis_apply, mvPolyEuler_D_X, smul_eq_mul]
    ext ν
    rw [MvPolynomial.coeff_mul_X', MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hμ : μ = ν
    · subst hμ
      by_cases hi : μ i = 0
      · simp [hi]
      · have hmem : i ∈ μ.support := Finsupp.mem_support_iff.mpr hi
        simp only [hmem, ↓reduceIte, mul_comm]
    · by_cases hmem : i ∈ ν.support
      · have hle : Finsupp.single i 1 ≤ ν :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem))
        by_cases hi : μ i = 0
        · simp [hmem, hi, hμ]
        · have hne : μ - Finsupp.single i 1 ≠ ν - Finsupp.single i 1 := by
            intro heq
            apply hμ
            have h1 : Finsupp.single i 1 ≤ μ :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
            rw [← tsub_add_cancel_of_le h1, heq, tsub_add_cancel_of_le hle]
          simp [hmem, hne, hμ]
      · simp [hmem, hμ]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_smul]
  congr 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  push_cast
  rfl

/-- Total Lie derivative `d ∘ ι_E + ι_E ∘ d` on `DeRhamAlg K (MvPolynomial (Fin m) K)`. -/
private def mvPolyLie (m : ℕ) :
    DeRhamAlg K (MvPolynomial (Fin m) K) →ₗ[K] DeRhamAlg K (MvPolynomial (Fin m) K) :=
  (deRhamTotalDiff K (MvPolynomial (Fin m) K)).comp
      ((interiorContraction (mvPolyEuler (K := K) m)).restrictScalars K) +
    ((interiorContraction (mvPolyEuler (K := K) m)).restrictScalars K).comp
      (deRhamTotalDiff K (MvPolynomial (Fin m) K))

private lemma mvPolyLie_smul_alg (m : ℕ) (f : MvPolynomial (Fin m) K)
    (y : DeRhamAlg K (MvPolynomial (Fin m) K)) :
    mvPolyLie (K := K) m (f • y) =
      (mvPolyEuler (K := K) m (KaehlerDifferential.D K (MvPolynomial (Fin m) K) f)) • y +
        f • mvPolyLie (K := K) m y := by
  let P := MvPolynomial (Fin m) K
  let ιE := interiorContraction (mvPolyEuler (K := K) m)
  change deRhamTotalDiff K P (ιE (f • y)) + ιE (deRhamTotalDiff K P (f • y)) = _
  rw [map_smul, Algebra.smul_def f y, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
    AlgHom.commutes (deRhamParity K P), Algebra.smul_def f (ιE y), deRhamTotalDiff_mul,
    deRhamTotalDiff_algebraMap, AlgHom.commutes (deRhamParity K P), map_add, interiorContraction_mul,
    interiorContraction_ι, deRhamParity_ι, neg_mul, ← Algebra.smul_def f,
    ← Algebra.smul_def f, map_smul, ← Algebra.smul_def]
  change (ExteriorAlgebra.ι P (KaehlerDifferential.D K P f) * ιE y +
      f • deRhamTotalDiff K P (ιE y)) +
    ((mvPolyEuler (K := K) m (KaehlerDifferential.D K P f)) • y +
      -(ExteriorAlgebra.ι P (KaehlerDifferential.D K P f) * ιE y) +
      f • ιE (deRhamTotalDiff K P y)) =
    (mvPolyEuler (K := K) m (KaehlerDifferential.D K P f)) • y +
      f • (deRhamTotalDiff K P (ιE y) + ιE (deRhamTotalDiff K P y))
  rw [smul_add]
  abel

private lemma mvPolyLie_dX_mul (m : ℕ) (i : Fin m) (y : DeRhamAlg K (MvPolynomial (Fin m) K)) :
    mvPolyLie (K := K) m
        (ExteriorAlgebra.ι (MvPolynomial (Fin m) K)
          (KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X i)) * y) =
      ExteriorAlgebra.ι (MvPolynomial (Fin m) K)
          (KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X i)) * y +
        ExteriorAlgebra.ι (MvPolynomial (Fin m) K)
          (KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X i)) *
          mvPolyLie (K := K) m y := by
  let P := MvPolynomial (Fin m) K
  let dXi : DeRhamAlg K P := ExteriorAlgebra.ι P (KaehlerDifferential.D K P (MvPolynomial.X i))
  let ιE := interiorContraction (mvPolyEuler (K := K) m)
  have hdd : deRhamTotalDiff K P dXi = 0 := deRhamTotalDiff_ι_D K P (MvPolynomial.X i)
  have hpar : deRhamParity K P dXi = -dXi := deRhamParity_ι K P _
  have hι : ιE dXi = algebraMap P (DeRhamAlg K P) (MvPolynomial.X i) := by
    rw [interiorContraction_ι, mvPolyEuler_D_X]
  change deRhamTotalDiff K P (ιE (dXi * y)) + ιE (deRhamTotalDiff K P (dXi * y)) =
    dXi * y + dXi * (deRhamTotalDiff K P (ιE y) + ιE (deRhamTotalDiff K P y))
  rw [interiorContraction_mul, hι, hpar, neg_mul, map_add, map_neg,
    deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes (deRhamParity K P),
    deRhamTotalDiff_mul, hdd, zero_mul, zero_add, hpar, neg_mul, neg_neg,
    deRhamTotalDiff_mul, hdd, zero_mul, zero_add, hpar, neg_mul,
    map_neg, interiorContraction_mul, hι, hpar, neg_mul, mul_add]
  abel

private lemma mvPolyLie_ιMulti (m p : ℕ) (v : Fin p → Fin m) :
    mvPolyLie (K := K) m
        (ExteriorAlgebra.ιMulti (MvPolynomial (Fin m) K) p
          (fun k => KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X (v k)))) =
      (p : K) • ExteriorAlgebra.ιMulti (MvPolynomial (Fin m) K) p
        (fun k => KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X (v k))) := by
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, Nat.cast_zero, zero_smul]
    change deRhamTotalDiff K _ (interiorContraction (mvPolyEuler (K := K) m) 1) +
        interiorContraction (mvPolyEuler (K := K) m) (deRhamTotalDiff K _ 1) = 0
    have h1 : (1 : DeRhamAlg K (MvPolynomial (Fin m) K)) =
        algebraMap (MvPolynomial (Fin m) K) (DeRhamAlg K (MvPolynomial (Fin m) K)) 1 :=
      (map_one _).symm
    rw [h1, interiorContraction_algebraMap, map_zero, deRhamTotalDiff_algebraMap,
      Derivation.map_one_eq_zero, map_zero, map_zero, add_zero]
  | succ r ih =>
    have hsplit : ExteriorAlgebra.ιMulti (MvPolynomial (Fin m) K) (r + 1)
          (fun k => KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X (v k))) =
        ExteriorAlgebra.ι (MvPolynomial (Fin m) K)
            (KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X (v 0))) *
          ExteriorAlgebra.ιMulti (MvPolynomial (Fin m) K) r
            (fun k => KaehlerDifferential.D K (MvPolynomial (Fin m) K) (MvPolynomial.X (v k.succ))) := by
      simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]
    rw [hsplit, mvPolyLie_dX_mul, ih (fun k => v k.succ), mul_smul_comm]
    push_cast
    rw [add_smul, one_smul, add_comm]

private def scalePolyWeight {m : ℕ} (p : ℕ) (μ : Fin m →₀ ℕ) : K :=
  if μ.sum (fun _ k => k) + p = 0 then 0 else ((μ.sum (fun _ k => k) + p : ℕ) : K)⁻¹

private lemma scalePoly_coeff_sum (m p : ℕ) (f : MvPolynomial (Fin m) K) (ν : Fin m →₀ ℕ) :
    (∑ μ ∈ f.support, scalePolyWeight (K := K) p μ • MvPolynomial.monomial μ (f.coeff μ)).coeff ν =
      scalePolyWeight (K := K) p ν * f.coeff ν := by
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : ν ∈ f.support
  · rw [Finset.sum_eq_single ν]
    · simp [MvPolynomial.coeff_monomial]
    · intro μ _ hμν; simp [MvPolynomial.coeff_monomial, hμν]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    · intro μ hμ
      have hμν : μ ≠ ν := fun h => hmem (h ▸ hμ)
      simp [MvPolynomial.coeff_monomial, hμν]

/-- Weight-rescaling linear map on `MvPolynomial (Fin m) K` dividing degree-`d` monomials by
`d + p` (and killing degree `0` when `p = 0`). -/
private def scalePoly (m p : ℕ) : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K where
  toFun f := ∑ μ ∈ f.support, scalePolyWeight (K := K) p μ • MvPolynomial.monomial μ (f.coeff μ)
  map_add' f g := by
    ext ν
    have hadd : ∀ a b : MvPolynomial (Fin m) K, (a + b).coeff ν = a.coeff ν + b.coeff ν :=
      fun a b => (MvPolynomial.lcoeff K ν).map_add a b
    rw [hadd, scalePoly_coeff_sum, scalePoly_coeff_sum, scalePoly_coeff_sum, hadd, mul_add]
  map_smul' c f := by
    ext ν
    rw [RingHom.id_apply, MvPolynomial.coeff_smul, scalePoly_coeff_sum, scalePoly_coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma scalePoly_monomial (m p : ℕ) (μ : Fin m →₀ ℕ) (c : K) :
    scalePoly (K := K) m p (MvPolynomial.monomial μ c) =
      (if μ.sum (fun _ k => k) + p = 0 then (0 : K)
       else ((μ.sum (fun _ k => k) + p : ℕ) : K)⁻¹) • MvPolynomial.monomial μ c := by
  ext ν
  change (∑ e ∈ (MvPolynomial.monomial μ c).support,
      scalePolyWeight (K := K) p e • MvPolynomial.monomial e ((MvPolynomial.monomial μ c).coeff e)).coeff ν = _
  rw [scalePoly_coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
  by_cases h : μ = ν
  · subst h; simp only [↓reduceIte, scalePolyWeight]
  · simp only [h, ↓reduceIte, mul_zero]

/-- Weight-rescaling linear map on `deRhamModule K (MvPolynomial (Fin m) K) p`. -/
private def scaleForm (m p : ℕ) :
    deRhamModule K (MvPolynomial (Fin m) K) p →ₗ[K] deRhamModule K (MvPolynomial (Fin m) K) p :=
  let bp := (KaehlerDifferential.mvPolynomialBasis K (Fin m)).exteriorPower p
  ∑ s : Set.powersetCard (Fin m) p,
    { toFun := fun ω => scalePoly (K := K) m p (bp.repr ω s) • bp s
      map_add' := fun x y => by rw [map_add, Finsupp.add_apply, map_add, add_smul]
      map_smul' := fun c x => by
        have hrepr : bp.repr (c • x) = c • bp.repr x :=
          (bp.repr.toLinearMap.restrictScalars K).map_smul c x
        rw [hrepr, Finsupp.smul_apply, map_smul, RingHom.id_apply, smul_assoc] }

private lemma scaleForm_monomial_basis (m p : ℕ) (μ : Fin m →₀ ℕ) (c : K)
    (s : Set.powersetCard (Fin m) p) :
    let bp := (KaehlerDifferential.mvPolynomialBasis K (Fin m)).exteriorPower p
    scaleForm (K := K) m p (MvPolynomial.monomial μ c • bp s) =
      (if μ.sum (fun _ k => k) + p = 0 then (0 : K)
       else ((μ.sum (fun _ k => k) + p : ℕ) : K)⁻¹) • (MvPolynomial.monomial μ c • bp s) := by
  intro bp
  rw [scaleForm, LinearMap.sum_apply]
  rw [Finset.sum_eq_single s]
  · change scalePoly (K := K) m p (bp.repr (MvPolynomial.monomial μ c • bp s) s) • bp s = _
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, scalePoly_monomial]
    rw [smul_assoc]
  · intro t _ hts
    change scalePoly (K := K) m p (bp.repr (MvPolynomial.monomial μ c • bp s) t) • bp t = 0
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_of_ne hts, smul_eq_mul, mul_zero, map_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- `scaleForm` commutes with `deRhamDiff`! -/
private lemma deRhamDiff_scaleForm (m p : ℕ) (ω : deRhamModule K (MvPolynomial (Fin m) K) p) :
    deRhamDiff K (MvPolynomial (Fin m) K) p (scaleForm (K := K) m p ω) =
      scaleForm (K := K) m (p + 1) (deRhamDiff K (MvPolynomial (Fin m) K) p ω) := by
  let P := MvPolynomial (Fin m) K
  let b := KaehlerDifferential.mvPolynomialBasis K (Fin m)
  let bp := b.exteriorPower p
  let bp1 := b.exteriorPower (p + 1)
  have hbasis : ∀ (μ : Fin m →₀ ℕ) (c : K) (s : Set.powersetCard (Fin m) p),
      deRhamDiff K P p (scaleForm (K := K) m p (MvPolynomial.monomial μ c • bp s)) =
        scaleForm (K := K) m (p + 1) (deRhamDiff K P p (MvPolynomial.monomial μ c • bp s)) := by
    intro μ c s
    have hscard : s.1.card = p := s.2
    rw [scaleForm_monomial_basis, map_smul]
    have hbp_val : (bp s).1 = ExteriorAlgebra.ιMulti P p (b ∘ (s.1.orderEmbOfFin hscard)) := by
      change (b.exteriorPower p s).1 = _
      rw [exteriorPower.basis_apply]
      rfl
    have hd_bps : deRhamDiff K P p (bp s) = 0 := by
      apply Subtype.ext
      have hval : (bp s).1 = ExteriorAlgebra.ιMulti P p
          (fun k => KaehlerDifferential.D K P (MvPolynomial.X ((s.1.orderEmbOfFin hscard) k))) := by
        rw [hbp_val]
        congr 1; funext k
        exact KaehlerDifferential.mvPolynomialBasis_apply K (Fin m) _
      change deRhamTotalDiff K P (bp s).1 = 0
      rw [hval]
      have hι0 : ∀ (r : ℕ) (v : Fin r → Fin m),
          deRhamTotalDiff K P (ExteriorAlgebra.ιMulti P r (fun k => KaehlerDifferential.D K P (MvPolynomial.X (v k)))) = 0 := by
        intro r
        induction r with
        | zero =>
          intro v
          simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
          have h1 : (1 : DeRhamAlg K P) = algebraMap P (DeRhamAlg K P) 1 := (map_one _).symm
          rw [h1, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
        | succ r' ihr =>
          intro v
          have hsp : ExteriorAlgebra.ιMulti P (r' + 1) (fun k => KaehlerDifferential.D K P (MvPolynomial.X (v k))) =
              ExteriorAlgebra.ι P (KaehlerDifferential.D K P (MvPolynomial.X (v 0))) *
                ExteriorAlgebra.ιMulti P r' (fun k => KaehlerDifferential.D K P (MvPolynomial.X (v k.succ))) := by
            simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]
          rw [hsp, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, zero_mul, zero_add,
            ihr (fun k => v k.succ), mul_zero]
      exact hι0 p (s.1.orderEmbOfFin hscard)
    have hd_term : deRhamDiff K P p (MvPolynomial.monomial μ c • bp s) =
        ∑ i : Fin m, MvPolynomial.pderiv i (MvPolynomial.monomial μ c) •
          ⟨ExteriorAlgebra.ι P (b i) * (bp s).1, by
            have h1 : ExteriorAlgebra.ι P (b i) ∈ ⋀[P]^1 (KaehlerDifferential K P) := by simp
            have hm := SetLike.GradedMul.mul_mem h1 (bp s).2
            rwa [show 1 + p = p + 1 by omega] at hm⟩ := by
      apply Subtype.ext
      change deRhamTotalDiff K P (MvPolynomial.monomial μ c • (bp s).1) = _
      rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
        show deRhamTotalDiff K P (bp s).1 = 0 from congrArg Subtype.val hd_bps, mul_zero, add_zero]
      rw [kaehler_D_mvPoly (K := K) m, map_sum, Finset.sum_mul]
      change ∑ i : Fin m, ExteriorAlgebra.ι P (MvPolynomial.pderiv i (MvPolynomial.monomial μ c) • b i) * (bp s).1 =
        (Submodule.subtype (⋀[P]^(p + 1) (KaehlerDifferential K P))) (∑ i : Fin m, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_mul_assoc]; rfl
    rw [hd_term, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set w : deRhamModule K P (p + 1) :=
      ⟨ExteriorAlgebra.ι P (b i) * (bp s).1, by
        have h1 : ExteriorAlgebra.ι P (b i) ∈ ⋀[P]^1 (KaehlerDifferential K P) := by simp
        have hm := SetLike.GradedMul.mul_mem h1 (bp s).2
        rwa [show 1 + p = p + 1 by omega] at hm⟩
    have hw_const : ∀ t : Set.powersetCard (Fin m) (p + 1),
        ∃ k : K, bp1.repr w t = MvPolynomial.C k := by
      intro t
      let v : Fin (p + 1) → Fin m := Fin.cons i (s.1.orderEmbOfFin hscard)
      have hw : w = exteriorPower.ιMulti P (p + 1) (b ∘ v) := by
        apply Subtype.ext
        change ExteriorAlgebra.ι P (b i) * (bp s).1 = ExteriorAlgebra.ιMulti P (p + 1) (b ∘ v)
        rw [hbp_val]
        simp [ExteriorAlgebra.ιMulti_apply, v, Matrix.vecTail]
      rw [hw, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
      let M : Matrix (Fin (p + 1)) (Fin (p + 1)) K :=
        fun a j => if v a = Set.powersetCard.ofFinEmbEquiv.symm t j then 1 else 0
      refine ⟨M.det, ?_⟩
      rw [RingHom.map_det]
      congr 1
      funext a j
      change b.coord (Set.powersetCard.ofFinEmbEquiv.symm t j) (b (v a)) = MvPolynomial.C (M a j)
      by_cases h : v a = Set.powersetCard.ofFinEmbEquiv.symm t j
      · simp [Module.Basis.coord_apply, M, h]
      · simp [Module.Basis.coord_apply, M, h]
    rw [MvPolynomial.pderiv_monomial]
    by_cases hi : μ i = 0
    · simp [hi]
    · have hwt : (μ - Finsupp.single i 1).sum (fun _ k => k) + (p + 1) =
          μ.sum (fun _ k => k) + p := by
        have hle : Finsupp.single i 1 ≤ μ :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
        have h1 : (μ - Finsupp.single i 1) + Finsupp.single i 1 = μ :=
          tsub_add_cancel_of_le hle
        have hsum : ((μ - Finsupp.single i 1) + Finsupp.single i 1).sum (fun _ k => k) =
            (μ - Finsupp.single i 1).sum (fun _ k => k) + (Finsupp.single i 1).sum (fun _ k => k) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [h1] at hsum
        have hs1 : (Finsupp.single i 1).sum (fun _ k => k) = 1 := by simp
        rw [hs1] at hsum
        omega
      have hscale_w : ∀ (ν : Fin m →₀ ℕ) (a : K),
          scaleForm (K := K) m (p + 1) (MvPolynomial.monomial ν a • w) =
            (if ν.sum (fun _ k => k) + (p + 1) = 0 then (0 : K)
             else ((ν.sum (fun _ k => k) + (p + 1) : ℕ) : K)⁻¹) •
              (MvPolynomial.monomial ν a • w) := by
        intro ν a
        conv_lhs => rw [← bp1.sum_repr w]
        conv_rhs => rw [← bp1.sum_repr w]
        rw [Finset.smul_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        obtain ⟨k, hk⟩ := hw_const t
        rw [hk, smul_smul, mul_comm (MvPolynomial.monomial ν a) (MvPolynomial.C k),
          MvPolynomial.C_mul_monomial, scaleForm_monomial_basis]
      rw [hscale_w, hwt]
  conv_lhs => rw [← bp.sum_repr ω]
  conv_rhs => rw [← bp.sum_repr ω]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpoly : ∀ f : P,
      deRhamDiff K P p (scaleForm (K := K) m p (f • bp s)) =
        scaleForm (K := K) m (p + 1) (deRhamDiff K P p (f • bp s)) := by
    intro f
    rw [f.as_sum, Finset.sum_smul, map_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun μ _ => hbasis μ (f.coeff μ) s
  exact hpoly (bp.repr ω s)

variable [CharZero K]

/-- `mvPolyLie` applied to `scaleForm` equals `id` in positive degrees `p + 1`! -/
private lemma mvPolyLie_scaleForm_succ (m p : ℕ)
    (ω : deRhamModule K (MvPolynomial (Fin m) K) (p + 1)) :
    mvPolyLie (K := K) m (scaleForm (K := K) m (p + 1) ω).1 = ω.1 := by
  let P := MvPolynomial (Fin m) K
  let b := KaehlerDifferential.mvPolynomialBasis K (Fin m)
  let bp := b.exteriorPower (p + 1)
  have hbasis : ∀ (μ : Fin m →₀ ℕ) (c : K) (s : Set.powersetCard (Fin m) (p + 1)),
      mvPolyLie (K := K) m (scaleForm (K := K) m (p + 1) (MvPolynomial.monomial μ c • bp s)).1 =
        (MvPolynomial.monomial μ c • bp s).1 := by
    intro μ c s
    have hscard : s.1.card = p + 1 := s.2
    rw [scaleForm_monomial_basis]
    have hne : μ.sum (fun _ k => k) + (p + 1) ≠ 0 := by omega
    have hneK : ((μ.sum (fun _ k => k) + (p + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hne
    simp only [hne, ↓reduceIte]
    change mvPolyLie (K := K) m
        ((((μ.sum (fun _ k => k) + (p + 1) : ℕ) : K)⁻¹) • (MvPolynomial.monomial μ c • (bp s).1)) =
      MvPolynomial.monomial μ c • (bp s).1
    rw [map_smul, mvPolyLie_smul_alg, mvPolyEuler_D_monomial]
    have hbp_val : (bp s).1 = ExteriorAlgebra.ιMulti P (p + 1) (b ∘ (s.1.orderEmbOfFin hscard)) := by
      change (b.exteriorPower (p + 1) s).1 = _
      rw [exteriorPower.basis_apply]; rfl
    have hval : (bp s).1 = ExteriorAlgebra.ιMulti P (p + 1)
        (fun k => KaehlerDifferential.D K P (MvPolynomial.X ((s.1.orderEmbOfFin hscard) k))) := by
      rw [hbp_val]
      congr 1; funext k
      exact KaehlerDifferential.mvPolynomialBasis_apply K (Fin m) _
    rw [hval, mvPolyLie_ιMulti, smul_assoc, smul_comm (MvPolynomial.monomial μ c) ((p + 1 : ℕ) : K),
      ← add_smul, ← Nat.cast_add, smul_smul, inv_mul_cancel₀ hneK, one_smul]
  conv_lhs => rw [← bp.sum_repr ω]
  conv_rhs => rw [← bp.sum_repr ω]
  rw [map_sum]
  change mvPolyLie (K := K) m ((Submodule.subtype _) (∑ s, _)) = (Submodule.subtype _) (∑ s, _)
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpoly : ∀ f : P,
      mvPolyLie (K := K) m (scaleForm (K := K) m (p + 1) (f • bp s)).1 = (f • bp s).1 := by
    intro f
    rw [f.as_sum, Finset.sum_smul, map_sum]
    change mvPolyLie (K := K) m ((Submodule.subtype _) (∑ μ ∈ f.support, _)) =
      (Submodule.subtype _) (∑ μ ∈ f.support, _)
    rw [map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun μ _ => hbasis μ (f.coeff μ) s
  exact hpoly (bp.repr ω s)

/-- **Algebraic Poincaré Lemma (positive degrees):** for all `m, n : ℕ`,
`H^{n+1}(deRhamComplex K (MvPolynomial (Fin m) K)) = 0`! -/
theorem deRham_mvPolynomial_H_succ_subsingleton (m n : ℕ) :
    Subsingleton ((deRhamComplex K (MvPolynomial (Fin m) K)).H (Int.ofNat (n + 1))) := by
  let P := MvPolynomial (Fin m) K
  let ιE := interiorContraction (mvPolyEuler (K := K) m)
  rw [KComplex.H_subsingleton_iff]
  intro ω hcyc
  let ω' : deRhamModule K P (n + 1) := ω
  apply ((deRhamComplex K P).mem_boundaries_succ_iff (Int.ofNat n) ω).mpr
  let η : deRhamModule K P n :=
    ⟨ιE (scaleForm (K := K) m (n + 1) ω').1,
     interiorContraction_mem_exteriorPower (mvPolyEuler (K := K) m) (scaleForm (K := K) m (n + 1) ω').2⟩
  refine ⟨η, Subtype.ext ?_⟩
  have hdω : deRhamDiff K P (n + 1) ω' = 0 := hcyc
  have hd_scale : deRhamDiff K P (n + 1) (scaleForm (K := K) m (n + 1) ω') = 0 := by
    rw [deRhamDiff_scaleForm (K := K) m (n + 1) ω', hdω, map_zero]
  have hlie := mvPolyLie_scaleForm_succ (K := K) m n ω'
  change deRhamTotalDiff K P (ιE (scaleForm (K := K) m (n + 1) ω').1) +
      ιE (deRhamTotalDiff K P (scaleForm (K := K) m (n + 1) ω').1) = ω'.1 at hlie
  have hd0 : deRhamTotalDiff K P (scaleForm (K := K) m (n + 1) ω').1 = 0 :=
    congrArg Subtype.val hd_scale
  rw [hd0, map_zero, add_zero] at hlie
  exact hlie

/-- Canonical map `K →ₗ[K] (deRhamComplex K A).H 0` sending `c ↦ [algebraMap K A c]`. -/
def deRhamH0Const {K A : Type u} [Field K] [CommRing A] [Algebra K A] :
    K →ₗ[K] (deRhamComplex K A).H 0 where
  toFun c :=
    (deRhamComplex K A).mkH 0
      ⟨algebraMap A (DeRhamAlg K A) (algebraMap K A c), (by simp)⟩
      (Subtype.ext (by
        change deRhamTotalDiff K A (algebraMap A (DeRhamAlg K A) (algebraMap K A c)) = 0
        rw [deRhamTotalDiff_algebraMap, Derivation.map_algebraMap, map_zero]))
  map_add' c₁ c₂ := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change algebraMap A (DeRhamAlg K A) (algebraMap K A (c₁ + c₂)) = _
    rw [map_add, map_add]; rfl
  map_smul' r c := by
    change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change algebraMap A (DeRhamAlg K A) (algebraMap K A (r * c)) =
      r • algebraMap A (DeRhamAlg K A) (algebraMap K A c)
    rw [map_mul, map_mul, ← Algebra.smul_def]; rfl

lemma deRhamComplexMap_deRhamH0Const {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (c : K) :
    (deRhamComplexMap f).mapH 0 (deRhamH0Const (K := K) (A := A) c) =
      deRhamH0Const (K := K) (A := B) c := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; apply Subtype.ext
  change deRhamAlgMap f (algebraMap A (DeRhamAlg K A) (algebraMap K A c)) = _
  rw [deRhamAlgMap_algebraMap, AlgHom.commutes]

/-- **Algebraic Poincaré Lemma (degree 0):** `deRhamH0Const : K →ₗ[K] H^0(K[x_0, ..., x_{m-1}])`
is bijective! -/
theorem deRham_mvPolynomial_H0_bijective (m : ℕ) :
    Function.Bijective (deRhamH0Const (K := K) (A := MvPolynomial (Fin m) K)) := by
  let P := MvPolynomial (Fin m) K
  let toP : deRhamModule K P 0 →ₗ[K] P :=
    ((ExteriorAlgebra.lift P ⟨0, fun _ => by simp⟩).toLinearMap.restrictScalars K).comp
      ((Submodule.subtype _).restrictScalars K)
  have htoP_alg : ∀ f : P, toP ⟨algebraMap P (DeRhamAlg K P) f,
      (by simp)⟩ = f := fun f => by
    change ExteriorAlgebra.lift P ⟨0, fun _ => by simp⟩ (algebraMap P (DeRhamAlg K P) f) = f
    exact AlgHom.commutes _ f
  have hconst_of_d0 : ∀ ω : deRhamModule K P 0, deRhamDiff K P 0 ω = 0 →
      ω = ⟨algebraMap P (DeRhamAlg K P) (MvPolynomial.C ((toP ω).coeff 0)),
        (by simp)⟩ := by
    intro ω hω
    have hf_ex : ∃ f : P, ω.1 = algebraMap P (DeRhamAlg K P) f := by
      have hsp : Submodule.span P (Set.range (ExteriorAlgebra.ιMulti P (M := KaehlerDifferential K P) 0)) =
          ⋀[P]^0 (KaehlerDifferential K P) :=
        ExteriorAlgebra.ιMulti_span_fixedDegree P 0
      have hmem : ω.1 ∈ Submodule.span P (Set.range (ExteriorAlgebra.ιMulti P (M := KaehlerDifferential K P) 0)) :=
        hsp.symm ▸ ω.2
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨v, rfl⟩
        exact ⟨1, by simp [ExteriorAlgebra.ιMulti_apply]⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ + f₂, by rw [map_add]⟩
      · rintro r _ _ ⟨f, rfl⟩; exact ⟨r * f, by rw [map_mul, ← Algebra.smul_def]⟩
    obtain ⟨f, hf⟩ := hf_ex
    have htoP : toP ω = f := by
      change ExteriorAlgebra.lift P ⟨0, fun _ => by simp⟩ ω.1 = f
      rw [hf, AlgHom.commutes]; rfl
    rw [htoP]
    apply Subtype.ext
    rw [hf]
    congr 1
    have hE0 : mvPolyEuler (K := K) m (KaehlerDifferential.D K P f) = 0 := by
      have h1 : ExteriorAlgebra.ι P (KaehlerDifferential.D K P f) = 0 := by
        have h0 : deRhamTotalDiff K P ω.1 = 0 := congrArg Subtype.val hω
        rwa [hf, deRhamTotalDiff_algebraMap] at h0
      have h2 := congrArg (interiorContraction (mvPolyEuler (K := K) m)) h1
      rw [interiorContraction_ι, map_zero] at h2
      have h3 := congrArg (ExteriorAlgebra.lift P ⟨(0 : KaehlerDifferential K P →ₗ[P] P), fun _ => mul_zero 0⟩) h2
      rw [AlgHom.commutes, map_zero] at h3
      exact h3
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp [MvPolynomial.coeff_C]
    · rw [MvPolynomial.coeff_C]
      simp only [Ne.symm hμ, ↓reduceIte]
      have hwt : μ.sum (fun _ k => k) ≠ 0 := by
        intro h0
        apply hμ
        ext i
        have h0' : ∑ j : Fin m, μ j = 0 := by
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h0
        exact Finset.sum_eq_zero_iff.mp h0' i (Finset.mem_univ i)
      have hcoeff : mvPolyEuler (K := K) m (KaehlerDifferential.D K P f) =
          ∑ ν ∈ f.support, ((ν.sum fun _ k => k : ℕ) : K) • MvPolynomial.monomial ν (f.coeff ν) := by
        conv_lhs => rw [f.as_sum]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun ν _ => mvPolyEuler_D_monomial (K := K) m ν (f.coeff ν)
      have hμ0 : (mvPolyEuler (K := K) m (KaehlerDifferential.D K P f)).coeff μ = 0 := by
        rw [hE0]; exact (MvPolynomial.lcoeff K μ).map_zero
      rw [hcoeff, MvPolynomial.coeff_sum] at hμ0
      have hsum_val : (∑ ν ∈ f.support,
          (((ν.sum fun _ k => k : ℕ) : K) • MvPolynomial.monomial ν (f.coeff ν)).coeff μ) =
          ((μ.sum fun _ k => k : ℕ) : K) * f.coeff μ := by
        by_cases hmem : μ ∈ f.support
        · rw [Finset.sum_eq_single μ]
          · simp [MvPolynomial.coeff_monomial]
          · intro ν _ hνμ; simp [MvPolynomial.coeff_monomial, hνμ]
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
          · intro ν hν
            have hνμ : ν ≠ μ := fun h => hmem (h ▸ hν)
            simp [MvPolynomial.coeff_monomial, hνμ]
      rw [hsum_val] at hμ0
      exact (mul_eq_zero.mp hμ0).resolve_left (Nat.cast_ne_zero.mpr hwt)
  let evalZero : (deRhamComplex K P).H 0 →ₗ[K] K :=
    Submodule.liftQ ((deRhamComplex K P).boundariesInCycles 0)
      ((MvPolynomial.lcoeff K 0).comp (toP.comp (Submodule.subtype _)))
      (by
        rintro ⟨ω, hω⟩ ⟨y, hy⟩
        have hy0 : y = 0 := @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) y 0
        subst hy0
        have hω0 : ω = 0 := by
          have h1 : ((deRhamComplex K P).dEq (sub_add_cancel 0 1)) 0 = ω := hy
          simpa using h1.symm
        let ω' : deRhamModule K P 0 := ω
        have hω0' : ω' = 0 := hω0
        change (MvPolynomial.lcoeff K 0) (toP ω') = 0
        rw [hω0', map_zero, map_zero])
  refine ⟨Function.LeftInverse.injective (g := evalZero) fun c => ?_,
    Function.RightInverse.surjective (g := evalZero) fun x => ?_⟩
  · exact (congrArg (fun f : P => f.coeff 0) (htoP_alg (MvPolynomial.C c))).trans
      (MvPolynomial.coeff_zero_C c)
  · induction x using Submodule.Quotient.induction_on with | H z =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext
    exact (hconst_of_d0 z.1 z.2).symm

/-- **Algebraic Poincaré Lemma (degree 0):** `H^0(deRhamComplex K (MvPolynomial (Fin m) K)) ≃ₗ[K] K`,
sending `c ↦ [algebraMap K P c]`! -/
def deRham_mvPolynomial_H0 (m : ℕ) :
    (deRhamComplex K (MvPolynomial (Fin m) K)).H 0 ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (deRhamH0Const (K := K) (A := MvPolynomial (Fin m) K))
    (deRham_mvPolynomial_H0_bijective (K := K) m)).symm

end AlgebraicPoincare

end ProjBridgeAndPoincare

/-!
## Projective Spaces `ℙ^m_K`, Hyperplane Gysin, `H^*(ℙ^m_K)`, `H^6(ℙ⁵_K)[χ] = 0`, and `traceP5`
-/

section ProjSpaceCohomology

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

section GeneralProjSpace

variable (K : Type u) [Field K]

/-- Standard degree grading on `K[x_0, ..., x_m]`. -/
abbrev ProjGrad (m : ℕ) : ℕ → Submodule K (MvPolynomial (Fin (m + 1)) K) :=
  MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K

/-- Canonical `GradedRing` instance on `ProjGrad K m`. -/
instance projGradedRing (K : Type u) [Field K] (m : ℕ) : GradedRing (ProjGrad K m) :=
  MvPolynomial.gradedAlgebra (σ := Fin (m + 1)) (R := K)

/-- Projective `m`-space `ℙ^m_K = Proj K[x_0, ..., x_m]`. -/
abbrev ProjSpace (m : ℕ) : Scheme.{u} := Proj (ProjGrad K m)

/-- Canonical ring isomorphism `K ≃+* ProjGrad K m 0`. -/
def projZeroEquiv (m : ℕ) : K ≃+* ProjGrad K m 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (m + 1)) c⟩
  invFun x := x.1.coeff 0
  left_inv c := by simp [MvPolynomial.coeff_C]
  right_inv x := by
    apply Subtype.ext
    ext d
    by_cases hd : d = 0
    · subst hd; simp [MvPolynomial.coeff_C]
    · change (MvPolynomial.C (x.1.coeff 0)).coeff d = x.1.coeff d
      rw [MvPolynomial.coeff_C]
      simp only [Ne.symm hd, ↓reduceIte]
      symm
      by_contra hne
      have hdeg := x.2 hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
      exact hd (Finsupp.ext fun i =>
        if hmem : i ∈ d.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
  map_mul' c d := Subtype.ext (map_mul MvPolynomial.C c d)
  map_add' c d := Subtype.ext (map_add MvPolynomial.C c d)

/-- Structure morphism `sProjSpace K m : ℙ^m_K ⟶ Spec K`. -/
def sProjSpace (m : ℕ) : ProjSpace K m ⟶ Spec (CommRingCat.of K) :=
  sProj (projZeroEquiv K m)

/-- Standard coordinate affine open `D_+(x_i) ⊂ ℙ^m_K`. -/
def projOpen (m : ℕ) (i : Fin (m + 1)) : (ProjSpace K m).Opens :=
  Proj.basicOpen (ProjGrad K m) (MvPolynomial.X i)

/-- Principal basic open `D_+(F) ⊂ ℙ^m_K`. -/
def projOpenH (m : ℕ) (F : MvPolynomial (Fin (m + 1)) K) : (ProjSpace K m).Opens :=
  Proj.basicOpen (ProjGrad K m) F

lemma mem_ProjGrad_X (m : ℕ) (i : Fin (m + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) ∈ ProjGrad K m 1 :=
  MvPolynomial.isHomogeneous_X K i

lemma isAffineOpen_projOpen (m : ℕ) (i : Fin (m + 1)) : IsAffineOpen (projOpen K m i) :=
  Proj.isAffineOpen_basicOpen (ProjGrad K m) (MvPolynomial.X i)
    (mem_ProjGrad_X K m i) Nat.zero_lt_one

lemma isAffineOpen_projOpenH (m : ℕ) {d : ℕ} (hd : 0 < d) {F : MvPolynomial (Fin (m + 1)) K}
    (hF : F.IsHomogeneous d) : IsAffineOpen (projOpenH K m F) :=
  Proj.isAffineOpen_basicOpen (ProjGrad K m) F hF hd

lemma iSup_projOpen_eq_top (m : ℕ) : ⨆ i : Fin (m + 1), projOpen K m i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' (ProjGrad K m) (fun i : Fin (m + 1) => MvPolynomial.X i)
    (fun i => ⟨1, mem_ProjGrad_X K m i⟩) ?_
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.C c = algebraMap (ProjGrad K m 0) (MvPolynomial (Fin (m + 1)) K)
        (projZeroEquiv K m c) := rfl
    rw [hC]; exact Subalgebra.algebraMap_mem _ _
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u i hu => exact mul_mem (hu trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Standard `(m + 1)`-open affine cover `{D_+(x_i)}` of `ℙ^m_K`. -/
def projStdCover (m : ℕ) : FinAffineCover (ProjSpace K m) where
  m := m + 1
  open_ := projOpen K m
  isAffine := isAffineOpen_projOpen K m
  covers := iSup_projOpen_eq_top K m

/-- Nonempty finite affine cover witness for `ℙ^m_K`. -/
lemma hProjSpace (m : ℕ) : Nonempty (FinAffineCover (ProjSpace K m)) := ⟨projStdCover K m⟩

/-! ### Open-Immersion Section Isomorphism `Sec (W.ι ≫ sY) (W.ι ⁻¹ᵁ V) ≃ₐ[K] Sec sY (V ⊓ W)` -/

/-- For any open `W : Y.Opens` and `V : Y.Opens`, `W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V ⊓ W`. -/
lemma opens_image_preimage_eq_inf {Y : Scheme.{u}} (W V : Y.Opens) :
    W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V ⊓ W := by
  ext x
  change (∃ y ∈ W.ι ⁻¹ᵁ V, W.ι y = x) ↔ x ∈ V ∧ x ∈ W
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hxV, hxW⟩
    exact ⟨⟨x, hxW⟩, hxV, rfl⟩

/-- If `V ⊓ W` is affine in `Y`, then `W.ι ⁻¹ᵁ V` is affine in `W.toScheme`. -/
lemma isAffineOpen_preimage_of_inf {Y : Scheme.{u}} (W V : Y.Opens)
    (hVW : IsAffineOpen (V ⊓ W)) : IsAffineOpen (W.ι ⁻¹ᵁ V) := by
  have h1 : IsAffineOpen (W.ι ''ᵁ (W.ι ⁻¹ᵁ V)) := by
    rw [opens_image_preimage_eq_inf]; exact hVW
  have h2 : W.ι ⁻¹ᵁ (W.ι ''ᵁ (W.ι ⁻¹ᵁ V)) = W.ι ⁻¹ᵁ V := by
    ext y
    change W.ι y ∈ W.ι ''ᵁ (W.ι ⁻¹ᵁ V) ↔ y ∈ W.ι ⁻¹ᵁ V
    rw [opens_image_preimage_eq_inf]
    exact ⟨fun h => h.1, fun h => ⟨h, y.2⟩⟩
  rw [← h2]
  exact h1.preimage_of_isOpenImmersion W.ι (by
    rw [opens_image_preimage_eq_inf, Scheme.Opens.opensRange_ι]; exact inf_le_right)

/-- Canonical `K`-algebra isomorphism `Sec sX U ≃ₐ[K] Sec sX V` induced by `U = V`. -/
def secEquivOfEq {K : Type u} [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (h : U = V) :
    Sec sX U ≃ₐ[K] Sec sX V := by
  let eIso : Γ(X, U) ≅ Γ(X, V) := X.presheaf.mapIso (eqToIso h.symm).op
  exact
    { toFun := fun s => eIso.hom.hom s
      invFun := fun s => eIso.inv.hom s
      left_inv := fun s => by change (eIso.hom ≫ eIso.inv).hom s = s; rw [Iso.hom_inv_id]; rfl
      right_inv := fun s => by change (eIso.inv ≫ eIso.hom).hom s = s; rw [Iso.inv_hom_id]; rfl
      map_mul' := fun _ _ => map_mul _ _ _
      map_add' := fun _ _ => map_add _ _ _
      commutes' := fun c => by
        change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ U (le_preimage_top _ _) ≫ eIso.hom).hom c =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ V (le_preimage_top _ _)).hom c
        refine congrArg (fun φ : CommRingCat.of K ⟶ Γ(X, V) => φ.hom c) ?_
        congr 1
        change (sX.app ⊤ ≫ X.presheaf.map _) ≫ X.presheaf.map _ = sX.app ⊤ ≫ X.presheaf.map _
        rw [Category.assoc]
        exact congrArg (sX.app ⊤ ≫ ·) (presheaf_map_comp_eq _ _ _) }

private lemma secEquivOfEq_secRes_eq {K : Type u} [Field K] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (CommRingCat.of K))
    {U₁ U₂ U₃ U₄ : Y.Opens} (h12 : U₂ ≤ U₁) (h24 : U₂ = U₄) (h13 : U₁ = U₃) (h34 : U₄ ≤ U₃)
    (x : Sec sY U₁) :
    secEquivOfEq sY h24 (secRes sY h12 x) = secRes sY h34 (secEquivOfEq sY h13 x) := by
  change (Y.presheaf.map (homOfLE h12).op ≫ Y.presheaf.map (eqToIso h24.symm).op.hom).hom x =
    (Y.presheaf.map (eqToIso h13.symm).op.hom ≫ Y.presheaf.map (homOfLE h34).op).hom x
  exact congrArg (fun φ : Γ(Y, U₁) ⟶ Γ(Y, U₄) => φ.hom x) (presheaf_map_comp_eq2 _ _ _ _)

private lemma secEquivOfEq_secPullback_eq {K : Type u} [Field K] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens}
    (h1 : V₁ ≤ f ⁻¹ᵁ U₁) (hV : V₁ = V₂) (hU : U₁ = U₂) (h2 : V₂ ≤ f ⁻¹ᵁ U₂)
    (x : Sec sY U₁) :
    secEquivOfEq sX hV (secPullback hf h1 x) = secPullback hf h2 (secEquivOfEq sY hU x) := by
  change (f.appLE U₁ V₁ h1 ≫ X.presheaf.map (eqToIso hV.symm).op.hom).hom x =
    (Y.presheaf.map (eqToIso hU.symm).op.hom ≫ f.appLE U₂ V₂ h2).hom x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Canonical `K`-algebra isomorphism `Sec (W.ι ≫ sY) (W.ι ⁻¹ᵁ V) ≃ₐ[K] Sec sY (V ⊓ W)`. -/
def openPreimageSecEquiv {K : Type u} [Field K] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (CommRingCat.of K)) (W V : Y.Opens) :
    Sec (W.ι ≫ sY) (W.ι ⁻¹ᵁ V) ≃ₐ[K] Sec sY (V ⊓ W) := by
  let eIso : Γ(W.toScheme, W.ι ⁻¹ᵁ V) ≅ Γ(Y, V ⊓ W) :=
    Y.presheaf.mapIso (eqToIso (opens_image_preimage_eq_inf W V).symm).op
  exact
    { toFun := fun s => eIso.hom.hom s
      invFun := fun s => eIso.inv.hom s
      left_inv := fun s => by change (eIso.hom ≫ eIso.inv).hom s = s; rw [Iso.hom_inv_id]; rfl
      right_inv := fun s => by change (eIso.inv ≫ eIso.hom).hom s = s; rw [Iso.inv_hom_id]; rfl
      map_mul' := fun _ _ => map_mul _ _ _
      map_add' := fun _ _ => map_add _ _ _
      commutes' := fun c => by
        change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            (W.ι ≫ sY).appLE ⊤ (W.ι ⁻¹ᵁ V) (le_preimage_top _ _) ≫ eIso.hom).hom c =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sY.appLE ⊤ (V ⊓ W) (le_preimage_top _ _)).hom c
        refine congrArg (fun φ : CommRingCat.of K ⟶ Γ(Y, V ⊓ W) => φ.hom c) ?_
        congr 1
        change (sY.app ⊤ ≫ Y.presheaf.map _ ≫ Y.presheaf.map _) ≫ Y.presheaf.map _ =
          sY.app ⊤ ≫ Y.presheaf.map _
        rw [Category.assoc, Category.assoc]
        congr 1
        exact presheaf_map_comp3_eq _ _ _ _ }

/-- `openPreimageSecEquiv` intertwines `secPullback` along `W.ι` with `secRes` from `V` to `V ⊓ W`. -/
lemma openPreimageSecEquiv_pullback {K : Type u} [Field K] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (CommRingCat.of K)) (W V : Y.Opens) (s : Sec sY V) :
    openPreimageSecEquiv sY W V (secPullback (rfl : W.ι ≫ sY = W.ι ≫ sY) (le_rfl : W.ι ⁻¹ᵁ V ≤ W.ι ⁻¹ᵁ V) s) =
      secRes sY (inf_le_left : V ⊓ W ≤ V) s := by
  change ((Y.presheaf.map _ ≫ Y.presheaf.map _) ≫ Y.presheaf.map _).hom s =
    (Y.presheaf.map _).hom s
  refine congrArg (fun φ : Γ(Y, V) ⟶ Γ(Y, V ⊓ W) => φ.hom s) ?_
  rw [Category.assoc]
  exact presheaf_map_comp3_eq _ _ _ _

/-! ### Dehomogenization `ProjSecAway (X i) ≃ₐ[K] MvPolynomial (Fin m) K` -/

/-- Dehomogenization variable map sending `i ↦ 1` and `i.succAbove k ↦ X k`. -/
def chartVar (m : ℕ) (i j : Fin (m + 1)) : MvPolynomial (Fin m) K :=
  if h : j = i then 1
  else MvPolynomial.X (if hlt : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩)

lemma chartVar_self (m : ℕ) (i : Fin (m + 1)) : chartVar K m i i = 1 := by simp [chartVar]

lemma chartVar_succAbove (m : ℕ) (i : Fin (m + 1)) (k : Fin m) :
    chartVar K m i (i.succAbove k) = MvPolynomial.X k := by
  have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
  simp only [chartVar, hne, ↓reduceDIte]
  congr 1; ext
  by_cases h : k.castSucc < i
  · have h1 : (i.succAbove k).1 = k.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
    have hlt : (i.succAbove k).1 < i.1 := by rw [h1]; exact h
    simp only [hlt, ↓reduceDIte]; exact h1
  · have hle : i ≤ k.castSucc := not_lt.mp h
    have h1 : (i.succAbove k).1 = k.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have hlt : ¬ (i.succAbove k).1 < i.1 := by rw [h1]; exact not_lt.mpr (by have : i.1 ≤ k.1 := hle; omega)
    simp only [hlt, ↓reduceDIte]; change (i.succAbove k).1 - 1 = k.1; omega

/-- Dehomogenization `K`-algebra hom `K[x_0, ..., x_m] →ₐ[K] K[t_0, ..., t_{m-1}]` at `x_i = 1`. -/
def dehomogPoly (m : ℕ) (i : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval (chartVar K m i)

lemma dehomogPoly_X_self (m : ℕ) (i : Fin (m + 1)) :
    dehomogPoly K m i (MvPolynomial.X i) = 1 := by
  simp [dehomogPoly, chartVar_self]

lemma dehomogPoly_X_succAbove (m : ℕ) (i : Fin (m + 1)) (k : Fin m) :
    dehomogPoly K m i (MvPolynomial.X (i.succAbove k)) = MvPolynomial.X k := by
  simp [dehomogPoly, chartVar_succAbove]

/-- Canonical `K`-algebra isomorphism `ProjSecAway (projZeroEquiv K m) (X i) ≃ₐ[K] K[t_0, ..., t_{m-1}]`. -/
def projAwayEquivPoly (m : ℕ) (i : Fin (m + 1)) :
    ProjSecAway (projZeroEquiv K m) (MvPolynomial.X i) ≃ₐ[K] MvPolynomial (Fin m) K := by
  let locToPoly : Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) →+* MvPolynomial (Fin m) K :=
    IsLocalization.Away.lift (MvPolynomial.X i)
      (by rw [show (dehomogPoly K m i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self K m i]; exact isUnit_one)
  let fwd : ProjSecAway (projZeroEquiv K m) (MvPolynomial.X i) →ₐ[K] MvPolynomial (Fin m) K :=
    { toRingHom := locToPoly.comp (ProjSecAway.valHom (projZeroEquiv K m) (MvPolynomial.X i))
      commutes' := fun c => by
        change locToPoly (algebraMap (MvPolynomial (Fin (m + 1)) K) _ (MvPolynomial.C c)) = MvPolynomial.C c
        rw [IsLocalization.Away.lift_eq]
        exact (dehomogPoly K m i).commutes c }
  let bwd : MvPolynomial (Fin m) K →ₐ[K] ProjSecAway (projZeroEquiv K m) (MvPolynomial.X i) :=
    MvPolynomial.aeval fun k : Fin m =>
      ProjSecAway.mk (projZeroEquiv K m) (mem_ProjGrad_X K m i) 1
        (MvPolynomial.X (i.succAbove k)) (by simpa using mem_ProjGrad_X K m (i.succAbove k))
  have hloc_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin (m + 1)) K) (ha : a ∈ ProjGrad K m (n • 1)),
      locToPoly (ProjSecAway.mk (projZeroEquiv K m) (mem_ProjGrad_X K m i) n a ha).val =
        dehomogPoly K m i a := fun n a ha => by
    dsimp only [locToPoly, ProjSecAway.mk]
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
        IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply MvPolynomial.algHom_ext; intro k
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [bwd]
    rw [MvPolynomial.aeval_X]
    exact (hloc_mk 1 _ _).trans (dehomogPoly_X_succAbove K m i k)
  · apply AlgHom.ext; intro z
    obtain ⟨n, a, ha, hz⟩ := z.mk_surjective (ProjGrad K m) (mem_ProjGrad_X K m i)
    have hz' : z = ProjSecAway.mk (projZeroEquiv K m) (mem_ProjGrad_X K m i) n a ha := hz.symm
    rw [hz', AlgHom.comp_apply, AlgHom.id_apply]
    change bwd (locToPoly (ProjSecAway.mk (projZeroEquiv K m) (mem_ProjGrad_X K m i) n a ha).val) = _
    rw [hloc_mk]
    apply HomogeneousLocalization.val_injective
    let L := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K)
    let toL : ProjSecAway (projZeroEquiv K m) (MvPolynomial.X i) →ₐ[K] L :=
      { toRingHom := ProjSecAway.valHom (projZeroEquiv K m) (MvPolynomial.X i)
        commutes' := fun _ => rfl }
    let homogVal : MvPolynomial (Fin (m + 1)) K →ₐ[K] L :=
      MvPolynomial.aeval fun j : Fin (m + 1) =>
        (Localization.mk (MvPolynomial.X j)
          (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i)) : L)
    have hcomp_eq : toL.comp (bwd.comp (dehomogPoly K m i)) = homogVal := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      dsimp only [homogVal]
      rw [MvPolynomial.aeval_X]
      by_cases hji : j = i
      · subst hji
        rw [dehomogPoly_X_self, map_one, map_one]
        rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        rw [dehomogPoly_X_succAbove]
        change (bwd (MvPolynomial.X k)).val = _
        dsimp only [bwd]
        rw [MvPolynomial.aeval_X]
        change (HomogeneousLocalization.Away.mk (ProjGrad K m) (mem_ProjGrad_X K m i) 1
          (MvPolynomial.X (i.succAbove k)) _).val = _
        rw [HomogeneousLocalization.Away.val_mk]
        simp only [pow_one]
    have hhomog_mul : ∀ (deg : ℕ) (p : MvPolynomial (Fin (m + 1)) K), p ∈ ProjGrad K m deg →
        homogVal p * algebraMap (MvPolynomial (Fin (m + 1)) K) L ((MvPolynomial.X i) ^ deg) =
          algebraMap (MvPolynomial (Fin (m + 1)) K) L p := by
      intro deg p hp
      have hmon : ∀ (d : Fin (m + 1) →₀ ℕ) (c : K), Finsupp.weight (1 : Fin (m + 1) → ℕ) d = deg →
          homogVal (MvPolynomial.monomial d c) *
              algebraMap (MvPolynomial (Fin (m + 1)) K) L ((MvPolynomial.X i) ^ deg) =
            algebraMap (MvPolynomial (Fin (m + 1)) K) L (MvPolynomial.monomial d c) := fun d c hd => by
        let invX : L := Localization.mk 1
          (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i))
        have hinv_mul : invX * algebraMap (MvPolynomial (Fin (m + 1)) K) L (MvPolynomial.X i) = 1 := by
          rw [← Localization.mk_one_eq_algebraMap]
          dsimp only [invX]
          rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp⟩
        have hgen : ∀ j : Fin (m + 1), homogVal (MvPolynomial.X j) =
            invX * algebraMap (MvPolynomial (Fin (m + 1)) K) L (MvPolynomial.X j) := fun j => by
          rw [← Localization.mk_one_eq_algebraMap]
          dsimp only [homogVal, invX]
          rw [MvPolynomial.aeval_X, Localization.mk_mul, one_mul, mul_one]
        have heval : homogVal (MvPolynomial.monomial d c) =
            invX ^ deg * algebraMap (MvPolynomial (Fin (m + 1)) K) L (MvPolynomial.monomial d c) := by
          rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod, map_prod]
          have hC : homogVal (MvPolynomial.C c) = algebraMap (MvPolynomial (Fin (m + 1)) K) L (MvPolynomial.C c) := by
            simp only [homogVal, MvPolynomial.aeval_C]
            exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (m + 1)) K) L c
          rw [hC]
          have hprod : ∏ j : Fin (m + 1), homogVal (MvPolynomial.X j ^ d j) =
              invX ^ deg * ∏ j : Fin (m + 1), algebraMap (MvPolynomial (Fin (m + 1)) K) L (MvPolynomial.X j ^ d j) := by
            simp_rw [map_pow, hgen, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hsum : ∑ j : Fin (m + 1), d j = deg := by
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
              simpa using hd
            rw [hsum]
          rw [hprod]; ring
        rw [heval, mul_assoc, mul_comm (algebraMap (MvPolynomial (Fin (m + 1)) K) L (MvPolynomial.monomial d c)),
            ← mul_assoc, map_pow, ← mul_pow, hinv_mul, one_pow, one_mul]
      conv_lhs => rw [p.as_sum, map_sum, Finset.sum_mul]
      conv_rhs => rw [p.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => hmon d (p.coeff d) (hp (MvPolynomial.mem_support_iff.mp hd))
    have hval_lhs : (bwd (dehomogPoly K m i a)).val = homogVal a :=
      congrArg (fun φ : MvPolynomial (Fin (m + 1)) K →ₐ[K] L => φ a) hcomp_eq
    rw [hval_lhs]
    have ha_n : a ∈ ProjGrad K m n := by simpa [smul_eq_mul, mul_one] using ha
    have hunit : IsUnit (algebraMap (MvPolynomial (Fin (m + 1)) K) L ((MvPolynomial.X i) ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i)).pow n
    apply hunit.mul_right_cancel
    rw [hhomog_mul n a ha_n]
    change algebraMap (MvPolynomial (Fin (m + 1)) K) L a =
      (HomogeneousLocalization.Away.mk (ProjGrad K m) (mem_ProjGrad_X K m i) n a ha).val *
        algebraMap (MvPolynomial (Fin (m + 1)) K) L ((MvPolynomial.X i) ^ n)
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Subtype.coe_mk]; ring⟩

lemma projAwayEquivPoly_mk (m : ℕ) (i : Fin (m + 1)) (n : ℕ)
    (a : MvPolynomial (Fin (m + 1)) K) (ha : a ∈ ProjGrad K m (n • 1)) :
    projAwayEquivPoly K m i (ProjSecAway.mk (projZeroEquiv K m) (mem_ProjGrad_X K m i) n a ha) =
      dehomogPoly K m i a := by
  change IsLocalization.Away.lift (MvPolynomial.X i)
      (show IsUnit ((dehomogPoly K m i).toRingHom (MvPolynomial.X i)) by
        rw [show (dehomogPoly K m i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self K m i]
        exact isUnit_one)
      (HomogeneousLocalization.Away.mk (ProjGrad K m) (mem_ProjGrad_X K m i) n a ha).val =
    dehomogPoly K m i a
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]

/-! ### Universal Localization & Smoothness Transport Helpers -/

/-- Transport `IsAlgLocAway` across `AlgEquiv`s on source and target. -/
lemma isAlgLocAway_of_equiv {K A₁ B₁ A₂ B₂ : Type u} [Field K]
    [CommRing A₁] [CommRing B₁] [CommRing A₂] [CommRing B₂]
    [Algebra K A₁] [Algebra K B₁] [Algebra K A₂] [Algebra K B₂]
    {f₁ : A₁ →ₐ[K] B₁} {f₂ : A₂ →ₐ[K] B₂} {t₁ : A₁}
    (eA : A₁ ≃ₐ[K] A₂) (eB : B₁ ≃ₐ[K] B₂)
    (hcomm : ∀ a, eB (f₁ a) = f₂ (eA a))
    (hf₁ : IsAlgLocAway f₁ t₁) :
    IsAlgLocAway f₂ (eA t₁) where
  map_unit := by rw [← hcomm]; exact hf₁.map_unit.map eB.toRingHom
  surj b₂ := by
    obtain ⟨n, a₁, ha₁⟩ := hf₁.surj (eB.symm b₂)
    refine ⟨n, eA a₁, ?_⟩
    have h := congrArg eB ha₁
    rw [map_mul, map_pow, eB.apply_symm_apply, hcomm, hcomm] at h
    exact h
  exists_of_eq a₂ a₂' h := by
    have h1 : f₁ (eA.symm a₂) = f₁ (eA.symm a₂') := by
      apply eB.injective
      rw [hcomm, hcomm, eA.apply_symm_apply, eA.apply_symm_apply]
      exact h
    obtain ⟨n, hn⟩ := hf₁.exists_of_eq _ _ h1
    refine ⟨n, ?_⟩
    have h2 := congrArg eA hn
    rw [map_mul, map_mul, map_pow, eA.apply_symm_apply, eA.apply_symm_apply] at h2
    exact h2

/-- Transport `IsAlgQuotBy` across `AlgEquiv`s on source and target. -/
lemma isAlgQuotBy_of_equiv {K A₁ C₁ A₂ C₂ : Type u} [Field K]
    [CommRing A₁] [CommRing C₁] [CommRing A₂] [CommRing C₂]
    [Algebra K A₁] [Algebra K C₁] [Algebra K A₂] [Algebra K C₂]
    {g₁ : A₁ →ₐ[K] C₁} {g₂ : A₂ →ₐ[K] C₂} {t₁ : A₁}
    (eA : A₁ ≃ₐ[K] A₂) (eC : C₁ ≃ₐ[K] C₂)
    (hcomm : ∀ a, eC (g₁ a) = g₂ (eA a))
    (hg₁ : IsAlgQuotBy g₁ t₁) :
    IsAlgQuotBy g₂ (eA t₁) where
  surj c₂ := by
    obtain ⟨a₁, ha₁⟩ := hg₁.surj (eC.symm c₂)
    exact ⟨eA a₁, by rw [← hcomm, ha₁, eC.apply_symm_apply]⟩
  ker_eq := by
    ext a₂
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton]
    have hmem : g₂ a₂ = 0 ↔ eA.symm a₂ ∈ RingHom.ker g₁.toRingHom := by
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · intro h; apply eC.injective; rw [map_zero, hcomm, eA.apply_symm_apply, h]
      · intro h; rw [← eA.apply_symm_apply a₂, ← hcomm, h, map_zero]
    rw [hmem, hg₁.ker_eq, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨eA q, ?_⟩
      have h := congrArg eA hq
      rw [eA.apply_symm_apply, map_mul] at h
      exact h
    · rintro ⟨q, hq⟩
      refine ⟨eA.symm q, ?_⟩
      have h := congrArg eA.symm hq
      rw [map_mul, eA.symm_apply_apply] at h
      exact h

lemma val_projAwayMapAlg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m m' : ℕ} {f g x : A} (hf : f ∈ 𝒜 m) (hg : g ∈ 𝒜 m') (hx : x = f * g)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • m)) :
    HomogeneousLocalization.val
        (projAwayMapAlg e₀ hg hx (ProjSecAway.mk e₀ hf n a ha)) =
      Localization.mk (a * g ^ n) (⟨x ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers x) := by
  change (HomogeneousLocalization.awayMap 𝒜 hg hx
      (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)).val = _
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]

/-- Universal homogeneous localization lemma: for `f ∈ 𝒜 df` and `a ∈ 𝒜 (n • df)`,
`ProjSecAway e₀ (f * a)` is the localization of `ProjSecAway e₀ f` away from `a / f^n`! -/
lemma isAlgLocAway_projAway_mul {K A : Type u} [Field K] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : K ≃+* 𝒜 0)
    {df n : ℕ} {f a : A} (hf : f ∈ 𝒜 df) (ha : a ∈ 𝒜 (n • df)) :
    IsAlgLocAway
      (projAwayMapAlg e₀ ha (rfl : f * a = f * a))
      (ProjSecAway.mk e₀ hf n a ha) := by
  have hfa : f * a ∈ 𝒜 ((n + 1) • df) := by
    have h := SetLike.GradedMul.mul_mem hf ha
    rwa [show df + n • df = (n + 1) • df by simp [add_mul, smul_eq_mul]; ring] at h
  have hfn1 : f ^ (n + 1) ∈ 𝒜 (1 • ((n + 1) • df)) := by
    simpa [one_smul] using SetLike.pow_mem_graded (n + 1) hf
  refine ⟨?_, ?_, ?_⟩
  · let u := projAwayMapAlg e₀ ha (rfl : f * a = f * a) (ProjSecAway.mk e₀ hf n a ha)
    let v := ProjSecAway.mk e₀ hfa 1 (f ^ (n + 1)) hfn1
    have huv : u * v = 1 := by
      apply HomogeneousLocalization.val_injective
      change (ProjSecAway.valHom e₀ (f * a) (u * v)) = (ProjSecAway.valHom e₀ (f * a) 1)
      rw [map_mul, map_one]
      change HomogeneousLocalization.val (projAwayMapAlg e₀ ha rfl (ProjSecAway.mk e₀ hf n a ha)) *
          (HomogeneousLocalization.Away.mk 𝒜 hfa 1 (f ^ (n + 1)) hfn1).val = 1
      rw [val_projAwayMapAlg e₀ hf ha rfl n a ha, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
      rw [mul_pow]; ring
    exact ⟨⟨u, v, huv, mul_comm u v ▸ huv⟩, rfl⟩
  · intro b
    obtain ⟨r, c, hc, hb⟩ := b.mk_surjective 𝒜 hfa
    have hb' : b = ProjSecAway.mk e₀ hfa r c hc := hb.symm
    rw [hb']
    have hc' : c ∈ 𝒜 ((r * (n + 1)) • df) := by
      simpa [smul_eq_mul, mul_assoc] using hc
    refine ⟨r, ProjSecAway.mk e₀ hf (r * (n + 1)) c hc', ?_⟩
    apply HomogeneousLocalization.val_injective
    change ProjSecAway.valHom e₀ (f * a)
        (projAwayMapAlg e₀ ha rfl (ProjSecAway.mk e₀ hf n a ha) ^ r * ProjSecAway.mk e₀ hfa r c hc) =
      ProjSecAway.valHom e₀ (f * a) (projAwayMapAlg e₀ ha rfl (ProjSecAway.mk e₀ hf (r * (n + 1)) c hc'))
    rw [map_mul, map_pow]
    change (HomogeneousLocalization.val (projAwayMapAlg e₀ ha rfl (ProjSecAway.mk e₀ hf n a ha))) ^ r *
        (HomogeneousLocalization.Away.mk 𝒜 hfa r c hc).val =
      HomogeneousLocalization.val (projAwayMapAlg e₀ ha rfl (ProjSecAway.mk e₀ hf (r * (n + 1)) c hc'))
    rw [val_projAwayMapAlg e₀ hf ha rfl n a ha, HomogeneousLocalization.Away.val_mk,
      val_projAwayMapAlg e₀ hf ha rfl (r * (n + 1)) c hc',
      Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul]
    have hpow : (f * a) ^ (r * (n + 1)) = ((f * a) ^ n) ^ r * (f * a) ^ r := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow]
    have ha_pow : a ^ (r * (n + 1)) = a ^ r * (a ^ n) ^ r := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [ha_pow, mul_pow, mul_pow, mul_pow]; ring
  · intro x₁ x₂ hx
    obtain ⟨r₁, c₁, hc₁, hx₁⟩ := x₁.mk_surjective 𝒜 hf
    obtain ⟨r₂, c₂, hc₂, hx₂⟩ := x₂.mk_surjective 𝒜 hf
    have hx₁' : x₁ = ProjSecAway.mk e₀ hf r₁ c₁ hc₁ := hx₁.symm
    have hx₂' : x₂ = ProjSecAway.mk e₀ hf r₂ c₂ hc₂ := hx₂.symm
    rw [hx₁', hx₂'] at hx ⊢
    have hval := congrArg HomogeneousLocalization.val hx
    rw [val_projAwayMapAlg e₀ hf ha rfl r₁ c₁ hc₁, val_projAwayMapAlg e₀ hf ha rfl r₂ c₂ hc₂,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hval
    refine ⟨k + r₁ + r₂, ?_⟩
    apply HomogeneousLocalization.val_injective
    change ProjSecAway.valHom e₀ f (ProjSecAway.mk e₀ hf n a ha ^ (k + r₁ + r₂) * ProjSecAway.mk e₀ hf r₁ c₁ hc₁) =
      ProjSecAway.valHom e₀ f (ProjSecAway.mk e₀ hf n a ha ^ (k + r₁ + r₂) * ProjSecAway.mk e₀ hf r₂ c₂ hc₂)
    rw [map_mul, map_mul, map_pow]
    change (HomogeneousLocalization.Away.mk 𝒜 hf n a ha).val ^ (k + r₁ + r₂) *
        (HomogeneousLocalization.Away.mk 𝒜 hf r₁ c₁ hc₁).val =
      (HomogeneousLocalization.Away.mk 𝒜 hf n a ha).val ^ (k + r₁ + r₂) *
        (HomogeneousLocalization.Away.mk 𝒜 hf r₂ c₂ hc₂).val
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨f ^ k, ⟨k, rfl⟩⟩, ?_⟩
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow] at hk ⊢
    rw [mul_pow, mul_pow, mul_pow] at hk
    have ha_split : a ^ (k + r₁ + r₂) = a ^ k * a ^ r₁ * a ^ r₂ := by simp only [pow_add]
    calc
      f ^ k * ((f ^ n) ^ (k + r₁ + r₂) * f ^ r₂ * (a ^ (k + r₁ + r₂) * c₁))
        = (f ^ n) ^ (k + r₁ + r₂) * (f ^ k * a ^ k * (f ^ r₂ * a ^ r₂ * (c₁ * a ^ r₁))) := by
          rw [ha_split]; ring
      _ = (f ^ n) ^ (k + r₁ + r₂) * (f ^ k * a ^ k * (f ^ r₁ * a ^ r₁ * (c₂ * a ^ r₂))) := by
          rw [hk]
      _ = f ^ k * ((f ^ n) ^ (k + r₁ + r₂) * f ^ r₁ * (a ^ (k + r₁ + r₂) * c₂)) := by
          rw [ha_split]; ring

/-- If `IsAlgLocAway f t` and `u : Aˣ`, then `IsAlgLocAway f (u * t)`. -/
lemma isAlgLocAway_unit_mul {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {t : A} (hf : IsAlgLocAway f t) (u : Aˣ) :
    IsAlgLocAway f ((u : A) * t) where
  map_unit := by rw [map_mul]; exact (u.isUnit.map f.toRingHom).mul hf.map_unit
  surj b := by
    obtain ⟨n, a, ha⟩ := hf.surj b
    refine ⟨n, (u : A) ^ n * a, ?_⟩
    rw [map_mul, mul_pow, mul_assoc, ha, map_mul, map_pow]
  exists_of_eq a₁ a₂ h := by
    obtain ⟨n, hn⟩ := hf.exists_of_eq a₁ a₂ h
    refine ⟨n, ?_⟩
    rw [mul_pow, mul_assoc, mul_assoc, hn]

/-- Transport `IsSmoothPrincipal` across a `K`-algebra equivalence. -/
lemma isSmoothPrincipal_of_algEquiv {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) {t : A} (hs : IsSmoothPrincipal K t) :
    IsSmoothPrincipal K (e t) := by
  refine ⟨?_⟩
  rcases hs.isUnit_or_basis with hu | ⟨htReg, d, b, hb0⟩
  · exact Or.inl (hu.map e.toRingHom)
  · right
    refine ⟨?_, d, ?_⟩
    · intro x y hxy
      apply e.symm.injective
      apply htReg
      have h := congrArg e.symm hxy
      simp only [smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply] at h
      exact h
    · let : Algebra A B := e.toAlgHom.toRingHom.toAlgebra
      have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
      have : IsLocalization (Submonoid.powers (1 : A)) B := by
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨_, n, rfl⟩; simp
        · intro b; refine ⟨⟨e.symm b, 1⟩, ?_⟩
          change b * e 1 = e (e.symm b); simp
        · intro a₁ a₂ h; exact ⟨1, by simpa using e.injective h⟩
      have : Algebra.FormallyEtale A B :=
        Algebra.FormallyEtale.of_isLocalization (Rₘ := B) (Submonoid.powers (1 : A))
      let b' : Module.Basis (Fin (d + 1)) B (KaehlerDifferential K B) :=
        (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B)
      refine ⟨b', ?_⟩
      dsimp only [b']
      rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb0,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl

/-- `IsSmoothPrincipal` is preserved by any localization away from an element. -/
lemma isSmoothPrincipal_of_isAlgLocAway {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} {s t : A}
    (hf : IsAlgLocAway f s) (ht : IsSmoothPrincipal K t) :
    IsSmoothPrincipal K (f t) := by
  refine ⟨?_⟩
  rcases ht.isUnit_or_basis with hu | ⟨htReg, d, b, hb0⟩
  · exact Or.inl (hu.map f.toRingHom)
  · right
    refine ⟨?_, d, ?_⟩
    · intro x y hxy
      obtain ⟨n₁, a₁, ha₁⟩ := hf.surj x
      obtain ⟨n₂, a₂, ha₂⟩ := hf.surj y
      have hmul : f (s ^ (n₁ + n₂) * (t * (s ^ n₂ * a₁))) =
          f (s ^ (n₁ + n₂) * (t * (s ^ n₁ * a₂))) := by
        simp only [map_mul, map_pow]
        have h1 : f s ^ n₁ * (f t * x) = f t * f a₁ := by rw [← ha₁]; ring
        have h2 : f s ^ n₂ * (f t * y) = f t * f a₂ := by rw [← ha₂]; ring
        have hxy' : f t * x = f t * y := hxy
        calc
          f s ^ (n₁ + n₂) * (f t * (f s ^ n₂ * f a₁))
            = f s ^ (n₁ + n₂) * (f s ^ n₂ * (f s ^ n₁ * (f t * x))) := by rw [h1]; ring
          _ = f s ^ (n₁ + n₂) * (f s ^ n₁ * (f s ^ n₂ * (f t * y))) := by rw [hxy']; ring
          _ = f s ^ (n₁ + n₂) * (f t * (f s ^ n₁ * f a₂)) := by rw [h2]; ring
      obtain ⟨k, hk⟩ := hf.exists_of_eq _ _ hmul
      have hk' : t * (s ^ (k + (n₁ + n₂) + n₂) * a₁) = t * (s ^ (k + (n₁ + n₂) + n₁) * a₂) := by
        simp only [pow_add] at hk ⊢; linear_combination hk
      have heq := htReg hk'
      have hfeq := congrArg f heq
      simp only [map_mul, map_pow] at hfeq
      have hunit : IsUnit (f s ^ (k + (n₁ + n₂) + n₁ + n₂)) := hf.map_unit.pow _
      apply hunit.mul_left_cancel
      calc
        f s ^ (k + (n₁ + n₂) + n₁ + n₂) * x
          = f s ^ (k + (n₁ + n₂) + n₂) * (f s ^ n₁ * x) := by simp only [pow_add]; ring
        _ = f s ^ (k + (n₁ + n₂) + n₂) * f a₁ := by rw [ha₁]
        _ = f s ^ (k + (n₁ + n₂) + n₁) * f a₂ := hfeq
        _ = f s ^ (k + (n₁ + n₂) + n₁) * (f s ^ n₂ * y) := by rw [← ha₂]
        _ = f s ^ (k + (n₁ + n₂) + n₁ + n₂) * y := by simp only [pow_add]; ring
    · let : Algebra A B := f.toRingHom.toAlgebra
      have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
      have : IsLocalization (Submonoid.powers s) B := hf.toIsLocalization
      have : Algebra.FormallyEtale A B :=
        Algebra.FormallyEtale.of_isLocalization (Rₘ := B) (Submonoid.powers s)
      let b' : Module.Basis (Fin (d + 1)) B (KaehlerDifferential K B) :=
        (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B)
      refine ⟨b', ?_⟩
      dsimp only [b']
      rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb0,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl

/-- Any variable `X j` in `MvPolynomial (Fin (m + 1)) K` is smooth principal! -/
lemma isSmoothPrincipal_mvPoly_X {K : Type u} [Field K] (m : ℕ) (j : Fin (m + 1)) :
    IsSmoothPrincipal K (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) K) := by
  refine ⟨Or.inr ⟨?_, m, ?_⟩⟩
  · exact IsRegular.isSMulRegular (isRegular_iff_ne_zero.mpr (MvPolynomial.X_ne_zero j))
  · refine ⟨(KaehlerDifferential.mvPolynomialBasis K (Fin (m + 1))).reindex (Equiv.swap j 0), ?_⟩
    simp [KaehlerDifferential.mvPolynomialBasis_apply]

/-! ### Coordinate Hyperplane `V(x_k) ⊂ ℙ^{m+1}_K` & `SmoothDivisorData` -/

/-- Projection `K[x_0, ..., x_{m+1}] →ₐ[K] K[y_0, ..., y_m]` killing `x_k` and mapping `x_{k.succAbove j} ↦ y_j`. -/
def hyperplaneQuotAlg (m : ℕ) (k : Fin (m + 2)) :
    MvPolynomial (Fin (m + 2)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  MvPolynomial.aeval fun j : Fin (m + 2) =>
    if h : j = k then 0
    else MvPolynomial.X (if hlt : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩)

lemma hyperplaneQuotAlg_X_self (m : ℕ) (k : Fin (m + 2)) :
    hyperplaneQuotAlg K m k (MvPolynomial.X k) = 0 := by
  simp [hyperplaneQuotAlg]

lemma hyperplaneQuotAlg_X_succAbove (m : ℕ) (k : Fin (m + 2)) (j : Fin (m + 1)) :
    hyperplaneQuotAlg K m k (MvPolynomial.X (k.succAbove j)) = MvPolynomial.X j := by
  have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
  simp only [hyperplaneQuotAlg, MvPolynomial.aeval_X, hne, ↓reduceDIte]
  congr 1; ext
  by_cases h : j.castSucc < k
  · have h1 : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
    have hlt : (k.succAbove j).1 < k.1 := by rw [h1]; exact h
    simp only [hlt, ↓reduceDIte]; exact h1
  · have hle : k ≤ j.castSucc := not_lt.mp h
    have h1 : (k.succAbove j).1 = j.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have hlt : ¬ (k.succAbove j).1 < k.1 := by
      rw [h1]; exact not_lt.mpr (by have : k.1 ≤ j.1 := hle; omega)
    simp only [hlt, ↓reduceDIte]; change (k.succAbove j).1 - 1 = j.1; omega

lemma hyperplaneQuotAlg_isHomogeneous (m : ℕ) (k : Fin (m + 2)) {d : ℕ}
    {p : MvPolynomial (Fin (m + 2)) K} (hp : p.IsHomogeneous d) :
    (hyperplaneQuotAlg K m k p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hC : (hyperplaneQuotAlg K m k (MvPolynomial.C (p.coeff μ))).IsHomogeneous 0 := by
    rw [hyperplaneQuotAlg, MvPolynomial.aeval_C]
    exact MvPolynomial.isHomogeneous_C _ _
  have hprod : (∏ j : Fin (m + 2), hyperplaneQuotAlg K m k (MvPolynomial.X j ^ μ j)).IsHomogeneous
      (∑ j : Fin (m + 2), μ j) := by
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ => ?_
    rw [map_pow]
    by_cases hjk : j = k
    · subst hjk
      rw [hyperplaneQuotAlg_X_self]
      cases hμj : μ j with
      | zero => simp [MvPolynomial.isHomogeneous_one]
      | succ r => simp [zero_pow (Nat.succ_ne_zero r), MvPolynomial.isHomogeneous_zero]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      rw [hyperplaneQuotAlg_X_succAbove]
      simpa using (MvPolynomial.isHomogeneous_X K j').pow (μ (k.succAbove j'))
  have hsum : ∑ j : Fin (m + 2), μ j = d := by
    have hw := hp (MvPolynomial.mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simpa using hw
  rw [hsum] at hprod
  simpa using hC.mul hprod

/-- Graded ring hom `ProjGrad K (m + 1) →+*ᵍ ProjGrad K m` cutting out the hyperplane `V(x_k)`. -/
def hyperplaneQuot (m : ℕ) (k : Fin (m + 2)) : ProjGrad K (m + 1) →+*ᵍ ProjGrad K m where
  __ := (hyperplaneQuotAlg K m k).toRingHom
  map_mem hx := hyperplaneQuotAlg_isHomogeneous K m k hx

lemma hyperplaneQuot_comp_rename (m : ℕ) (k : Fin (m + 2)) (q : MvPolynomial (Fin (m + 1)) K) :
    hyperplaneQuot K m k (MvPolynomial.rename k.succAbove q) = q := by
  change (hyperplaneQuotAlg K m k).comp (MvPolynomial.rename k.succAbove) q = AlgHom.id K _ q
  congr 1
  apply MvPolynomial.algHom_ext; intro j
  simp [hyperplaneQuotAlg_X_succAbove]

lemma hyperplaneQuot_surjective (m : ℕ) (k : Fin (m + 2)) :
    Function.Surjective (hyperplaneQuot K m k) :=
  fun q => ⟨MvPolynomial.rename k.succAbove q, hyperplaneQuot_comp_rename K m k q⟩

lemma rename_succAbove_isHomogeneous (m : ℕ) (k : Fin (m + 2)) {d : ℕ}
    {q : MvPolynomial (Fin (m + 1)) K} (hq : q.IsHomogeneous d) :
    (MvPolynomial.rename k.succAbove q).IsHomogeneous d := by
  rw [q.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  rw [MvPolynomial.rename_monomial]
  apply MvPolynomial.isHomogeneous_monomial
  have hw := hq (MvPolynomial.mem_support_iff.mp hμ)
  change Finsupp.sum (Finsupp.mapDomain k.succAbove μ) (fun _ n => n) = d
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simpa [Finsupp.weight_apply] using hw

lemma hyperplaneQuot_ker_eq_span (m : ℕ) (k : Fin (m + 2)) (p : MvPolynomial (Fin (m + 2)) K) :
    hyperplaneQuot K m k p = 0 ↔ p ∈ Ideal.span ({MvPolynomial.X k} : Set (MvPolynomial (Fin (m + 2)) K)) := by
  constructor
  · intro hp0
    have hdiff : ∀ q : MvPolynomial (Fin (m + 2)) K,
        q - MvPolynomial.rename k.succAbove (hyperplaneQuot K m k q) ∈
          Ideal.span ({MvPolynomial.X k} : Set (MvPolynomial (Fin (m + 2)) K)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        have h1 : hyperplaneQuot K m k (MvPolynomial.C c) = MvPolynomial.C c :=
          (hyperplaneQuotAlg K m k).commutes c
        rw [h1, MvPolynomial.rename_C, sub_self]
        exact Ideal.zero_mem _
      | add u v hu hv =>
        rw [map_add, map_add, show u + v - (MvPolynomial.rename k.succAbove (hyperplaneQuot K m k u) +
            MvPolynomial.rename k.succAbove (hyperplaneQuot K m k v)) =
            (u - MvPolynomial.rename k.succAbove (hyperplaneQuot K m k u)) +
            (v - MvPolynomial.rename k.succAbove (hyperplaneQuot K m k v)) by ring]
        exact Ideal.add_mem _ hu hv
      | mul_X u j hu =>
        rw [map_mul, map_mul]
        by_cases hjk : j = k
        · subst hjk
          change u * MvPolynomial.X j -
            MvPolynomial.rename j.succAbove (hyperplaneQuotAlg K m j u) *
              MvPolynomial.rename j.succAbove (hyperplaneQuotAlg K m j (MvPolynomial.X j)) ∈ _
          rw [hyperplaneQuotAlg_X_self, map_zero, mul_zero, sub_zero]
          exact Ideal.mul_mem_left _ u (Ideal.subset_span (Set.mem_singleton _))
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
          have hX : hyperplaneQuot K m k (MvPolynomial.X (k.succAbove j')) = MvPolynomial.X j' :=
            hyperplaneQuotAlg_X_succAbove K m k j'
          rw [hX, MvPolynomial.rename_X, ← sub_mul]
          exact Ideal.mul_mem_right _ _ hu
    have hp := hdiff p
    rw [hp0, map_zero, sub_zero] at hp
    exact hp
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, rfl⟩ := hmem
    change hyperplaneQuotAlg K m k (MvPolynomial.X k * c) = 0
    rw [map_mul, hyperplaneQuotAlg_X_self, zero_mul]

/-- Closed immersion of the coordinate hyperplane `V(x_k) : ℙ^m_K ⟶ ℙ^{m+1}_K`. -/
def hyperplaneIncl (m : ℕ) (k : Fin (m + 2)) : ProjSpace K m ⟶ ProjSpace K (m + 1) :=
  Proj.map (hyperplaneQuot K m k)
    (irrelevant_le_map_of_graded_surj (hyperplaneQuot K m k) (hyperplaneQuot_surjective K m k))

lemma hyperplaneIncl_comp_sProj (m : ℕ) (k : Fin (m + 2)) :
    hyperplaneIncl K m k ≫ sProjSpace K (m + 1) = sProjSpace K m := by
  refine projMap_comp_sProj (projZeroEquiv K (m + 1)) (projZeroEquiv K m) (hyperplaneQuot K m k) _
    (fun c => (hyperplaneQuotAlg K m k).commutes c) (fun j : Fin (m + 1) => MvPolynomial.X (k.succAbove j))
    (fun j => mem_ProjGrad_X K (m + 1) (k.succAbove j)) ?_
  have heq : (fun j : Fin (m + 1) => Proj.basicOpen (ProjGrad K m)
      (hyperplaneQuot K m k (MvPolynomial.X (k.succAbove j)))) = projOpen K m := by
    funext j; change Proj.basicOpen (ProjGrad K m) (hyperplaneQuotAlg K m k (MvPolynomial.X (k.succAbove j))) = _
    rw [hyperplaneQuotAlg_X_succAbove]; rfl
  rw [heq]
  exact iSup_projOpen_eq_top K m

/-- Simplex product `∏ r, X (α r)` of degree `q + 1`. -/
def simplexProd (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) K :=
  ∏ r : Fin (q + 1), MvPolynomial.X (α r)

lemma simplexProd_mem (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) :
    simplexProd K m α ∈ ProjGrad K m (q + 1) := by
  have h : (∏ r : Fin (q + 1), (MvPolynomial.X (α r) : MvPolynomial (Fin (m + 1)) K)).IsHomogeneous
      (∑ _r : Fin (q + 1), 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun r _ => MvPolynomial.isHomogeneous_X K (α r)
  unfold simplexProd
  simpa using h

lemma projStdCover_inter_eq_basicOpen (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) :
    (projStdCover K m).inter α = projOpenH K m (simplexProd K m α) := by
  induction q with
  | zero =>
    change ⨅ r : Fin 1, projOpen K m (α r) = projOpenH K m (∏ r : Fin 1, MvPolynomial.X (α r))
    simp [projOpen, projOpenH]
  | succ q' ih =>
    have h1 : (projStdCover K m).inter α =
        projOpen K m (α 0) ⊓ (projStdCover K m).inter (fun r : Fin (q' + 1) => α r.succ) := by
      ext x
      change x ∈ opensInter (projOpen K m) α ↔
        x ∈ projOpen K m (α 0) ∧ x ∈ opensInter (projOpen K m) (fun r : Fin (q' + 1) => α r.succ)
      rw [mem_opensInter, mem_opensInter]
      constructor
      · intro hx; exact ⟨hx 0, fun r => hx r.succ⟩
      · rintro ⟨h0, hs⟩ r
        cases r using Fin.cases with
        | zero => exact h0
        | succ r' => exact hs r'
    rw [h1, ih (fun r => α r.succ)]
    change Proj.basicOpen (ProjGrad K m) (MvPolynomial.X (α 0)) ⊓
        Proj.basicOpen (ProjGrad K m) (∏ r : Fin (q' + 1), MvPolynomial.X (α r.succ)) =
      Proj.basicOpen (ProjGrad K m) (∏ r : Fin (q' + 2), MvPolynomial.X (α r))
    rw [← Proj.basicOpen_mul, ← Fin.prod_univ_succ (fun r => (MvPolynomial.X (α r) : MvPolynomial (Fin (m + 1)) K))]

/-- The tail product `∏ r : Fin q, X (α r.succ)` of degree `q`. -/
def simplexTailProd (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) K :=
  ∏ r : Fin q, MvPolynomial.X (α r.succ)

lemma simplexTailProd_mem (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) :
    simplexTailProd K m α ∈ ProjGrad K m q := by
  have h : (∏ r : Fin q, (MvPolynomial.X (α r.succ) : MvPolynomial (Fin (m + 1)) K)).IsHomogeneous
      (∑ _r : Fin q, 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun r _ => MvPolynomial.isHomogeneous_X K (α r.succ)
  unfold simplexTailProd
  simpa using h

lemma simplexProd_eq_head_mul_tail (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) :
    simplexProd K m α = MvPolynomial.X (α 0) * simplexTailProd K m α :=
  Fin.prod_univ_succ _

/-- Helper: `X (α r)` divides `simplexProd K m α` for any `r : Fin (q + 1)`, with homogeneous cofactor
of degree `q`. -/
lemma simplexProd_dvd_X (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) (r : Fin (q + 1)) :
    ∃ c : MvPolynomial (Fin (m + 1)) K, c ∈ ProjGrad K m q ∧
      simplexProd K m α = MvPolynomial.X (α r) * c := by
  refine ⟨∏ s : Fin q, MvPolynomial.X (α (r.succAbove s)), ?_, ?_⟩
  · have h : (∏ s : Fin q, (MvPolynomial.X (α (r.succAbove s)) : MvPolynomial (Fin (m + 1)) K)).IsHomogeneous
        (∑ _s : Fin q, 1) :=
      MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun s _ => MvPolynomial.isHomogeneous_X K _
    simpa using h
  · dsimp only [simplexProd]
    exact (Fin.prod_univ_succAbove (fun s => (MvPolynomial.X (α s) : MvPolynomial (Fin (m + 1)) K)) r)

/-- Helper: `simplexProd K m (α ∘ l.succAbove)` divides `simplexProd K m α`. -/
lemma simplexProd_face_dvd (m : ℕ) {q : ℕ} (α : Fin (q + 2) → Fin (m + 1)) (l : Fin (q + 2)) :
    simplexProd K m α = MvPolynomial.X (α l) * simplexProd K m (α ∘ l.succAbove) :=
  Fin.prod_univ_succAbove (fun s => (MvPolynomial.X (α s) : MvPolynomial (Fin (m + 1)) K)) l

private def hpOpenU (m : ℕ) (k : Fin (m + 2)) (a : Fin (m + 2)) :
    (projOpen K (m + 1) k).toScheme.Opens :=
  (projOpen K (m + 1) k).ι ⁻¹ᵁ projOpen K (m + 1) a

private def hpOpenZ (m : ℕ) (k : Fin (m + 2)) (a : Fin (m + 2)) :
    (ProjSpace K m).Opens :=
  projOpenH K m (hyperplaneQuot K m k (MvPolynomial.X a))

private lemma hpOpenZ_eq (m : ℕ) (k : Fin (m + 2)) (a : Fin (m + 2)) :
    hpOpenZ K m k a = hyperplaneIncl K m k ⁻¹ᵁ projOpen K (m + 1) a :=
  (Proj.map_preimage_basicOpen (hyperplaneQuot K m k) _ (MvPolynomial.X a)).symm

private lemma hpOpenU_aff (m : ℕ) (k : Fin (m + 2)) (a : Fin (m + 2)) :
    IsAffineOpen (hpOpenU K m k a) := by
  apply isAffineOpen_preimage_of_inf
  change IsAffineOpen (Proj.basicOpen (ProjGrad K (m + 1)) (MvPolynomial.X a) ⊓
    Proj.basicOpen (ProjGrad K (m + 1)) (MvPolynomial.X k))
  rw [← Proj.basicOpen_mul]
  exact isAffineOpen_projOpenH K (m + 1) (by omega : 0 < 2)
    ((mem_ProjGrad_X K (m + 1) a).mul (mem_ProjGrad_X K (m + 1) k))

private lemma hpOpenU_cov (m : ℕ) (k : Fin (m + 2)) :
    ⨆ a : Fin (m + 2), hpOpenU K m k a = ⊤ := by
  ext x
  change x ∈ ⨆ a : Fin (m + 2), (projOpen K (m + 1) k).ι ⁻¹ᵁ projOpen K (m + 1) a ↔ True
  simp only [Opens.mem_iSup, Scheme.Hom.mem_preimage, iff_true]
  have hx : (projOpen K (m + 1) k).ι x ∈ ⨆ a : Fin (m + 2), projOpen K (m + 1) a := by
    rw [iSup_projOpen_eq_top]; trivial
  exact Opens.mem_iSup.mp hx

private lemma hpOpenZ_aff (m : ℕ) (k : Fin (m + 2)) (a : Fin (m + 2)) :
    IsAffineOpen (hpOpenZ K m k a) := by
  dsimp only [hpOpenZ]
  by_cases hak : a = k
  · subst hak
    change IsAffineOpen (Proj.basicOpen (ProjGrad K m) (hyperplaneQuotAlg K m a (MvPolynomial.X a)))
    rw [hyperplaneQuotAlg_X_self, Proj.basicOpen_zero]
    exact isAffineOpen_bot _
  · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hak
    change IsAffineOpen (Proj.basicOpen (ProjGrad K m)
      (hyperplaneQuotAlg K m k (MvPolynomial.X (k.succAbove a'))))
    rw [hyperplaneQuotAlg_X_succAbove]
    exact isAffineOpen_projOpen K m a'

private lemma hpOpenZ_cov (m : ℕ) (k : Fin (m + 2)) :
    ⨆ a : Fin (m + 2), hpOpenZ K m k a = ⊤ := by
  rw [eq_top_iff, ← iSup_projOpen_eq_top K m]
  refine iSup_le fun a' => ?_
  refine le_iSup_of_le (k.succAbove a') ?_
  change projOpen K m a' ≤ Proj.basicOpen (ProjGrad K m)
    (hyperplaneQuotAlg K m k (MvPolynomial.X (k.succAbove a')))
  rw [hyperplaneQuotAlg_X_succAbove]
  exact le_rfl

private def hpNum (m : ℕ) (k : Fin (m + 2)) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    MvPolynomial (Fin (m + 2)) K :=
  MvPolynomial.X k * simplexTailProd K (m + 1) α

private lemma hpNum_mem (m : ℕ) (k : Fin (m + 2)) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    hpNum K m k α ∈ ProjGrad K (m + 1) (1 • (q + 1)) := by
  have h := SetLike.GradedMul.mul_mem (mem_ProjGrad_X K (m + 1) k) (simplexTailProd_mem K (m + 1) α)
  rwa [show 1 + q = 1 • (q + 1) by simp [add_comm]] at h

private noncomputable def hpEM (m : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    ProjSecAway (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) ≃ₐ[K]
      Sec (sProjSpace K (m + 1)) ((projStdCover K (m + 1)).inter α) :=
  (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) (Nat.succ_pos q)).trans
    (secEquivOfEq (sProjSpace K (m + 1)) (projStdCover_inter_eq_basicOpen K (m + 1) α).symm)

private noncomputable def hpTAlg (m : ℕ) (k : Fin (m + 2)) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    ProjSecAway (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) :=
  ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) 1 (hpNum K m k α) (hpNum_mem K m k α)

private noncomputable def hpTSec (m : ℕ) (k : Fin (m + 2)) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    Sec (sProjSpace K (m + 1)) ((projStdCover K (m + 1)).inter α) :=
  hpEM K m α (hpTAlg K m k α)

private lemma hpInterU_eq (m : ℕ) (k : Fin (m + 2)) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    opensInter (hpOpenU K m k) α = (projOpen K (m + 1) k).ι ⁻¹ᵁ ((projStdCover K (m + 1)).inter α) := by
  ext x
  change x ∈ opensInter (hpOpenU K m k) α ↔ (projOpen K (m + 1) k).ι x ∈ opensInter (projOpen K (m + 1)) α
  rw [mem_opensInter, mem_opensInter]
  rfl

private lemma hpInterZ_eq (m : ℕ) (k : Fin (m + 2)) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    opensInter (hpOpenZ K m k) α = projOpenH K m (hyperplaneQuot K m k (simplexProd K (m + 1) α)) := by
  induction q with
  | zero =>
    change ⨅ r : Fin 1, hpOpenZ K m k (α r) =
      projOpenH K m (hyperplaneQuot K m k (∏ r : Fin 1, MvPolynomial.X (α r)))
    simp [hpOpenZ, projOpenH]
  | succ q' ih =>
    have h1 : opensInter (hpOpenZ K m k) α =
        hpOpenZ K m k (α 0) ⊓ opensInter (hpOpenZ K m k) (fun r : Fin (q' + 1) => α r.succ) := by
      ext x
      change x ∈ opensInter (hpOpenZ K m k) α ↔
        x ∈ hpOpenZ K m k (α 0) ∧ x ∈ opensInter (hpOpenZ K m k) (fun r : Fin (q' + 1) => α r.succ)
      rw [mem_opensInter, mem_opensInter]
      constructor
      · intro hx; exact ⟨hx 0, fun r => hx r.succ⟩
      · rintro ⟨h0, hs⟩ r
        cases r using Fin.cases with
        | zero => exact h0
        | succ r' => exact hs r'
    rw [h1, ih (fun r => α r.succ)]
    change Proj.basicOpen (ProjGrad K m) (hyperplaneQuot K m k (MvPolynomial.X (α 0))) ⊓
        Proj.basicOpen (ProjGrad K m) (hyperplaneQuot K m k (∏ r : Fin (q' + 1), MvPolynomial.X (α r.succ))) =
      Proj.basicOpen (ProjGrad K m) (hyperplaneQuot K m k (∏ r : Fin (q' + 2), MvPolynomial.X (α r)))
    rw [← Proj.basicOpen_mul, ← map_mul,
      ← Fin.prod_univ_succ (fun r => (MvPolynomial.X (α r) : MvPolynomial (Fin (m + 2)) K))]

private lemma hpInf_eq (m : ℕ) (k : Fin (m + 2)) {q : ℕ} (α : Fin (q + 1) → Fin (m + 2)) :
    ((projStdCover K (m + 1)).inter α) ⊓ projOpen K (m + 1) k =
      projOpenH K (m + 1) (simplexProd K (m + 1) α * hpNum K m k α) := by
  rw [projStdCover_inter_eq_basicOpen]
  change Proj.basicOpen (ProjGrad K (m + 1)) (simplexProd K (m + 1) α) ⊓
      Proj.basicOpen (ProjGrad K (m + 1)) (MvPolynomial.X k) =
    Proj.basicOpen (ProjGrad K (m + 1)) (simplexProd K (m + 1) α * (MvPolynomial.X k * simplexTailProd K (m + 1) α))
  rw [Proj.basicOpen_mul, Proj.basicOpen_mul]
  have hle : Proj.basicOpen (ProjGrad K (m + 1)) (simplexProd K (m + 1) α) ≤
      Proj.basicOpen (ProjGrad K (m + 1)) (simplexTailProd K (m + 1) α) := by
    rw [simplexProd_eq_head_mul_tail, Proj.basicOpen_mul]
    exact inf_le_right
  ext x
  exact ⟨fun ⟨hA, hB⟩ => ⟨hA, hB, hle hA⟩, fun ⟨hA, hB, _⟩ => ⟨hA, hB⟩⟩

private lemma hpLoc (m : ℕ) (k : Fin (m + 2)) {q : ℕ}
    (α : Fin (q + 1) → Fin (m + 2)) :
    IsAlgLocAway
      (secPullback
        (rfl : (projOpen K (m + 1) k).ι ≫ sProjSpace K (m + 1) =
          (projOpen K (m + 1) k).ι ≫ sProjSpace K (m + 1))
        (show opensInter (hpOpenU K m k) α ≤ (projOpen K (m + 1) k).ι ⁻¹ᵁ (projStdCover K (m + 1)).inter α from
          fun x hx => by
            change (projOpen K (m + 1) k).ι x ∈ opensInter (projOpen K (m + 1)) α
            rw [mem_opensInter]
            exact fun r => (mem_opensInter (hpOpenU K m k) α x).mp hx r))
      (hpTSec K m k α) := by
  let sM := sProjSpace K (m + 1)
  let sU := (projOpen K (m + 1) k).ι ≫ sProjSpace K (m + 1)
  have hpa_num : simplexProd K (m + 1) α * hpNum K m k α ∈ ProjGrad K (m + 1) (2 * (q + 1)) := by
    have h := SetLike.GradedMul.mul_mem (simplexProd_mem K (m + 1) α) (hpNum_mem K m k α)
    rwa [show q + 1 + 1 • (q + 1) = 2 * (q + 1) by simp [two_mul]] at h
  let eU : ProjSecAway (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α * hpNum K m k α) ≃ₐ[K]
      Sec sU (opensInter (hpOpenU K m k) α) :=
    ((projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) hpa_num (by omega)).trans
      (secEquivOfEq sM (hpInf_eq K m k α).symm)).trans
      ((openPreimageSecEquiv sM (projOpen K (m + 1) k) ((projStdCover K (m + 1)).inter α)).symm.trans
        (secEquivOfEq sU (hpInterU_eq K m k α).symm))
  refine isAlgLocAway_of_equiv (hpEM K m α) eU ?_
    (isAlgLocAway_projAway_mul (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) (hpNum_mem K m k α))
  intro z
  have hL' : openPreimageSecEquiv sM (projOpen K (m + 1) k) ((projStdCover K (m + 1)).inter α)
      ((secEquivOfEq sU (hpInterU_eq K m k α).symm).symm (eU (projAwayMapAlg (projZeroEquiv K (m + 1))
        (hpNum_mem K m k α) rfl z))) =
      secEquivOfEq sM (hpInf_eq K m k α).symm
        (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) hpa_num (by omega)
          (projAwayMapAlg (projZeroEquiv K (m + 1)) (hpNum_mem K m k α) rfl z)) := by
    dsimp only [eU, AlgEquiv.trans_apply]
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
    rfl
  have hleU : opensInter (hpOpenU K m k) α ≤ (projOpen K (m + 1) k).ι ⁻¹ᵁ (projStdCover K (m + 1)).inter α :=
    fun x hx => by
      change (projOpen K (m + 1) k).ι x ∈ opensInter (projOpen K (m + 1)) α
      rw [mem_opensInter]
      exact fun r => (mem_opensInter (hpOpenU K m k) α x).mp hx r
  have hR : openPreimageSecEquiv sM (projOpen K (m + 1) k) ((projStdCover K (m + 1)).inter α)
      ((secEquivOfEq sU (hpInterU_eq K m k α).symm).symm
        (secPullback (rfl : (projOpen K (m + 1) k).ι ≫ sM = sU) hleU (hpEM K m α z))) =
      secRes sM (inf_le_left : ((projStdCover K (m + 1)).inter α) ⊓ projOpen K (m + 1) k ≤
        (projStdCover K (m + 1)).inter α) (hpEM K m α z) := by
    have hp : (secEquivOfEq sU (hpInterU_eq K m k α).symm).symm
        (secPullback (rfl : (projOpen K (m + 1) k).ι ≫ sM = sU) hleU (hpEM K m α z)) =
        secPullback (rfl : (projOpen K (m + 1) k).ι ≫ sM = sU) le_rfl (hpEM K m α z) := by
      change ((projOpen K (m + 1) k).ι.appLE _ _ _ ≫ (projOpen K (m + 1) k).toScheme.presheaf.map _).hom
          (hpEM K m α z) =
        ((projOpen K (m + 1) k).ι.appLE _ _ le_rfl).hom (hpEM K m α z)
      rw [Scheme.Hom.appLE_map]
    rw [hp]
    exact openPreimageSecEquiv_pullback sM (projOpen K (m + 1) k) ((projStdCover K (m + 1)).inter α) (hpEM K m α z)
  have hmid : secEquivOfEq sM (hpInf_eq K m k α).symm
      (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) hpa_num (by omega)
        (projAwayMapAlg (projZeroEquiv K (m + 1)) (hpNum_mem K m k α) rfl z)) =
      secRes sM (inf_le_left : ((projStdCover K (m + 1)).inter α) ⊓ projOpen K (m + 1) k ≤
        (projStdCover K (m + 1)).inter α) (hpEM K m α z) := by
    have hres := projBasicOpenSecEquiv_res (projZeroEquiv K (m + 1))
      (simplexProd_mem K (m + 1) α) (Nat.succ_pos q) (hpNum_mem K m k α)
      (rfl : simplexProd K (m + 1) α * hpNum K m k α = simplexProd K (m + 1) α * hpNum K m k α)
      (by rw [Proj.basicOpen_mul]; exact inf_le_left) z
    refine (congrArg (secEquivOfEq sM (hpInf_eq K m k α).symm) hres.symm).trans ?_
    exact secEquivOfEq_secRes_eq sM _ _ (projStdCover_inter_eq_basicOpen K (m + 1) α).symm _ _
  exact (AlgEquiv.injective (secEquivOfEq sU (hpInterU_eq K m k α).symm).symm <|
    AlgEquiv.injective (openPreimageSecEquiv sM (projOpen K (m + 1) k) ((projStdCover K (m + 1)).inter α)) <|
      hL'.trans (hmid.trans hR.symm))

private lemma hpQuot (m : ℕ) (k : Fin (m + 2)) {q : ℕ}
    (α : Fin (q + 1) → Fin (m + 2)) :
    IsAlgQuotBy
      (secPullback (hyperplaneIncl_comp_sProj K m k)
        (show opensInter (hpOpenZ K m k) α ≤ hyperplaneIncl K m k ⁻¹ᵁ (projStdCover K (m + 1)).inter α from
          fun x hx => by
            change hyperplaneIncl K m k x ∈ opensInter (projOpen K (m + 1)) α
            rw [mem_opensInter]
            exact fun r => (hpOpenZ_eq K m k (α r)).le ((mem_opensInter (hpOpenZ K m k) α x).mp hx r)))
      (hpTSec K m k α) := by
  let φ := hyperplaneQuot K m k
  let pα := simplexProd K (m + 1) α
  have hφ_mem : φ pα ∈ ProjGrad K m (q + 1) := φ.map_mem (simplexProd_mem K (m + 1) α)
  let eZ : ProjSecAway (projZeroEquiv K m) (φ pα) ≃ₐ[K] Sec (sProjSpace K m) (opensInter (hpOpenZ K m k) α) :=
    (projBasicOpenSecEquiv (projZeroEquiv K m) hφ_mem (Nat.succ_pos q)).trans
      (secEquivOfEq (sProjSpace K m) (hpInterZ_eq K m k α).symm)
  let mapAlg : ProjSecAway (projZeroEquiv K (m + 1)) pα →ₐ[K] ProjSecAway (projZeroEquiv K m) (φ pα) :=
    projAwayMapGraded (projZeroEquiv K (m + 1)) (projZeroEquiv K m) φ
      (fun c => (hyperplaneQuotAlg K m k).commutes c) pα
  refine isAlgQuotBy_of_equiv (g₁ := mapAlg) (hpEM K m α) eZ ?_ ?_
  · intro z
    have hm := projBasicOpenSecEquiv_map (projZeroEquiv K (m + 1)) (projZeroEquiv K m) φ _
      (fun c => (hyperplaneQuotAlg K m k).commutes c) (hyperplaneIncl_comp_sProj K m k)
      (simplexProd_mem K (m + 1) α) (Nat.succ_pos q)
      (Proj.map_preimage_basicOpen φ _ pα).ge z
    dsimp only [eZ, hpEM, mapAlg, AlgEquiv.trans_apply]
    refine (congrArg (secEquivOfEq (sProjSpace K m) (hpInterZ_eq K m k α).symm) hm.symm).trans ?_
    exact secEquivOfEq_secPullback_eq (hyperplaneIncl_comp_sProj K m k) _ _
      (projStdCover_inter_eq_basicOpen K (m + 1) α).symm _ _
  · refine ⟨?_, ?_⟩
    · intro y
      obtain ⟨n, b, hb, hy⟩ := y.mk_surjective (ProjGrad K m) hφ_mem
      have hy' : y = ProjSecAway.mk (projZeroEquiv K m) hφ_mem n b hb := hy.symm
      rw [hy']
      have hb' : MvPolynomial.rename k.succAbove b ∈ ProjGrad K (m + 1) (n • (q + 1)) :=
        rename_succAbove_isHomogeneous K m k hb
      refine ⟨ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) n
          (MvPolynomial.rename k.succAbove b) hb', ?_⟩
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.Away.map φ pα
        (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) n
          (MvPolynomial.rename k.succAbove b) hb')).val =
        (HomogeneousLocalization.Away.mk (ProjGrad K m) hφ_mem n b hb).val
      rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk]
      simp only [φ, hyperplaneQuot_comp_rename]
    · ext z
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton]
      constructor
      · intro hz
        obtain ⟨n, a, ha, hz'⟩ := z.mk_surjective (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α)
        have hz_eq : z = ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) n a ha := hz'.symm
        rw [hz_eq] at hz ⊢
        have hval : (HomogeneousLocalization.Away.map φ pα
            (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) n a ha)).val = 0 := by
          have h0 := congrArg (ProjSecAway.valHom (projZeroEquiv K m) (φ pα)) hz
          rw [map_zero] at h0
          exact h0
        rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk,
          ← Localization.mk_zero (S := Submonoid.powers (φ pα)) 1,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
        obtain ⟨⟨_, r, hr⟩, hrel⟩ := hval
        dsimp only at hr
        simp only [OneMemClass.coe_one, one_mul, mul_zero] at hrel
        have hφ0 : φ (pα ^ (r + 1) * a) = 0 := by
          rw [map_mul, map_pow, pow_succ', mul_assoc, hr, hrel, mul_zero]
        have hdvd : MvPolynomial.X k ∣ pα ^ (r + 1) * a := by
          rw [← Ideal.mem_span_singleton]
          exact (hyperplaneQuot_ker_eq_span K m k _).mp hφ0
        obtain ⟨c, hc⟩ := hdvd
        let degC : ℕ := (r + 1 + n) * (q + 1) - 1
        let cH : MvPolynomial (Fin (m + 2)) K := MvPolynomial.homogeneousComponent degC c
        have hcH_mem : cH ∈ ProjGrad K (m + 1) degC :=
          MvPolynomial.homogeneousComponent_isHomogeneous degC c
        have hprod_hom : (pα ^ (r + 1) * a).IsHomogeneous ((r + 1 + n) * (q + 1)) := by
          have h1 := (simplexProd_mem K (m + 1) α).pow (r + 1)
          have h2 := h1.mul ha
          rwa [show (q + 1) * (r + 1) + n • (q + 1) = (r + 1 + n) * (q + 1) by simp [smul_eq_mul]; ring] at h2
        have hc_eq : pα ^ (r + 1) * a = MvPolynomial.X k * cH := by
          have hwd : ∀ μ : Fin (m + 2) →₀ ℕ,
              Finsupp.degree μ = Finsupp.weight (1 : Fin (m + 2) → ℕ) μ := fun μ => by
            rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
            exact Finset.sum_congr rfl fun _ _ => by simp
          have hself : MvPolynomial.homogeneousComponent ((r + 1 + n) * (q + 1)) (pα ^ (r + 1) * a) =
              pα ^ (r + 1) * a := by
            ext μ
            rw [MvPolynomial.coeff_homogeneousComponent]
            split_ifs with hw
            · rfl
            · by_contra hne
              exact hw ((hwd μ).trans (hprod_hom (Ne.symm hne)))
          have hcomp := congrArg (MvPolynomial.homogeneousComponent ((r + 1 + n) * (q + 1))) hc
          rw [hself] at hcomp
          have hdeg_succ : (r + 1 + n) * (q + 1) = degC + 1 := by
            dsimp only [degC]; have : 1 ≤ (r + 1 + n) * (q + 1) := Nat.mul_pos (by omega) (by omega); omega
          rw [hcomp]
          ext μ
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_X_mul']
          by_cases hk : k ∈ μ.support
          · have hdeg_iff : Finsupp.degree μ = (r + 1 + n) * (q + 1) ↔
                Finsupp.degree (μ - Finsupp.single k 1) = degC := by
              have hle : Finsupp.single k 1 ≤ μ :=
                Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk))
              have hadd : (μ - Finsupp.single k 1) + Finsupp.single k 1 = μ :=
                tsub_add_cancel_of_le hle
              have hw := congrArg Finsupp.degree hadd
              rw [map_add, Finsupp.degree_single] at hw
              rw [← hw, hdeg_succ]; omega
            simp only [hk, ↓reduceIte, MvPolynomial.coeff_X_mul']
            dsimp only [cH]
            rw [MvPolynomial.coeff_homogeneousComponent]
            exact if_congr hdeg_iff rfl rfl
          · simp only [hk, ↓reduceIte, MvPolynomial.coeff_X_mul', ite_self]
        have hnum_mem : MvPolynomial.X (α 0) * cH ∈ ProjGrad K (m + 1) ((r + 1 + n) • (q + 1)) := by
          have h := (mem_ProjGrad_X K (m + 1) (α 0)).mul hcH_mem
          have hdeg_succ : 1 + degC = (r + 1 + n) • (q + 1) := by
            dsimp only [degC]; simp only [smul_eq_mul]
            have : 1 ≤ (r + 1 + n) * (q + 1) := Nat.mul_pos (by omega) (by omega); omega
          rwa [hdeg_succ] at h
        refine ⟨ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α)
            (r + 1 + n) (MvPolynomial.X (α 0) * cH) hnum_mem, ?_⟩
        apply HomogeneousLocalization.val_injective
        change ProjSecAway.valHom (projZeroEquiv K (m + 1)) pα
            (ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) n a ha) =
          ProjSecAway.valHom (projZeroEquiv K (m + 1)) pα
            (hpTAlg K m k α * ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α)
              (r + 1 + n) (MvPolynomial.X (α 0) * cH) hnum_mem)
        rw [map_mul]
        change (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) n a ha).val =
          (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
              (hpNum K m k α) (hpNum_mem K m k α)).val *
          (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α)
              (r + 1 + n) (MvPolynomial.X (α 0) * cH) hnum_mem).val
        rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
          HomogeneousLocalization.Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
        have hpa_split : pα = MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α :=
          simplexProd_eq_head_mul_tail K (m + 1) α
        calc
          pα * pα ^ (r + 1 + n) * a
            = pα * pα ^ n * (pα ^ (r + 1) * a) := by rw [pow_add]; ring
          _ = (MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α) * pα ^ n * (MvPolynomial.X k * cH) := by
              rw [hc_eq, ← hpa_split]
          _ = pα ^ n * (hpNum K m k α * (MvPolynomial.X (α 0) * cH)) := by dsimp only [hpNum]; ring
      · rintro ⟨w, rfl⟩
        rw [map_mul]
        have ht0 : mapAlg (hpTAlg K m k α) = 0 := by
          apply HomogeneousLocalization.val_injective
          change ProjSecAway.valHom (projZeroEquiv K m) (φ pα) (mapAlg (hpTAlg K m k α)) =
            ProjSecAway.valHom (projZeroEquiv K m) (φ pα) 0
          rw [map_zero]
          change (HomogeneousLocalization.Away.map φ pα
            (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
              (hpNum K m k α) (hpNum_mem K m k α))).val = 0
          rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
          have hnum0 : φ (hpNum K m k α) = 0 := by
            change hyperplaneQuotAlg K m k (MvPolynomial.X k * simplexTailProd K (m + 1) α) = 0
            rw [map_mul, hyperplaneQuotAlg_X_self, zero_mul]
          rw [hnum0, Localization.mk_zero]
        rw [ht0, zero_mul]

private lemma hpSmooth_of_ne (m : ℕ) (k : Fin (m + 2)) {q : ℕ}
    (α : Fin (q + 1) → Fin (m + 2)) (hne : α 0 ≠ k)
    {b : MvPolynomial (Fin (m + 2)) K} (hb : MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α = b)
    (hbm : b ∈ ProjGrad K (m + 1) (q + 1)) :
    IsSmoothPrincipal K
      (ProjSecAway.mk (projZeroEquiv K (m + 1)) hbm 1 (hpNum K m k α) (hpNum_mem K m k α)) := by
  subst hb
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hne.symm
  have hX0_t : (projAwayEquivPoly K (m + 1) (α 0)).symm (MvPolynomial.X j₀) =
      ProjSecAway.mk (projZeroEquiv K (m + 1)) (mem_ProjGrad_X K (m + 1) (α 0)) 1
        (MvPolynomial.X k) (by simpa using mem_ProjGrad_X K (m + 1) k) := by
    apply (projAwayEquivPoly K (m + 1) (α 0)).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk, ← hj₀, dehomogPoly_X_succAbove]
  have hs0 : IsSmoothPrincipal K
      (ProjSecAway.mk (projZeroEquiv K (m + 1)) (mem_ProjGrad_X K (m + 1) (α 0)) 1
        (MvPolynomial.X k) (by simpa using mem_ProjGrad_X K (m + 1) k)) := by
    rw [← hX0_t]
    exact isSmoothPrincipal_of_algEquiv (projAwayEquivPoly K (m + 1) (α 0)).symm
      (isSmoothPrincipal_mvPoly_X m j₀)
  have htail_mem : simplexTailProd K (m + 1) α ∈ ProjGrad K (m + 1) (q • 1) := by
    simpa [smul_eq_mul, mul_one] using simplexTailProd_mem K (m + 1) α
  have hloc_step := isAlgLocAway_projAway_mul (projZeroEquiv K (m + 1))
    (mem_ProjGrad_X K (m + 1) (α 0)) htail_mem
  have hpush := isSmoothPrincipal_of_isAlgLocAway hloc_step hs0
  have heq_t : projAwayMapAlg (projZeroEquiv K (m + 1)) htail_mem rfl
      (ProjSecAway.mk (projZeroEquiv K (m + 1)) (mem_ProjGrad_X K (m + 1) (α 0)) 1
        (MvPolynomial.X k) (by simpa using mem_ProjGrad_X K (m + 1) k)) =
      ProjSecAway.mk (projZeroEquiv K (m + 1)) hbm 1 (hpNum K m k α) (hpNum_mem K m k α) := by
    apply HomogeneousLocalization.val_injective
    have h1 := val_projAwayMapAlg (projZeroEquiv K (m + 1)) (mem_ProjGrad_X K (m + 1) (α 0)) htail_mem rfl 1
      (MvPolynomial.X k) (by simpa using mem_ProjGrad_X K (m + 1) k)
    have h2 : (ProjSecAway.mk (projZeroEquiv K (m + 1)) hbm 1 (hpNum K m k α) (hpNum_mem K m k α)).val =
        Localization.mk (hpNum K m k α)
          ⟨(MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
      dsimp only [ProjSecAway.mk]
      exact HomogeneousLocalization.Away.val_mk _ _ _ _ _
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, hpNum]
  rwa [heq_t] at hpush

private lemma hpSmooth (m : ℕ) (k : Fin (m + 2)) {q : ℕ}
    (α : Fin (q + 1) → Fin (m + 2)) :
    IsSmoothPrincipal K (hpTSec K m k α) := by
  apply isSmoothPrincipal_of_algEquiv (hpEM K m α)
  by_cases hk : ∃ r : Fin (q + 1), α r = k
  · obtain ⟨r, hr⟩ := hk
    obtain ⟨c, hc_mem, hc_eq⟩ := simplexProd_dvd_X K (m + 1) α r
    rw [hr] at hc_eq
    have hinv_mem : MvPolynomial.X (α 0) * c ∈ ProjGrad K (m + 1) (1 • (q + 1)) := by
      have h := (mem_ProjGrad_X K (m + 1) (α 0)).mul hc_mem
      rwa [show 1 + q = 1 • (q + 1) by simp [add_comm]] at h
    let invAlg : ProjSecAway (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) :=
      ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) 1
        (MvPolynomial.X (α 0) * c) hinv_mem
    have hmul1 : hpTAlg K m k α * invAlg = 1 := by
      apply HomogeneousLocalization.val_injective
      change ProjSecAway.valHom (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) (hpTAlg K m k α * invAlg) =
        ProjSecAway.valHom (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) 1
      rw [map_mul, map_one]
      change (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
          (hpNum K m k α) (hpNum_mem K m k α)).val *
        (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
          (MvPolynomial.X (α 0) * c) hinv_mem).val = 1
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
      have hpa_split : simplexProd K (m + 1) α = MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α :=
        simplexProd_eq_head_mul_tail K (m + 1) α
      dsimp only [hpNum]
      calc
        MvPolynomial.X k * simplexTailProd K (m + 1) α * (MvPolynomial.X (α 0) * c)
          = (MvPolynomial.X k * c) * (MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α) := by ring
        _ = simplexProd K (m + 1) α * simplexProd K (m + 1) α := by rw [← hc_eq, ← hpa_split]
    exact ⟨Or.inl ⟨⟨hpTAlg K m k α, invAlg, hmul1, mul_comm (hpTAlg K m k α) invAlg ▸ hmul1⟩, rfl⟩⟩
  · push Not at hk
    exact hpSmooth_of_ne K m k α (hk 0) (simplexProd_eq_head_mul_tail K (m + 1) α).symm
      (simplexProd_mem K (m + 1) α)

private lemma hpFace (m : ℕ) (k : Fin (m + 2)) {q : ℕ}
    (α : Fin (q + 2) → Fin (m + 2)) (l : Fin (q + 2)) :
    ∃ u : (Sec (sProjSpace K (m + 1)) ((projStdCover K (m + 1)).inter α))ˣ,
      secRes (sProjSpace K (m + 1)) (opensInter_le_face (projStdCover K (m + 1)).open_ α l)
          (hpTSec K m k (α ∘ l.succAbove)) =
        (u : Sec (sProjSpace K (m + 1)) ((projStdCover K (m + 1)).inter α)) * hpTSec K m k α := by
  let β : Fin (q + 1) → Fin (m + 2) := α ∘ l.succAbove
  have hface_eq : simplexProd K (m + 1) α = simplexProd K (m + 1) β * MvPolynomial.X (α l) :=
    (simplexProd_face_dvd K (m + 1) α l).trans (mul_comm _ _)
  obtain ⟨c0, hc0_mem, hc0_eq⟩ := simplexProd_dvd_X K (m + 1) α (l.succAbove 0)
  obtain ⟨c1, hc1_mem, hc1_eq⟩ := simplexProd_dvd_X K (m + 1) α 0
  have hu_mem : MvPolynomial.X (α 0) * c0 ∈ ProjGrad K (m + 1) (1 • (q + 2)) := by
    have h := (mem_ProjGrad_X K (m + 1) (α 0)).mul hc0_mem
    rwa [show 1 + (q + 1) = 1 • (q + 2) by simp; omega] at h
  have hv_mem : MvPolynomial.X (β 0) * c1 ∈ ProjGrad K (m + 1) (1 • (q + 2)) := by
    have h := (mem_ProjGrad_X K (m + 1) (β 0)).mul hc1_mem
    rwa [show 1 + (q + 1) = 1 • (q + 2) by simp; omega] at h
  let uAlg : ProjSecAway (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) :=
    ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) 1
      (MvPolynomial.X (α 0) * c0) hu_mem
  let vAlg : ProjSecAway (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) :=
    ProjSecAway.mk (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α) 1
      (MvPolynomial.X (β 0) * c1) hv_mem
  have huv : uAlg * vAlg = 1 := by
    apply HomogeneousLocalization.val_injective
    change ProjSecAway.valHom (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) (uAlg * vAlg) =
      ProjSecAway.valHom (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) 1
    rw [map_mul, map_one]
    change (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
        (MvPolynomial.X (α 0) * c0) hu_mem).val *
      (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
        (MvPolynomial.X (β 0) * c1) hv_mem).val = 1
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
    change MvPolynomial.X (α 0) * c0 * (MvPolynomial.X (α (l.succAbove 0)) * c1) =
      simplexProd K (m + 1) α * simplexProd K (m + 1) α
    calc
      MvPolynomial.X (α 0) * c0 * (MvPolynomial.X (α (l.succAbove 0)) * c1)
        = (MvPolynomial.X (α 0) * c1) * (MvPolynomial.X (α (l.succAbove 0)) * c0) := by ring
      _ = simplexProd K (m + 1) α * simplexProd K (m + 1) α := by rw [← hc1_eq, ← hc0_eq]
  let uUnit : (ProjSecAway (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α))ˣ :=
    ⟨uAlg, vAlg, huv, mul_comm uAlg vAlg ▸ huv⟩
  have halg_eq : projAwayMapAlg (projZeroEquiv K (m + 1)) (mem_ProjGrad_X K (m + 1) (α l)) hface_eq
      (hpTAlg K m k β) = uAlg * hpTAlg K m k α := by
    apply HomogeneousLocalization.val_injective
    have h1 := val_projAwayMapAlg (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) β)
      (mem_ProjGrad_X K (m + 1) (α l)) hface_eq 1 (hpNum K m k β) (hpNum_mem K m k β)
    have h2 : (uAlg * hpTAlg K m k α).val =
        Localization.mk (MvPolynomial.X (α 0) * c0 * hpNum K m k α)
          (⟨simplexProd K (m + 1) α ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ *
           ⟨simplexProd K (m + 1) α ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩) := by
      change ProjSecAway.valHom (projZeroEquiv K (m + 1)) (simplexProd K (m + 1) α) (uAlg * hpTAlg K m k α) = _
      rw [map_mul]
      change (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
          (MvPolynomial.X (α 0) * c0) hu_mem).val *
        (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) α) 1
          (hpNum K m k α) (hpNum_mem K m k α)).val = _
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
    have hpa_split : simplexProd K (m + 1) α = MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α :=
      simplexProd_eq_head_mul_tail K (m + 1) α
    have hpb_split : simplexProd K (m + 1) β = MvPolynomial.X (α (l.succAbove 0)) * simplexTailProd K (m + 1) β :=
      simplexProd_eq_head_mul_tail K (m + 1) β
    dsimp only [hpNum]
    change simplexProd K (m + 1) α * simplexProd K (m + 1) α *
        (MvPolynomial.X k * simplexTailProd K (m + 1) β * MvPolynomial.X (α l)) =
      simplexProd K (m + 1) α * (MvPolynomial.X (α 0) * c0 * (MvPolynomial.X k * simplexTailProd K (m + 1) α))
    calc
      simplexProd K (m + 1) α * simplexProd K (m + 1) α *
          (MvPolynomial.X k * simplexTailProd K (m + 1) β * MvPolynomial.X (α l))
        = (MvPolynomial.X (α (l.succAbove 0)) * c0) * (MvPolynomial.X (α 0) * simplexTailProd K (m + 1) α) *
            (MvPolynomial.X k * simplexTailProd K (m + 1) β * MvPolynomial.X (α l)) := by rw [← hc0_eq, ← hpa_split]
      _ = (MvPolynomial.X (α (l.succAbove 0)) * simplexTailProd K (m + 1) β * MvPolynomial.X (α l)) *
            (MvPolynomial.X (α 0) * c0 * (MvPolynomial.X k * simplexTailProd K (m + 1) α)) := by ring
      _ = simplexProd K (m + 1) α * (MvPolynomial.X (α 0) * c0 * (MvPolynomial.X k * simplexTailProd K (m + 1) α)) := by
            rw [← hpb_split, ← hface_eq]
  refine ⟨Units.map (hpEM K m α).toRingHom.toMonoidHom uUnit, ?_⟩
  change secRes (sProjSpace K (m + 1)) (opensInter_le_face (projStdCover K (m + 1)).open_ α l)
      (hpEM K m β (hpTAlg K m k β)) =
    hpEM K m α uAlg * hpEM K m α (hpTAlg K m k α)
  rw [← map_mul, ← halg_eq]
  have hle_face : projOpenH K (m + 1) (simplexProd K (m + 1) α) ≤ projOpenH K (m + 1) (simplexProd K (m + 1) β) := by
    dsimp only [projOpenH]; rw [hface_eq, Proj.basicOpen_mul]; exact inf_le_left
  have hres := projBasicOpenSecEquiv_res (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) β)
    (Nat.succ_pos q) (mem_ProjGrad_X K (m + 1) (α l)) hface_eq hle_face (hpTAlg K m k β)
  have hres' : hpEM K m α (projAwayMapAlg (projZeroEquiv K (m + 1)) (mem_ProjGrad_X K (m + 1) (α l))
      hface_eq (hpTAlg K m k β)) =
      secEquivOfEq (sProjSpace K (m + 1)) (projStdCover_inter_eq_basicOpen K (m + 1) α).symm
        (secRes (sProjSpace K (m + 1)) hle_face
          (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) β) (Nat.succ_pos q)
            (hpTAlg K m k β))) := by
    dsimp only [hpEM, AlgEquiv.trans_apply]
    exact congrArg (secEquivOfEq (sProjSpace K (m + 1)) (projStdCover_inter_eq_basicOpen K (m + 1) α).symm) hres.symm
  rw [hres']
  exact (secEquivOfEq_secRes_eq (sProjSpace K (m + 1)) _ _
    (projStdCover_inter_eq_basicOpen K (m + 1) β).symm _ _).symm

/-- **Smooth Divisor Data for any coordinate hyperplane `V(x_k) ⊂ ℙ^{m+1}_K`**! -/
def hyperplaneDivisorData (m : ℕ) (k : Fin (m + 2)) :
    SmoothDivisorData (K := K)
      (hj := (rfl : (projOpen K (m + 1) k).ι ≫ sProjSpace K (m + 1) =
        (projOpen K (m + 1) k).ι ≫ sProjSpace K (m + 1)))
      (hi := hyperplaneIncl_comp_sProj K m k) where
  covM := projStdCover K (m + 1)
  openU := hpOpenU K m k
  isAffineU := hpOpenU_aff K m k
  coversU := hpOpenU_cov K m k
  hUle := fun _ => le_rfl
  openZ := hpOpenZ K m k
  isAffineZ := hpOpenZ_aff K m k
  coversZ := hpOpenZ_cov K m k
  hZle := fun a => (hpOpenZ_eq K m k a).le
  t := fun α => hpTSec K m k α
  hLoc := fun α => hpLoc K m k α
  hQuot := fun α => hpQuot K m k α
  hSmooth := fun α => hpSmooth K m k α
  hFace := fun α l => hpFace K m k α l

/-! ### Canonical Constant Map `K →ₗ[K] H^0(X)` & Cohomology `H^*(ℙ^m_K)` -/

/-- Canonical constant class map `K →ₗ[K] H_dR sX hX 0` on any separated `K`-scheme `X`,
defined as pullback from `Spec K`! Strictly natural under EVERY `K`-morphism `f : X ⟶ Y`! -/
def H_dR_zero_const {K : Type u} [Field K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) :
    K →ₗ[K] H_dR sX hX 0 :=
  let hS : Nonempty (FinAffineCover (Spec (CommRingCat.of K))) := ⟨FinAffineCover.ofAffine _⟩
  (H_dR_pullback (Category.comp_id sX) hX hS 0).comp
    ((H_dR_of_isAffine (𝟙 (Spec (CommRingCat.of K))) hS 0).toLinearMap.comp
      (deRhamH0Const (K := K)))

/-- `H_dR_zero_const` is strictly natural under EVERY `K`-morphism `f : X ⟶ Y`! -/
lemma H_dR_zero_const_natural {K : Type u} [Field K] {X Y : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (c : K) :
    H_dR_pullback hf hX hY 0 (H_dR_zero_const sY hY c) = H_dR_zero_const sX hX c := by
  let hS : Nonempty (FinAffineCover (Spec (CommRingCat.of K))) := ⟨FinAffineCover.ofAffine _⟩
  dsimp only [H_dR_zero_const, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp hf (Category.comp_id sY) hX hY hS 0]
  have aux : ∀ (g : X ⟶ Spec (CommRingCat.of K)) (hg : g = sX) (hs : g ≫ 𝟙 _ = sX),
      H_dR_pullback hs hX hS 0 = H_dR_pullback (Category.comp_id sX) hX hS 0 := by
    intro g hg hs; subst hg; rfl
  rw [aux (f ≫ sY) hf _]

/-- If `H_dR_zero_const sX hX` is surjective, EVERY `K`-endomorphism of `X` acts as `id` on `H^0(X)`! -/
lemma H_dR_pullback_zero_eq_id_of_const_surj {K : Type u} [Field K] {X : Scheme.{u}}
    [X.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)}
    (hX : Nonempty (FinAffineCover X))
    (hsurj : Function.Surjective (H_dR_zero_const sX hX))
    {f : X ⟶ X} (hf : f ≫ sX = sX) :
    H_dR_pullback hf hX hX 0 = LinearMap.id := by
  apply LinearMap.ext; intro x
  obtain ⟨c, rfl⟩ := hsurj x
  exact H_dR_zero_const_natural hf hX hX c

section CharZeroProjSpace

variable [CharZero K]

/-- On any coordinate open `D_+(x_k) ⊂ ℙ^m_K`, `H^{n+1}(D_+(x_k)) = 0`! -/
theorem H_dR_projOpen_succ_subsingleton (m : ℕ) (k : Fin (m + 1)) (n : ℕ)
    (hU : Nonempty (FinAffineCover (projOpen K m k).toScheme)) :
    Subsingleton (H_dR ((projOpen K m k).ι ≫ sProjSpace K m) hU (Int.ofNat (n + 1))) := by
  have : IsAffine (projOpen K m k).toScheme := isAffineOpen_projOpen K m k
  let eAlg : Sec ((projOpen K m k).ι ≫ sProjSpace K m) ⊤ ≃ₐ[K] MvPolynomial (Fin m) K :=
    (secTopOpenEquiv (sProjSpace K m) (projOpen K m k)).trans
      ((projBasicOpenSecEquiv (projZeroEquiv K m) (mem_ProjGrad_X K m k) Nat.zero_lt_one).symm.trans
        (projAwayEquivPoly K m k))
  let eH : H_dR ((projOpen K m k).ι ≫ sProjSpace K m) hU (Int.ofNat (n + 1)) ≃ₗ[K]
      (deRhamComplex K (MvPolynomial (Fin m) K)).H (Int.ofNat (n + 1)) :=
    (H_dR_of_isAffine ((projOpen K m k).ι ≫ sProjSpace K m) hU (Int.ofNat (n + 1))).symm.trans
      (deRhamComplexEquiv eAlg (Int.ofNat (n + 1)))
  have := deRham_mvPolynomial_H_succ_subsingleton (K := K) m n
  exact eH.injective.subsingleton

/-- On any affine `K`-scheme `X`, `H_dR_zero_const sX hX c = H_dR_of_isAffine sX hX 0 (deRhamH0Const c)`. -/
lemma H_dR_zero_const_eq_of_isAffine {K : Type u} [Field K] {X : Scheme.{u}} [IsAffine X]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (c : K) :
    H_dR_zero_const sX hX c = H_dR_of_isAffine sX hX 0 (deRhamH0Const c) := by
  unfold H_dR_zero_const
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [H_dR_of_isAffine_natural]
  exact congrArg (H_dR_of_isAffine sX hX 0)
    (deRhamComplexMap_deRhamH0Const (secPullback (Category.comp_id sX) (le_preimage_top sX ⊤)) c)

/-- If `X` is affine with `Sec sX ⊤ ≃ₐ[K] K[x_0, ..., x_{m-1}]`, then `H_dR_zero_const sX hX` is bijective! -/
lemma H_dR_zero_const_bijective_of_equiv_mvPoly {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [IsAffine X] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (m : ℕ)
    (eAlg : Sec sX ⊤ ≃ₐ[K] MvPolynomial (Fin m) K) :
    Function.Bijective (H_dR_zero_const sX hX) := by
  have hEq : (H_dR_zero_const sX hX : K → H_dR sX hX 0) =
      (H_dR_of_isAffine sX hX 0) ∘ (deRhamComplexEquiv eAlg.symm 0) ∘
        (deRhamH0Const (K := K) (A := MvPolynomial (Fin m) K)) := by
    funext c
    exact (H_dR_zero_const_eq_of_isAffine sX hX c).trans
      (congrArg (H_dR_of_isAffine sX hX 0)
        (deRhamComplexMap_deRhamH0Const eAlg.symm.toAlgHom c).symm)
  rw [hEq]
  exact (H_dR_of_isAffine sX hX 0).bijective.comp
    ((deRhamComplexEquiv eAlg.symm 0).bijective.comp
      (deRham_mvPolynomial_H0_bijective (K := K) m))

/-- On any coordinate open `D_+(x_k) ⊂ ℙ^m_K`, `H_dR_zero_const` is bijective (`H^0(D_+(x_k)) ≃ K`)! -/
theorem H_dR_projOpen_zero_const_bijective (m : ℕ) (k : Fin (m + 1))
    (hU : Nonempty (FinAffineCover (projOpen K m k).toScheme)) :
    Function.Bijective (H_dR_zero_const ((projOpen K m k).ι ≫ sProjSpace K m) hU) := by
  have : IsAffine (projOpen K m k).toScheme := isAffineOpen_projOpen K m k
  exact H_dR_zero_const_bijective_of_equiv_mvPoly _ hU m
    ((secTopOpenEquiv (sProjSpace K m) (projOpen K m k)).trans
      ((projBasicOpenSecEquiv (projZeroEquiv K m) (mem_ProjGrad_X K m k) Nat.zero_lt_one).symm.trans
        (projAwayEquivPoly K m k)))

/-- Pullback along any isomorphism of separated `K`-schemes is bijective on `H_dR`! -/
lemma H_dR_pullback_bijective_of_isIso {K : Type u} [Field K] {X Y : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} [IsIso f] (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    Function.Bijective (H_dR_pullback hf hX hY n) := by
  have hinv : inv f ≫ sX = sY := by rw [← hf, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv hY hX n) fun x => ?_,
    Function.RightInverse.surjective (g := H_dR_pullback hinv hY hX n) fun y => ?_⟩
  · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp hinv hf hY hX hY n]
    have h := H_dR_pullback_id sY hY n
    have aux : ∀ (g : Y ⟶ Y) (hg : g = 𝟙 _) (hs : g ≫ sY = sY),
        H_dR_pullback hs hY hY n x = x := by
      intro g hg hs; subst hg; exact LinearMap.congr_fun h x
    exact aux (inv f ≫ f) (IsIso.inv_hom_id f) _
  · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp hf hinv hX hY hX n]
    have h := H_dR_pullback_id sX hX n
    have aux : ∀ (g : X ⟶ X) (hg : g = 𝟙 _) (hs : g ≫ sX = sX),
        H_dR_pullback hs hX hX n y = y := by
      intro g hg hs; subst hg; exact LinearMap.congr_fun h y
    exact aux (f ≫ inv f) (IsIso.hom_inv_id f) _

/-- If `f* : H^0(Y) → H^0(X)` is bijective and `H_dR_zero_const` on `X` is bijective,
then `H_dR_zero_const` on `Y` is bijective! -/
lemma H_dR_zero_const_bijective_of_pullback_bijective {K : Type u} [Field K] {X Y : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hpb : Function.Bijective (H_dR_pullback hf hX hY 0))
    (hcb : Function.Bijective (H_dR_zero_const sX hX)) :
    Function.Bijective (H_dR_zero_const sY hY) := by
  have hcomp : (H_dR_pullback hf hX hY 0).comp (H_dR_zero_const sY hY) = H_dR_zero_const sX hX :=
    LinearMap.ext fun c => H_dR_zero_const_natural hf hX hY c
  rw [← hcomp] at hcb
  exact ⟨fun a b hab => hcb.1 (by simp only [LinearMap.comp_apply, hab]), fun x => by
    obtain ⟨c, hc⟩ := hcb.2 (H_dR_pullback hf hX hY 0 x)
    exact ⟨c, hpb.1 hc⟩⟩

omit [CharZero K] in
/-- On `ℙ⁰_K`, the open immersion `D_+(x_0) ↪ ℙ⁰_K` is an isomorphism, so pullback on `H^n`
is bijective for every `n : ℤ`! -/
private lemma H_dR_ProjSpace_zero_pullback_bijective
    (hU : Nonempty (FinAffineCover (projOpen K 0 0).toScheme)) (n : ℤ) :
    Function.Bijective
      (H_dR_pullback (f := (projOpen K 0 0).ι)
        (rfl : (projOpen K 0 0).ι ≫ sProjSpace K 0 = (projOpen K 0 0).ι ≫ sProjSpace K 0)
        hU (hProjSpace K 0) n) := by
  have htop : projOpen K 0 0 = ⊤ := by
    rw [← iSup_projOpen_eq_top K 0]
    exact le_antisymm (le_iSup (projOpen K 0) 0) (iSup_le fun i => by rw [Fin.eq_zero i])
  have : IsIso (projOpen K 0 0).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ ((Scheme.Opens.opensRange_ι _).trans htop)
  exact H_dR_pullback_bijective_of_isIso (f := (projOpen K 0 0).ι)
    (rfl : (projOpen K 0 0).ι ≫ sProjSpace K 0 = (projOpen K 0 0).ι ≫ sProjSpace K 0)
    hU (hProjSpace K 0) n

omit [CharZero K] in
private lemma projOpen0Cover : Nonempty (FinAffineCover (projOpen K 0 0).toScheme) :=
  letI : IsAffine (projOpen K 0 0).toScheme := isAffineOpen_projOpen K 0 0
  ⟨FinAffineCover.ofAffine _⟩

/-- **Degree-0 cohomology of `ℙ^m_K`:** `H_dR_zero_const : K →ₗ[K] H^0(ℙ^m_K)` is bijective! -/
theorem H_dR_ProjSpace_zero_const_bijective (m : ℕ) :
    Function.Bijective (H_dR_zero_const (sProjSpace K m) (hProjSpace K m)) := by
  cases m with
  | zero =>
    exact H_dR_zero_const_bijective_of_pullback_bijective (f := (projOpen K 0 0).ι) rfl
      (projOpen0Cover K) (hProjSpace K 0)
      (H_dR_ProjSpace_zero_pullback_bijective K (projOpen0Cover K) 0)
      (H_dR_projOpen_zero_const_bijective K 0 0 (projOpen0Cover K))
  | succ m' =>
    let D := hyperplaneDivisorData K m' 0
    exact H_dR_zero_const_bijective_of_pullback_bijective (f := (projOpen K (m' + 1) 0).ι) rfl
      ⟨D.covU⟩ (hProjSpace K (m' + 1))
      (D.pullback_bijective_zero (hProjSpace K (m' + 1)) ⟨D.covU⟩)
      (H_dR_projOpen_zero_const_bijective K (m' + 1) 0 ⟨D.covU⟩)

/-- Canonical isomorphism `H^0(ℙ^m_K) ≃ₗ[K] K` (inverse of `H_dR_zero_const`). -/
def H_dR_ProjSpace_zero (m : ℕ) :
    H_dR (sProjSpace K m) (hProjSpace K m) 0 ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (H_dR_zero_const (sProjSpace K m) (hProjSpace K m))
    (H_dR_ProjSpace_zero_const_bijective K m)).symm

/-- **Degree-1 vanishing on `ℙ^m_K`:** `H^1(ℙ^m_K) = 0`! -/
theorem H_dR_ProjSpace_one_subsingleton (m : ℕ) :
    Subsingleton (H_dR (sProjSpace K m) (hProjSpace K m) 1) := by
  cases m with
  | zero =>
    have := H_dR_projOpen_succ_subsingleton K 0 0 0 (projOpen0Cover K)
    exact (H_dR_ProjSpace_zero_pullback_bijective K (projOpen0Cover K) 1).1.subsingleton
  | succ m' =>
    let D := hyperplaneDivisorData K m' 0
    have := H_dR_projOpen_succ_subsingleton K (m' + 1) 0 0 ⟨D.covU⟩
    exact (D.pullback_injective_one (hProjSpace K (m' + 1)) ⟨D.covU⟩).subsingleton

/-- **Hyperplane Gysin Isomorphism:** for every `m, n : ℕ` and `k : Fin (m + 2)`,
`gysinPushforward : H^n(ℙ^m_K) ≃ₗ[K] H^{n+2}(ℙ^{m+1}_K)`! -/
def H_dR_ProjSpace_gysinEquiv (m : ℕ) (k : Fin (m + 2)) (n : ℕ) :
    H_dR (sProjSpace K m) (hProjSpace K m) (Int.ofNat n) ≃ₗ[K]
      H_dR (sProjSpace K (m + 1)) (hProjSpace K (m + 1)) (Int.ofNat (n + 2)) :=
  LinearEquiv.ofBijective
    ((hyperplaneDivisorData K m k).gysinPushforward
      (hProjSpace K (m + 1)) ⟨(hyperplaneDivisorData K m k).covU⟩ (hProjSpace K m) n)
    ((hyperplaneDivisorData K m k).gysinPushforward_bijective_of_U_vanish
      (hProjSpace K (m + 1)) ⟨(hyperplaneDivisorData K m k).covU⟩ (hProjSpace K m) n
      (H_dR_projOpen_succ_subsingleton K (m + 1) k n ⟨(hyperplaneDivisorData K m k).covU⟩)
      (H_dR_projOpen_succ_subsingleton K (m + 1) k (n + 1) ⟨(hyperplaneDivisorData K m k).covU⟩))

/-- **Odd Cohomology Vanishing on `ℙ^m_K`:** `H^{2r+1}(ℙ^m_K) = 0` for all `m, r : ℕ`! -/
theorem H_dR_ProjSpace_odd_subsingleton : ∀ (m r : ℕ),
    Subsingleton (H_dR (sProjSpace K m) (hProjSpace K m) (Int.ofNat (2 * r + 1)))
  | m, 0 => H_dR_ProjSpace_one_subsingleton K m
  | 0, r + 1 => by
    have := H_dR_projOpen_succ_subsingleton K 0 0 (2 * (r + 1)) (projOpen0Cover K)
    exact (H_dR_ProjSpace_zero_pullback_bijective K (projOpen0Cover K) (Int.ofNat (2 * (r + 1) + 1))).1.subsingleton
  | m + 1, r + 1 => by
    have := H_dR_ProjSpace_odd_subsingleton m r
    have e := H_dR_ProjSpace_gysinEquiv K m 0 (2 * r + 1)
    have hdeg : (2 * r + 1) + 2 = 2 * (r + 1) + 1 := by omega
    rw [← hdeg]
    exact e.symm.injective.subsingleton

/-- **Even Cohomology of `ℙ^m_K`:** `H^{2r}(ℙ^m_K) ≃ₗ[K] K` for all `r ≤ m`! -/
def H_dR_ProjSpace_even_equiv : ∀ (m r : ℕ), r ≤ m →
    H_dR (sProjSpace K m) (hProjSpace K m) (Int.ofNat (2 * r)) ≃ₗ[K] K
  | m, 0, _ => H_dR_ProjSpace_zero K m
  | 0, r + 1, hr => absurd hr (by omega)
  | m + 1, r + 1, hr =>
    (H_dR_ProjSpace_gysinEquiv K m (Fin.last (m + 1)) (2 * r)).symm.trans
      (H_dR_ProjSpace_even_equiv m r (by omega))

end CharZeroProjSpace

/-! ### Signed Coordinate Automorphisms of `ℙ^m_K`, `H^6(ℙ⁵_K)[χ] = 0`, and `traceP5` -/

/-- Restrict a morphism `f : Y₁ ⟶ Y₂` along open subschemes `W₁ ≤ f ⁻¹ᵁ W₂`. -/
def openRestrictHom {Y₁ Y₂ : Scheme.{u}} (f : Y₁ ⟶ Y₂) (W₁ : Y₁.Opens) (W₂ : Y₂.Opens)
    (hW : W₁ ≤ f ⁻¹ᵁ W₂) : W₁.toScheme ⟶ W₂.toScheme :=
  IsOpenImmersion.lift W₂.ι (W₁.ι ≫ f) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hW x.2)

lemma openRestrictHom_ι {Y₁ Y₂ : Scheme.{u}} (f : Y₁ ⟶ Y₂) (W₁ : Y₁.Opens) (W₂ : Y₂.Opens)
    (hW : W₁ ≤ f ⁻¹ᵁ W₂) :
    openRestrictHom f W₁ W₂ hW ≫ W₂.ι = W₁.ι ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

/-- `Proj.basicOpen` is unchanged by multiplying by a nonzero scalar `C (u : K)`. -/
lemma projOpenH_C_mul_unit (m : ℕ) (u : Kˣ) (f : MvPolynomial (Fin (m + 1)) K) :
    projOpenH K m (MvPolynomial.C (u : K) * f) = projOpenH K m f := by
  ext x
  change MvPolynomial.C (u : K) * f ∉ x.asHomogeneousIdeal ↔ f ∉ x.asHomogeneousIdeal
  refine not_congr ⟨fun h => ?_, fun h => Ideal.mul_mem_left _ _ h⟩
  have h1 := Ideal.mul_mem_left _ (MvPolynomial.C ((u⁻¹ : Kˣ) : K)) h
  rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h1

/-- Signed coordinate permutation automorphism of `K[x_0, ..., x_m]`: `X i ↦ C (ε i) * X (σ i)`. -/
def signedPermPoly (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Kˣ) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.C (ε i : K) * MvPolynomial.X (σ i))
    (MvPolynomial.aeval fun i => MvPolynomial.C (((ε (σ.symm i))⁻¹ : Kˣ) : K) * MvPolynomial.X (σ.symm i))
    (by
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        ← mul_assoc, ← map_mul, Equiv.apply_symm_apply, Units.inv_mul, map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        ← mul_assoc, ← map_mul, Equiv.symm_apply_apply, Units.mul_inv, map_one, one_mul])

lemma signedPermPoly_X (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Kˣ)
    (i : Fin (m + 1)) :
    signedPermPoly K m σ ε (MvPolynomial.X i) =
      MvPolynomial.C (ε i : K) * MvPolynomial.X (σ i) := by
  simp [signedPermPoly]

lemma signedPermPoly_isHomogeneous (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Kˣ)
    {d : ℕ} {p : MvPolynomial (Fin (m + 1)) K} (hp : p ∈ ProjGrad K m d) :
    signedPermPoly K m σ ε p ∈ ProjGrad K m d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  have hw : Finsupp.weight (1 : Fin (m + 1) → ℕ) μ = d := hp (MvPolynomial.mem_support_iff.mp hμ)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hC : signedPermPoly K m σ ε (MvPolynomial.C (p.coeff μ)) = MvPolynomial.C (p.coeff μ) :=
    (signedPermPoly K m σ ε).commutes (p.coeff μ)
  rw [hC]
  have hprod : (∏ i : Fin (m + 1), signedPermPoly K m σ ε (MvPolynomial.X i ^ μ i)).IsHomogeneous
      (∑ i : Fin (m + 1), μ i) := by
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => ?_
    rw [map_pow, signedPermPoly_X, mul_pow, ← map_pow]
    simpa [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (m + 1)) ((ε i : K) ^ μ i)).mul
        ((MvPolynomial.isHomogeneous_X K (σ i)).pow (μ i))
  have hsum : ∑ i : Fin (m + 1), μ i = d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simpa using hw
  rw [hsum] at hprod
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (m + 1)) (p.coeff μ)).mul hprod

/-- Graded ring endomorphism of `ProjGrad K m` induced by `signedPermPoly K m σ ε`. -/
def signedPermGraded (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Kˣ) :
    ProjGrad K m →+*ᵍ ProjGrad K m where
  toRingHom := (signedPermPoly K m σ ε).toRingHom
  map_mem hp := signedPermPoly_isHomogeneous K m σ ε hp

lemma signedPermGraded_surjective (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Kˣ) :
    Function.Surjective (signedPermGraded K m σ ε) :=
  (signedPermPoly K m σ ε).surjective

/-- Projective automorphism `signedPermProj K m σ ε : ℙ^m_K ⟶ ℙ^m_K`. -/
def signedPermProj (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Kˣ) :
    ProjSpace K m ⟶ ProjSpace K m :=
  Proj.map (signedPermGraded K m σ ε)
    (irrelevant_le_map_of_graded_surj (signedPermGraded K m σ ε) (signedPermGraded_surjective K m σ ε))

lemma signedPermProj_comp_sProj (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Kˣ) :
    signedPermProj K m σ ε ≫ sProjSpace K m = sProjSpace K m := by
  refine projMap_comp_sProj (projZeroEquiv K m) (projZeroEquiv K m) (signedPermGraded K m σ ε)
    (irrelevant_le_map_of_graded_surj (signedPermGraded K m σ ε) (signedPermGraded_surjective K m σ ε))
    (fun c => (signedPermPoly K m σ ε).commutes c) (fun i : Fin (m + 1) => MvPolynomial.X i)
    (mem_ProjGrad_X K m) ?_
  have heq : (fun i : Fin (m + 1) => Proj.basicOpen (ProjGrad K m)
      (signedPermGraded K m σ ε (MvPolynomial.X i))) = fun i => projOpen K m (σ i) := by
    funext i
    change projOpenH K m (signedPermPoly K m σ ε (MvPolynomial.X i)) = projOpenH K m (MvPolynomial.X (σ i))
    rw [signedPermPoly_X, projOpenH_C_mul_unit]
  rw [heq, Equiv.iSup_comp (g := projOpen K m) σ]
  exact iSup_projOpen_eq_top K m

lemma signedPermProj_preimage_projOpen (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (ε : Fin (m + 1) → Kˣ) (a : Fin (m + 1)) :
    signedPermProj K m σ ε ⁻¹ᵁ projOpen K m a = projOpen K m (σ a) := by
  change signedPermProj K m σ ε ⁻¹ᵁ Proj.basicOpen (ProjGrad K m) (MvPolynomial.X a) =
    Proj.basicOpen (ProjGrad K m) (MvPolynomial.X (σ a))
  rw [signedPermProj, Proj.map_preimage_basicOpen]
  change projOpenH K m (signedPermPoly K m σ ε (MvPolynomial.X a)) = projOpenH K m (MvPolynomial.X (σ a))
  rw [signedPermPoly_X, projOpenH_C_mul_unit]

private lemma permRestrict_ne {m : ℕ} {k : Fin (m + 2)} {σ : Equiv.Perm (Fin (m + 2))}
    (hσ : σ k = k) (j : Fin (m + 1)) : σ (k.succAbove j) ≠ k := fun h =>
  Fin.succAbove_ne k j (σ.injective (h.trans hσ.symm))

private lemma permRestrict_symm_ne {m : ℕ} {k : Fin (m + 2)} {σ : Equiv.Perm (Fin (m + 2))}
    (hσ : σ k = k) (j : Fin (m + 1)) : σ.symm (k.succAbove j) ≠ k := fun h =>
  Fin.succAbove_ne k j (σ.symm.injective (h.trans ((σ.symm_apply_eq.mpr hσ.symm).symm)))

/-- Restrict a permutation `σ : Perm (Fin (m + 2))` fixing `k` to `Perm (Fin (m + 1))`. -/
def permRestrict (m : ℕ) (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ k = k) :
    Equiv.Perm (Fin (m + 1)) where
  toFun j := Classical.choose (Fin.exists_succAbove_eq (permRestrict_ne hσ j))
  invFun j := Classical.choose (Fin.exists_succAbove_eq (permRestrict_symm_ne hσ j))
  left_inv j := by
    apply Fin.succAbove_right_injective (p := k)
    rw [Classical.choose_spec (Fin.exists_succAbove_eq (permRestrict_symm_ne hσ _)),
      Classical.choose_spec (Fin.exists_succAbove_eq (permRestrict_ne hσ j)), Equiv.symm_apply_apply]
  right_inv j := by
    apply Fin.succAbove_right_injective (p := k)
    rw [Classical.choose_spec (Fin.exists_succAbove_eq (permRestrict_ne hσ _)),
      Classical.choose_spec (Fin.exists_succAbove_eq (permRestrict_symm_ne hσ j)), Equiv.apply_symm_apply]

lemma succAbove_permRestrict (m : ℕ) (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ k = k) (j : Fin (m + 1)) :
    k.succAbove (permRestrict m k σ hσ j) = σ (k.succAbove j) :=
  Classical.choose_spec (Fin.exists_succAbove_eq (permRestrict_ne hσ j))

lemma hyperplaneQuot_comp_signedPermGraded (m : ℕ) (k : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ k = k) (ε : Fin (m + 2) → Kˣ) :
    (hyperplaneQuot K m k).comp (signedPermGraded K (m + 1) σ ε) =
      (signedPermGraded K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j))).comp
        (hyperplaneQuot K m k) := by
  apply GradedRingHom.ext; intro p
  change hyperplaneQuotAlg K m k (signedPermPoly K (m + 1) σ ε p) =
    signedPermPoly K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j))
      (hyperplaneQuotAlg K m k p)
  have hAlg : (hyperplaneQuotAlg K m k).comp (signedPermPoly K (m + 1) σ ε).toAlgHom =
      (signedPermPoly K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j))).toAlgHom.comp
        (hyperplaneQuotAlg K m k) := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    by_cases hjk : j = k
    · subst hjk
      rw [signedPermPoly_X, hσ, map_mul, hyperplaneQuotAlg_X_self, mul_zero, map_zero]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      rw [signedPermPoly_X, ← succAbove_permRestrict m k σ hσ j', map_mul,
        hyperplaneQuotAlg_X_succAbove, hyperplaneQuotAlg_X_succAbove, signedPermPoly_X]
      have hC : hyperplaneQuotAlg K m k (MvPolynomial.C (ε (k.succAbove j') : K)) =
          MvPolynomial.C (ε (k.succAbove j') : K) := (hyperplaneQuotAlg K m k).commutes _
      rw [hC]
  exact AlgHom.congr_fun hAlg p

lemma signedPermProj_hyperplane_sq (m : ℕ) (k : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ k = k) (ε : Fin (m + 2) → Kˣ) :
    signedPermProj K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j)) ≫
        hyperplaneIncl K m k =
      hyperplaneIncl K m k ≫ signedPermProj K (m + 1) σ ε := by
  have h1 := (Proj.map_comp (f := signedPermGraded K (m + 1) σ ε) (g := hyperplaneQuot K m k)
    (irrelevant_le_map_of_graded_surj _ (signedPermGraded_surjective K (m + 1) σ ε))
    (irrelevant_le_map_of_graded_surj _ (hyperplaneQuot_surjective K m k))).symm
  have h2 := (Proj.map_comp
    (f := hyperplaneQuot K m k)
    (g := signedPermGraded K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j)))
    (irrelevant_le_map_of_graded_surj _ (hyperplaneQuot_surjective K m k))
    (irrelevant_le_map_of_graded_surj _ (signedPermGraded_surjective K m _ _))).symm
  have heq := hyperplaneQuot_comp_signedPermGraded K m k σ hσ ε
  change Proj.map (signedPermGraded K m _ _) _ ≫ Proj.map (hyperplaneQuot K m k) _ =
    Proj.map (hyperplaneQuot K m k) _ ≫ Proj.map (signedPermGraded K (m + 1) σ ε) _
  rw [h1, h2]
  have aux : ∀ (φ₁ φ₂ : ProjGrad K (m + 1) →+*ᵍ ProjGrad K m) (hφ : φ₁ = φ₂)
      (h1' : HomogeneousIdeal.irrelevant (ProjGrad K m) ≤ (HomogeneousIdeal.irrelevant (ProjGrad K (m + 1))).map φ₁)
      (h2' : HomogeneousIdeal.irrelevant (ProjGrad K m) ≤ (HomogeneousIdeal.irrelevant (ProjGrad K (m + 1))).map φ₂),
      Proj.map φ₁ h1' = Proj.map φ₂ h2' := by
    intro φ₁ φ₂ hφ h1' h2'; subst hφ; rfl
  exact aux _ _ heq.symm _ _

private lemma signedPerm_hpUnit (m : ℕ) (k : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ k = k) (ε : Fin (m + 2) → Kˣ)
    {q : ℕ} (α : Fin (q + 1) → Fin (projStdCover K (m + 1)).m) :
    ∃ u : (Sec (sProjSpace K (m + 1)) ((projStdCover K (m + 1)).inter α))ˣ,
      secPullback (signedPermProj_comp_sProj K (m + 1) σ ε)
        (show (projStdCover K (m + 1)).inter α ≤
            signedPermProj K (m + 1) σ ε ⁻¹ᵁ (projStdCover K (m + 1)).inter (σ.symm ∘ α) from
          fun _ hx => by
            rw [Scheme.Hom.mem_preimage, mem_opensInter]
            exact fun r => by
              let a' : Fin (m + 2) := α r
              have hle : projOpen K (m + 1) a' ≤
                  signedPermProj K (m + 1) σ ε ⁻¹ᵁ projOpen K (m + 1) (σ.symm a') := by
                rw [signedPermProj_preimage_projOpen, Equiv.apply_symm_apply]
              exact hle ((mem_opensInter (projStdCover K (m + 1)).open_ α _).mp hx r))
        (hpTSec K m k (σ.symm ∘ α)) =
      (u : Sec (sProjSpace K (m + 1)) ((projStdCover K (m + 1)).inter α)) * hpTSec K m k α := by
  let α' : Fin (q + 1) → Fin (m + 2) := α
  let β : Fin (q + 1) → Fin (m + 2) := σ.symm ∘ α'
  let φ := signedPermGraded K (m + 1) σ ε
  have hφ0 : ∀ r : K, φ (projZeroEquiv K (m + 1) r) = projZeroEquiv K (m + 1) r :=
    fun r => (signedPermPoly K (m + 1) σ ε).commutes r
  let cP : Kˣ := ∏ r : Fin (q + 1), ε (β r)
  let cT : Kˣ := ∏ r : Fin q, ε (β r.succ)
  have hφ_p : φ (simplexProd K (m + 1) β) = MvPolynomial.C (cP : K) * simplexProd K (m + 1) α' := by
    change signedPermPoly K (m + 1) σ ε (∏ r : Fin (q + 1), MvPolynomial.X (β r)) = _
    rw [map_prod]
    simp_rw [signedPermPoly_X, β, Function.comp_apply, Equiv.apply_symm_apply]
    rw [Finset.prod_mul_distrib, ← map_prod]
    have hcP : (cP : K) = ∏ r : Fin (q + 1), (ε (β r) : K) :=
      map_prod (Units.coeHom K) (fun r => ε (β r)) Finset.univ
    rw [hcP]; rfl
  have hφ_tail : φ (simplexTailProd K (m + 1) β) = MvPolynomial.C (cT : K) * simplexTailProd K (m + 1) α' := by
    change signedPermPoly K (m + 1) σ ε (∏ r : Fin q, MvPolynomial.X (β r.succ)) = _
    rw [map_prod]
    simp_rw [signedPermPoly_X, β, Function.comp_apply, Equiv.apply_symm_apply]
    rw [Finset.prod_mul_distrib, ← map_prod]
    have hcT : (cT : K) = ∏ r : Fin q, (ε (β r.succ) : K) :=
      map_prod (Units.coeHom K) (fun r : Fin q => ε (β r.succ)) Finset.univ
    rw [hcT]; rfl
  have hφ_num : φ (hpNum K m k β) = MvPolynomial.C ((ε k * cT : Kˣ) : K) * hpNum K m k α' := by
    change signedPermPoly K (m + 1) σ ε (MvPolynomial.X k * simplexTailProd K (m + 1) β) = _
    rw [map_mul, signedPermPoly_X, hσ]
    change MvPolynomial.C (ε k : K) * MvPolynomial.X k * φ (simplexTailProd K (m + 1) β) = _
    rw [hφ_tail, Units.val_mul, map_mul]
    dsimp only [hpNum]; ring
  let uK : Kˣ := ε k * cT * cP⁻¹
  have hopen_eq : projOpenH K (m + 1) (φ (simplexProd K (m + 1) β)) =
      projOpenH K (m + 1) (simplexProd K (m + 1) α') := by
    rw [hφ_p, projOpenH_C_mul_unit]
  have hmap_val : projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (φ.map_mem (simplexProd_mem K (m + 1) β))
      (Nat.succ_pos q)
      (projAwayMapGraded (projZeroEquiv K (m + 1)) (projZeroEquiv K (m + 1)) φ
        hφ0 (simplexProd K (m + 1) β) (hpTAlg K m k β)) =
      algebraMap K (Sec (sProjSpace K (m + 1)) (projOpenH K (m + 1) (φ (simplexProd K (m + 1) β)))) (uK : K) *
        secEquivOfEq (sProjSpace K (m + 1)) hopen_eq.symm
          (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α') (Nat.succ_pos q)
            (hpTAlg K m k α')) := by
    have hC_mem : MvPolynomial.C (cP : K) ∈ ProjGrad K (m + 1) (0 : ℕ) :=
      MvPolynomial.isHomogeneous_C (Fin (m + 2)) (cP : K)
    have hres_eq : secEquivOfEq (sProjSpace K (m + 1)) hopen_eq.symm
          (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α') (Nat.succ_pos q)
            (hpTAlg K m k α')) =
        projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (φ.map_mem (simplexProd_mem K (m + 1) β)) (Nat.succ_pos q)
          (projAwayMapAlg (projZeroEquiv K (m + 1)) hC_mem (hφ_p.trans (mul_comm _ _)) (hpTAlg K m k α')) := by
      have hres := projBasicOpenSecEquiv_res (projZeroEquiv K (m + 1))
        (simplexProd_mem K (m + 1) α') (Nat.succ_pos q) hC_mem (hφ_p.trans (mul_comm _ _))
        hopen_eq.le (hpTAlg K m k α')
      exact (congrArg (fun ψ : Γ(ProjSpace K (m + 1), _) ⟶ Γ(ProjSpace K (m + 1), _) =>
          ψ.hom (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α')
            (Nat.succ_pos q) (hpTAlg K m k α')))
          (congrArg (ProjSpace K (m + 1)).presheaf.map (Subsingleton.elim _ _))).trans hres
    rw [hres_eq]
    have hcomm : algebraMap K (Sec (sProjSpace K (m + 1)) (projOpenH K (m + 1) (φ (simplexProd K (m + 1) β)))) (uK : K) =
        projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (φ.map_mem (simplexProd_mem K (m + 1) β)) (Nat.succ_pos q)
          (algebraMap K (ProjSecAway (projZeroEquiv K (m + 1)) (φ (simplexProd K (m + 1) β))) (uK : K)) :=
      (AlgEquiv.commutes (projBasicOpenSecEquiv (projZeroEquiv K (m + 1))
        (φ.map_mem (simplexProd_mem K (m + 1) β)) (Nat.succ_pos q)) (uK : K)).symm
    rw [hcomm]
    refine (congrArg (projBasicOpenSecEquiv (projZeroEquiv K (m + 1))
        (φ.map_mem (simplexProd_mem K (m + 1) β)) (Nat.succ_pos q)) ?_).trans (map_mul _ _ _)
    apply HomogeneousLocalization.val_injective
    have hL : (projAwayMapGraded (projZeroEquiv K (m + 1)) (projZeroEquiv K (m + 1)) φ
        hφ0 (simplexProd K (m + 1) β) (hpTAlg K m k β)).val =
        Localization.mk (φ (hpNum K m k β))
          ⟨φ (simplexProd K (m + 1) β) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
      change (HomogeneousLocalization.Away.map φ (simplexProd K (m + 1) β)
        (HomogeneousLocalization.Away.mk (ProjGrad K (m + 1)) (simplexProd_mem K (m + 1) β) 1
          (hpNum K m k β) (hpNum_mem K m k β))).val = _
      rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
    have hR : (algebraMap K (ProjSecAway (projZeroEquiv K (m + 1)) (φ (simplexProd K (m + 1) β))) (uK : K) *
          projAwayMapAlg (projZeroEquiv K (m + 1)) hC_mem (hφ_p.trans (mul_comm _ _)) (hpTAlg K m k α')).val =
        Localization.mk (MvPolynomial.C (uK : K) * (hpNum K m k α' * MvPolynomial.C (cP : K) ^ 1))
          (1 * ⟨φ (simplexProd K (m + 1) β) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩) := by
      change ProjSecAway.valHom (projZeroEquiv K (m + 1)) (φ (simplexProd K (m + 1) β)) _ = _
      rw [map_mul]
      have h1 : ProjSecAway.valHom (projZeroEquiv K (m + 1)) (φ (simplexProd K (m + 1) β))
          (algebraMap K _ (uK : K)) = Localization.mk (MvPolynomial.C (uK : K)) 1 := rfl
      have h2 := val_projAwayMapAlg (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α') hC_mem
        (hφ_p.trans (mul_comm _ _)) 1 (hpNum K m k α') (hpNum_mem K m k α')
      exact (congrArg₂ (· * ·) h1 h2).trans (Localization.mk_mul _ _ _ _)
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, hφ_num]
    have hu_mul : (MvPolynomial.C (uK : K) : MvPolynomial (Fin (m + 2)) K) * MvPolynomial.C (cP : K) =
        MvPolynomial.C ((ε k * cT : Kˣ) : K) := by
      rw [← map_mul]; congr 1
      dsimp only [uK]
      simp [mul_assoc]
    calc
      φ (simplexProd K (m + 1) β) * (MvPolynomial.C ((ε k * cT : Kˣ) : K) * hpNum K m k α')
        = φ (simplexProd K (m + 1) β) * ((MvPolynomial.C (uK : K) * MvPolynomial.C (cP : K)) * hpNum K m k α') := by
            rw [hu_mul]
      _ = φ (simplexProd K (m + 1) β) * (MvPolynomial.C (uK : K) * (hpNum K m k α' * MvPolynomial.C (cP : K))) := by
            ring
  refine ⟨Units.map (algebraMap K (Sec (sProjSpace K (m + 1)) ((projStdCover K (m + 1)).inter α'))).toMonoidHom uK, ?_⟩
  let hle_inter : (projStdCover K (m + 1)).inter α ≤
      signedPermProj K (m + 1) σ ε ⁻¹ᵁ (projStdCover K (m + 1)).inter (σ.symm ∘ α) :=
    fun _ hx => by
      rw [Scheme.Hom.mem_preimage, mem_opensInter]
      exact fun r => by
        let a' : Fin (m + 2) := α r
        have hle : projOpen K (m + 1) a' ≤
            signedPermProj K (m + 1) σ ε ⁻¹ᵁ projOpen K (m + 1) (σ.symm a') := by
          rw [signedPermProj_preimage_projOpen, Equiv.apply_symm_apply]
        exact hle ((mem_opensInter (projStdCover K (m + 1)).open_ α _).mp hx r)
  change secPullback (signedPermProj_comp_sProj K (m + 1) σ ε) hle_inter (hpEM K m β (hpTAlg K m k β)) =
    algebraMap K _ (uK : K) * hpEM K m α' (hpTAlg K m k α')
  have hm := projBasicOpenSecEquiv_map (projZeroEquiv K (m + 1)) (projZeroEquiv K (m + 1)) φ
    (irrelevant_le_map_of_graded_surj _ (signedPermGraded_surjective K (m + 1) σ ε))
    hφ0
    (signedPermProj_comp_sProj K (m + 1) σ ε)
    (simplexProd_mem K (m + 1) β) (Nat.succ_pos q)
    (Proj.map_preimage_basicOpen φ _ (simplexProd K (m + 1) β)).ge (hpTAlg K m k β)
  have hstep1 : secPullback (signedPermProj_comp_sProj K (m + 1) σ ε) hle_inter (hpEM K m β (hpTAlg K m k β)) =
      secEquivOfEq (sProjSpace K (m + 1)) (hopen_eq.trans (projStdCover_inter_eq_basicOpen K (m + 1) α').symm)
        (secPullback (signedPermProj_comp_sProj K (m + 1) σ ε)
          (Proj.map_preimage_basicOpen φ _ (simplexProd K (m + 1) β)).ge
          (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) β) (Nat.succ_pos q)
            (hpTAlg K m k β))) :=
    (secEquivOfEq_secPullback_eq (signedPermProj_comp_sProj K (m + 1) σ ε)
      (Proj.map_preimage_basicOpen φ _ (simplexProd K (m + 1) β)).ge
      (hopen_eq.trans (projStdCover_inter_eq_basicOpen K (m + 1) α').symm)
      (projStdCover_inter_eq_basicOpen K (m + 1) β).symm hle_inter
      (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) β) (Nat.succ_pos q)
        (hpTAlg K m k β))).symm
  have hstep2 : secEquivOfEq (sProjSpace K (m + 1)) (hopen_eq.trans (projStdCover_inter_eq_basicOpen K (m + 1) α').symm)
        (secPullback (signedPermProj_comp_sProj K (m + 1) σ ε)
          (Proj.map_preimage_basicOpen φ _ (simplexProd K (m + 1) β)).ge
          (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) β) (Nat.succ_pos q)
            (hpTAlg K m k β))) =
      algebraMap K _ (uK : K) * hpEM K m α' (hpTAlg K m k α') := by
    have hinner : secPullback (signedPermProj_comp_sProj K (m + 1) σ ε)
          (Proj.map_preimage_basicOpen φ _ (simplexProd K (m + 1) β)).ge
          (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) β) (Nat.succ_pos q)
            (hpTAlg K m k β)) =
        algebraMap K (Sec (sProjSpace K (m + 1)) (projOpenH K (m + 1) (φ (simplexProd K (m + 1) β)))) (uK : K) *
          secEquivOfEq (sProjSpace K (m + 1)) hopen_eq.symm
            (projBasicOpenSecEquiv (projZeroEquiv K (m + 1)) (simplexProd_mem K (m + 1) α') (Nat.succ_pos q)
              (hpTAlg K m k α')) :=
      hm.trans hmap_val
    rw [hinner, map_mul, AlgEquiv.commutes]
    congr 1
  exact hstep1.trans hstep2

/-- `SmoothDivisorHom` induced by a signed coordinate permutation fixing coordinate `k`. -/
def signedPerm_hyperplaneDivisorHom (m : ℕ) (k : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ k = k) (ε : Fin (m + 2) → Kˣ) :
    SmoothDivisorHom (K := K)
      (hyperplaneDivisorData K m k) (hyperplaneDivisorData K m k)
      (fM := signedPermProj K (m + 1) σ ε)
      (fU := openRestrictHom (signedPermProj K (m + 1) σ ε)
        (projOpen K (m + 1) k) (projOpen K (m + 1) k)
        (by rw [signedPermProj_preimage_projOpen, hσ]))
      (fZ := signedPermProj K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j)))
      (signedPermProj_comp_sProj K (m + 1) σ ε)
      (by
        rw [← Category.assoc, openRestrictHom_ι, Category.assoc,
          signedPermProj_comp_sProj])
      (signedPermProj_comp_sProj K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j))) where
  hsqU := openRestrictHom_ι _ _ _ _
  hsqZ := signedPermProj_hyperplane_sq K m k σ hσ ε
  ρ := σ.symm
  hρM a := by
    let a' : Fin (m + 2) := a
    change projOpen K (m + 1) a' ≤ signedPermProj K (m + 1) σ ε ⁻¹ᵁ projOpen K (m + 1) (σ.symm a')
    rw [signedPermProj_preimage_projOpen, Equiv.apply_symm_apply]
  hρU a := by
    let a' : Fin (m + 2) := a
    intro x hx
    change (openRestrictHom _ _ _ _ ≫ (projOpen K (m + 1) k).ι) x ∈ projOpen K (m + 1) (σ.symm a')
    rw [openRestrictHom_ι]
    have hx' : (projOpen K (m + 1) k).ι x ∈ projOpen K (m + 1) a' := hx
    have hle : projOpen K (m + 1) a' ≤ signedPermProj K (m + 1) σ ε ⁻¹ᵁ projOpen K (m + 1) (σ.symm a') := by
      rw [signedPermProj_preimage_projOpen, Equiv.apply_symm_apply]
    exact hle hx'
  hρZ a := by
    let a' : Fin (m + 2) := a
    intro x hx
    change (signedPermProj K m _ _ x) ∈ hpOpenZ K m k (σ.symm a')
    rw [hpOpenZ_eq]
    change (signedPermProj K m _ _ ≫ hyperplaneIncl K m k) x ∈ projOpen K (m + 1) (σ.symm a')
    rw [signedPermProj_hyperplane_sq]
    have hx' : hyperplaneIncl K m k x ∈ projOpen K (m + 1) a' := (hpOpenZ_eq K m k a').le hx
    have hle : projOpen K (m + 1) a' ≤ signedPermProj K (m + 1) σ ε ⁻¹ᵁ projOpen K (m + 1) (σ.symm a') := by
      rw [signedPermProj_preimage_projOpen, Equiv.apply_symm_apply]
    exact hle hx'
  hUnit α := signedPerm_hpUnit K m k σ hσ ε α

/-- If `signedPermProj` acts as `id` on `H^n(ℙ^m_K)` after restricting to a fixed hyperplane `V(x_k)`,
then it acts as `id` on `H^{n+2}(ℙ^{m+1}_K)`! -/
theorem signedPermProj_eq_id_of_fixed_hyperplane [CharZero K] (m : ℕ) (k : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ k = k) (ε : Fin (m + 2) → Kˣ) (n : ℕ)
    (hZ : H_dR_pullback (signedPermProj_comp_sProj K m (permRestrict m k σ hσ) (fun j => ε (k.succAbove j)))
        (hProjSpace K m) (hProjSpace K m) (Int.ofNat n) = LinearMap.id) :
    H_dR_pullback (signedPermProj_comp_sProj K (m + 1) σ ε)
      (hProjSpace K (m + 1)) (hProjSpace K (m + 1)) (Int.ofNat (n + 2)) = LinearMap.id :=
  SmoothDivisorHom.pullback_eq_id_of_self_gysin_surj
    (signedPerm_hyperplaneDivisorHom K m k σ hσ ε)
    (hProjSpace K (m + 1)) ⟨(hyperplaneDivisorData K m k).covU⟩ (hProjSpace K m) n
    ((hyperplaneDivisorData K m k).gysinPushforward_bijective_of_U_vanish
      (hProjSpace K (m + 1)) ⟨(hyperplaneDivisorData K m k).covU⟩ (hProjSpace K m) n
      (H_dR_projOpen_succ_subsingleton K (m + 1) k n ⟨(hyperplaneDivisorData K m k).covU⟩)
      (H_dR_projOpen_succ_subsingleton K (m + 1) k (n + 1) ⟨(hyperplaneDivisorData K m k).covU⟩)).2
    hZ

/-- Every `K`-endomorphism of `ℙ^m_K` acts as `id` on `H^0(ℙ^m_K)`! -/
theorem H_dR_ProjSpace_pullback_zero_eq_id [CharZero K] (m : ℕ) {f : ProjSpace K m ⟶ ProjSpace K m}
    (hf : f ≫ sProjSpace K m = sProjSpace K m) :
    H_dR_pullback hf (hProjSpace K m) (hProjSpace K m) 0 = LinearMap.id :=
  H_dR_pullback_zero_eq_id_of_const_surj (hProjSpace K m) (H_dR_ProjSpace_zero_const_bijective K m).2 hf

/-- Every purely diagonal scaling `X i ↦ ε i • X i` acts as `id` on `H^{2r}(ℙ^m_K)` for all `r ≤ m`! -/
theorem signedPermProj_diag_eq_id [CharZero K] (m r : ℕ) (hr : r ≤ m)
    (ε : Fin (m + 1) → Kˣ) :
    H_dR_pullback (signedPermProj_comp_sProj K m 1 ε)
      (hProjSpace K m) (hProjSpace K m) (Int.ofNat (2 * r)) = LinearMap.id := by
  induction r generalizing m with
  | zero => exact H_dR_ProjSpace_pullback_zero_eq_id K m (signedPermProj_comp_sProj K m 1 ε)
  | succ r ih =>
    cases m with
    | zero => exact absurd hr (by omega)
    | succ m =>
      have h1_fix : (1 : Equiv.Perm (Fin (m + 2))) (Fin.last (m + 1)) = Fin.last (m + 1) :=
        Equiv.Perm.one_apply _
      have hrest : permRestrict m (Fin.last (m + 1)) 1 h1_fix = 1 := by
        apply Equiv.ext; intro j
        apply Fin.succAbove_right_injective (p := Fin.last (m + 1))
        rw [succAbove_permRestrict]; rfl
      have ih' := ih m (by omega) (fun j => ε ((Fin.last (m + 1)).succAbove j))
      refine signedPermProj_eq_id_of_fixed_hyperplane K m (Fin.last (m + 1)) 1 h1_fix ε (2 * r) ?_
      have aux : ∀ (τ : Equiv.Perm (Fin (m + 1))) (hτ : τ = 1),
          H_dR_pullback (signedPermProj_comp_sProj K m τ (fun j => ε ((Fin.last (m + 1)).succAbove j)))
            (hProjSpace K m) (hProjSpace K m) (Int.ofNat (2 * r)) = LinearMap.id := by
        intro τ hτ; subst hτ; exact ih'
      exact aux _ hrest

private noncomputable def p1Dlog {R : Type u} [CommRing R] [Algebra K R] (v u : R) :
    deRhamModule K R 1 :=
  ⟨algebraMap R (DeRhamAlg K R) v * ExteriorAlgebra.ι R (KaehlerDifferential.D K R u), by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ v (by simp)⟩

private lemma p1Dlog_closed {R : Type u} [CommRing R] [Algebra K R] (v u : R) (hvu : v * u = 1) :
    deRhamDiff K R 1 (p1Dlog K v u) = 0 := by
  apply Subtype.ext
  change deRhamTotalDiff K R (algebraMap R (DeRhamAlg K R) v *
    ExteriorAlgebra.ι R (KaehlerDifferential.D K R u)) = 0
  rw [deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
    deRhamTotalDiff_ι_D, mul_zero, add_zero]
  have hD1 : KaehlerDifferential.D K R (v * u) = 0 := by rw [hvu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz] at hD1
  have hDv : KaehlerDifferential.D K R v = -(v * v) • KaehlerDifferential.D K R u := by
    have h1 := congrArg (v • ·) hD1
    rw [smul_add, smul_zero, smul_smul, smul_smul, mul_comm v u, mul_comm u v, hvu, one_smul] at h1
    have h2 := eq_neg_of_add_eq_zero_right h1
    rwa [neg_smul]
  rw [hDv, map_smul, Algebra.smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

private lemma p1Dlog_map {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (g : R →ₐ[K] S) (v u : R) :
    deRhamMap g 1 (p1Dlog K v u) = p1Dlog K (g v) (g u) := by
  apply Subtype.ext
  change deRhamAlgMap g (algebraMap R (DeRhamAlg K R) v *
    ExteriorAlgebra.ι R (KaehlerDifferential.D K R u)) = _
  rw [map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D]
  rfl

private lemma p1Dlog_mul {R : Type u} [CommRing R] [Algebra K R] (v₁ u₁ v₂ u₂ : R)
    (h1 : v₁ * u₁ = 1) (h2 : v₂ * u₂ = 1) :
    p1Dlog K (v₁ * v₂) (u₁ * u₂) = p1Dlog K v₁ u₁ + p1Dlog K v₂ u₂ := by
  apply Subtype.ext
  change algebraMap R (DeRhamAlg K R) (v₁ * v₂) * ExteriorAlgebra.ι R (KaehlerDifferential.D K R (u₁ * u₂)) =
    algebraMap R (DeRhamAlg K R) v₁ * ExteriorAlgebra.ι R (KaehlerDifferential.D K R u₁) +
    algebraMap R (DeRhamAlg K R) v₂ * ExteriorAlgebra.ι R (KaehlerDifferential.D K R u₂)
  rw [Derivation.leibniz, map_add, map_smul, map_smul, mul_add]
  have hA : algebraMap R (DeRhamAlg K R) (v₁ * v₂) * (u₁ • ExteriorAlgebra.ι R (KaehlerDifferential.D K R u₂)) =
      algebraMap R (DeRhamAlg K R) v₂ * ExteriorAlgebra.ι R (KaehlerDifferential.D K R u₂) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_def, ← mul_assoc, ← map_mul]
    have : u₁ * (v₁ * v₂) = v₂ := by rw [← mul_assoc, mul_comm u₁ v₁, h1, one_mul]
    rw [this]
  have hB : algebraMap R (DeRhamAlg K R) (v₁ * v₂) * (u₂ • ExteriorAlgebra.ι R (KaehlerDifferential.D K R u₁)) =
      algebraMap R (DeRhamAlg K R) v₁ * ExteriorAlgebra.ι R (KaehlerDifferential.D K R u₁) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_def, ← mul_assoc, ← map_mul]
    have : u₂ * (v₁ * v₂) = v₁ := by rw [mul_comm v₁ v₂, ← mul_assoc, mul_comm u₂ v₂, h2, one_mul]
    rw [this]
  rw [hA, hB, add_comm]

private noncomputable def p1UAlg (a b : Fin 2) :
    ProjSecAway (projZeroEquiv K 1) (MvPolynomial.X a * MvPolynomial.X b) :=
  ProjSecAway.mk (projZeroEquiv K 1) ((mem_ProjGrad_X K 1 a).mul (mem_ProjGrad_X K 1 b)) 1
    (MvPolynomial.X b * MvPolynomial.X b) (by simpa using (mem_ProjGrad_X K 1 b).mul (mem_ProjGrad_X K 1 b))

private noncomputable def p1VAlg (a b : Fin 2) :
    ProjSecAway (projZeroEquiv K 1) (MvPolynomial.X a * MvPolynomial.X b) :=
  ProjSecAway.mk (projZeroEquiv K 1) ((mem_ProjGrad_X K 1 a).mul (mem_ProjGrad_X K 1 b)) 1
    (MvPolynomial.X a * MvPolynomial.X a) (by simpa using (mem_ProjGrad_X K 1 a).mul (mem_ProjGrad_X K 1 a))

private lemma p1VUAlg (a b : Fin 2) : p1VAlg K a b * p1UAlg K a b = 1 := by
  apply HomogeneousLocalization.val_injective
  change ProjSecAway.valHom (projZeroEquiv K 1) _ (p1VAlg K a b * p1UAlg K a b) =
    ProjSecAway.valHom (projZeroEquiv K 1) _ 1
  rw [map_mul, map_one]
  have hV : ProjSecAway.valHom (projZeroEquiv K 1) (MvPolynomial.X a * MvPolynomial.X b) (p1VAlg K a b) =
      Localization.mk (MvPolynomial.X a * MvPolynomial.X a)
        ⟨(MvPolynomial.X a * MvPolynomial.X b) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := rfl
  have hU : ProjSecAway.valHom (projZeroEquiv K 1) (MvPolynomial.X a * MvPolynomial.X b) (p1UAlg K a b) =
      Localization.mk (MvPolynomial.X b * MvPolynomial.X b)
        ⟨(MvPolynomial.X a * MvPolynomial.X b) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := rfl
  rw [hV, hU, Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]; ring⟩

private lemma p1SimplexProd_eq (α : Fin 2 → Fin 2) :
    simplexProd K 1 α = MvPolynomial.X (α 0) * MvPolynomial.X (α 1) := by
  dsimp only [simplexProd]; simp [Fin.prod_univ_two]

private noncomputable def p1ESec (α : Fin 2 → Fin 2) :
    ProjSecAway (projZeroEquiv K 1) (MvPolynomial.X (α 0) * MvPolynomial.X (α 1)) ≃ₐ[K]
      Sec (sProjSpace K 1) ((projStdCover K 1).inter α) :=
  (projBasicOpenSecEquiv (projZeroEquiv K 1)
    ((mem_ProjGrad_X K 1 (α 0)).mul (mem_ProjGrad_X K 1 (α 1))) (by omega)).trans
    (secEquivOfEq (sProjSpace K 1)
      ((projStdCover_inter_eq_basicOpen K 1 α).trans (by rw [p1SimplexProd_eq K α]; rfl)).symm)

private noncomputable def p1USec (α : Fin 2 → Fin 2) : Sec (sProjSpace K 1) ((projStdCover K 1).inter α) :=
  p1ESec K α (p1UAlg K (α 0) (α 1))

private noncomputable def p1VSec (α : Fin 2 → Fin 2) : Sec (sProjSpace K 1) ((projStdCover K 1).inter α) :=
  p1ESec K α (p1VAlg K (α 0) (α 1))

private lemma p1VUSec (α : Fin 2 → Fin 2) : p1VSec K α * p1USec K α = 1 := by
  dsimp only [p1VSec, p1USec]; rw [← map_mul, p1VUAlg, map_one]

/-- Polymorphic helper: a `(1, 1)`-supported total degree-2 cochain in any `KBicomplex K`. -/
private def bicomplexSingle11 (B : KBicomplex.{u, u} K) (x : B.obj 1 1) : B.totObj 2 :=
  fun p q _ =>
    if hp : p = 1 then
      if hq : q = 1 then cast (by subst hp; subst hq; rfl) x else 0
    else 0

private lemma bicomplexSingle11_11 (B : KBicomplex.{u, u} K) (x : B.obj 1 1) :
    bicomplexSingle11 K B x 1 1 ⟨rfl⟩ = x := by
  dsimp only [bicomplexSingle11]
  simp only [↓reduceDIte]
  rfl

private lemma bicomplexSingle11_ne (B : KBicomplex.{u, u} K) (x : B.obj 1 1)
    (p q : ℕ) (h : PLift (p + q = 2)) (hne : p ≠ 1 ∨ q ≠ 1) :
    bicomplexSingle11 K B x p q h = 0 := by
  unfold bicomplexSingle11
  split_ifs with hp hq
  · omega
  · rfl
  · rfl

private lemma bicomplexSingle11_closed (B : KBicomplex.{u, u} K) (x : B.obj 1 1)
    (hdH : B.dH 1 1 x = 0) (hdV : B.dV 1 1 x = 0) :
    B.tot.d (Int.ofNat 2) (bicomplexSingle11 K B x) = 0 := by
  funext p q h
  change B.totD 2 (bicomplexSingle11 K B x) p q h = 0
  have hpq : p + q = 3 := h.down
  cases p with
  | zero =>
    have hq3 : q = 3 := by omega
    subst hq3
    change (0 : B.obj 0 3) + (-1 : ℤ) ^ 0 • B.dV 0 2 (bicomplexSingle11 K B x 0 2 ⟨by omega⟩) = 0
    rw [bicomplexSingle11_ne K B x 0 2 ⟨by omega⟩ (Or.inl (by omega)), map_zero, smul_zero, add_zero]
  | succ p' =>
    cases q with
    | zero =>
      have hp2 : p' = 2 := by omega
      subst hp2
      change B.dH 2 0 (bicomplexSingle11 K B x 2 0 ⟨by omega⟩) + (0 : B.obj 3 0) = 0
      rw [bicomplexSingle11_ne K B x 2 0 ⟨by omega⟩ (Or.inl (by omega)), map_zero, add_zero]
    | succ q' =>
      by_cases hp' : p' = 1
      · subst hp'
        have hq'0 : q' = 0 := by omega
        subst hq'0
        change B.dH 1 1 (bicomplexSingle11 K B x 1 1 ⟨rfl⟩) +
          (-1 : ℤ) ^ 2 • B.dV 2 0 (bicomplexSingle11 K B x 2 0 ⟨by omega⟩) = 0
        rw [bicomplexSingle11_ne K B x 2 0 ⟨by omega⟩ (Or.inl (by omega)), map_zero, smul_zero,
          add_zero, bicomplexSingle11_11, hdH]
      · by_cases hq' : q' = 1
        · subst hq'
          have hp'0 : p' = 0 := by omega
          subst hp'0
          have h02 : B.dH 0 2 (bicomplexSingle11 K B x 0 2 ⟨by omega⟩) = 0 := by
            rw [bicomplexSingle11_ne K B x 0 2 ⟨by omega⟩ (Or.inl (by omega)), map_zero]
          change B.dH 0 2 (bicomplexSingle11 K B x 0 2 ⟨by omega⟩) +
            (-1 : ℤ) ^ 1 • B.dV 1 1 (bicomplexSingle11 K B x 1 1 ⟨rfl⟩) = 0
          rw [h02]
          refine (zero_add _).trans ?_
          rw [bicomplexSingle11_11, hdV, smul_zero]
        · omega

private lemma p1Dlog_triple_cancel {R : Type u} [CommRing R] [Algebra K R]
    {v0 u0 v1 u1 v2 u2 : R}
    (h0 : v0 * u0 = 1) (h2 : v2 * u2 = 1)
    (hu : u1 = u0 * u2) (hv : v1 = v0 * v2) :
    p1Dlog K v0 u0 + -p1Dlog K v1 u1 + p1Dlog K v2 u2 = 0 := by
  rw [hv, hu, p1Dlog_mul K v0 u0 v2 u2 h0 h2]
  abel

private lemma p1Dlog_cech3_zero {R : Fin 3 → Type u} {S : Type u}
    [∀ k, CommRing (R k)] [CommRing S] [∀ k, Algebra K (R k)] [Algebra K S]
    (φ : ∀ k : Fin 3, R k →ₐ[K] S) (v u : ∀ k : Fin 3, R k)
    (h0 : v 0 * u 0 = 1) (h2 : v 2 * u 2 = 1)
    (hu : φ 1 (u 1) = φ 0 (u 0) * φ 2 (u 2))
    (hv : φ 1 (v 1) = φ 0 (v 0) * φ 2 (v 2)) :
    ∑ k : Fin 3, (-1 : ℤ) ^ (k : ℕ) • deRhamMap (φ k) 1 (p1Dlog K (v k) (u k)) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by norm_num, p1Dlog_map]
  exact p1Dlog_triple_cancel K
    (by rw [← map_mul, h0, map_one]) (by rw [← map_mul, h2, map_one]) hu hv

private noncomputable def p1Cocycle11 :
    (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).obj 1 1 :=
  fun α : Fin (1 + 1) → Fin (projStdCover K 1).m =>
    let α' : Fin 2 → Fin 2 := α
    p1Dlog K (p1VSec K α') (p1USec K α')

private noncomputable abbrev p1Cocycle :
    (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).totObj 2 :=
  bicomplexSingle11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)) (p1Cocycle11 K)

private lemma p1Cocycle_11 :
    p1Cocycle K 1 1 ⟨rfl⟩ = p1Cocycle11 K :=
  bicomplexSingle11_11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)) (p1Cocycle11 K)

private lemma p1Cocycle_triple_rel (α : Fin 3 → Fin 2) :
    secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α 1) (p1USec K (α ∘ (1 : Fin 3).succAbove)) =
      secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α 0) (p1USec K (α ∘ (0 : Fin 3).succAbove)) *
      secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α 2) (p1USec K (α ∘ (2 : Fin 3).succAbove)) ∧
    secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α 1) (p1VSec K (α ∘ (1 : Fin 3).succAbove)) =
      secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α 0) (p1VSec K (α ∘ (0 : Fin 3).succAbove)) *
      secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α 2) (p1VSec K (α ∘ (2 : Fin 3).succAbove)) := by
  let α0 : Fin 2 → Fin 2 := α ∘ (0 : Fin 3).succAbove
  let α1 : Fin 2 → Fin 2 := α ∘ (1 : Fin 3).succAbove
  let α2 : Fin 2 → Fin 2 := α ∘ (2 : Fin 3).succAbove
  have hface : ∀ l : Fin 3,
      simplexProd K 1 α = (MvPolynomial.X ((α ∘ l.succAbove) 0) *
        MvPolynomial.X ((α ∘ l.succAbove) 1)) * MvPolynomial.X (α l) := fun l => by
    rw [← p1SimplexProd_eq K (α ∘ l.succAbove), mul_comm]
    exact simplexProd_face_dvd K 1 α l
  have hres_to_alg : ∀ (l : Fin 3)
      (x : ProjSecAway (projZeroEquiv K 1) (MvPolynomial.X ((α ∘ l.succAbove) 0) *
        MvPolynomial.X ((α ∘ l.succAbove) 1))),
      secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α l) (p1ESec K (α ∘ l.succAbove) x) =
        hpEM K 0 α (projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α l)) (hface l) x) := by
    intro l x
    have hle : projOpenH K 1 (simplexProd K 1 α) ≤
        projOpenH K 1 (MvPolynomial.X ((α ∘ l.succAbove) 0) * MvPolynomial.X ((α ∘ l.succAbove) 1)) := by
      dsimp only [projOpenH]; rw [hface l, Proj.basicOpen_mul]; exact inf_le_left
    have hres := projBasicOpenSecEquiv_res (projZeroEquiv K 1)
      ((mem_ProjGrad_X K 1 ((α ∘ l.succAbove) 0)).mul (mem_ProjGrad_X K 1 ((α ∘ l.succAbove) 1)))
      (Nat.zero_lt_succ 1) (mem_ProjGrad_X K 1 (α l)) (hface l) hle x
    have h1 : hpEM K 0 α (projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α l)) (hface l) x) =
        secEquivOfEq (sProjSpace K 1) (projStdCover_inter_eq_basicOpen K 1 α).symm
          (secRes (sProjSpace K 1) hle
            (projBasicOpenSecEquiv (projZeroEquiv K 1)
              ((mem_ProjGrad_X K 1 ((α ∘ l.succAbove) 0)).mul (mem_ProjGrad_X K 1 ((α ∘ l.succAbove) 1)))
              (Nat.zero_lt_succ 1) x)) := by
      dsimp only [hpEM, AlgEquiv.trans_apply]
      exact congrArg (secEquivOfEq (sProjSpace K 1) (projStdCover_inter_eq_basicOpen K 1 α).symm) hres.symm
    exact (secEquivOfEq_secRes_eq (sProjSpace K 1) hle
      (projStdCover_inter_eq_basicOpen K 1 α).symm
      ((projStdCover_inter_eq_basicOpen K 1 (α ∘ l.succAbove)).trans (by rw [p1SimplexProd_eq])).symm _ _).symm.trans h1.symm
  have hsp : simplexProd K 1 α = MvPolynomial.X (α 0) * MvPolynomial.X (α 1) * MvPolynomial.X (α 2) := by
    dsimp only [simplexProd]; rw [Fin.prod_univ_three]
  constructor
  · have halgU : projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 1)) (hface 1) (p1UAlg K (α1 0) (α1 1)) =
        projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 0)) (hface 0) (p1UAlg K (α0 0) (α0 1)) *
        projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 2)) (hface 2) (p1UAlg K (α2 0) (α2 1)) := by
      apply HomogeneousLocalization.val_injective
      have hL := val_projAwayMapAlg (projZeroEquiv K 1)
        ((mem_ProjGrad_X K 1 (α1 0)).mul (mem_ProjGrad_X K 1 (α1 1)))
        (mem_ProjGrad_X K 1 (α 1)) (hface 1) 1 (MvPolynomial.X (α1 1) * MvPolynomial.X (α1 1))
        (by simpa using (mem_ProjGrad_X K 1 (α1 1)).mul (mem_ProjGrad_X K 1 (α1 1)))
      have hR0 := val_projAwayMapAlg (projZeroEquiv K 1)
        ((mem_ProjGrad_X K 1 (α0 0)).mul (mem_ProjGrad_X K 1 (α0 1)))
        (mem_ProjGrad_X K 1 (α 0)) (hface 0) 1 (MvPolynomial.X (α0 1) * MvPolynomial.X (α0 1))
        (by simpa using (mem_ProjGrad_X K 1 (α0 1)).mul (mem_ProjGrad_X K 1 (α0 1)))
      have hR2 := val_projAwayMapAlg (projZeroEquiv K 1)
        ((mem_ProjGrad_X K 1 (α2 0)).mul (mem_ProjGrad_X K 1 (α2 1)))
        (mem_ProjGrad_X K 1 (α 2)) (hface 2) 1 (MvPolynomial.X (α2 1) * MvPolynomial.X (α2 1))
        (by simpa using (mem_ProjGrad_X K 1 (α2 1)).mul (mem_ProjGrad_X K 1 (α2 1)))
      have hR : (projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 0)) (hface 0) (p1UAlg K (α0 0) (α0 1)) *
          projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 2)) (hface 2) (p1UAlg K (α2 0) (α2 1))).val =
          Localization.mk (MvPolynomial.X (α0 1) * MvPolynomial.X (α0 1) * MvPolynomial.X (α 0) ^ 1)
            ⟨simplexProd K 1 α ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ *
          Localization.mk (MvPolynomial.X (α2 1) * MvPolynomial.X (α2 1) * MvPolynomial.X (α 2) ^ 1)
            ⟨simplexProd K 1 α ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
        change ProjSecAway.valHom (projZeroEquiv K 1) _ (_ * _) = _
        rw [map_mul]
        exact congrArg₂ (· * ·) hR0 hR2
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
      change simplexProd K 1 α * simplexProd K 1 α * (MvPolynomial.X (α 2) * MvPolynomial.X (α 2) * MvPolynomial.X (α 1)) =
        simplexProd K 1 α * (MvPolynomial.X (α 2) * MvPolynomial.X (α 2) * MvPolynomial.X (α 0) *
          (MvPolynomial.X (α 1) * MvPolynomial.X (α 1) * MvPolynomial.X (α 2)))
      rw [hsp]; ring
    exact (hres_to_alg 1 (p1UAlg K (α1 0) (α1 1))).trans
      ((congrArg (hpEM K 0 α) halgU).trans
        ((map_mul (hpEM K 0 α) _ _).trans
          (congrArg₂ (· * ·) (hres_to_alg 0 (p1UAlg K (α0 0) (α0 1))).symm
            (hres_to_alg 2 (p1UAlg K (α2 0) (α2 1))).symm)))
  · have halgV : projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 1)) (hface 1) (p1VAlg K (α1 0) (α1 1)) =
        projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 0)) (hface 0) (p1VAlg K (α0 0) (α0 1)) *
        projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 2)) (hface 2) (p1VAlg K (α2 0) (α2 1)) := by
      apply HomogeneousLocalization.val_injective
      have hL := val_projAwayMapAlg (projZeroEquiv K 1)
        ((mem_ProjGrad_X K 1 (α1 0)).mul (mem_ProjGrad_X K 1 (α1 1)))
        (mem_ProjGrad_X K 1 (α 1)) (hface 1) 1 (MvPolynomial.X (α1 0) * MvPolynomial.X (α1 0))
        (by simpa using (mem_ProjGrad_X K 1 (α1 0)).mul (mem_ProjGrad_X K 1 (α1 0)))
      have hR0 := val_projAwayMapAlg (projZeroEquiv K 1)
        ((mem_ProjGrad_X K 1 (α0 0)).mul (mem_ProjGrad_X K 1 (α0 1)))
        (mem_ProjGrad_X K 1 (α 0)) (hface 0) 1 (MvPolynomial.X (α0 0) * MvPolynomial.X (α0 0))
        (by simpa using (mem_ProjGrad_X K 1 (α0 0)).mul (mem_ProjGrad_X K 1 (α0 0)))
      have hR2 := val_projAwayMapAlg (projZeroEquiv K 1)
        ((mem_ProjGrad_X K 1 (α2 0)).mul (mem_ProjGrad_X K 1 (α2 1)))
        (mem_ProjGrad_X K 1 (α 2)) (hface 2) 1 (MvPolynomial.X (α2 0) * MvPolynomial.X (α2 0))
        (by simpa using (mem_ProjGrad_X K 1 (α2 0)).mul (mem_ProjGrad_X K 1 (α2 0)))
      have hR : (projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 0)) (hface 0) (p1VAlg K (α0 0) (α0 1)) *
          projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 (α 2)) (hface 2) (p1VAlg K (α2 0) (α2 1))).val =
          Localization.mk (MvPolynomial.X (α0 0) * MvPolynomial.X (α0 0) * MvPolynomial.X (α 0) ^ 1)
            ⟨simplexProd K 1 α ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ *
          Localization.mk (MvPolynomial.X (α2 0) * MvPolynomial.X (α2 0) * MvPolynomial.X (α 2) ^ 1)
            ⟨simplexProd K 1 α ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
        change ProjSecAway.valHom (projZeroEquiv K 1) _ (_ * _) = _
        rw [map_mul]
        exact congrArg₂ (· * ·) hR0 hR2
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
      change simplexProd K 1 α * simplexProd K 1 α * (MvPolynomial.X (α 0) * MvPolynomial.X (α 0) * MvPolynomial.X (α 1)) =
        simplexProd K 1 α * (MvPolynomial.X (α 1) * MvPolynomial.X (α 1) * MvPolynomial.X (α 0) *
          (MvPolynomial.X (α 0) * MvPolynomial.X (α 0) * MvPolynomial.X (α 2)))
      rw [hsp]; ring
    exact (hres_to_alg 1 (p1VAlg K (α1 0) (α1 1))).trans
      ((congrArg (hpEM K 0 α) halgV).trans
        ((map_mul (hpEM K 0 α) _ _).trans
          (congrArg₂ (· * ·) (hres_to_alg 0 (p1VAlg K (α0 0) (α0 1))).symm
            (hres_to_alg 2 (p1VAlg K (α2 0) (α2 1))).symm)))

private lemma p1Cocycle_closed :
    (cechDeRhamComplex (sProjSpace K 1) (projStdCover K 1)).d (Int.ofNat 2) (p1Cocycle K) = 0 :=
  bicomplexSingle11_closed K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)) (p1Cocycle11 K)
    (funext fun α =>
      let α' : Fin 2 → Fin 2 := α
      p1Dlog_closed K (p1VSec K α') (p1USec K α') (p1VUSec K α'))
    (funext fun α =>
      let α' : Fin 3 → Fin 2 := α
      let hr := p1Cocycle_triple_rel K α'
      p1Dlog_cech3_zero K
        (fun k => secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ α' k))
        (fun k => p1VSec K (α' ∘ k.succAbove))
        (fun k => p1USec K (α' ∘ k.succAbove))
        (p1VUSec K (α' ∘ (0 : Fin 3).succAbove))
        (p1VUSec K (α' ∘ (2 : Fin 3).succAbove))
        hr.1 hr.2)

/-- Polymorphic helper: if `pullbackChainMap` fixes a `(1, 1)`-supported cocycle on the nose,
then `H_dR_pullback` fixes its cohomology class. -/
private lemma H_dR_pullback_single11_eq
    {X : Scheme.{u}} [X.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)}
    (hX : Nonempty (FinAffineCover X)) (cov : FinAffineCover X)
    {f : X ⟶ X} (hf : f ≫ sX = sX)
    (ρ : Fin cov.m → Fin cov.m) (hρ : ∀ a, cov.open_ a ≤ f ⁻¹ᵁ cov.open_ (ρ a))
    (x : (cechDeRhamBicomplex sX cov).obj 1 1)
    (hc : (cechDeRhamComplex sX cov).d (Int.ofNat 2) (bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x) = 0)
    (hfix : ∀ (α : Fin 2 → Fin cov.m) (hle : cov.inter α ≤ f ⁻¹ᵁ cov.inter (ρ ∘ α)),
        deRhamMap (secPullback hf hle) 1 (x (ρ ∘ α)) = x α) :
    H_dR_pullback hf hX hX (Int.ofNat 2)
      (H_dR_equiv sX hX cov (Int.ofNat 2)
        ((cechDeRhamComplex sX cov).mkH (Int.ofNat 2)
          (bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x) hc)) =
    H_dR_equiv sX hX cov (Int.ofNat 2)
      ((cechDeRhamComplex sX cov).mkH (Int.ofNat 2)
        (bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x) hc) := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hX cov cov ρ hρ (Int.ofNat 2)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  apply congrArg (H_dR_equiv sX hX cov (Int.ofNat 2))
  apply congrArg (Submodule.Quotient.mk (p := (cechDeRhamComplex sX cov).boundariesInCycles (Int.ofNat 2)))
  apply Subtype.ext
  funext p q h α
  by_cases hp : p = 1
  · subst hp
    by_cases hq : q = 1
    · subst hq
      change deRhamMap (secPullback hf _) 1 (bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x 1 1 ⟨rfl⟩ (ρ ∘ α)) =
        bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x 1 1 ⟨rfl⟩ α
      rw [bicomplexSingle11_11]
      exact hfix α _
    · change deRhamMap (secPullback hf _) 1 (bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x 1 q h (ρ ∘ α)) =
        bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x 1 q h α
      rw [bicomplexSingle11_ne K _ x 1 q h (Or.inr hq)]
      exact map_zero _
  · change deRhamMap (secPullback hf _) p (bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x p q h (ρ ∘ α)) =
      bicomplexSingle11 K (cechDeRhamBicomplex sX cov) x p q h α
    rw [bicomplexSingle11_ne K _ x p q h (Or.inl hp)]
    exact map_zero _

/-- Polymorphic helper: if a degree-2 cocycle's `(1, 1)` component is not in the image of `totD 1`,
then its `H_dR` class is nonzero. -/
private lemma H_dR_mkH_two_ne_zero_of_not_totD
    {X : Scheme.{u}} [X.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)}
    (hX : Nonempty (FinAffineCover X)) (cov : FinAffineCover X)
    (c : (cechDeRhamBicomplex sX cov).totObj 2)
    (hc : (cechDeRhamComplex sX cov).d (Int.ofNat 2) c = 0)
    (hnot : ∀ η : (cechDeRhamBicomplex sX cov).totObj 1,
      (cechDeRhamBicomplex sX cov).totD 1 η 1 1 ⟨rfl⟩ ≠ c 1 1 ⟨rfl⟩) :
    H_dR_equiv sX hX cov (Int.ofNat 2) ((cechDeRhamComplex sX cov).mkH (Int.ofNat 2) c hc) ≠ 0 := by
  intro h0
  have hξ0 : (cechDeRhamComplex sX cov).mkH (Int.ofNat 2) c hc = 0 :=
    (H_dR_equiv sX hX cov (Int.ofNat 2)).injective (h0.trans (map_zero _).symm)
  have hmem : c ∈ (cechDeRhamComplex sX cov).boundaries (Int.ofNat 2) :=
    (Submodule.Quotient.mk_eq_zero ((cechDeRhamComplex sX cov).boundariesInCycles (Int.ofNat 2))).mp hξ0
  obtain ⟨η, hη⟩ : ∃ η : (cechDeRhamBicomplex sX cov).totObj 1,
      (cechDeRhamBicomplex sX cov).totD 1 η = c :=
    ((cechDeRhamComplex sX cov).mem_boundaries_succ_iff 1 c).mp hmem
  exact hnot η (congrArg (fun z : (cechDeRhamBicomplex sX cov).totObj 2 => z 1 1 ⟨rfl⟩) hη)

/-- Polymorphic helper: a `K`-linear endomorphism of a 1-dimensional `K`-space fixing a nonzero
vector equals `LinearMap.id`. -/
private lemma linearMap_eq_id_of_equiv_field_of_fixed {V : Type u} [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] K) (v : V) (hv : v ≠ 0) (T : V →ₗ[K] V) (hT : T v = v) :
    T = LinearMap.id := by
  have hev : e v ≠ 0 := fun h => hv (e.injective (h.trans (map_zero e).symm))
  apply LinearMap.ext; intro x
  have hx : x = (e x * (e v)⁻¹) • v := by
    apply e.injective
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hev, mul_one]
  rw [hx, map_smul, hT, LinearMap.id_apply]

private lemma p1Cocycle_closed_single :
    (cechDeRhamComplex (sProjSpace K 1) (projStdCover K 1)).d (Int.ofNat 2)
      (bicomplexSingle11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)) (p1Cocycle11 K)) = 0 := by
  simpa only [p1Cocycle] using p1Cocycle_closed K

private lemma secEquivOfEq_eq_secRes {Y : Scheme.{u}} (sY : Y ⟶ Spec (CommRingCat.of K))
    {U V : Y.Opens} (heq : U = V) (x : Sec sY U) :
    secEquivOfEq sY heq x = secRes sY heq.symm.le x :=
  congrArg (fun ψ : Γ(Y, U) ⟶ Γ(Y, V) => ψ.hom x)
    (congrArg Y.presheaf.map (Subsingleton.elim _ _))

private lemma secEquivOfEq_trans {Y : Scheme.{u}} (sY : Y ⟶ Spec (CommRingCat.of K))
    {U V W : Y.Opens} (h1 : U = V) (h2 : V = W) (x : Sec sY U) :
    secEquivOfEq sY h2 (secEquivOfEq sY h1 x) = secEquivOfEq sY (h1.trans h2) x :=
  congrArg (fun ψ : Γ(Y, U) ⟶ Γ(Y, W) => ψ.hom x) (presheaf_map_comp_eq _ _ _)

private abbrev p1Swap : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1

private lemma p1Swap_open_le (a : Fin (projStdCover K 1).m) :
    (projStdCover K 1).open_ a ≤
      signedPermProj K 1 p1Swap 1 ⁻¹ᵁ (projStdCover K 1).open_ (p1Swap a) := by
  let a' : Fin 2 := a
  change projOpen K 1 a' ≤ signedPermProj K 1 p1Swap 1 ⁻¹ᵁ projOpen K 1 (p1Swap a')
  rw [signedPermProj_preimage_projOpen, show p1Swap (p1Swap a') = a' from Equiv.swap_apply_self _ _ _]

private lemma p1Swap_sec_eq (α : Fin 2 → Fin 2) (i : Fin 2)
    (hle : (projStdCover K 1).inter α ≤
      signedPermProj K 1 p1Swap 1 ⁻¹ᵁ (projStdCover K 1).inter (p1Swap ∘ α)) :
    secPullback (signedPermProj_comp_sProj K 1 p1Swap 1) hle
      (p1ESec K (p1Swap ∘ α)
        (ProjSecAway.mk (projZeroEquiv K 1)
          ((mem_ProjGrad_X K 1 (p1Swap (α 0))).mul
            (mem_ProjGrad_X K 1 (p1Swap (α 1)))) 1
          (MvPolynomial.X (p1Swap (α i)) *
            MvPolynomial.X (p1Swap (α i)))
          (by simpa using ((mem_ProjGrad_X K 1 (p1Swap (α i))).mul
            (mem_ProjGrad_X K 1 (p1Swap (α i))))))) =
    p1ESec K α
      (ProjSecAway.mk (projZeroEquiv K 1)
        ((mem_ProjGrad_X K 1 (α 0)).mul (mem_ProjGrad_X K 1 (α 1))) 1
        (MvPolynomial.X (α i) * MvPolynomial.X (α i))
        (by simpa using (mem_ProjGrad_X K 1 (α i)).mul (mem_ProjGrad_X K 1 (α i)))) := by
  let σ : Equiv.Perm (Fin 2) := p1Swap
  let φ := signedPermGraded K 1 σ 1
  let pβ : MvPolynomial (Fin 2) K := MvPolynomial.X (σ (α 0)) * MvPolynomial.X (σ (α 1))
  let pα : MvPolynomial (Fin 2) K := MvPolynomial.X (α 0) * MvPolynomial.X (α 1)
  have hpβ : pβ ∈ ProjGrad K 1 (1 + 1) := (mem_ProjGrad_X K 1 (σ (α 0))).mul (mem_ProjGrad_X K 1 (σ (α 1)))
  have hpα : pα ∈ ProjGrad K 1 (1 + 1) := (mem_ProjGrad_X K 1 (α 0)).mul (mem_ProjGrad_X K 1 (α 1))
  have hφ0 : ∀ r : K, φ (projZeroEquiv K 1 r) = projZeroEquiv K 1 r :=
    fun r => (signedPermPoly K 1 σ 1).commutes r
  have hφ_prod : φ pβ = pα := by
    change signedPermPoly K 1 σ 1 (MvPolynomial.X (σ (α 0)) * MvPolynomial.X (σ (α 1))) = _
    rw [map_mul, signedPermPoly_X, signedPermPoly_X]
    simp only [Units.val_one, map_one, one_mul, Pi.one_apply, σ, p1Swap, Equiv.swap_apply_self]
    rfl
  have hopen_eq : projOpenH K 1 (φ pβ) = projOpenH K 1 pα := congrArg (projOpenH K 1) hφ_prod
  have hopen_α : projOpenH K 1 pα = (projStdCover K 1).inter α :=
    (congrArg (projOpenH K 1) (p1SimplexProd_eq K α).symm).trans
      (projStdCover_inter_eq_basicOpen K 1 α).symm
  have hopen_β : projOpenH K 1 pβ = (projStdCover K 1).inter (p1Swap ∘ α) :=
    (congrArg (projOpenH K 1) (p1SimplexProd_eq K (p1Swap ∘ α)).symm).trans
      (projStdCover_inter_eq_basicOpen K 1 (p1Swap ∘ α)).symm
  let xβ : ProjSecAway (projZeroEquiv K 1) pβ :=
    ProjSecAway.mk (projZeroEquiv K 1) hpβ 1
      (MvPolynomial.X (σ (α i)) * MvPolynomial.X (σ (α i)))
      (by simpa using (mem_ProjGrad_X K 1 (σ (α i))).mul (mem_ProjGrad_X K 1 (σ (α i))))
  let xα : ProjSecAway (projZeroEquiv K 1) pα :=
    ProjSecAway.mk (projZeroEquiv K 1) hpα 1
      (MvPolynomial.X (α i) * MvPolynomial.X (α i))
      (by simpa using (mem_ProjGrad_X K 1 (α i)).mul (mem_ProjGrad_X K 1 (α i)))
  have h1_mem : (1 : MvPolynomial (Fin 2) K) ∈ ProjGrad K 1 0 := MvPolynomial.isHomogeneous_one (Fin 2) K
  have hmul1 : φ pβ = pα * 1 := hφ_prod.trans (mul_one pα).symm
  have hres := projBasicOpenSecEquiv_res (projZeroEquiv K 1) hpα (by omega) h1_mem hmul1 hopen_eq.le xα
  have hres_eq : secEquivOfEq (sProjSpace K 1) hopen_eq.symm
        (projBasicOpenSecEquiv (projZeroEquiv K 1) hpα (by omega) xα) =
      projBasicOpenSecEquiv (projZeroEquiv K 1) (φ.map_mem hpβ) (by omega)
        (projAwayMapAlg (projZeroEquiv K 1) h1_mem hmul1 xα) :=
    (secEquivOfEq_eq_secRes K (sProjSpace K 1) hopen_eq.symm _).trans hres
  have halg : projAwayMapGraded (projZeroEquiv K 1) (projZeroEquiv K 1) φ hφ0 pβ xβ =
      projAwayMapAlg (projZeroEquiv K 1) h1_mem hmul1 xα := by
    apply HomogeneousLocalization.val_injective
    have hL : (projAwayMapGraded (projZeroEquiv K 1) (projZeroEquiv K 1) φ hφ0 pβ xβ).val =
        Localization.mk (φ (MvPolynomial.X (σ (α i)) * MvPolynomial.X (σ (α i))))
          ⟨φ pβ ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
      change (HomogeneousLocalization.Away.map φ pβ
        (HomogeneousLocalization.Away.mk (ProjGrad K 1) hpβ 1 _ _)).val = _
      rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
    have hR := val_projAwayMapAlg (projZeroEquiv K 1) hpα h1_mem hmul1 1
      (MvPolynomial.X (α i) * MvPolynomial.X (α i))
      (by simpa using (mem_ProjGrad_X K 1 (α i)).mul (mem_ProjGrad_X K 1 (α i)))
    have hnum : φ (MvPolynomial.X (σ (α i)) * MvPolynomial.X (σ (α i))) =
        MvPolynomial.X (α i) * MvPolynomial.X (α i) := by
      change signedPermPoly K 1 σ 1 (MvPolynomial.X (σ (α i)) * MvPolynomial.X (σ (α i))) = _
      rw [map_mul, signedPermPoly_X]
      simp only [Units.val_one, map_one, one_mul, Pi.one_apply, σ, p1Swap, Equiv.swap_apply_self]
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [hnum, one_pow, mul_one]
  have hm := projBasicOpenSecEquiv_map (projZeroEquiv K 1) (projZeroEquiv K 1) φ
    (irrelevant_le_map_of_graded_surj _ (signedPermGraded_surjective K 1 σ 1))
    hφ0 (signedPermProj_comp_sProj K 1 σ 1) hpβ (by omega)
    (Proj.map_preimage_basicOpen φ _ pβ).ge xβ
  have hinner : secPullback (signedPermProj_comp_sProj K 1 σ 1) (Proj.map_preimage_basicOpen φ _ pβ).ge
        (projBasicOpenSecEquiv (projZeroEquiv K 1) hpβ (by omega) xβ) =
      secEquivOfEq (sProjSpace K 1) hopen_eq.symm
        (projBasicOpenSecEquiv (projZeroEquiv K 1) hpα (by omega) xα) :=
    hm.trans ((congrArg (projBasicOpenSecEquiv (projZeroEquiv K 1) (φ.map_mem hpβ) (by omega)) halg).trans
      hres_eq.symm)
  have hstep1 := (secEquivOfEq_secPullback_eq (signedPermProj_comp_sProj K 1 σ 1)
    (Proj.map_preimage_basicOpen φ _ pβ).ge (hopen_eq.trans hopen_α) hopen_β hle
    (projBasicOpenSecEquiv (projZeroEquiv K 1) hpβ (by omega) xβ)).symm
  have hstep2 : secEquivOfEq (sProjSpace K 1) (hopen_eq.trans hopen_α)
        (secEquivOfEq (sProjSpace K 1) hopen_eq.symm
          (projBasicOpenSecEquiv (projZeroEquiv K 1) hpα (by omega) xα)) =
      secEquivOfEq (sProjSpace K 1) hopen_α
        (projBasicOpenSecEquiv (projZeroEquiv K 1) hpα (by omega) xα) :=
    secEquivOfEq_trans K (sProjSpace K 1) hopen_eq.symm (hopen_eq.trans hopen_α) _
  exact hstep1.trans ((congrArg (secEquivOfEq (sProjSpace K 1) (hopen_eq.trans hopen_α)) hinner).trans hstep2)

private lemma p1Swap_vSec_eq (α : Fin 2 → Fin 2)
    (hle : (projStdCover K 1).inter α ≤
      signedPermProj K 1 p1Swap 1 ⁻¹ᵁ (projStdCover K 1).inter (p1Swap ∘ α)) :
    secPullback (signedPermProj_comp_sProj K 1 p1Swap 1) hle (p1VSec K (p1Swap ∘ α)) = p1VSec K α :=
  p1Swap_sec_eq K α 0 hle

private lemma p1Swap_uSec_eq (α : Fin 2 → Fin 2)
    (hle : (projStdCover K 1).inter α ≤
      signedPermProj K 1 p1Swap 1 ⁻¹ᵁ (projStdCover K 1).inter (p1Swap ∘ α)) :
    secPullback (signedPermProj_comp_sProj K 1 p1Swap 1) hle (p1USec K (p1Swap ∘ α)) = p1USec K α :=
  p1Swap_sec_eq K α 1 hle

private lemma p1Cocycle11_swap (α : Fin 2 → Fin 2)
    (hle : (projStdCover K 1).inter α ≤
      signedPermProj K 1 p1Swap 1 ⁻¹ᵁ (projStdCover K 1).inter (p1Swap ∘ α)) :
    deRhamMap (secPullback (signedPermProj_comp_sProj K 1 p1Swap 1) hle) 1
      (p1Cocycle11 K (p1Swap ∘ α)) = p1Cocycle11 K α := by
  change deRhamMap (secPullback (signedPermProj_comp_sProj K 1 p1Swap 1) hle) 1
    (p1Dlog K (p1VSec K (p1Swap ∘ α)) (p1USec K (p1Swap ∘ α))) =
      p1Dlog K (p1VSec K α) (p1USec K α)
  rw [p1Dlog_map]
  exact congrArg₂ (p1Dlog K) (p1Swap_vSec_eq K α hle) (p1Swap_uSec_eq K α hle)

-- Match the dimension expression in `signedPermProj_comp_sProj`: changing this to
-- `Fin 2` forces expensive conversion through the induced cohomology pullback.
private lemma p1Canonical_swap_fixed :
    H_dR_pullback (signedPermProj_comp_sProj K 1 (Equiv.swap (0 : Fin (1 + 1)) 1) 1)
      (hProjSpace K 1) (hProjSpace K 1) (Int.ofNat 2)
      (H_dR_equiv (sProjSpace K 1) (hProjSpace K 1) (projStdCover K 1) (Int.ofNat 2)
      ((cechDeRhamComplex (sProjSpace K 1) (projStdCover K 1)).mkH (Int.ofNat 2)
        (bicomplexSingle11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1))
          (p1Cocycle11 K)) (p1Cocycle_closed_single K))) = H_dR_equiv (sProjSpace K 1) (hProjSpace K 1) (projStdCover K 1) (Int.ofNat 2)
      ((cechDeRhamComplex (sProjSpace K 1) (projStdCover K 1)).mkH (Int.ofNat 2)
        (bicomplexSingle11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1))
          (p1Cocycle11 K)) (p1Cocycle_closed_single K)) :=
  H_dR_pullback_single11_eq K (hProjSpace K 1) (projStdCover K 1)
    (signedPermProj_comp_sProj K 1 (Equiv.swap (0 : Fin (1 + 1)) 1) 1) (Equiv.swap (0 : Fin (1 + 1)) 1) (p1Swap_open_le K)
    (p1Cocycle11 K) (p1Cocycle_closed_single K)
    (fun α hle => p1Cocycle11_swap K α hle)

private noncomputable def laurentDerivFun : AddMonoidAlgebra K ℤ →ₗ[K] AddMonoidAlgebra K ℤ where
  toFun f := f.coeff.sum fun n c => AddMonoidAlgebra.single (n - 1) ((n : K) * c)
  map_add' f g := by
    change (f.coeff + g.coeff).sum (fun n c => AddMonoidAlgebra.single (n - 1) ((n : K) * c)) = _
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, AddMonoidAlgebra.single_add])
  map_smul' r f := by
    change (r • f.coeff).sum (fun n c => AddMonoidAlgebra.single (n - 1) ((n : K) * c)) =
      r • f.coeff.sum (fun n c => AddMonoidAlgebra.single (n - 1) ((n : K) * c))
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

private lemma laurentDerivFun_single (n : ℤ) (c : K) :
    laurentDerivFun K (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single (n - 1) ((n : K) * c) := by
  change (AddMonoidAlgebra.single n c).coeff.sum (fun k a => AddMonoidAlgebra.single (k - 1) ((k : K) * a)) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

private noncomputable def laurentDeriv : Derivation K (AddMonoidAlgebra K ℤ) (AddMonoidAlgebra K ℤ) where
  toLinearMap := laurentDerivFun K
  map_one_eq_zero' := by
    change laurentDerivFun K (AddMonoidAlgebra.single (0 : ℤ) (1 : K)) = 0
    rw [laurentDerivFun_single]; simp
  leibniz' f g := by
    change laurentDerivFun K (f * g) = f • laurentDerivFun K g + g • laurentDerivFun K f
    induction f using AddMonoidAlgebra.induction_on with
    | of n =>
      induction g using AddMonoidAlgebra.induction_on with
      | of k =>
        simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, AddMonoidAlgebra.single_mul_single,
          one_mul, smul_eq_mul, laurentDerivFun_single, mul_one]
        have h1 : n + (k - 1) = n + k - 1 := by omega
        have h2 : k + (n - 1) = n + k - 1 := by omega
        rw [h1, h2, ← AddMonoidAlgebra.single_add]; congr 1; push_cast; ring
      | add g₁ g₂ ih₁ ih₂ =>
        rw [mul_add, map_add, map_add, smul_add, add_smul, ih₁, ih₂]; abel
      | smul r g ih =>
        rw [mul_smul_comm, map_smul, map_smul, ih]
        simp only [smul_add, smul_eq_mul, mul_smul_comm, smul_mul_assoc]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, smul_add, add_smul, ih₁, ih₂]; abel
    | smul r f ih =>
      rw [smul_mul_assoc, map_smul, map_smul, ih]
      simp only [smul_add, smul_eq_mul, mul_smul_comm, smul_mul_assoc]

private lemma laurentDeriv_single (n : ℤ) (c : K) :
    laurentDeriv K (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single (n - 1) ((n : K) * c) :=
  laurentDerivFun_single K n c

private lemma addMonoidAlgebra_coeff_sum {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra K ℤ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private noncomputable def laurentRes : deRhamModule K (AddMonoidAlgebra K ℤ) 1 →ₗ[K] K where
  toFun ω :=
    (ExteriorAlgebra.algebraMapInv
      (interiorContraction (laurentDeriv K).liftKaehlerDifferential ω.1)).coeff (-1)
  map_add' ω₁ ω₂ := by
    change (ExteriorAlgebra.algebraMapInv (interiorContraction _ (ω₁.1 + ω₂.1))).coeff (-1) = _
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r ω := by
    have h1 : interiorContraction (laurentDeriv K).liftKaehlerDifferential (r • ω.1) =
        r • interiorContraction (laurentDeriv K).liftKaehlerDifferential ω.1 :=
      LinearMap.map_smul_of_tower _ r ω.1
    change (ExteriorAlgebra.algebraMapInv (interiorContraction _ (r • ω.1))).coeff (-1) =
      r * (ExteriorAlgebra.algebraMapInv (interiorContraction _ ω.1)).coeff (-1)
    rw [h1, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K (AddMonoidAlgebra K ℤ) (DeRhamAlg K (AddMonoidAlgebra K ℤ)),
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← Algebra.smul_def r,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private lemma laurentRes_D (g : AddMonoidAlgebra K ℤ) :
    laurentRes K ⟨ExteriorAlgebra.ι (AddMonoidAlgebra K ℤ) (KaehlerDifferential.D K (AddMonoidAlgebra K ℤ) g),
      by simp⟩ = 0 := by
  dsimp only [laurentRes, LinearMap.coe_mk, AddHom.coe_mk]
  rw [interiorContraction_ι, Derivation.liftKaehlerDifferential_comp_D, AlgHom.commutes]
  change (g.coeff.sum fun n c => AddMonoidAlgebra.single (n - 1) ((n : K) * c)).coeff (-1) = 0
  rw [Finsupp.sum, addMonoidAlgebra_coeff_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hn
  · have hn0 : n = 0 := by omega
    subst hn0; simp
  · rfl

private lemma laurentRes_mul_D (f g : AddMonoidAlgebra K ℤ) :
    laurentRes K ⟨algebraMap (AddMonoidAlgebra K ℤ) (DeRhamAlg K (AddMonoidAlgebra K ℤ)) f *
      ExteriorAlgebra.ι (AddMonoidAlgebra K ℤ) (KaehlerDifferential.D K (AddMonoidAlgebra K ℤ) g),
      by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ f (by simp)⟩ = (f * laurentDeriv K g).coeff (-1) := by
  dsimp only [laurentRes, LinearMap.coe_mk, AddHom.coe_mk]
  rw [interiorContraction_mul, interiorContraction_algebraMap, zero_mul, zero_add,
    AlgHom.commutes (deRhamParity K _), interiorContraction_ι,
    Derivation.liftKaehlerDifferential_comp_D, ← map_mul, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma laurentRes_of_poly_map (g : MvPolynomial (Fin 1) K →ₐ[K] AddMonoidAlgebra K ℤ)
    (h1 : ∀ p : MvPolynomial (Fin 1) K, (g p * laurentDeriv K (g (MvPolynomial.X 0))).coeff (-1) = 0)
    (θ : deRhamModule K (MvPolynomial (Fin 1) K) 1) :
    laurentRes K (deRhamMap g 1 θ) = 0 := by
  have hθ_mem : θ.1 ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) K)
      (M := KaehlerDifferential K (MvPolynomial (Fin 1) K))) := by
    simpa [pow_one] using θ.2
  obtain ⟨v, hv⟩ := hθ_mem
  have hv_eq : v = ((KaehlerDifferential.mvPolynomialBasis K (Fin 1)).repr v 0) •
      KaehlerDifferential.D K (MvPolynomial (Fin 1) K) (MvPolynomial.X 0) := by
    have h := ((KaehlerDifferential.mvPolynomialBasis K (Fin 1)).sum_repr v).symm
    simpa [Fin.sum_univ_one, KaehlerDifferential.mvPolynomialBasis_apply] using h
  let p : MvPolynomial (Fin 1) K := (KaehlerDifferential.mvPolynomialBasis K (Fin 1)).repr v 0
  have hθ_eq : deRhamMap g 1 θ =
      ⟨algebraMap (AddMonoidAlgebra K ℤ) (DeRhamAlg K (AddMonoidAlgebra K ℤ)) (g p) *
        ExteriorAlgebra.ι (AddMonoidAlgebra K ℤ) (KaehlerDifferential.D K (AddMonoidAlgebra K ℤ) (g (MvPolynomial.X 0))),
        by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ (g p) (by simp)⟩ := by
    apply Subtype.ext
    change deRhamAlgMap g θ.1 = _
    rw [← hv, hv_eq, map_smul, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap,
      deRhamAlgMap_ι, kaehlerMap_D]
  rw [hθ_eq, laurentRes_mul_D]
  exact h1 p

private abbrev p1Idx01 : Fin 2 → Fin 2 := ![(0 : Fin 2), (1 : Fin 2)]
private abbrev p1Idx0 : Fin 1 → Fin 2 := p1Idx01 ∘ (1 : Fin 2).succAbove
private abbrev p1Idx1 : Fin 1 → Fin 2 := p1Idx01 ∘ (0 : Fin 2).succAbove

private noncomputable def p1ToL :
    Sec (sProjSpace K 1) ((projStdCover K 1).inter p1Idx01) →ₐ[K] AddMonoidAlgebra K ℤ :=
  let L := AddMonoidAlgebra K ℤ
  let tL : L := AddMonoidAlgebra.single 1 1
  let tInv : L := AddMonoidAlgebra.single (-1) 1
  let evPoly : MvPolynomial (Fin 2) K →ₐ[K] L := MvPolynomial.aeval ![1, tL]
  have ht_mul : tL * tInv = 1 := by
    dsimp only [tL, tInv]
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  have hev_unit : IsUnit (evPoly (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact ⟨⟨tL, tInv, ht_mul, mul_comm tL tInv ▸ ht_mul⟩, rfl⟩
  let evLoc : Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) →ₐ[K] L :=
    IsLocalization.Away.liftAlgHom (MvPolynomial.X 0 * MvPolynomial.X 1) hev_unit
  let evAway : ProjSecAway (projZeroEquiv K 1) (MvPolynomial.X 0 * MvPolynomial.X 1) →ₐ[K] L :=
    { toRingHom := evLoc.toRingHom.comp (ProjSecAway.valHom (projZeroEquiv K 1) _)
      commutes' := fun c => by
        change evLoc (ProjSecAway.valHom (projZeroEquiv K 1) _ (algebraMap K _ c)) = algebraMap K L c
        have h1 : ProjSecAway.valHom (projZeroEquiv K 1) (MvPolynomial.X 0 * MvPolynomial.X 1)
            (algebraMap K _ c) = algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.C c) :=
          Localization.mk_one_eq_algebraMap (MvPolynomial.C c)
        rw [h1]
        change evLoc (algebraMap _ _ (algebraMap K _ c)) = _
        rw [← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), evLoc.commutes] }
  evAway.comp (p1ESec K p1Idx01).symm.toAlgHom

private lemma p1ToL_uSec : p1ToL K (p1USec K p1Idx01) = AddMonoidAlgebra.single 1 1 := by
  let L := AddMonoidAlgebra K ℤ
  let tL : L := AddMonoidAlgebra.single 1 1
  let tInv : L := AddMonoidAlgebra.single (-1) 1
  have ht_mul : tL * tInv = 1 := by
    dsimp only [tL, tInv]; rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  let f : MvPolynomial (Fin 2) K := MvPolynomial.X 0 * MvPolynomial.X 1
  let evPoly : MvPolynomial (Fin 2) K →ₐ[K] L := MvPolynomial.aeval ![1, tL]
  have hev_unit : IsUnit (evPoly f) := by
    dsimp only [f]
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact ⟨⟨tL, tInv, ht_mul, mul_comm tL tInv ▸ ht_mul⟩, rfl⟩
  let φ : Localization.Away f →ₐ[K] L := IsLocalization.Away.liftAlgHom f hev_unit
  have hstep : p1ToL K (p1USec K p1Idx01) =
      φ (ProjSecAway.valHom (projZeroEquiv K 1) f (p1UAlg K 0 1)) :=
    congrArg (fun z => φ (ProjSecAway.valHom (projZeroEquiv K 1) f z))
      ((p1ESec K p1Idx01).symm_apply_apply (p1UAlg K 0 1))
  have hval_mul : ProjSecAway.valHom (projZeroEquiv K 1) f (p1UAlg K 0 1) *
      algebraMap (MvPolynomial (Fin 2) K) (Localization.Away f) f =
      algebraMap (MvPolynomial (Fin 2) K) (Localization.Away f) (MvPolynomial.X 1 * MvPolynomial.X 1) := by
    have h1 : ProjSecAway.valHom (projZeroEquiv K 1) f (p1UAlg K 0 1) =
        Localization.mk (MvPolynomial.X 1 * MvPolynomial.X 1)
          ⟨f ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
      change (p1UAlg K 0 1).val = _
      dsimp only [f, p1UAlg, ProjSecAway.mk]
      exact HomogeneousLocalization.Away.val_mk _ _ _ _ _
    rw [h1, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  have hmap := congrArg φ hval_mul
  rw [map_mul] at hmap
  have hφ_eq : ∀ p : MvPolynomial (Fin 2) K,
      φ (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away f) p) = evPoly p := fun p => by
    change IsLocalization.Away.liftAlgHom f hev_unit (algebraMap _ _ p) = evPoly.toRingHom p
    rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  rw [hφ_eq, hφ_eq] at hmap
  have hf_ev : evPoly f = tL := by
    dsimp only [f, evPoly]
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  have hX1_ev : evPoly (MvPolynomial.X 1 * MvPolynomial.X 1) = tL * tL := by
    dsimp only [evPoly]
    rw [map_mul, MvPolynomial.aeval_X]; rfl
  rw [hf_ev, hX1_ev] at hmap
  have h2 := congrArg (· * tInv) hmap
  rw [mul_assoc, ht_mul, mul_one, mul_assoc, ht_mul, mul_one] at h2
  exact hstep.trans h2

private lemma p1ToL_vSec : p1ToL K (p1VSec K p1Idx01) = AddMonoidAlgebra.single (-1) 1 := by
  let tL : AddMonoidAlgebra K ℤ := AddMonoidAlgebra.single 1 1
  let tInv : AddMonoidAlgebra K ℤ := AddMonoidAlgebra.single (-1) 1
  have ht_mul : tL * tInv = 1 := by
    dsimp only [tL, tInv]; rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  have h := congrArg (p1ToL K) (p1VUSec K p1Idx01)
  rw [map_mul, map_one, p1ToL_uSec K] at h
  calc p1ToL K (p1VSec K p1Idx01) = p1ToL K (p1VSec K p1Idx01) * (tL * tInv) := by rw [ht_mul, mul_one]
    _ = (p1ToL K (p1VSec K p1Idx01) * tL) * tInv := by rw [mul_assoc]
    _ = tInv := by rw [h, one_mul]

private lemma p1ToL_chart0_res (ω : deRhamModule K (Sec (sProjSpace K 1) ((projStdCover K 1).inter p1Idx0)) 1) :
    laurentRes K (deRhamMap ((p1ToL K).comp
      (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1))) 1 ω) = 0 := by
  have hsp0 : simplexProd K 1 p1Idx0 = MvPolynomial.X 0 := by
    dsimp only [simplexProd, p1Idx0, p1Idx01]; rw [Fin.prod_univ_one]; rfl
  have hopen0 : projOpenH K 1 (MvPolynomial.X 0) = (projStdCover K 1).inter p1Idx0 :=
    (congrArg (projOpenH K 1) hsp0.symm).trans (projStdCover_inter_eq_basicOpen K 1 p1Idx0).symm
  have hopen01 : projOpenH K 1 (MvPolynomial.X 0 * MvPolynomial.X 1) = (projStdCover K 1).inter p1Idx01 :=
    (congrArg (projOpenH K 1) (p1SimplexProd_eq K p1Idx01).symm).trans
      (projStdCover_inter_eq_basicOpen K 1 p1Idx01).symm
  let e0 : Sec (sProjSpace K 1) ((projStdCover K 1).inter p1Idx0) ≃ₐ[K] MvPolynomial (Fin 1) K :=
    ((projBasicOpenSecEquiv (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) Nat.zero_lt_one).trans
      (secEquivOfEq (sProjSpace K 1) hopen0)).symm.trans (projAwayEquivPoly K 1 0)
  let g0 : MvPolynomial (Fin 1) K →ₐ[K] AddMonoidAlgebra K ℤ :=
    ((p1ToL K).comp (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1))).comp
      e0.symm.toAlgHom
  have hg0_X : g0 (MvPolynomial.X 0) = AddMonoidAlgebra.single 1 1 := by
    have hX : e0.symm (MvPolynomial.X 0) =
        secEquivOfEq (sProjSpace K 1) hopen0
          (projBasicOpenSecEquiv (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) Nat.zero_lt_one
            (ProjSecAway.mk (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) 1 (MvPolynomial.X 1)
              (by simpa using mem_ProjGrad_X K 1 1))) := by
      dsimp only [e0, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, AlgEquiv.trans_apply]
      apply congrArg (secEquivOfEq (sProjSpace K 1) hopen0)
      apply congrArg (projBasicOpenSecEquiv (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) Nat.zero_lt_one)
      apply (projAwayEquivPoly K 1 0).injective
      rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
      exact (dehomogPoly_X_succAbove K 1 0 0).symm
    have hres_u : secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1)
        (e0.symm (MvPolynomial.X 0)) = p1USec K p1Idx01 := by
      rw [hX]
      have hle : projOpenH K 1 (MvPolynomial.X 0 * MvPolynomial.X 1) ≤ projOpenH K 1 (MvPolynomial.X 0) := by
        dsimp only [projOpenH]; rw [Proj.basicOpen_mul]; exact inf_le_left
      have hres := projBasicOpenSecEquiv_res (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) Nat.zero_lt_one
        (mem_ProjGrad_X K 1 1) rfl hle
        (ProjSecAway.mk (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) 1 (MvPolynomial.X 1)
          (by simpa using mem_ProjGrad_X K 1 1))
      have hm : projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) rfl
          (ProjSecAway.mk (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) 1 (MvPolynomial.X 1)
            (by simpa using mem_ProjGrad_X K 1 1)) = p1UAlg K 0 1 := by
        apply HomogeneousLocalization.val_injective
        have h1 := val_projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) (mem_ProjGrad_X K 1 1) rfl 1
          (MvPolynomial.X 1) (by simpa using mem_ProjGrad_X K 1 1)
        have h2 : (p1UAlg K 0 1).val = Localization.mk (MvPolynomial.X 1 * MvPolynomial.X 1)
            ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
          dsimp only [p1UAlg, ProjSecAway.mk]; exact HomogeneousLocalization.Away.val_mk _ _ _ _ _
        refine h1.trans (Eq.trans ?_ h2.symm)
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      rw [hm] at hres
      exact (secEquivOfEq_secRes_eq (sProjSpace K 1) hle hopen01 hopen0 _ _).symm.trans
        (congrArg (secEquivOfEq (sProjSpace K 1) hopen01) hres)
    change p1ToL K (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1)
        (e0.symm (MvPolynomial.X 0))) = _
    rw [hres_u]
    exact p1ToL_uSec K
  have hpoly_nonneg : ∀ p : MvPolynomial (Fin 1) K, ∀ n : ℤ, n < 0 → (g0 p).coeff n = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro n hn; rw [← MvPolynomial.algebraMap_eq, g0.commutes]
      change (AddMonoidAlgebra.single (0 : ℤ) c).coeff n = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> [omega; rfl]
    | add p q hp hq =>
      intro n hn; rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp n hn, hq n hn, add_zero]
    | mul_X p i hp =>
      have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      intro n hn
      rw [map_mul, hg0_X, AddMonoidAlgebra.coeff_mul_single_apply, hp (n + -1) (by omega), zero_mul]
  have hrew : deRhamMap ((p1ToL K).comp (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1))) 1 ω =
      deRhamMap g0 1 (deRhamMap e0.toAlgHom 1 ω) := by
    rw [← deRhamMap_comp_apply]
    refine congrArg (fun φ => deRhamMap φ 1 ω) (AlgHom.ext fun a => ?_)
    exact congrArg (fun z => p1ToL K (secRes (sProjSpace K 1)
      (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1) z)) (e0.symm_apply_apply a).symm
  rw [hrew]
  refine laurentRes_of_poly_map K g0 (fun p => ?_) _
  rw [hg0_X, laurentDeriv_single]
  simp only [sub_self, Int.cast_one, one_mul]
  rw [show AddMonoidAlgebra.single (0 : ℤ) (1 : K) = 1 from rfl, mul_one]
  exact hpoly_nonneg p (-1) (by omega)

private lemma p1ToL_chart1_res (ω : deRhamModule K (Sec (sProjSpace K 1) ((projStdCover K 1).inter p1Idx1)) 1) :
    laurentRes K (deRhamMap ((p1ToL K).comp
      (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0))) 1 ω) = 0 := by
  have hsp1 : simplexProd K 1 p1Idx1 = MvPolynomial.X 1 := by
    dsimp only [simplexProd, p1Idx1, p1Idx01]; rw [Fin.prod_univ_one]; rfl
  have hopen1 : projOpenH K 1 (MvPolynomial.X 1) = (projStdCover K 1).inter p1Idx1 :=
    (congrArg (projOpenH K 1) hsp1.symm).trans (projStdCover_inter_eq_basicOpen K 1 p1Idx1).symm
  have hopen01 : projOpenH K 1 (MvPolynomial.X 0 * MvPolynomial.X 1) = (projStdCover K 1).inter p1Idx01 :=
    (congrArg (projOpenH K 1) (p1SimplexProd_eq K p1Idx01).symm).trans
      (projStdCover_inter_eq_basicOpen K 1 p1Idx01).symm
  let e1 : Sec (sProjSpace K 1) ((projStdCover K 1).inter p1Idx1) ≃ₐ[K] MvPolynomial (Fin 1) K :=
    ((projBasicOpenSecEquiv (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) Nat.zero_lt_one).trans
      (secEquivOfEq (sProjSpace K 1) hopen1)).symm.trans (projAwayEquivPoly K 1 1)
  let g1 : MvPolynomial (Fin 1) K →ₐ[K] AddMonoidAlgebra K ℤ :=
    ((p1ToL K).comp (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0))).comp
      e1.symm.toAlgHom
  have hg1_X : g1 (MvPolynomial.X 0) = AddMonoidAlgebra.single (-1) 1 := by
    have hX : e1.symm (MvPolynomial.X 0) =
        secEquivOfEq (sProjSpace K 1) hopen1
          (projBasicOpenSecEquiv (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) Nat.zero_lt_one
            (ProjSecAway.mk (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) 1 (MvPolynomial.X 0)
              (by simpa using mem_ProjGrad_X K 1 0))) := by
      dsimp only [e1, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, AlgEquiv.trans_apply]
      apply congrArg (secEquivOfEq (sProjSpace K 1) hopen1)
      apply congrArg (projBasicOpenSecEquiv (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) Nat.zero_lt_one)
      apply (projAwayEquivPoly K 1 1).injective
      rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
      exact (dehomogPoly_X_succAbove K 1 1 0).symm
    have hres_v : secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0)
        (e1.symm (MvPolynomial.X 0)) = p1VSec K p1Idx01 := by
      rw [hX]
      have hle : projOpenH K 1 (MvPolynomial.X 0 * MvPolynomial.X 1) ≤ projOpenH K 1 (MvPolynomial.X 1) := by
        dsimp only [projOpenH]; rw [Proj.basicOpen_mul]; exact inf_le_right
      have hres := projBasicOpenSecEquiv_res (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) Nat.zero_lt_one
        (mem_ProjGrad_X K 1 0) (mul_comm _ _) hle
        (ProjSecAway.mk (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) 1 (MvPolynomial.X 0)
          (by simpa using mem_ProjGrad_X K 1 0))
      have hm : projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 0) (mul_comm _ _)
          (ProjSecAway.mk (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) 1 (MvPolynomial.X 0)
            (by simpa using mem_ProjGrad_X K 1 0)) = p1VAlg K 0 1 := by
        apply HomogeneousLocalization.val_injective
        have h1 := val_projAwayMapAlg (projZeroEquiv K 1) (mem_ProjGrad_X K 1 1) (mem_ProjGrad_X K 1 0)
          (mul_comm _ _) 1 (MvPolynomial.X 0) (by simpa using mem_ProjGrad_X K 1 0)
        have h2 : (p1VAlg K 0 1).val = Localization.mk (MvPolynomial.X 0 * MvPolynomial.X 0)
            ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
          dsimp only [p1VAlg, ProjSecAway.mk]; exact HomogeneousLocalization.Away.val_mk _ _ _ _ _
        refine h1.trans (Eq.trans ?_ h2.symm)
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      rw [hm] at hres
      exact (secEquivOfEq_secRes_eq (sProjSpace K 1) hle hopen01 hopen1 _ _).symm.trans
        (congrArg (secEquivOfEq (sProjSpace K 1) hopen01) hres)
    change p1ToL K (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0)
        (e1.symm (MvPolynomial.X 0))) = _
    rw [hres_v]
    exact p1ToL_vSec K
  have hpoly_nonpos : ∀ p : MvPolynomial (Fin 1) K, ∀ n : ℤ, 0 < n → (g1 p).coeff n = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro n hn; rw [← MvPolynomial.algebraMap_eq, g1.commutes]
      change (AddMonoidAlgebra.single (0 : ℤ) c).coeff n = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> [omega; rfl]
    | add p q hp hq =>
      intro n hn; rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp n hn, hq n hn, add_zero]
    | mul_X p i hp =>
      have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      intro n hn
      rw [map_mul, hg1_X, AddMonoidAlgebra.coeff_mul_single_apply, hp (n + -(-1)) (by omega), zero_mul]
  have hrew : deRhamMap ((p1ToL K).comp (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0))) 1 ω =
      deRhamMap g1 1 (deRhamMap e1.toAlgHom 1 ω) := by
    rw [← deRhamMap_comp_apply]
    refine congrArg (fun φ => deRhamMap φ 1 ω) (AlgHom.ext fun a => ?_)
    exact congrArg (fun z => p1ToL K (secRes (sProjSpace K 1)
      (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0) z)) (e1.symm_apply_apply a).symm
  rw [hrew]
  refine laurentRes_of_poly_map K g1 (fun p => ?_) _
  rw [hg1_X, laurentDeriv_single, AddMonoidAlgebra.coeff_mul_single_apply]
  rw [hpoly_nonpos p ((-1 : ℤ) + -(-1 - 1)) (by omega), zero_mul]

private lemma laurentRes_diff_zero (ω : deRhamModule K (AddMonoidAlgebra K ℤ) 0) :
    laurentRes K (deRhamDiff K (AddMonoidAlgebra K ℤ) 0 ω) = 0 := by
  have hg_ex : ∃ f : AddMonoidAlgebra K ℤ, ω.1 = algebraMap (AddMonoidAlgebra K ℤ) (DeRhamAlg K (AddMonoidAlgebra K ℤ)) f := by
    have aux : ∀ x : DeRhamAlg K (AddMonoidAlgebra K ℤ),
        x ∈ ⋀[AddMonoidAlgebra K ℤ]^0 (KaehlerDifferential K (AddMonoidAlgebra K ℤ)) →
        ∃ f : AddMonoidAlgebra K ℤ, x = algebraMap (AddMonoidAlgebra K ℤ) (DeRhamAlg K (AddMonoidAlgebra K ℤ)) f := by
      intro x hx
      rw [← ExteriorAlgebra.ιMulti_span_fixedDegree (AddMonoidAlgebra K ℤ) 0] at hx
      refine Submodule.span_induction (p := fun y _ => ∃ f : AddMonoidAlgebra K ℤ,
          y = algebraMap (AddMonoidAlgebra K ℤ) (DeRhamAlg K (AddMonoidAlgebra K ℤ)) f) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨_, rfl⟩; exact ⟨1, by simp [ExteriorAlgebra.ιMulti_apply]⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ + f₂, by rw [map_add]⟩
      · rintro r _ _ ⟨f, rfl⟩; exact ⟨r * f, by rw [map_mul, ← Algebra.smul_def]⟩
    exact aux ω.1 ω.2
  obtain ⟨f, hf_eq⟩ := hg_ex
  have hd_eq : deRhamDiff K (AddMonoidAlgebra K ℤ) 0 ω =
      ⟨ExteriorAlgebra.ι (AddMonoidAlgebra K ℤ) (KaehlerDifferential.D K (AddMonoidAlgebra K ℤ) f),
        by simp⟩ := by
    apply Subtype.ext
    change deRhamTotalDiff K (AddMonoidAlgebra K ℤ) ω.1 = _
    rw [hf_eq, deRhamTotalDiff_algebraMap]
  rw [hd_eq]; exact laurentRes_D K f

private lemma single11_not_totD {B : KBicomplex.{u, u} K}
    (L : B.obj 1 1 →ₗ[K] K) (x : B.obj 1 1) (hx : L x ≠ 0)
    (hH : ∀ z : B.obj 0 1, L (B.dH 0 1 z) = 0)
    (hV : ∀ z : B.obj 1 0, L (B.dV 1 0 z) = 0)
    (η : B.totObj 1) :
    B.totD 1 η 1 1 ⟨rfl⟩ ≠ bicomplexSingle11 K B x 1 1 ⟨rfl⟩ := by
  intro h
  have he := congrArg L h
  rw [KBicomplex.totD_succ_succ, bicomplexSingle11_11, map_add, map_zsmul,
    hH, hV, smul_zero, add_zero] at he
  exact hx he.symm

private lemma laurentRes_dlog_eq_one {R : Type u} [CommRing R] [Algebra K R]
    (g : R →ₐ[K] AddMonoidAlgebra K ℤ) (v u : R)
    (hu : g u = AddMonoidAlgebra.single 1 1)
    (hv : g v = AddMonoidAlgebra.single (-1) 1) :
    laurentRes K (deRhamMap g 1 (p1Dlog K v u)) = 1 := by
  rw [p1Dlog_map K g v u, hu, hv]
  change laurentRes K ⟨algebraMap _ _ (AddMonoidAlgebra.single (-1) 1) *
    ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (AddMonoidAlgebra.single 1 1)), _⟩ = 1
  rw [laurentRes_mul_D, laurentDeriv_single]
  simp only [sub_self, Int.cast_one, one_mul]
  rw [show AddMonoidAlgebra.single (0 : ℤ) (1 : K) = 1 from rfl, mul_one,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

private def p1Pair :
    (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).obj 1 1 →ₗ[K] K where
  toFun c := laurentRes K (deRhamMap (p1ToL K) 1 (c p1Idx01))
  map_add' a b := by
    change laurentRes K (deRhamMap (p1ToL K) 1 (a p1Idx01 + b p1Idx01)) = _
    rw [map_add, map_add]
  map_smul' r a := by
    change laurentRes K (deRhamMap (p1ToL K) 1 (r • a p1Idx01)) = _
    rw [map_smul, map_smul, RingHom.id_apply]

private lemma p1Pair_apply
    (c : (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).obj 1 1) :
    p1Pair K c = laurentRes K (deRhamMap (p1ToL K) 1 (c p1Idx01)) := rfl

private lemma p1Cocycle11_apply (α : Fin 2 → Fin 2) :
    p1Cocycle11 K α = p1Dlog K (p1VSec K α) (p1USec K α) := rfl

private lemma p1Pair_cocycle : p1Pair K (p1Cocycle11 K) = 1 := by
  rw [p1Pair_apply K, p1Cocycle11_apply K]
  exact laurentRes_dlog_eq_one K (p1ToL K) (p1VSec K p1Idx01) (p1USec K p1Idx01)
    (p1ToL_uSec K) (p1ToL_vSec K)

private lemma p1Pair_dH
    (z : (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).obj 0 1) :
    p1Pair K ((cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).dH 0 1 z) = 0 := by
  rw [p1Pair_apply K]
  change laurentRes K (deRhamMap (p1ToL K) 1 (deRhamDiff K _ 0 (z p1Idx01))) = 0
  rw [deRhamMap_diff (p1ToL K) 0]
  exact laurentRes_diff_zero K _

private lemma p1Pair_face0
    (y : (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).obj 1 0) : laurentRes K (deRhamMap (p1ToL K) 1 (deRhamMap (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0)) 1
      (y (p1Idx01 ∘ (0 : Fin 2).succAbove)))) = 0 := by
  rw [← deRhamMap_comp_apply (p1ToL K)
    (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 0)) 1]
  exact p1ToL_chart1_res K (y (p1Idx01 ∘ (0 : Fin 2).succAbove))

private lemma p1Pair_face1
    (y : (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).obj 1 0) : laurentRes K (deRhamMap (p1ToL K) 1 (deRhamMap (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1)) 1
      (y (p1Idx01 ∘ (1 : Fin 2).succAbove)))) = 0 := by
  rw [← deRhamMap_comp_apply (p1ToL K)
    (secRes (sProjSpace K 1) (opensInter_le_face (projStdCover K 1).open_ p1Idx01 1)) 1]
  exact p1ToL_chart0_res K (y (p1Idx01 ∘ (1 : Fin 2).succAbove))

private lemma p1Pair_dV
    (y : (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).obj 1 0) :
    p1Pair K ((cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).dV 1 0 y) = 0 := by
  rw [p1Pair_apply K]
  change laurentRes K (deRhamMap (p1ToL K) 1
    (∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
      deRhamMap (secRes (sProjSpace K 1)
        (opensInter_le_face (projStdCover K 1).open_ p1Idx01 k)) 1
        (y (p1Idx01 ∘ k.succAbove)))) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
  rw [map_add, map_neg, map_add, map_neg, p1Pair_face0 K y, p1Pair_face1 K y, neg_zero, add_zero]

private lemma p1Cocycle_not_totD
    (η : (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).totObj 1) :
    (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)).totD 1 η 1 1 ⟨rfl⟩ ≠
      bicomplexSingle11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1))
        (p1Cocycle11 K) 1 1 ⟨rfl⟩ :=
  single11_not_totD K
    (B := cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1))
    (p1Pair K) (p1Cocycle11 K) (by rw [p1Pair_cocycle]; exact one_ne_zero)
    (p1Pair_dH K) (p1Pair_dV K) η

private lemma p1Canonical_ne_zero :
    (H_dR_equiv (sProjSpace K 1) (hProjSpace K 1) (projStdCover K 1) (Int.ofNat 2)
      ((cechDeRhamComplex (sProjSpace K 1) (projStdCover K 1)).mkH (Int.ofNat 2)
        (bicomplexSingle11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1))
          (p1Cocycle11 K)) (p1Cocycle_closed_single K))) ≠ 0 :=
  H_dR_mkH_two_ne_zero_of_not_totD K
    (X := ProjSpace K 1) (sX := sProjSpace K 1) (hProjSpace K 1) (projStdCover K 1)
    (bicomplexSingle11 K (cechDeRhamBicomplex (sProjSpace K 1) (projStdCover K 1)) (p1Cocycle11 K))
    (p1Cocycle_closed_single K) (p1Cocycle_not_totD K)

private lemma H_dR_pullback_eq_id_of_fixed {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (n : ℤ)
    (e : H_dR sX hX n ≃ₗ[K] K) (v : H_dR sX hX n) (hv : v ≠ 0)
    {f : X ⟶ X} (hf : f ≫ sX = sX)
    (hT : H_dR_pullback hf hX hX n v = v) :
    H_dR_pullback hf hX hX n = LinearMap.id :=
  linearMap_eq_id_of_equiv_field_of_fixed K e v hv (H_dR_pullback hf hX hX n) hT

/-- On `ℙ¹_K`, the coordinate swap `X 0 ↔ X 1` acts as `+id` on `H^2(ℙ¹_K)`! -/
theorem p1_swap_H2_eq_id [CharZero K] :
    H_dR_pullback (signedPermProj_comp_sProj K 1 (Equiv.swap 0 1) 1)
      (hProjSpace K 1) (hProjSpace K 1) (Int.ofNat 2) = LinearMap.id :=
  H_dR_pullback_eq_id_of_fixed K (sProjSpace K 1) (hProjSpace K 1) (Int.ofNat 2)
    (H_dR_ProjSpace_even_equiv K 1 1 le_rfl) _ (p1Canonical_ne_zero K)
    (signedPermProj_comp_sProj K 1 (Equiv.swap 0 1) 1) (p1Canonical_swap_fixed K)

end GeneralProjSpace

section P5Generic

open CategoryTheory AlgebraicGeometry QcrSymbols QcrGriffithsBridge QcrGriffithsBridge.Symmetry

/-- Ambient projective 5-space `ℙ⁵_K` over `K = QcrSymbols.GenericField`. -/
abbrev P5_K : Scheme.{0} := ProjSpace GenericField 5

/-- Structure morphism `sP5 : P5_K ⟶ Spec GenericField`. -/
def sP5 : P5_K ⟶ Spec (CommRingCat.of GenericField) := sProjSpace GenericField 5

/-- Nonempty finite affine cover witness for `P5_K`. -/
lemma hP5 : Nonempty (FinAffineCover P5_K) := hProjSpace GenericField 5

/-- `H^5(ℙ⁵_K) = 0`! -/
theorem H5_P5_subsingleton : Subsingleton (H_dR sP5 hP5 5) :=
  H_dR_ProjSpace_odd_subsingleton GenericField 5 2

/-- Coordinate permutation of `g : Symmetry.H` as an `Equiv.Perm (Fin 6)`. -/
def H_coordPerm (g : Symmetry.H) : Equiv.Perm (Fin 6) where
  toFun := Symmetry.coordinateIndex g
  invFun := Symmetry.coordinateIndex g⁻¹
  left_inv i := by
    have h := AlgHom.congr_fun (Symmetry.polynomialAction_mul g⁻¹ g) (MvPolynomial.X i)
    rw [inv_mul_cancel, Symmetry.polynomialAction_one] at h
    simp only [AlgHom.id_apply, AlgHom.comp_apply, Symmetry.polynomialAction_X, map_mul,
      Symmetry.polynomialAction_C] at h
    have hev := congrArg (MvPolynomial.eval (Pi.single i (1 : GenericField))) h
    simp only [MvPolynomial.eval_X, Pi.single_eq_same, map_mul, MvPolynomial.eval_C] at hev
    by_contra hne
    rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero] at hev
    exact one_ne_zero hev
  right_inv i := by
    have h := AlgHom.congr_fun (Symmetry.polynomialAction_mul g g⁻¹) (MvPolynomial.X i)
    rw [mul_inv_cancel, Symmetry.polynomialAction_one] at h
    simp only [AlgHom.id_apply, AlgHom.comp_apply, Symmetry.polynomialAction_X, map_mul,
      Symmetry.polynomialAction_C] at h
    have hev := congrArg (MvPolynomial.eval (Pi.single i (1 : GenericField))) h
    simp only [MvPolynomial.eval_X, Pi.single_eq_same, map_mul, MvPolynomial.eval_C] at hev
    by_contra hne
    rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero] at hev
    exact one_ne_zero hev

/-- Coordinate sign unit of `g : Symmetry.H` as a unit in `GenericFieldˣ`. -/
def H_coordSign (g : Symmetry.H) (i : Fin 6) : GenericFieldˣ :=
  Symmetry.signUnit (Symmetry.coordinateSign g i)

lemma signedPermPoly_eq_polynomialAction (g : Symmetry.H) :
    (signedPermPoly GenericField 5 (H_coordPerm g) (H_coordSign g)).toAlgHom =
      Symmetry.polynomialAction g := by
  apply MvPolynomial.algHom_ext; intro i
  rw [AlgEquiv.coe_toAlgHom, signedPermPoly_X, Symmetry.polynomialAction_X]
  rfl

/-- Graded endomorphism of `ProjGrad GenericField 5` matching `Symmetry.polynomialAction g`. -/
def H_gradedAction (g : Symmetry.H) : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5 :=
  signedPermGraded GenericField 5 (H_coordPerm g) (H_coordSign g)

lemma H_gradedAction_one : H_gradedAction 1 = GradedRingHom.id (ProjGrad GenericField 5) := by
  apply GradedRingHom.ext; intro p
  change (signedPermPoly GenericField 5 (H_coordPerm 1) (H_coordSign 1)).toAlgHom p = p
  rw [signedPermPoly_eq_polynomialAction, Symmetry.polynomialAction_one]; rfl

lemma H_gradedAction_mul (g h : Symmetry.H) :
    H_gradedAction (g * h) = (H_gradedAction g).comp (H_gradedAction h) := by
  apply GradedRingHom.ext; intro p
  change (signedPermPoly GenericField 5 (H_coordPerm (g * h)) (H_coordSign (g * h))).toAlgHom p =
    (signedPermPoly GenericField 5 (H_coordPerm g) (H_coordSign g)).toAlgHom
      ((signedPermPoly GenericField 5 (H_coordPerm h) (H_coordSign h)).toAlgHom p)
  simp only [signedPermPoly_eq_polynomialAction, Symmetry.polynomialAction_mul, AlgHom.comp_apply]

/-- Projective automorphism of `P5_K` induced by `g : Symmetry.H`. -/
def H_projAction (g : Symmetry.H) : P5_K ⟶ P5_K :=
  signedPermProj GenericField 5 (H_coordPerm g) (H_coordSign g)

lemma H_projAction_comp_sP5 (g : Symmetry.H) : H_projAction g ≫ sP5 = sP5 :=
  signedPermProj_comp_sProj GenericField 5 (H_coordPerm g) (H_coordSign g)

lemma H_projAction_one : H_projAction 1 = 𝟙 P5_K := by
  dsimp only [H_projAction, signedPermProj]
  have aux : ∀ (φ : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5)
      (hφ : φ = GradedRingHom.id _)
      (hirr : HomogeneousIdeal.irrelevant (ProjGrad GenericField 5) ≤
        (HomogeneousIdeal.irrelevant (ProjGrad GenericField 5)).map φ),
      Proj.map φ hirr = 𝟙 P5_K := by
    intro φ hφ hirr; subst hφ; exact Proj.map_id
  exact aux _ H_gradedAction_one _

lemma H_projAction_mul (g h : Symmetry.H) :
    H_projAction (g * h) = H_projAction g ≫ H_projAction h := by
  dsimp only [H_projAction, signedPermProj]
  rw [← Proj.map_comp]
  have aux : ∀ (φ₁ φ₂ : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5) (hφ : φ₁ = φ₂)
      (h1 : HomogeneousIdeal.irrelevant (ProjGrad GenericField 5) ≤
        (HomogeneousIdeal.irrelevant (ProjGrad GenericField 5)).map φ₁)
      (h2 : HomogeneousIdeal.irrelevant (ProjGrad GenericField 5) ≤
        (HomogeneousIdeal.irrelevant (ProjGrad GenericField 5)).map φ₂),
      Proj.map φ₁ h1 = Proj.map φ₂ h2 := by
    intro φ₁ φ₂ hφ h1 h2; subst hφ; rfl
  exact aux _ _ (H_gradedAction_mul g h) _ _

/-- Left `H`-representation on `H_dR sP5 hP5 n` for any `n : ℤ`. -/
def H_P5_Rep (n : ℤ) : Symmetry.H →* Module.End GenericField (H_dR sP5 hP5 n) where
  toFun g := H_dR_pullback (H_projAction_comp_sP5 g) hP5 hP5 n
  map_one' := by
    have aux : ∀ (f : P5_K ⟶ P5_K) (hf : f = 𝟙 P5_K) (hs : f ≫ sP5 = sP5),
        H_dR_pullback hs hP5 hP5 n = LinearMap.id := by
      intro f hf hs; subst hf; exact H_dR_pullback_id sP5 hP5 n
    exact aux _ H_projAction_one _
  map_mul' g h := by
    have aux : ∀ (f : P5_K ⟶ P5_K) (hf : f = H_projAction g ≫ H_projAction h) (hs : f ≫ sP5 = sP5),
        H_dR_pullback hs hP5 hP5 n =
          (H_dR_pullback (H_projAction_comp_sP5 g) hP5 hP5 n).comp
            (H_dR_pullback (H_projAction_comp_sP5 h) hP5 hP5 n) := by
      intro f hf hs; subst hf
      exact H_dR_pullback_comp (H_projAction_comp_sP5 g) (H_projAction_comp_sP5 h) hP5 hP5 hP5 n
    exact aux _ (H_projAction_mul g h) _

/-- `exchange 0` acts as `id` on `H^6(P5_K)` (by descending 3 fixed hyperplanes `5, 4, 2` to `ℙ²`)! -/
theorem H_P5_Rep_6_exchange0 : H_P5_Rep 6 (Symmetry.exchange 0) = 1 := by
  change H_dR_pullback (H_projAction_comp_sP5 (Symmetry.exchange 0)) hP5 hP5 6 = 1
  dsimp only [H_projAction_comp_sP5, sP5]
  rw [Module.End.one_eq_id]
  have h5 : H_coordPerm (Symmetry.exchange 0) 5 = 5 := by
    change Symmetry.coordinateIndex (Symmetry.exchange 0) 5 = 5
    rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 4 5 _ h5 _ 4 ?_
  let σ4 := permRestrict 4 5 (H_coordPerm (Symmetry.exchange 0)) h5
  have h4 : σ4 4 = 4 := by
    apply Fin.succAbove_right_injective (p := (5 : Fin 6))
    rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 0) 4 = 4
    rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 3 4 σ4 h4 _ 2 ?_
  let σ3 := permRestrict 3 4 σ4 h4
  have h2 : σ3 2 = 2 := by
    apply Fin.succAbove_right_injective (p := (4 : Fin 5))
    rw [succAbove_permRestrict]
    apply Fin.succAbove_right_injective (p := (5 : Fin 6))
    rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 0) 2 = 2
    rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 2 2 σ3 h2 _ 0 ?_
  exact H_dR_ProjSpace_pullback_zero_eq_id GenericField 2 _

/-- **`H^6(ℙ⁵_K)[χ] = 0`**: the `χ`-character projector kills `H^6(ℙ⁵_K)`! -/
theorem H6_P5_chi_eq_zero (x : H_dR sP5 hP5 6) :
    Symmetry.characterAverage (H_P5_Rep 6) x = 0 := by
  have h1 := LinearMap.congr_fun (Symmetry.twistedRepresentation_average (H_P5_Rep 6) (Symmetry.exchange 0)) x
  have htw : Symmetry.twistedRepresentation (H_P5_Rep 6) (Symmetry.exchange 0) = -1 := by
    change ((Symmetry.chi (Symmetry.exchange 0) : GenericFieldˣ) : GenericField) • H_P5_Rep 6 (Symmetry.exchange 0) = -1
    rw [Symmetry.chi_exchange, H_P5_Rep_6_exchange0, Units.val_neg, Units.val_one, neg_smul, one_smul]
  rw [htw, neg_one_mul, LinearMap.neg_apply] at h1
  have h2 : (2 : GenericField) • Symmetry.characterAverage (H_P5_Rep 6) x = 0 := by
    rw [two_smul]
    have hneg := congrArg (· + Symmetry.characterAverage (H_P5_Rep 6) x) h1
    simpa [neg_add_cancel] using hneg.symm
  have h2ne : (2 : GenericField) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

/-- Top de Rham trace isomorphism `traceP5 : H^{10}(ℙ⁵_K) ≃ₗ[GenericField] GenericField`. -/
def traceP5 : H_dR sP5 hP5 10 ≃ₗ[GenericField] GenericField :=
  H_dR_ProjSpace_even_equiv GenericField 5 5 le_rfl

private lemma H_P5_Rep_10_diag (g : Symmetry.H) (hperm : Symmetry.coordinateIndex g = id) :
    H_P5_Rep 10 g = 1 := by
  have h1 : H_coordPerm g = 1 := by
    apply Equiv.ext; intro i; change Symmetry.coordinateIndex g i = i; rw [hperm]; rfl
  change H_dR_pullback (H_projAction_comp_sP5 g) hP5 hP5 10 = 1
  dsimp only [H_projAction_comp_sP5, sP5]
  rw [Module.End.one_eq_id]
  have aux : ∀ (τ : Equiv.Perm (Fin 6)) (hτ : τ = 1),
      H_dR_pullback (signedPermProj_comp_sProj GenericField 5 τ (H_coordSign g))
        (hProjSpace GenericField 5) (hProjSpace GenericField 5) (Int.ofNat 10) = LinearMap.id := by
    intro τ hτ; subst hτ; exact signedPermProj_diag_eq_id GenericField 5 5 le_rfl (H_coordSign g)
  exact aux _ h1

private lemma H_P5_Rep_10_exchange0 : H_P5_Rep 10 (Symmetry.exchange 0) = 1 := by
  have hε : H_coordSign (Symmetry.exchange 0) = 1 := by
    funext i
    change Symmetry.signUnit (Symmetry.coordinateSign (Symmetry.exchange 0) i) = 1
    rw [Symmetry.coordinateSign_exchange 0, Pi.zero_apply, Symmetry.signUnit_zero]
  change H_dR_pullback (H_projAction_comp_sP5 (Symmetry.exchange 0)) hP5 hP5 10 = 1
  dsimp only [H_projAction_comp_sP5, sP5]
  rw [Module.End.one_eq_id]
  have h5 : H_coordPerm (Symmetry.exchange 0) 5 = 5 := by
    change Symmetry.coordinateIndex (Symmetry.exchange 0) 5 = 5
    rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 4 5 _ h5 _ 8 ?_
  let σ4 := permRestrict 4 5 (H_coordPerm (Symmetry.exchange 0)) h5
  have h4 : σ4 4 = 4 := by
    apply Fin.succAbove_right_injective (p := (5 : Fin 6))
    rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 0) 4 = 4
    rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 3 4 σ4 h4 _ 6 ?_
  let σ3 := permRestrict 3 4 σ4 h4
  have h2 : σ3 2 = 2 := by
    apply Fin.succAbove_right_injective (p := (4 : Fin 5)); rw [succAbove_permRestrict]
    apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 0) 2 = 2
    rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 2 2 σ3 h2 _ 4 ?_
  let σ2 := permRestrict 2 2 σ3 h2
  have h1 : σ2 1 = 1 := by
    apply Fin.succAbove_right_injective (p := (2 : Fin 4)); rw [succAbove_permRestrict]
    apply Fin.succAbove_right_injective (p := (4 : Fin 5)); rw [succAbove_permRestrict]
    apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 0) 1 = 1
    rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 1 1 σ2 h1 _ 2 ?_
  let σ1 := permRestrict 1 1 σ2 h1
  have hσ1 : σ1 = Equiv.swap 0 1 := by
    apply Equiv.ext; intro j; fin_cases j
    · apply Fin.succAbove_right_injective (p := (1 : Fin 3)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (2 : Fin 4)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (4 : Fin 5)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
      change Symmetry.coordinateIndex (Symmetry.exchange 0) 0 = 3
      rw [Symmetry.coordinateIndex_exchange_zero]; rfl
    · apply Fin.succAbove_right_injective (p := (1 : Fin 3)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (2 : Fin 4)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (4 : Fin 5)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
      change Symmetry.coordinateIndex (Symmetry.exchange 0) 3 = 0
      rw [Symmetry.coordinateIndex_exchange_zero]; rfl
  have hε1 : (fun j : Fin 2 => H_coordSign (Symmetry.exchange 0)
      ((5 : Fin 6).succAbove ((4 : Fin 5).succAbove ((2 : Fin 4).succAbove ((1 : Fin 3).succAbove j))))) = 1 := by
    funext j; rw [hε]; rfl
  have aux : ∀ (τ : Equiv.Perm (Fin 2)) (δ : Fin 2 → GenericFieldˣ) (hτ : τ = Equiv.swap 0 1) (hδ : δ = 1),
      H_dR_pullback (signedPermProj_comp_sProj GenericField 1 τ δ)
        (hProjSpace GenericField 1) (hProjSpace GenericField 1) (Int.ofNat 2) = LinearMap.id := by
    intro τ δ hτ hδ; subst hτ; subst hδ; exact p1_swap_H2_eq_id GenericField
  exact aux _ _ hσ1 hε1

private lemma H_P5_Rep_10_exchange1 : H_P5_Rep 10 (Symmetry.exchange 1) = 1 := by
  have hε : H_coordSign (Symmetry.exchange 1) = 1 := by
    funext i
    change Symmetry.signUnit (Symmetry.coordinateSign (Symmetry.exchange 1) i) = 1
    rw [Symmetry.coordinateSign_exchange 1, Pi.zero_apply, Symmetry.signUnit_zero]
  change H_dR_pullback (H_projAction_comp_sP5 (Symmetry.exchange 1)) hP5 hP5 10 = 1
  dsimp only [H_projAction_comp_sP5, sP5]
  rw [Module.End.one_eq_id]
  have h5 : H_coordPerm (Symmetry.exchange 1) 5 = 5 := by
    change Symmetry.coordinateIndex (Symmetry.exchange 1) 5 = 5
    rw [Symmetry.coordinateIndex_exchange_one]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 4 5 _ h5 _ 8 ?_
  let σ4 := permRestrict 4 5 (H_coordPerm (Symmetry.exchange 1)) h5
  have h3 : σ4 3 = 3 := by
    apply Fin.succAbove_right_injective (p := (5 : Fin 6))
    rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 1) 3 = 3
    rw [Symmetry.coordinateIndex_exchange_one]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 3 3 σ4 h3 _ 6 ?_
  let σ3 := permRestrict 3 3 σ4 h3
  have h2 : σ3 2 = 2 := by
    apply Fin.succAbove_right_injective (p := (3 : Fin 5)); rw [succAbove_permRestrict]
    apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 1) 2 = 2
    rw [Symmetry.coordinateIndex_exchange_one]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 2 2 σ3 h2 _ 4 ?_
  let σ2 := permRestrict 2 2 σ3 h2
  have h0 : σ2 0 = 0 := by
    apply Fin.succAbove_right_injective (p := (2 : Fin 4)); rw [succAbove_permRestrict]
    apply Fin.succAbove_right_injective (p := (3 : Fin 5)); rw [succAbove_permRestrict]
    apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
    change Symmetry.coordinateIndex (Symmetry.exchange 1) 0 = 0
    rw [Symmetry.coordinateIndex_exchange_one]; rfl
  refine signedPermProj_eq_id_of_fixed_hyperplane GenericField 1 0 σ2 h0 _ 2 ?_
  let σ1 := permRestrict 1 0 σ2 h0
  have hσ1 : σ1 = Equiv.swap 0 1 := by
    apply Equiv.ext; intro j; fin_cases j
    · apply Fin.succAbove_right_injective (p := (0 : Fin 3)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (2 : Fin 4)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (3 : Fin 5)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
      change Symmetry.coordinateIndex (Symmetry.exchange 1) 1 = 4
      rw [Symmetry.coordinateIndex_exchange_one]; rfl
    · apply Fin.succAbove_right_injective (p := (0 : Fin 3)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (2 : Fin 4)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (3 : Fin 5)); rw [succAbove_permRestrict]
      apply Fin.succAbove_right_injective (p := (5 : Fin 6)); rw [succAbove_permRestrict]
      change Symmetry.coordinateIndex (Symmetry.exchange 1) 4 = 1
      rw [Symmetry.coordinateIndex_exchange_one]; rfl
  have hε1 : (fun j : Fin 2 => H_coordSign (Symmetry.exchange 1)
      ((5 : Fin 6).succAbove ((3 : Fin 5).succAbove ((2 : Fin 4).succAbove ((0 : Fin 3).succAbove j))))) = 1 := by
    funext j; rw [hε]; rfl
  have aux : ∀ (τ : Equiv.Perm (Fin 2)) (δ : Fin 2 → GenericFieldˣ) (hτ : τ = Equiv.swap 0 1) (hδ : δ = 1),
      H_dR_pullback (signedPermProj_comp_sProj GenericField 1 τ δ)
        (hProjSpace GenericField 1) (hProjSpace GenericField 1) (Int.ofNat 2) = LinearMap.id := by
    intro τ δ hτ hδ; subst hτ; subst hδ; exact p1_swap_H2_eq_id GenericField
  exact aux _ _ hσ1 hε1

/-- Every `g : Symmetry.H` acts trivially (`= 1`) on `H^{10}(ℙ⁵_K)`! -/
theorem H_P5_Rep_10_eq_one (g : Symmetry.H) : H_P5_Rep 10 g = 1 := by
  rw [← Symmetry.generatorWord_eq g]
  simp only [Symmetry.generatorWord, map_mul, map_pow,
    H_P5_Rep_10_diag (Symmetry.pairedSign 0) (Symmetry.coordinateIndex_pairedSign 0),
    H_P5_Rep_10_diag (Symmetry.pairedSign 1) (Symmetry.coordinateIndex_pairedSign 1),
    H_P5_Rep_10_diag (Symmetry.pairedSign 2) (Symmetry.coordinateIndex_pairedSign 2),
    H_P5_Rep_10_diag Symmetry.ySign Symmetry.coordinateIndex_ySign,
    H_P5_Rep_10_exchange0, H_P5_Rep_10_exchange1, one_pow, mul_one]

/-- `traceP5` is strictly `H`-invariant: `traceP5 (H_P5_Rep 10 g z) = traceP5 z`! -/
theorem traceP5_H_invariant (g : Symmetry.H) (z : H_dR sP5 hP5 10) :
    traceP5 (H_P5_Rep 10 g z) = traceP5 z := by
  rw [H_P5_Rep_10_eq_one g, one_apply_eq_self]

end P5Generic

end ProjSpaceCohomology

end QcrHypersurfaceResidue
