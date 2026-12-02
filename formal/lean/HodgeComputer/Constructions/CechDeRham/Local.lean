import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Concrete Čech–de Rham Local Theory & Affine Exactness

Over an arbitrary commutative base ring `K`, this module establishes:
1. **Étale base change & localization of exterior powers of Kähler differentials:**
   - `deRhamAlgBaseChange : B ⊗[A] DeRhamAlg K A ≃ₐ[B] DeRhamAlg K B` for formally étale `A → B`.
   - `deRhamModuleBaseChange : B ⊗[A] deRhamModule K A p ≃ₗ[B] deRhamModule K B p`.
   - `isLocalizedModule_deRhamModule`: for `IsLocalization M B`, `Ω^p_{B/K}` is the localization
     of `Ω^p_{A/K}` at `M`.
2. **Diamond-free `K`-algebra of scheme sections `Sec sX U`** on any `K`-scheme
   `sX : X ⟶ Spec (CommRingCat.of K)`, with functorial restriction `secRes` and pullback
   `secPullback`, plus localization on `X.basicOpen f` for affine opens.
3. **Presheaf Čech complex & affine acyclicity** (`CechAugExact`):
   - `cechAugExact_of_split`: exactness when `W ≤ V i₀` (explicit contracting homotopy).
   - `cechAugExact_of_basicOpen`: exactness for principal basic-open covers `{X.basicOpen (s i)}`
     of an affine open `W` (uniform-exponent partition-of-unity argument).
   - `cechAugExact_of_affine`: exactness for ANY finite affine open cover of an affine open `W`
     on a separated `K`-scheme (refinement by finite basic-open cover + double-Čech bicomplex
     via `KBicomplex.augToTot_isQuasiIso` and `KBicomplex.augRowToTot_isQuasiIso`).
-/

noncomputable section

open scoped TensorProduct DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: Étale Base Change & Localization of `deRhamModule K A p` -/

section BaseChange

variable (K : Type u) [CommRing K]
variable (A B : Type u) [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

lemma deRhamMap_smul {K' : Type u} [CommRing K'] {A' B' : Type v} [CommRing A'] [CommRing B']
    [Algebra K' A'] [Algebra K' B'] (f : A' →ₐ[K'] B') (p : ℕ) (a : A')
    (ω : deRhamModule K' A' p) :
    deRhamMap f p (a • ω) = f a • deRhamMap f p ω := by
  ext
  change deRhamAlgMap f (a • ω.1) = f a • deRhamAlgMap f ω.1
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

/-- `A`-linear pushforward `Ω^p_{A/K} →ₗ[A] Ω^p_{B/K}` along `IsScalarTower K A B`. -/
def deRhamMapA (p : ℕ) : deRhamModule K A p →ₗ[A] deRhamModule K B p where
  toFun := deRhamMap (IsScalarTower.toAlgHom K A B) p
  map_add' := map_add _
  map_smul' a ω := by
    change deRhamMap (IsScalarTower.toAlgHom K A B) p (a • ω) =
      algebraMap A B a • deRhamMap (IsScalarTower.toAlgHom K A B) p ω
    exact deRhamMap_smul (IsScalarTower.toAlgHom K A B) p a ω

@[simp]
lemma deRhamMapA_apply (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMapA K A B p ω = deRhamMap (IsScalarTower.toAlgHom K A B) p ω := rfl

/-- An equivalence of `B`-modules induces an `AlgEquiv` of their exterior algebras. -/
def exteriorAlgebraEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) :
    ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R N where
  __ := ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι R).comp e.toLinearMap, fun _ =>
    ExteriorAlgebra.ι_sq_zero _⟩
  invFun := ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι R).comp e.symm.toLinearMap, fun _ =>
    ExteriorAlgebra.ι_sq_zero _⟩
  left_inv x := by
    change ExteriorAlgebra.lift R _ (ExteriorAlgebra.lift R _ x) = x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a => simp
    | ι m => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  right_inv y := by
    change ExteriorAlgebra.lift R _ (ExteriorAlgebra.lift R _ y) = y
    induction y using ExteriorAlgebra.induction with
    | algebraMap a => simp
    | ι n => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]

lemma exteriorAlgebraEquiv_ι {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) (m : M) :
    exteriorAlgebraEquiv e (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (e m) :=
  ExteriorAlgebra.lift_ι_apply R ((ExteriorAlgebra.ι R).comp e.toLinearMap)
    (fun _ => ExteriorAlgebra.ι_sq_zero _) m

/-- Canonical `B`-algebra isomorphism `B ⊗[A] ⋀• Ω[A⁄K] ≃ₐ[B] ⋀• Ω[B⁄K]` for formally étale
`A → B`. -/
def deRhamAlgBaseChange [Algebra.FormallyEtale A B] :
    B ⊗[A] DeRhamAlg K A ≃ₐ[B] DeRhamAlg K B :=
  (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) B).trans
    (exteriorAlgebraEquiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B))

lemma deRhamAlgBaseChange_tmul [Algebra.FormallyEtale A B] (b : B) (x : DeRhamAlg K A) :
    deRhamAlgBaseChange K A B (b ⊗ₜ[A] x) =
      b • deRhamAlgMap (IsScalarTower.toAlgHom K A B) x := by
  have h1 : ∀ y : DeRhamAlg K A,
      deRhamAlgBaseChange K A B (1 ⊗ₜ[A] y) =
        deRhamAlgMap (IsScalarTower.toAlgHom K A B) y := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap a =>
      have htmul : (1 : B) ⊗ₜ[A] algebraMap A (DeRhamAlg K A) a =
          algebraMap B (B ⊗[A] DeRhamAlg K A) (algebraMap A B a) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply]
      rw [htmul, AlgEquiv.commutes, deRhamAlgMap_algebraMap]
      rfl
    | ι ω =>
      rw [deRhamAlgBaseChange, AlgEquiv.trans_apply, ExteriorAlgebra.baseChangeEquiv_apply,
          exteriorAlgebraEquiv_ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
          KaehlerDifferential.mapBaseChange_tmul, one_smul, deRhamAlgMap_ι]
      congr 1
      have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨a, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D]; rfl
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro a u _ hu
        rw [map_smul, kaehlerMap_smul, hu, ← algebraMap_smul B a]
        rfl
    | add u v hu hv =>
      rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
    | mul u v hu hv =>
      have hmul : (1 : B) ⊗ₜ[A] (u * v) = ((1 : B) ⊗ₜ[A] u) * ((1 : B) ⊗ₜ[A] v) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul, map_mul, map_mul, hu, hv]
  have hsmul : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsmul, map_smul, h1 x]

/-- Degree-`p` `A`-linear projection `⋀• Ω[A⁄K] →ₗ[A] ⋀^p Ω[A⁄K]` from the `ℕ`-grading. -/
def deRhamModuleProj (p : ℕ) : DeRhamAlg K A →ₗ[A] deRhamModule K A p :=
  (DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p).comp
    (ExteriorAlgebra.GradedAlgebra.liftι A (KaehlerDifferential K A)).toLinearMap

@[simp]
lemma deRhamModuleProj_coe (p : ℕ) (x : deRhamModule K A p) :
    deRhamModuleProj K A p x.1 = x := by
  change DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p
    (ExteriorAlgebra.GradedAlgebra.liftι A (KaehlerDifferential K A) x.1) = x
  rw [ExteriorAlgebra.GradedAlgebra.liftι_eq A (KaehlerDifferential K A) p x]
  exact DirectSum.component.lof_self A p x

/-- Forward base-change map `B ⊗[A] Ω^p_{A/K} →ₗ[B] Ω^p_{B/K}`. -/
def deRhamModuleBaseChangeFwd (p : ℕ) :
    B ⊗[A] deRhamModule K A p →ₗ[B] deRhamModule K B p :=
  (deRhamMapA K A B p).liftBaseChange B

lemma deRhamModuleBaseChangeFwd_tmul (p : ℕ) (b : B) (x : deRhamModule K A p) :
    deRhamModuleBaseChangeFwd K A B p (b ⊗ₜ[A] x) =
      b • deRhamMap (IsScalarTower.toAlgHom K A B) p x := rfl

lemma deRhamModuleBaseChangeFwd_surjective [Algebra.FormallyEtale A B] (p : ℕ) :
    Function.Surjective (deRhamModuleBaseChangeFwd K A B p) := by
  rw [← LinearMap.range_eq_top]
  have h1 : ∀ y : DeRhamAlg K B, y ∈ ⋀[B]^p (KaehlerDifferential K B) →
      ∃ t : B ⊗[A] deRhamModule K A p, (deRhamModuleBaseChangeFwd K A B p t).1 = y := by
    intro y hy
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree B p] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, rfl⟩
      -- Express each `v i ∈ Ω[B⁄K]` via `B ⊗[A] Ω[A⁄K] ≃ Ω[B⁄K]` and expand by multilinearity.
      have hgen : ∀ (k : ℕ) (w : Fin k → KaehlerDifferential K B),
          ∃ t : B ⊗[A] deRhamModule K A k,
            (deRhamModuleBaseChangeFwd K A B k t).1 = ExteriorAlgebra.ιMulti B k w := by
        intro k
        induction k with
        | zero =>
          intro w
          refine ⟨1 ⊗ₜ[A] ⟨1, ?_⟩, ?_⟩
          · have : (1 : DeRhamAlg K A) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
              simp [ExteriorAlgebra.ιMulti_apply]
            rw [this]
            exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
          · simp [deRhamModuleBaseChangeFwd_tmul, ExteriorAlgebra.ιMulti_apply]
        | succ k ih =>
          intro w
          obtain ⟨t₀, ht₀⟩ := ih (Fin.tail w)
          have hw0 : w 0 ∈ Submodule.span B
              (Set.range (KaehlerDifferential.map K K A B)) := by
            have hsurj := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B).surjective
            obtain ⟨z, hz⟩ := hsurj (w 0)
            rw [← hz]
            clear hz
            induction z using TensorProduct.inductionOn with
            | tmul b ω =>
              rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
                  KaehlerDifferential.mapBaseChange_tmul]
              exact Submodule.smul_mem _ b (Submodule.subset_span ⟨ω, rfl⟩)
            | add u v hu hv =>
              rw [map_add]
              exact Submodule.add_mem _ hu hv
          have hstep : ∀ ω ∈ Submodule.span B (Set.range (KaehlerDifferential.map K K A B)),
              ∃ t : B ⊗[A] deRhamModule K A (k + 1),
                (deRhamModuleBaseChangeFwd K A B (k + 1) t).1 =
                  ExteriorAlgebra.ι B ω * ExteriorAlgebra.ιMulti B k (Fin.tail w) := by
            intro ω hω
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
            · rintro _ ⟨η, rfl⟩
              have hwedge : ∀ u : B ⊗[A] deRhamModule K A k,
                  ∃ t : B ⊗[A] deRhamModule K A (k + 1),
                    (deRhamModuleBaseChangeFwd K A B (k + 1) t).1 =
                      ExteriorAlgebra.ι B (KaehlerDifferential.map K K A B η) *
                        (deRhamModuleBaseChangeFwd K A B k u).1 := by
                intro u
                induction u using TensorProduct.inductionOn with
                | tmul b x =>
                  have hη : ExteriorAlgebra.ι A η ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
                  have hmul : ExteriorAlgebra.ι A η * x.1 ∈
                      ⋀[A]^(k + 1) (KaehlerDifferential K A) := by
                    have hm := SetLike.GradedMul.mul_mem hη x.2
                    rwa [show 1 + k = k + 1 by omega] at hm
                  refine ⟨b ⊗ₜ[A] ⟨ExteriorAlgebra.ι A η * x.1, hmul⟩, ?_⟩
                  change b • deRhamAlgMap (IsScalarTower.toAlgHom K A B)
                      (ExteriorAlgebra.ι A η * x.1) =
                    ExteriorAlgebra.ι B (KaehlerDifferential.map K K A B η) *
                      (b • deRhamAlgMap (IsScalarTower.toAlgHom K A B) x.1)
                  rw [map_mul, deRhamAlgMap_ι, mul_smul_comm]
                  congr 3
                  have hmem : η ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
                    rw [KaehlerDifferential.span_range_derivation]; trivial
                  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
                  · rintro _ ⟨a, rfl⟩
                    rw [kaehlerMap_D, KaehlerDifferential.map_D]; rfl
                  · simp
                  · intro r s _ _ hr hs; simp [map_add, hr, hs]
                  · intro a r _ hr
                    rw [kaehlerMap_smul, map_smul, hr, ← algebraMap_smul B a]; rfl
                | add u₁ u₂ hu₁ hu₂ =>
                  obtain ⟨t₁, ht₁⟩ := hu₁
                  obtain ⟨t₂, ht₂⟩ := hu₂
                  refine ⟨t₁ + t₂, ?_⟩
                  simp only [map_add, Submodule.coe_add, ht₁, ht₂, mul_add]
              obtain ⟨t, ht⟩ := hwedge t₀
              exact ⟨t, ht.trans (by rw [ht₀])⟩
            · exact ⟨0, by simp⟩
            · intro ω₁ ω₂ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
              refine ⟨t₁ + t₂, ?_⟩
              simp only [map_add, Submodule.coe_add, ht₁, ht₂, add_mul]
            · intro b ω₁ _ ⟨t₁, ht₁⟩
              refine ⟨b • t₁, ?_⟩
              simp only [map_smul, SetLike.val_smul, ht₁, smul_mul_assoc]
          obtain ⟨t, ht⟩ := hstep (w 0) hw0
          refine ⟨t, ht.trans ?_⟩
          simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.prod_cons, Fin.tail]
      exact hgen p v
    · exact ⟨0, by simp⟩
    · intro u v _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact ⟨t₁ + t₂, by simp [map_add, ht₁, ht₂]⟩
    · intro b u _ ⟨t₁, ht₁⟩
      exact ⟨b • t₁, by simp [map_smul, ht₁]⟩
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨t, ht⟩ := h1 y.1 y.2
  exact ⟨t, Subtype.ext ht⟩

/-- Canonical `B`-linear isomorphism `B ⊗[A] Ω^p_{A/K} ≃ₗ[B] Ω^p_{B/K}` for formally étale
`A → B`. -/
def deRhamModuleBaseChange [Algebra.FormallyEtale A B] (p : ℕ) :
    B ⊗[A] deRhamModule K A p ≃ₗ[B] deRhamModule K B p := by
  let fwd := deRhamModuleBaseChangeFwd K A B p
  let bwd : deRhamModule K B p →ₗ[B] B ⊗[A] deRhamModule K A p :=
    ((deRhamModuleProj K A p).baseChange B).comp
      ((deRhamAlgBaseChange K A B).symm.toLinearMap.comp
        (⋀[B]^p (KaehlerDifferential K B)).subtype)
  have hleft : ∀ t : B ⊗[A] deRhamModule K A p, bwd (fwd t) = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul b x =>
      change ((deRhamModuleProj K A p).baseChange B)
          ((deRhamAlgBaseChange K A B).symm
            (b • deRhamAlgMap (IsScalarTower.toAlgHom K A B) x.1)) = b ⊗ₜ[A] x
      rw [← deRhamAlgBaseChange_tmul K A B b x.1, AlgEquiv.symm_apply_apply,
          LinearMap.baseChange_tmul, deRhamModuleProj_coe]
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv]
  refine LinearEquiv.ofBijective fwd ⟨?_, deRhamModuleBaseChangeFwd_surjective K A B p⟩
  exact Function.LeftInverse.injective hleft

lemma deRhamModuleBaseChange_tmul [Algebra.FormallyEtale A B] (p : ℕ) (b : B)
    (x : deRhamModule K A p) :
    deRhamModuleBaseChange K A B p (b ⊗ₜ[A] x) =
      b • deRhamMap (IsScalarTower.toAlgHom K A B) p x := rfl

/-- If `B` is a localization of `A` at `M`, then `Ω^p_{B/K}` is the localization of `Ω^p_{A/K}`
at `M`. -/
theorem isLocalizedModule_deRhamModule (M : Submonoid A) [IsLocalization M B] (p : ℕ) :
    IsLocalizedModule M (deRhamMapA K A B p) := by
  have _ : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  refine (isLocalizedModule_iff_isBaseChange M B (deRhamMapA K A B p)).mpr ?_
  change Function.Bijective _
  convert (deRhamModuleBaseChange K A B p).bijective using 1
  change _ = ((deRhamModuleBaseChange K A B p).toLinearMap.restrictScalars A :
      B ⊗[A] deRhamModule K A p → _)
  congr!

end BaseChange

/-! ## Part 2: Diamond-Free `K`-Algebra of Scheme Sections & Localization on `basicOpen` -/

section SchemeSections

variable {K : Type u} [CommRing K]

/-- Sections `Γ(X, U)` wrapped with the canonical `K`-algebra structure induced by
`sX : X ⟶ Spec (CommRingCat.of K)`, avoiding `Algebra` typeclass diamonds on `Γ(X, U)`. -/
def Sec {X : Scheme.{u}} (_sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) : Type u :=
  Γ(X, U)

instance Sec.commRing {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    CommRing (Sec sX U) :=
  inferInstanceAs (CommRing Γ(X, U))

lemma le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ => trivial

/-- Canonical structure ring hom `K →+* Sec sX U`. -/
def secStrHom {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    K →+* Sec sX U :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ U (le_preimage_top sX U)).hom

instance Sec.algebra {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    Algebra K (Sec sX U) :=
  (secStrHom sX U).toAlgebra

/-- Ring equivalence identifying `Sec sX U` with `Γ(X, U)`. -/
def secToΓ {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    Sec sX U ≃+* Γ(X, U) :=
  RingEquiv.refl _

/-- Functorial `K`-algebra restriction `Sec sX V →ₐ[K] Sec sX U` for `U ≤ V`. -/
def secRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U ≤ V) : Sec sX V →ₐ[K] Sec sX U where
  toRingHom := (X.presheaf.map (homOfLE h).op).hom
  commutes' k := by
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      sX.appLE ⊤ V (le_preimage_top sX V) ≫ X.presheaf.map (homOfLE h).op).hom k =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ U (le_preimage_top sX U)).hom k
    rw [Scheme.Hom.appLE_map]

lemma secRes_id {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    secRes sX (le_refl U) = AlgHom.id K (Sec sX U) := by
  ext a
  change (X.presheaf.map (𝟙 (op U))).hom a = a
  rw [X.presheaf.map_id]
  rfl

lemma secRes_comp {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) :
    (secRes sX hUV).comp (secRes sX hVW) = secRes sX (hUV.trans hVW) := by
  ext a
  change (X.presheaf.map (homOfLE hVW).op ≫ X.presheaf.map (homOfLE hUV).op).hom a = _
  rw [← X.presheaf.map_comp]
  rfl

/-- Functorial `K`-algebra pullback `Sec sY U →ₐ[K] Sec sX V` along a `K`-morphism
`f : X ⟶ Y` (`f ≫ sY = sX`) for `V ≤ f ⁻¹ᵁ U`. -/
def secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) :
    Sec sY U →ₐ[K] Sec sX V where
  toRingHom := (f.appLE U V hVU).hom
  commutes' k := by
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      sY.appLE ⊤ U (le_preimage_top sY U) ≫ f.appLE U V hVU).hom k =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ V (le_preimage_top sX V)).hom k
    have hcomp : sY.appLE ⊤ U (le_preimage_top sY U) ≫ f.appLE U V hVU =
        sX.appLE ⊤ V (le_preimage_top sX V) := by
      rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
          ← Category.assoc, ← Scheme.Hom.comp_app]
      subst hf
      rfl
    rw [hcomp]

/-- Algebraic `p`-forms on an open subset `U` of `(X, sX)`. -/
abbrev deRhamSec {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (p : ℕ) : Type u :=
  deRhamModule K (Sec sX U) p

/-- Restriction map on algebraic `p`-forms `Ω^p(V) →ₗ[K] Ω^p(U)` for `U ≤ V`. -/
abbrev deRhamSecRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U ≤ V) (p : ℕ) :
    deRhamSec sX V p →ₗ[K] deRhamSec sX U p :=
  deRhamMap (secRes sX h) p

lemma deRhamSecRes_id {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (p : ℕ) :
    deRhamSecRes sX (le_refl U) p = LinearMap.id := by
  rw [deRhamSecRes, secRes_id, deRhamMap_id]

lemma deRhamSecRes_comp {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (p : ℕ) :
    (deRhamSecRes sX hUV p).comp (deRhamSecRes sX hVW p) =
      deRhamSecRes sX (hUV.trans hVW) p := by
  rw [deRhamSecRes, deRhamSecRes, ← deRhamMap_comp, secRes_comp]

lemma deRhamSecRes_comp_apply {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (p : ℕ) (ω : deRhamSec sX W p) :
    deRhamSecRes sX hUV p (deRhamSecRes sX hVW p ω) =
      deRhamSecRes sX (hUV.trans hVW) p ω :=
  LinearMap.congr_fun (deRhamSecRes_comp sX hUV hVW p) ω

lemma deRhamSecRes_smul {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U ≤ V) (p : ℕ) (a : Sec sX V) (ω : deRhamSec sX V p) :
    deRhamSecRes sX h p (a • ω) = secRes sX h a • deRhamSecRes sX h p ω :=
  deRhamMap_smul (secRes sX h) p a ω

/-- Transport `IsLocalization` between two `Algebra` instances with the same `algebraMap`,
avoiding expensive definitional-equality unfolding of scheme presheaf maps. -/
private lemma isLocalization_of_algebraMap_eq {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) (a₁ a₂ : Algebra R S)
    (h : ∀ r, @algebraMap R S _ _ a₁ r = @algebraMap R S _ _ a₂ r)
    (hL : @IsLocalization R _ M S _ a₁) : @IsLocalization R _ M S _ a₂ := by
  let _ := a₂
  refine ⟨fun y => by simpa [← h y.1] using @IsLocalization.map_units R _ M S _ a₁ hL y,
          fun z => by
            obtain ⟨⟨x, s⟩, hxs⟩ := @IsLocalization.surj R _ M S _ a₁ hL z
            exact ⟨⟨x, s⟩, by simpa [← h s.1, ← h x] using hxs⟩,
          fun {x y} hxy => by
            have hxy' : @algebraMap R S _ _ a₁ x = @algebraMap R S _ _ a₁ y := by
              simpa [h] using hxy
            exact @IsLocalization.exists_of_eq R _ M S _ a₁ hL x y hxy'⟩

/-- Surjectivity of denominator-cleared restriction from an affine open `U` to `X.basicOpen f`. -/
lemma deRhamSec_basicOpen_surj {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U) (p : ℕ)
    (y : deRhamSec sX (X.basicOpen (secToΓ sX U f)) p) :
    ∃ (n : ℕ) (x : deRhamSec sX U p),
      (secRes sX (X.basicOpen_le (secToΓ sX U f)) f) ^ n • y =
        deRhamSecRes sX (X.basicOpen_le (secToΓ sX U f)) p x := by
  let V : X.Opens := X.basicOpen (secToΓ sX U f)
  have hVU : V ≤ U := X.basicOpen_le (secToΓ sX U f)
  let algRes : Algebra (Sec sX U) (Sec sX V) := (secRes sX hVU).toRingHom.toAlgebra
  let _ := algRes
  have _ : IsScalarTower K (Sec sX U) (Sec sX V) :=
    IsScalarTower.of_algebraMap_eq fun k => ((secRes sX hVU).commutes k).symm
  have _ : IsLocalization.Away f (Sec sX V) :=
    isLocalization_of_algebraMap_eq (Submonoid.powers f)
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX U f))).op).hom.toAlgebra
      algRes (fun _ => rfl) (hU.isLocalization_basicOpen (secToΓ sX U f))
  have _ : IsLocalizedModule.Away f (deRhamMapA K (Sec sX U) (Sec sX V) p) :=
    isLocalizedModule_deRhamModule K (Sec sX U) (Sec sX V) (Submonoid.powers f) p
  obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj (deRhamMapA K (Sec sX U) (Sec sX V) p) f y
  refine ⟨n, x, ?_⟩
  have hsmul : (f ^ n : Sec sX U) • y = (secRes sX hVU f) ^ n • y := by
    rw [← algebraMap_smul (Sec sX V) (f ^ n) y, map_pow]
    rfl
  have hmap : deRhamMapA K (Sec sX U) (Sec sX V) p x = deRhamSecRes sX hVU p x := by
    have halg : IsScalarTower.toAlgHom K (Sec sX U) (Sec sX V) = secRes sX hVU := by
      ext a; rfl
    rw [deRhamMapA_apply, halg]
  rw [← hsmul, hx, hmap]

/-- Elements of `Ω^p(U)` vanishing on `X.basicOpen f` are annihilated by a power of `f`. -/
lemma deRhamSec_basicOpen_exists_of_eq_zero {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U) (p : ℕ)
    (x : deRhamSec sX U p)
    (hx : deRhamSecRes sX (X.basicOpen_le (secToΓ sX U f)) p x = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  let V : X.Opens := X.basicOpen (secToΓ sX U f)
  have hVU : V ≤ U := X.basicOpen_le (secToΓ sX U f)
  let algRes : Algebra (Sec sX U) (Sec sX V) := (secRes sX hVU).toRingHom.toAlgebra
  let _ := algRes
  have _ : IsScalarTower K (Sec sX U) (Sec sX V) :=
    IsScalarTower.of_algebraMap_eq fun k => ((secRes sX hVU).commutes k).symm
  have _ : IsLocalization.Away f (Sec sX V) :=
    isLocalization_of_algebraMap_eq (Submonoid.powers f)
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX U f))).op).hom.toAlgebra
      algRes (fun _ => rfl) (hU.isLocalization_basicOpen (secToΓ sX U f))
  have _ : IsLocalizedModule.Away f (deRhamMapA K (Sec sX U) (Sec sX V) p) :=
    isLocalizedModule_deRhamModule K (Sec sX U) (Sec sX V) (Submonoid.powers f) p
  have halg : IsScalarTower.toAlgHom K (Sec sX U) (Sec sX V) = secRes sX hVU := by
    ext a; rfl
  have hx' : deRhamMapA K (Sec sX U) (Sec sX V) p x = deRhamMapA K (Sec sX U) (Sec sX V) p 0 := by
    rw [map_zero, deRhamMapA_apply, halg]
    exact hx
  obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq f hx'
  exact ⟨n, by simpa using hn⟩

/-- Transported version of `deRhamSec_basicOpen_surj` for any `V = X.basicOpen f`. -/
lemma deRhamSec_eq_basicOpen_surj {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U)
    (hV : V = X.basicOpen (secToΓ sX U f)) (hVU : V ≤ U) (p : ℕ)
    (y : deRhamSec sX V p) :
    ∃ (n : ℕ) (x : deRhamSec sX U p),
      (secRes sX hVU f) ^ n • y = deRhamSecRes sX hVU p x := by
  subst hV
  exact deRhamSec_basicOpen_surj sX hU f p y

/-- Transported version of `deRhamSec_basicOpen_exists_of_eq_zero` for any `V = X.basicOpen f`. -/
lemma deRhamSec_eq_basicOpen_exists_of_eq_zero {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U)
    (hV : V = X.basicOpen (secToΓ sX U f)) (hVU : V ≤ U) (p : ℕ)
    (x : deRhamSec sX U p) (hx : deRhamSecRes sX hVU p x = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  subst hV
  exact deRhamSec_basicOpen_exists_of_eq_zero sX hU f p x hx

end SchemeSections

/-! ## Part 3: Presheaf Čech Complex & Affine Exactness -/

section CechExact

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Finite intersection `V_{α 0} ∩ ... ∩ V_{α q}` for a tuple `α : Fin (q + 1) → Fin m`. -/
def opensInter {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (α : Fin (q + 1) → Fin m) : X.Opens :=
  ⨅ k : Fin (q + 1), V (α k)

lemma opensInter_le {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (α : Fin (q + 1) → Fin m)
    (k : Fin (q + 1)) : opensInter V α ≤ V (α k) :=
  iInf_le (fun j => V (α j)) k

lemma opensInter_le_face {m : ℕ} (V : Fin m → X.Opens) {q : ℕ}
    (α : Fin (q + 2) → Fin m) (k : Fin (q + 2)) :
    opensInter V α ≤ opensInter V (α ∘ k.succAbove) :=
  le_iInf fun j => iInf_le (fun i => V (α i)) (k.succAbove j)

lemma opensInter_cons_le {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (i : Fin m)
    (α : Fin (q + 1) → Fin m) : opensInter V (Fin.cons i α) ≤ opensInter V α :=
  le_iInf fun k => opensInter_le V (Fin.cons i α) k.succ

lemma opensInter_cons_le_head {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (i : Fin m)
    (α : Fin (q + 1) → Fin m) :
    opensInter V (Fin.cons i α) ≤ opensInter V (fun _ : Fin 1 => i) :=
  le_iInf fun _ => opensInter_le V (Fin.cons i α) 0

lemma opensInter_le_of_le {m : ℕ} {V : Fin m → X.Opens} {W : X.Opens}
    (hVW : ∀ i, V i ≤ W) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ W :=
  (opensInter_le V α 0).trans (hVW (α 0))

lemma mem_opensInter {m : ℕ} (V : Fin m → X.Opens) {q : ℕ} (α : Fin (q + 1) → Fin m) (x : X) :
    x ∈ opensInter V α ↔ ∀ k : Fin (q + 1), x ∈ V (α k) := by
  refine ⟨fun hx k => opensInter_le V α k hx, fun hx => ?_⟩
  let W : X.Opens := ⟨⋂ k : Fin (q + 1), (V (α k) : Set X),
    isOpen_iInter_of_finite fun k => (V (α k)).isOpen⟩
  have hW : W ≤ opensInter V α :=
    le_iInf fun k y hy => Set.mem_iInter.mp hy k
  exact hW (Set.mem_iInter.mpr hx)

/-- Degree-`q` Čech cochains for `p`-forms with respect to a finite open family `V`. -/
def cechObj {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) : Type u :=
  (α : Fin (q + 1) → Fin m) → deRhamSec sX (opensInter V α) p

lemma deRhamSecRes_cech_congr {m : ℕ} (V : Fin m → X.Opens) {p q : ℕ}
    (c : cechObj sX V p q) {U : X.Opens} {α₁ α₂ : Fin (q + 1) → Fin m}
    (hα : α₁ = α₂) (h₁ : U ≤ opensInter V α₁) (h₂ : U ≤ opensInter V α₂) :
    deRhamSecRes sX h₁ p (c α₁) = deRhamSecRes sX h₂ p (c α₂) := by
  subst hα; rfl

instance cechObj.addCommGroup {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    AddCommGroup (cechObj sX V p q) :=
  Pi.addCommGroup

instance cechObj.module {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    Module K (cechObj sX V p q) :=
  Pi.module _ _ K

/-- Čech coboundary `δ^q : C^q(V, Ω^p) →ₗ[K] C^{q+1}(V, Ω^p)`. -/
def cechDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    cechObj sX V p q →ₗ[K] cechObj sX V p (q + 1) where
  toFun c α :=
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face V α k) p (c (α ∘ k.succAbove))
  map_add' c₁ c₂ := by
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c₁ (α ∘ k.succAbove) + c₂ (α ∘ k.succAbove)) =
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c₁ (α ∘ k.succAbove))) +
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c₂ (α ∘ k.succAbove)))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (r • c (α ∘ k.succAbove)) =
      r • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V α k) p (c (α ∘ k.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_comm]

/-- Helper: `predAbove (j.succAbove i)` recovers `i`. -/
private lemma predAbove_succAbove_swap {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (i.predAbove j).predAbove (j.succAbove i) = i := by
  ext
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private lemma parity_swap_succAbove_predAbove {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (-1 : ℤ) ^ ((j.succAbove i).1 + (i.predAbove j).1) = -(-1 : ℤ) ^ (j.1 + i.1) := by
  by_cases h : i.castSucc < j
  · have h1 : (j.succAbove i).1 = i.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
    have h2 : (i.predAbove j).1 = j.1 - 1 := by
      rw [Fin.predAbove_of_castSucc_lt _ _ h]; rfl
    have hlt : i.1 < j.1 := h
    rw [h1, h2]
    have hsum : j.1 + i.1 = (i.1 + (j.1 - 1)) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one, neg_neg]
  · have hle : j ≤ i.castSucc := not_lt.mp h
    have h1 : (j.succAbove i).1 = i.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have h2 : (i.predAbove j).1 = j.1 := by rw [Fin.predAbove_of_le_castSucc _ _ hle]; rfl
    rw [h1, h2]
    have hsum : i.1 + 1 + j.1 = (j.1 + i.1) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one]

/-- `δ^{q+1} ∘ δ^q = 0` for the Čech coboundary (characteristic-free via involution pairing). -/
lemma cechDiff_comp_cechDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    (cechDiff sX V p (q + 1)).comp (cechDiff sX V p q) = 0 := by
  refine LinearMap.ext fun c => ?_
  funext α
  change ∑ j : Fin (q + 3), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (opensInter_le_face V α j) p
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (opensInter_le_face V (α ∘ j.succAbove) i) p
            (c ((α ∘ j.succAbove) ∘ i.succAbove))) = 0
  have hterm : ∀ (j : Fin (q + 3)) (i : Fin (q + 2)),
      (-1 : ℤ) ^ j.1 • deRhamSecRes sX (opensInter_le_face V α j) p
        ((-1 : ℤ) ^ i.1 • deRhamSecRes sX (opensInter_le_face V (α ∘ j.succAbove) i) p
          (c ((α ∘ j.succAbove) ∘ i.succAbove))) =
      (-1 : ℤ) ^ (j.1 + i.1) •
        deRhamSecRes sX
          ((opensInter_le_face V α j).trans (opensInter_le_face V (α ∘ j.succAbove) i)) p
          (c (α ∘ j.succAbove ∘ i.succAbove)) := by
    intro j i
    rw [map_zsmul, smul_smul, ← pow_add, deRhamSecRes_comp_apply]
    rfl
  simp_rw [map_sum, Finset.smul_sum, hterm]
  rw [← Fintype.sum_prod_type']
  let f : Fin (q + 3) × Fin (q + 2) → deRhamSec sX (opensInter V α) p := fun ji =>
    (-1 : ℤ) ^ (ji.1.1 + ji.2.1) •
      deRhamSecRes sX
        ((opensInter_le_face V α ji.1).trans (opensInter_le_face V (α ∘ ji.1.succAbove) ji.2)) p
        (c (α ∘ ji.1.succAbove ∘ ji.2.succAbove))
  change ∑ ji : Fin (q + 3) × Fin (q + 2), f ji = 0
  let sA : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun ji => ji.2.castSucc < ji.1
  let sB : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun ji => ¬ (ji.2.castSucc < ji.1)
  have hsplit : ∑ ji : Fin (q + 3) × Fin (q + 2), f ji = (∑ ji ∈ sA, f ji) + (∑ ji ∈ sB, f ji) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ji => ji.2.castSucc < ji.1) f).symm
  rw [hsplit]
  have hbij : ∑ ji ∈ sB, f ji = ∑ ji ∈ sA, f (ji.1.succAbove ji.2, ji.2.predAbove ji.1) := by
    refine (Finset.sum_bij (fun ji _ => (ji.1.succAbove ji.2, ji.2.predAbove ji.1)) ?_ ?_ ?_ ?_).symm
    · intro ji hji
      simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
      have h1 : (ji.1.succAbove ji.2).1 = ji.2.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hji]; rfl
      have h2 : (ji.2.predAbove ji.1).1 = ji.1.1 - 1 := by
        rw [Fin.predAbove_of_castSucc_lt _ _ hji]; rfl
      have hlt : ji.2.1 < ji.1.1 := hji
      change ¬ ((ji.2.predAbove ji.1).1 < (ji.1.succAbove ji.2).1)
      omega
    · intro ji₁ _ ji₂ _ heq
      have h1 : ji₁.1.succAbove ji₁.2 = ji₂.1.succAbove ji₂.2 := congrArg Prod.fst heq
      have h2 : ji₁.2.predAbove ji₁.1 = ji₂.2.predAbove ji₂.1 := congrArg Prod.snd heq
      ext
      · have := congrArg₂ Fin.succAbove h1 h2
        simpa [Fin.succAbove_succAbove_predAbove] using congrArg Fin.val this
      · have := congrArg₂ Fin.predAbove h2 h1
        simpa [predAbove_succAbove_swap] using congrArg Fin.val this
    · intro ji hji
      refine ⟨(ji.1.succAbove ji.2, ji.2.predAbove ji.1), ?_, ?_⟩
      · simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
        have hle : ji.1 ≤ ji.2.castSucc := not_lt.mp hji
        have h1 : (ji.1.succAbove ji.2).1 = ji.2.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
        have h2 : (ji.2.predAbove ji.1).1 = ji.1.1 := by
          rw [Fin.predAbove_of_le_castSucc _ _ hle]; rfl
        change (ji.2.predAbove ji.1).1 < (ji.1.succAbove ji.2).1
        have hle' : ji.1.1 ≤ ji.2.1 := hle
        omega
      · exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (predAbove_succAbove_swap _ _)
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ji _ => ?_
  dsimp only [f]
  have hcomp : α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove =
      α ∘ ji.1.succAbove ∘ ji.2.succAbove := by
    funext k
    exact congrArg α (Fin.succAbove_succAbove_succAbove_predAbove ji.1 ji.2 k)
  have hres :
      deRhamSecRes sX
          ((opensInter_le_face V α (ji.1.succAbove ji.2)).trans
            (opensInter_le_face V (α ∘ (ji.1.succAbove ji.2).succAbove) (ji.2.predAbove ji.1))) p
          (c (α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove)) =
      deRhamSecRes sX
          ((opensInter_le_face V α ji.1).trans (opensInter_le_face V (α ∘ ji.1.succAbove) ji.2)) p
          (c (α ∘ ji.1.succAbove ∘ ji.2.succAbove)) :=
    deRhamSecRes_cech_congr sX V c hcomp _ _
  rw [hres, parity_swap_succAbove_predAbove, neg_smul, add_neg_cancel]

/-- Pure coherent Čech cochain complex `C•(V, Ω^p)`. -/
def cechCohomComplex {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) : KComplex.{u, u} K :=
  KComplex.ofNat (cechObj sX V p) (cechDiff sX V p) (cechDiff_comp_cechDiff sX V p)

/-- Augmentation map `ε : Ω^p(W) →ₗ[K] C^0(V, Ω^p)` when `∀ i, V i ≤ W`. -/
def cechAug {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens) (hVW : ∀ i, V i ≤ W) (p : ℕ) :
    deRhamSec sX W p →ₗ[K] cechObj sX V p 0 where
  toFun ω α := deRhamSecRes sX (opensInter_le_of_le hVW α) p ω
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' _ _ := by funext α; exact map_smul _ _ _

lemma cechDiff_comp_cechAug {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (p : ℕ) :
    (cechDiff sX V p 0).comp (cechAug sX V W hVW p) = 0 := by
  refine LinearMap.ext fun ω => ?_
  funext α
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face V α k) p
        (deRhamSecRes sX (opensInter_le_of_le hVW (α ∘ k.succAbove)) p ω) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    deRhamSecRes_comp_apply, add_neg_cancel]

/-- Exactness of the augmented Čech complex `0 → Ω^p(W) → C^0(V, Ω^p) → C^1(V, Ω^p) → …`. -/
structure CechAugExact {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (p : ℕ) : Prop where
  inj : Function.Injective (cechAug sX V W hVW p)
  exact0 : ∀ c : cechObj sX V p 0, cechDiff sX V p 0 c = 0 →
    ∃ x : deRhamSec sX W p, cechAug sX V W hVW p x = c
  exactSucc : ∀ (q : ℕ) (c : cechObj sX V p (q + 1)), cechDiff sX V p (q + 1) c = 0 →
    ∃ b : cechObj sX V p q, cechDiff sX V p q b = c

/-- **Split-Cover Exactness:** If `W ≤ V i₀` for some `i₀`, the augmented Čech complex is
contractible (hence exact). -/
theorem cechAugExact_of_split {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (i₀ : Fin m) (hi₀ : W ≤ V i₀) (p : ℕ) :
    CechAugExact sX V W hVW p := by
  have hWi₀ : W ≤ opensInter V (fun _ : Fin 1 => i₀) := le_iInf fun _ => hi₀
  have hcons : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m),
      opensInter V α ≤ opensInter V (Fin.cons i₀ α) := by
    intro q α
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ ?_ k
    · exact (opensInter_le_of_le hVW α).trans hi₀
    · intro j; exact opensInter_le V α j
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity via retraction at `i₀`
    intro x₁ x₂ h
    have h0 := congrFun h (fun _ => i₀)
    have h1 := congrArg (deRhamSecRes sX hWi₀ p) h0
    change deRhamSecRes sX hWi₀ p (deRhamSecRes sX _ p x₁) =
      deRhamSecRes sX hWi₀ p (deRhamSecRes sX _ p x₂) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id,
        LinearMap.id_apply, LinearMap.id_apply] at h1
    exact h1
  · -- Exactness at `q = 0`
    intro c hc
    refine ⟨deRhamSecRes sX hWi₀ p (c (fun _ => i₀)), ?_⟩
    funext α
    have h0 := congrFun hc (Fin.cons i₀ α)
    change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) k) p
          (c (Fin.cons i₀ α ∘ k.succAbove)) = 0 at h0
    rw [Fin.sum_univ_two] at h0
    have hres0 := congrArg (deRhamSecRes sX (hcons α) p) h0
    rw [map_add, map_zero] at hres0
    have hface0 : Fin.cons i₀ α ∘ (0 : Fin 2).succAbove = α := by
      funext j; fin_cases j; rfl
    have hface1 : Fin.cons i₀ α ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => i₀) := by
      funext j; fin_cases j; rfl
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
      map_neg, deRhamSecRes_comp_apply] at hres0
    have hfirst : deRhamSecRes sX
        ((hcons α).trans (opensInter_le_face V (Fin.cons i₀ α) 0)) p
        (c (Fin.cons i₀ α ∘ (0 : Fin 2).succAbove)) = c α := by
      rw [deRhamSecRes_cech_congr sX V c hface0 _ (le_refl _), deRhamSecRes_id, LinearMap.id_apply]
    have hsecond : deRhamSecRes sX
        ((hcons α).trans (opensInter_le_face V (Fin.cons i₀ α) 1)) p
        (c (Fin.cons i₀ α ∘ (1 : Fin 2).succAbove)) =
        cechAug sX V W hVW p (deRhamSecRes sX hWi₀ p (c (fun _ => i₀))) α := by
      change _ = deRhamSecRes sX (opensInter_le_of_le hVW α) p
        (deRhamSecRes sX hWi₀ p (c (fun _ => i₀)))
      rw [deRhamSecRes_comp_apply]
      exact deRhamSecRes_cech_congr sX V c hface1 _ _
    rw [hfirst, hsecond] at hres0
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hres0)).symm
  · -- Exactness at `q + 1`
    intro q c hc
    let b : cechObj sX V p q := fun β => deRhamSecRes sX (hcons β) p (c (Fin.cons i₀ β))
    refine ⟨b, ?_⟩
    funext α
    have h0 := congrFun hc (Fin.cons i₀ α)
    have hres0 := congrArg (deRhamSecRes sX (hcons α) p) h0
    change _ = deRhamSecRes sX (hcons α) p 0 at hres0
    rw [map_zero] at hres0
    change deRhamSecRes sX (hcons α) p
      (∑ k : Fin (q + 3), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) k) p
          (c (Fin.cons i₀ α ∘ k.succAbove))) = 0 at hres0
    rw [Fin.sum_univ_succ, map_add, map_sum] at hres0
    have hhead : deRhamSecRes sX (hcons α) p
        ((-1 : ℤ) ^ (0 : Fin (q + 3)).1 •
          deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) 0) p
            (c (Fin.cons i₀ α ∘ (0 : Fin (q + 3)).succAbove))) = c α := by
      simp only [Fin.val_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
      have hface0 : Fin.cons i₀ α ∘ (0 : Fin (q + 3)).succAbove = α := by funext j; rfl
      rw [deRhamSecRes_cech_congr sX V c hface0 _ (le_refl _), deRhamSecRes_id, LinearMap.id_apply]
    have htail :
        ∑ j : Fin (q + 2),
          deRhamSecRes sX (hcons α) p
            ((-1 : ℤ) ^ j.succ.1 •
              deRhamSecRes sX (opensInter_le_face V (Fin.cons i₀ α) j.succ) p
                (c (Fin.cons i₀ α ∘ j.succ.succAbove))) =
        -(cechDiff sX V p q b α) := by
      change _ = -(∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (opensInter_le_face V α j) p
          (deRhamSecRes sX (hcons (α ∘ j.succAbove)) p (c (Fin.cons i₀ (α ∘ j.succAbove)))))
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, Fin.val_succ, pow_succ,
          mul_neg_one, neg_smul]
      congr 2
      have hface : Fin.cons i₀ α ∘ j.succ.succAbove = Fin.cons i₀ (α ∘ j.succAbove) := by
        funext r
        refine Fin.cases rfl (fun x => ?_) r
        have h : j.succ.succAbove x.succ = (j.succAbove x).succ := by
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> simp <;> omega
        simp only [Function.comp_apply, h, Fin.cons_succ]
      exact deRhamSecRes_cech_congr sX V c hface _ _
    rw [hhead, htail] at hres0
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hres0)).symm

/-- Partition of unity: if `Ideal.span (Set.range s) = ⊤` in `R`, then for every `N : ℕ`
there exist `b : Fin m → R` with `∑ i, b i * s i ^ N = 1`. -/
lemma exists_partition_of_unity_pow {R : Type*} [CommRing R] {m : ℕ} (s : Fin m → R)
    (hs : Ideal.span (Set.range s) = ⊤) (N : ℕ) :
    ∃ b : Fin m → R, ∑ i : Fin m, b i * s i ^ N = 1 := by
  have hpow : Ideal.span ((fun x : R => x ^ N) '' Set.range s) = ⊤ :=
    Ideal.span_pow_eq_top (Set.range s) hs N
  have hrange : (fun x : R => x ^ N) '' Set.range s = Set.range (fun i => s i ^ N) := by
    ext y; simp
  rw [hrange] at hpow
  have h1 : (1 : R) ∈ Ideal.span (Set.range (fun i => s i ^ N)) := by
    rw [hpow]; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨b, hb⟩ := h1
  exact ⟨b, by simpa [smul_eq_mul] using hb⟩

lemma CechAugExact.congr {m : ℕ} {V₁ V₂ : Fin m → X.Opens} {W : X.Opens}
    (hV : V₁ = V₂) {h₁ : ∀ i, V₁ i ≤ W} {h₂ : ∀ i, V₂ i ≤ W} {p : ℕ}
    (h : CechAugExact sX V₁ W h₁ p) : CechAugExact sX V₂ W h₂ p := by
  subst hV; exact h

/-- The finite family of principal basic opens `X.basicOpen (s i)` inside `W`. -/
def basicOpenFam {W : X.Opens} {m : ℕ} (s : Fin m → Sec sX W) : Fin m → X.Opens :=
  fun i => X.basicOpen (secToΓ sX W (s i))

lemma basicOpenFam_le {W : X.Opens} {m : ℕ} (s : Fin m → Sec sX W) (i : Fin m) :
    basicOpenFam sX s i ≤ W :=
  X.basicOpen_le (secToΓ sX W (s i))

/-- Helper: every finite intersection of basic opens of an affine open `W` is affine. -/
private lemma basicOpen_inter_isAffine {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    IsAffineOpen (opensInter (basicOpenFam sX s) α) := by
  induction q with
  | zero =>
    have heq : opensInter (basicOpenFam sX s) α = X.basicOpen (secToΓ sX W (s (α 0))) := by
      apply Opens.ext; ext x
      change x ∈ opensInter (basicOpenFam sX s) α ↔ x ∈ X.basicOpen (secToΓ sX W (s (α 0)))
      simp [mem_opensInter, basicOpenFam]
    rw [heq]
    exact hW.basicOpen (secToΓ sX W (s (α 0)))
  | succ q ih =>
    have hsplit : opensInter (basicOpenFam sX s) α =
        X.basicOpen (secToΓ sX W (s (α 0))) ⊓ opensInter (basicOpenFam sX s) (Fin.tail α) := by
      apply Opens.ext; ext x
      change x ∈ opensInter (basicOpenFam sX s) α ↔
        x ∈ basicOpenFam sX s (α 0) ⊓ opensInter (basicOpenFam sX s) (Fin.tail α)
      simp only [mem_opensInter, Opens.mem_inf, Fin.forall_fin_succ, Fin.tail]
    have hres : opensInter (basicOpenFam sX s) α =
        X.basicOpen (secToΓ sX (opensInter (basicOpenFam sX s) (Fin.tail α))
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.tail α)) (s (α 0)))) := by
      rw [hsplit, inf_comm]
      exact (Scheme.basicOpen_res X (secToΓ sX W (s (α 0)))
        (homOfLE (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.tail α))).op).symm
    rw [hres]
    exact (ih (Fin.tail α)).basicOpen _

/-- Helper: adding `X.basicOpen (s i)` to a finite intersection `V_α` is the basic open of
`res(s i)` inside `V_α`. -/
private lemma basicOpen_cons_eq {W : X.Opens} {m : ℕ} (s : Fin m → Sec sX W)
    {q : ℕ} (i : Fin m) (α : Fin (q + 1) → Fin m) :
    opensInter (basicOpenFam sX s) (Fin.cons i α) =
      X.basicOpen (secToΓ sX (opensInter (basicOpenFam sX s) α)
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i))) := by
  have hsplit : opensInter (basicOpenFam sX s) (Fin.cons i α) =
      opensInter (basicOpenFam sX s) α ⊓ basicOpenFam sX s i := by
    apply Opens.ext; ext x
    change x ∈ opensInter (basicOpenFam sX s) (Fin.cons i α) ↔
      x ∈ opensInter (basicOpenFam sX s) α ⊓ basicOpenFam sX s i
    simp only [mem_opensInter, Opens.mem_inf, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact and_comm
  rw [hsplit]
  exact (Scheme.basicOpen_res X (secToΓ sX W (s i))
    (homOfLE (opensInter_le_of_le (basicOpenFam_le sX s) α)).op).symm

private lemma basicOpen_span_eq_top {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) :
    Ideal.span (Set.range s) = ⊤ := by
  change Ideal.span (Set.range (fun i => secToΓ sX W (s i))) = ⊤
  rw [← hW.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le f.1) ?_
  exact hcov.symm.le.trans (iSup_le fun i => le_iSup_of_le ⟨secToΓ sX W (s i), ⟨i, rfl⟩⟩ (le_refl _))

private lemma basicOpen_inj {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) (p : ℕ) :
    Function.Injective (cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p) := by
  have hspan := basicOpen_span_eq_top sX hW s hcov
  intro x₁ x₂ hEq
  have hdiff : ∀ i : Fin m, deRhamSecRes sX (basicOpenFam_le sX s i) p (x₁ - x₂) = 0 := by
    intro i
    have hi := congrFun hEq (fun _ => i)
    have hVeq : basicOpenFam sX s i = opensInter (basicOpenFam sX s) (fun _ : Fin 1 => i) := by
      ext x; simp [mem_opensInter, basicOpenFam]
    have h0 : deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p
        (x₁ - x₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hi
    have h1 := congrArg (deRhamSecRes sX (le_of_eq hVeq) p) h0
    rw [deRhamSecRes_comp_apply, map_zero] at h1
    exact h1
  have hex : ∀ i : Fin m, ∃ n : ℕ, s i ^ n • (x₁ - x₂) = 0 := fun i =>
    deRhamSec_basicOpen_exists_of_eq_zero sX hW (s i) p (x₁ - x₂) (hdiff i)
  choose n hn using hex
  let N : ℕ := Finset.univ.sup n
  have hN : ∀ i : Fin m, s i ^ N • (x₁ - x₂) = 0 := by
    intro i
    have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hpow : s i ^ N = s i ^ (N - n i) * s i ^ n i := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hn i, smul_zero]
  obtain ⟨b, hb⟩ := exists_partition_of_unity_pow s hspan N
  have hzero : x₁ - x₂ = 0 := by
    calc x₁ - x₂ = (1 : Sec sX W) • (x₁ - x₂) := (one_smul _ _).symm
      _ = (∑ i : Fin m, b i * s i ^ N) • (x₁ - x₂) := by rw [hb]
      _ = ∑ i : Fin m, b i • (s i ^ N • (x₁ - x₂)) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hN i, smul_zero]
  exact sub_eq_zero.mp hzero

private lemma basicOpen_exact0 {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) (p : ℕ)
    (c : cechObj sX (basicOpenFam sX s) p 0)
    (hc : cechDiff sX (basicOpenFam sX s) p 0 c = 0) :
    ∃ x : deRhamSec sX W p,
      cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p x = c := by
  have hspan := basicOpen_span_eq_top sX hW s hcov
  have hVeq : ∀ i : Fin m, opensInter (basicOpenFam sX s) (fun _ : Fin 1 => i) =
      basicOpenFam sX s i := fun i => by
    ext x; simp [mem_opensInter, basicOpenFam]
  have hsurj : ∀ i : Fin m, ∃ (n : ℕ) (z : deRhamSec sX W p),
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) (s i)) ^ n •
          c (fun _ => i) =
        deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p z :=
    fun i =>
      deRhamSec_eq_basicOpen_surj sX hW (s i) (hVeq i)
        (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p (c (fun _ => i))
  choose n z hz using hsurj
  let N₀ : ℕ := Finset.univ.sup n
  let z₀ : Fin m → deRhamSec sX W p := fun i => s i ^ (N₀ - n i) • z i
  have hz₀ : ∀ i : Fin m,
      deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p (z₀ i) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) (s i)) ^ N₀ •
          c (fun _ => i) := by
    intro i
    have hle : n i ≤ N₀ := Finset.le_sup (Finset.mem_univ i)
    dsimp only [z₀]
    rw [deRhamSecRes_smul, map_pow, ← hz i, smul_smul, ← pow_add, Nat.sub_add_cancel hle]
  have hkill : ∀ (i j : Fin m), ∃ r : ℕ,
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i)) ^ r •
        ((secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i)) ^ N₀ •
          c (fun _ => j) -
          cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p (z₀ i) (fun _ => j)) = 0 := by
    intro i j
    have hle_ij : opensInter (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) ≤
        opensInter (basicOpenFam sX s) (fun _ : Fin 1 => j) :=
      opensInter_cons_le (basicOpenFam sX s) i (fun _ : Fin 1 => j)
    refine deRhamSec_eq_basicOpen_exists_of_eq_zero sX
      (basicOpen_inter_isAffine sX hW s (fun _ : Fin 1 => j))
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i))
      (basicOpen_cons_eq sX s i (fun _ : Fin 1 => j)) hle_ij p _ ?_
    rw [map_sub, deRhamSecRes_smul, map_pow]
    have h0 := congrFun hc (Fin.cons i (fun _ : Fin 1 => j))
    change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) k) p
          (c (Fin.cons i (fun _ : Fin 1 => j) ∘ k.succAbove)) = 0 at h0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul] at h0
    have hf0 : Fin.cons i (fun _ : Fin 1 => j) ∘ (0 : Fin 2).succAbove = (fun _ => j) := by
      funext r; fin_cases r; rfl
    have hf1 : Fin.cons i (fun _ : Fin 1 => j) ∘ (1 : Fin 2).succAbove = (fun _ => i) := by
      funext r; fin_cases r; rfl
    have h1 := deRhamSecRes_cech_congr sX (basicOpenFam sX s) c hf0
      (opensInter_le_face (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) 0) hle_ij
    have h2 := deRhamSecRes_cech_congr sX (basicOpenFam sX s) c hf1
      (opensInter_le_face (basicOpenFam sX s) (Fin.cons i (fun _ : Fin 1 => j)) 1)
      (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j))
    rw [h1, h2] at h0
    have heq_c :
        deRhamSecRes sX hle_ij p (c (fun _ => j)) =
          deRhamSecRes sX (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j)) p
            (c (fun _ => i)) :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have haug_ij :
        deRhamSecRes sX hle_ij p
            (cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p (z₀ i) (fun _ => j)) =
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s)
              (Fin.cons i (fun _ : Fin 1 => j))) (s i)) ^ N₀ •
            deRhamSecRes sX (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j)) p
              (c (fun _ => i)) := by
      change deRhamSecRes sX hle_ij p
          (deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
            (z₀ i)) = _
      rw [deRhamSecRes_comp_apply]
      have hcomp2 :
          deRhamSecRes sX (opensInter_cons_le_head (basicOpenFam sX s) i (fun _ : Fin 1 => j)) p
            (deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => i)) p
              (z₀ i)) =
          deRhamSecRes sX
            (hle_ij.trans (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))) p
            (z₀ i) := by
        rw [deRhamSecRes_comp_apply]
      rw [← hcomp2, hz₀ i, deRhamSecRes_smul, map_pow]
      congr 2
      exact AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [haug_ij, ← heq_c]
    have hres_s :
        secRes sX hle_ij
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) (s i)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s)
          (Fin.cons i (fun _ : Fin 1 => j))) (s i) :=
      AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [hres_s, sub_self]
  choose r hr using hkill
  let R : ℕ := Finset.univ.sup fun ij : Fin m × Fin m => r ij.1 ij.2
  let N : ℕ := N₀ + R
  obtain ⟨b, hb⟩ := exists_partition_of_unity_pow s hspan N
  refine ⟨∑ i : Fin m, b i • (s i ^ R • z₀ i), ?_⟩
  funext α
  have hα : α = fun _ : Fin 1 => α 0 := by funext k; fin_cases k; rfl
  rw [hα]
  set j := α 0
  have hterm : ∀ i : Fin m,
      cechAug sX (basicOpenFam sX s) W (basicOpenFam_le sX s) p (b i • (s i ^ R • z₀ i))
          (fun _ => j) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))
          (b i * s i ^ N)) • c (fun _ => j) := by
    intro i
    change deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
        (b i • (s i ^ R • z₀ i)) = _
    rw [deRhamSecRes_smul, deRhamSecRes_smul, map_pow, map_mul, map_pow, mul_smul]
    congr 1
    have hleR : r i j ≤ R :=
      Finset.le_sup (f := fun ij : Fin m × Fin m => r ij.1 ij.2) (Finset.mem_univ (i, j))
    have h0 := congrArg
      (fun u => (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))
        (s i)) ^ (R - r i j) • u)
      (hr i j)
    rw [smul_zero, smul_smul, ← pow_add, Nat.sub_add_cancel hleR, smul_sub, smul_smul,
        ← pow_add, add_comm R N₀] at h0
    exact (sub_eq_zero.mp h0).symm
  change deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
      (∑ i : Fin m, b i • (s i ^ R • z₀ i)) = c (fun _ => j)
  rw [map_sum]
  have hterm' : ∀ i : Fin m,
      deRhamSecRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j)) p
        (b i • (s i ^ R • z₀ i)) =
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (fun _ : Fin 1 => j))
        (b i * s i ^ N)) • c (fun _ => j) := hterm
  simp_rw [hterm']
  rw [← Finset.sum_smul, ← map_sum, hb, map_one, one_smul]

private lemma basicOpen_exactSucc {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, basicOpenFam sX s i = W) (p q : ℕ)
    (c : cechObj sX (basicOpenFam sX s) p (q + 1))
    (hc : cechDiff sX (basicOpenFam sX s) p (q + 1) c = 0) :
    ∃ b : cechObj sX (basicOpenFam sX s) p q,
      cechDiff sX (basicOpenFam sX s) p q b = c := by
  have hspan := basicOpen_span_eq_top sX hW s hcov
  have hsurj : ∀ (i : Fin m) (α : Fin (q + 1) → Fin m),
      ∃ (n : ℕ) (z : deRhamSec sX (opensInter (basicOpenFam sX s) α) p),
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i)) ^ n •
            c (Fin.cons i α) =
          deRhamSecRes sX (opensInter_cons_le (basicOpenFam sX s) i α) p z := by
    intro i α
    obtain ⟨n, z, hz⟩ := deRhamSec_eq_basicOpen_surj sX (basicOpen_inter_isAffine sX hW s α)
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i))
      (basicOpen_cons_eq sX s i α) (opensInter_cons_le (basicOpenFam sX s) i α) p (c (Fin.cons i α))
    have hcomp_s : secRes sX (opensInter_cons_le (basicOpenFam sX s) i α)
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i) :=
      AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [hcomp_s] at hz
    exact ⟨n, z, hz⟩
  choose n z hz using hsurj
  let N₀ : ℕ := Finset.univ.sup fun iα : Fin m × (Fin (q + 1) → Fin m) => n iα.1 iα.2
  let z₀ : Fin m → cechObj sX (basicOpenFam sX s) p q := fun i α =>
    (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i)) ^ (N₀ - n i α) • z i α
  have hz₀ : ∀ (i : Fin m) (α : Fin (q + 1) → Fin m),
      deRhamSecRes sX (opensInter_cons_le (basicOpenFam sX s) i α) p (z₀ i α) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i)) ^ N₀ •
          c (Fin.cons i α) := by
    intro i α
    have hle : n i α ≤ N₀ :=
      Finset.le_sup (f := fun iα : Fin m × (Fin (q + 1) → Fin m) => n iα.1 iα.2)
        (Finset.mem_univ (i, α))
    dsimp only [z₀]
    have hcomp_s : secRes sX (opensInter_cons_le (basicOpenFam sX s) i α)
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (s i)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i α)) (s i) :=
      AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [deRhamSecRes_smul, map_pow, hcomp_s, ← hz i α, smul_smul, ← pow_add,
        Nat.sub_add_cancel hle]
  have hkill : ∀ (i : Fin m) (β : Fin (q + 2) → Fin m), ∃ r : ℕ,
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) ^ r •
        ((secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) ^ N₀ • c β -
          cechDiff sX (basicOpenFam sX s) p q (z₀ i) β) = 0 := by
    intro i β
    have hle_iβ : opensInter (basicOpenFam sX s) (Fin.cons i β) ≤
        opensInter (basicOpenFam sX s) β :=
      opensInter_cons_le (basicOpenFam sX s) i β
    refine deRhamSec_eq_basicOpen_exists_of_eq_zero sX (basicOpen_inter_isAffine sX hW s β)
      (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i))
      (basicOpen_cons_eq sX s i β) hle_iβ p _ ?_
    have hcomp_s : secRes sX hle_iβ
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i) :=
      AlgHom.congr_fun (secRes_comp sX _ _) (s i)
    rw [map_sub, deRhamSecRes_smul, map_pow, hcomp_s]
    have h0 := congrFun hc (Fin.cons i β)
    change ∑ k : Fin (q + 3), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) (Fin.cons i β) k) p
          (c (Fin.cons i β ∘ k.succAbove)) = 0 at h0
    rw [Fin.sum_univ_succ] at h0
    have h0' := congrArg
      (fun u => (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i)) ^ N₀ • u) h0
    rw [smul_zero, smul_add, Finset.smul_sum] at h0'
    have hhead :
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i)) ^ N₀ •
        ((-1 : ℤ) ^ (0 : Fin (q + 3)).1 •
          deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) (Fin.cons i β) 0) p
            (c (Fin.cons i β ∘ (0 : Fin (q + 3)).succAbove))) =
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i)) ^ N₀ •
          deRhamSecRes sX hle_iβ p (c β) := by
      simp only [Fin.val_zero, pow_zero, one_zsmul]
      rfl
    have htail :
        ∑ k : Fin (q + 2),
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i)) ^ N₀ •
            ((-1 : ℤ) ^ k.succ.1 •
              deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) (Fin.cons i β) k.succ) p
                (c (Fin.cons i β ∘ k.succ.succAbove))) =
        -(deRhamSecRes sX hle_iβ p (cechDiff sX (basicOpenFam sX s) p q (z₀ i) β)) := by
      change _ = -(deRhamSecRes sX hle_iβ p
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
          deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
            (z₀ i (β ∘ k.succAbove))))
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, deRhamSecRes_comp_apply, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
          smul_neg, smul_comm]
      congr 2
      have hface : Fin.cons i β ∘ k.succ.succAbove = Fin.cons i (β ∘ k.succAbove) := by
        funext r
        refine Fin.cases rfl (fun x => ?_) r
        have h : k.succ.succAbove x.succ = (k.succAbove x).succ := by
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> simp <;> omega
        simp only [Function.comp_apply, h, Fin.cons_succ]
      have hle_face : opensInter (basicOpenFam sX s) (Fin.cons i β) ≤
          opensInter (basicOpenFam sX s) (Fin.cons i (β ∘ k.succAbove)) := by
        rw [← hface]
        exact opensInter_le_face (basicOpenFam sX s) (Fin.cons i β) k.succ
      have hres_z :
          deRhamSecRes sX (hle_iβ.trans (opensInter_le_face (basicOpenFam sX s) β k)) p
            (z₀ i (β ∘ k.succAbove)) =
          deRhamSecRes sX hle_face p
            (deRhamSecRes sX (opensInter_cons_le (basicOpenFam sX s) i (β ∘ k.succAbove)) p
              (z₀ i (β ∘ k.succAbove))) := by
        rw [deRhamSecRes_comp_apply]
      have hcomp_s2 : secRes sX hle_face
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i (β ∘ k.succAbove)))
            (s i)) =
          secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (Fin.cons i β)) (s i) :=
        AlgHom.congr_fun (secRes_comp sX _ _) (s i)
      rw [hres_z, hz₀ i (β ∘ k.succAbove), deRhamSecRes_smul, map_pow, hcomp_s2]
      congr 1
      exact deRhamSecRes_cech_congr sX (basicOpenFam sX s) c hface _ _
    rw [hhead, htail] at h0'
    simpa [sub_eq_add_neg] using h0'
  choose r hr using hkill
  let R : ℕ := Finset.univ.sup fun iβ : Fin m × (Fin (q + 2) → Fin m) => r iβ.1 iβ.2
  let N : ℕ := N₀ + R
  obtain ⟨b, hb⟩ := exists_partition_of_unity_pow s hspan N
  let y : cechObj sX (basicOpenFam sX s) p q := fun α =>
    ∑ i : Fin m, secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) α) (b i * s i ^ R) • z₀ i α
  refine ⟨y, ?_⟩
  funext β
  have hdiff_y : cechDiff sX (basicOpenFam sX s) p q y β =
      ∑ i : Fin m,
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (b i * s i ^ R) •
          cechDiff sX (basicOpenFam sX s) p q (z₀ i) β := by
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
          (∑ i : Fin m,
            secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (β ∘ k.succAbove))
              (b i * s i ^ R) • z₀ i (β ∘ k.succAbove)) = _
    simp_rw [map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
          (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (β ∘ k.succAbove))
            (b i * s i ^ R) • z₀ i (β ∘ k.succAbove)) =
      secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (b i * s i ^ R) •
        ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
          deRhamSecRes sX (opensInter_le_face (basicOpenFam sX s) β k) p
            (z₀ i (β ∘ k.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcomp_bs : secRes sX (opensInter_le_face (basicOpenFam sX s) β k)
        (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) (β ∘ k.succAbove)) (b i * s i ^ R)) =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (b i * s i ^ R) :=
      AlgHom.congr_fun (secRes_comp sX _ _) _
    rw [deRhamSecRes_smul, hcomp_bs, smul_comm]
  rw [hdiff_y]
  have hterm : ∀ i : Fin m,
      secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (b i * s i ^ R) •
          cechDiff sX (basicOpenFam sX s) p q (z₀ i) β =
        secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (b i * s i ^ N) • c β := by
    intro i
    rw [map_mul, map_pow, map_mul, map_pow, mul_smul, mul_smul]
    congr 1
    have hleR : r i β ≤ R :=
      Finset.le_sup (f := fun iβ : Fin m × (Fin (q + 2) → Fin m) => r iβ.1 iβ.2)
        (Finset.mem_univ (i, β))
    have h0 := congrArg
      (fun u => (secRes sX (opensInter_le_of_le (basicOpenFam_le sX s) β) (s i)) ^ (R - r i β) • u)
      (hr i β)
    rw [smul_zero, smul_smul, ← pow_add, Nat.sub_add_cancel hleR, smul_sub, smul_smul,
        ← pow_add, add_comm R N₀] at h0
    exact (sub_eq_zero.mp h0).symm
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← map_sum, hb, map_one, one_smul]

/-- **Principal Basic-Open Exactness:** For an affine open `W` and sections `s : Fin m → Sec sX W`
whose basic opens cover `W`, the augmented Čech complex of `Ω^p` on `{X.basicOpen (s i)}` is
exact in every degree (uniform-exponent partition-of-unity proof). -/
theorem cechAugExact_of_basicOpen {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (s : Fin m → Sec sX W)
    (hcov : ⨆ i : Fin m, X.basicOpen (secToΓ sX W (s i)) = W) (p : ℕ) :
    CechAugExact sX (fun i => X.basicOpen (secToΓ sX W (s i))) W
      (fun i => X.basicOpen_le (secToΓ sX W (s i))) p :=
  ⟨basicOpen_inj sX hW s hcov p,
   basicOpen_exact0 sX hW s hcov p,
   basicOpen_exactSucc sX hW s hcov p⟩

/-- Every finite open cover of an affine open `W` admits a finite refinement by principal basic
opens `X.basicOpen (s j)` of `W`. -/
lemma exists_basicOpen_refinement {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (V : Fin m → X.Opens) (hcov : ⨆ i : Fin m, V i = W) :
    ∃ (k : ℕ) (s : Fin k → Sec sX W) (ρ : Fin k → Fin m),
      (⨆ j : Fin k, X.basicOpen (secToΓ sX W (s j)) = W) ∧
      (∀ j : Fin k, X.basicOpen (secToΓ sX W (s j)) ≤ V (ρ j)) := by
  have hpt : ∀ x : W, ∃ (i : Fin m) (f : Sec sX W),
      X.basicOpen (secToΓ sX W f) ≤ V i ∧ (x : X) ∈ X.basicOpen (secToΓ sX W f) := by
    intro x
    have hx : (x : X) ∈ ⨆ i : Fin m, V i := by rw [hcov]; exact x.2
    rw [Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨f, hfle, hfx⟩ := hW.exists_basicOpen_le (⟨x.1, hi⟩ : V i) x.2
    exact ⟨i, (secToΓ sX W).symm f, hfle, hfx⟩
  choose idx sec hle hmem using hpt
  have hopen : ∀ x : W, IsOpen (X.basicOpen (secToΓ sX W (sec x)) : Set X) := fun x =>
    (X.basicOpen (secToΓ sX W (sec x))).isOpen
  have hsub : (W : Set X) ⊆ ⋃ x : W, (X.basicOpen (secToΓ sX W (sec x)) : Set X) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hW.isCompact.elim_finite_subcover
    (fun x : W => (X.basicOpen (secToΓ sX W (sec x)) : Set X)) hopen hsub
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun j => sec (e j).1, fun j => idx (e j).1, ?_, fun j => hle (e j).1⟩
  refine le_antisymm (iSup_le fun j => X.basicOpen_le _) ?_
  intro y hy
  have hy' := ht hy
  simp only [Set.mem_iUnion, exists_prop] at hy'
  obtain ⟨x, hxt, hyx⟩ := hy'
  rw [Opens.mem_iSup]
  refine ⟨e.symm ⟨x, hxt⟩, ?_⟩
  simpa using hyx

/-- Helper: finite intersection with a fixed open on the left. -/
lemma opensInter_inf_left_fam {k : ℕ} (U : X.Opens) (D : Fin k → X.Opens)
    {b : ℕ} (β : Fin (b + 1) → Fin k) :
    opensInter (fun j => U ⊓ D j) β = U ⊓ opensInter D β := by
  apply Opens.ext; ext x
  change x ∈ opensInter (fun j => U ⊓ D j) β ↔ x ∈ U ⊓ opensInter D β
  simp only [mem_opensInter, Opens.mem_inf]
  exact ⟨fun h => ⟨(h 0).1, fun j => (h j).2⟩, fun ⟨h1, h2⟩ j => ⟨h1, h2 j⟩⟩

/-- Helper: finite intersection with a fixed open on the right. -/
lemma opensInter_inf_right_fam {m : ℕ} (V : Fin m → X.Opens) (U : X.Opens)
    {a : ℕ} (α : Fin (a + 1) → Fin m) :
    opensInter (fun i => V i ⊓ U) α = opensInter V α ⊓ U := by
  apply Opens.ext; ext x
  change x ∈ opensInter (fun i => V i ⊓ U) α ↔ x ∈ opensInter V α ⊓ U
  simp only [mem_opensInter, Opens.mem_inf]
  exact ⟨fun h => ⟨fun i => (h i).1, (h 0).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2⟩⟩

/-- Degree-`(a, b)` object of the pure double Čech bicomplex for two finite open families
`V : Fin m → X.Opens` and `D : Fin k → X.Opens` in fixed form degree `p`. -/
abbrev pureDoubleCechObj {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p a b : ℕ) : Type u :=
  (α : Fin (a + 1) → Fin m) → (β : Fin (b + 1) → Fin k) →
    deRhamSec sX (opensInter V α ⊓ opensInter D β) p

/-- Horizontal differential (`V`-Čech) of `pureDoubleCech`. -/
def pureDoubleCechDH {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p a b : ℕ) :
    pureDoubleCechObj sX V D p a b →ₗ[K] pureDoubleCechObj sX V D p (a + 1) b where
  toFun c α β :=
    ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
        (c (α ∘ i.succAbove) β)
  map_add' c₁ c₂ := by
    funext α β
    change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (c₁ (α ∘ i.succAbove) β + c₂ (α ∘ i.succAbove) β) =
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p (c₁ (α ∘ i.succAbove) β)) +
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p (c₂ (α ∘ i.succAbove) β))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext α β
    change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
          (r • c (α ∘ i.succAbove) β) =
      r • ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
          (c (α ∘ i.succAbove) β)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]

/-- Vertical differential (`D`-Čech) of `pureDoubleCech`. -/
def pureDoubleCechDV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p a b : ℕ) :
    pureDoubleCechObj sX V D p a b →ₗ[K] pureDoubleCechObj sX V D p a (b + 1) where
  toFun c α β :=
    ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
        (c α (β ∘ j.succAbove))
  map_add' c₁ c₂ := by
    funext α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p
        (c₁ α (β ∘ j.succAbove) + c₂ α (β ∘ j.succAbove)) =
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (c₁ α (β ∘ j.succAbove))) +
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (c₂ α (β ∘ j.succAbove)))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
          (r • c α (β ∘ j.succAbove)) =
      r • ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
          (c α (β ∘ j.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]

/-- Pure double Čech bicomplex for two finite open families `V`, `D` in fixed form degree `p`. -/
def pureDoubleCech {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KBicomplex.{u, u} K where
  obj := pureDoubleCechObj sX V D p
  dH := pureDoubleCechDH sX V D p
  dV := pureDoubleCechDV sX V D p
  dH_dH a b := by
    refine LinearMap.ext fun c => ?_
    funext α β
    let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter D β
    let cβ : cechObj sX rowFam p a := fun α' =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α')) p (c α' β)
    have hdd := congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sX rowFam p a) cβ) α
    have htr := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p) hdd
    change _ = deRhamSecRes sX _ p 0 at htr
    rw [map_zero] at htr
    change _ = (0 : deRhamSec sX _ p)
    rw [← htr]
    change ∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (a + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p _) =
      deRhamSecRes sX _ p (∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (a + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (deRhamSecRes sX _ p _)))
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  dV_dV a b := by
    refine LinearMap.ext fun c => ?_
    funext α β
    let colFam : Fin k → X.Opens := fun j => opensInter V α ⊓ D j
    let cα : cechObj sX colFam p b := fun β' =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β')) p (c α β')
    have hdd := congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sX colFam p b) cα) β
    have htr := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p) hdd
    change _ = deRhamSecRes sX _ p 0 at htr
    rw [map_zero] at htr
    change _ = (0 : deRhamSec sX _ p)
    rw [← htr]
    change ∑ i : Fin (b + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p _) =
      deRhamSecRes sX _ p (∑ i : Fin (b + 3), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p (deRhamSecRes sX _ p _)))
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  comm a b := by
    refine LinearMap.ext fun c => ?_
    funext α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p
        (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p _) =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX _ p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 • deRhamSecRes sX _ p _)
    simp_rw [map_sum, map_zsmul, Finset.smul_sum, deRhamSecRes_comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]

/-- Column augmentation `C^a(V, Ω^p) →ₗ[K] pureDoubleCech^{a, 0}`. -/
def pureDoubleCechAugV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p a : ℕ) :
    cechObj sX V p a →ₗ[K] (pureDoubleCech sX V D p).obj a 0 where
  toFun c α _ := deRhamSecRes sX inf_le_left p (c α)
  map_add' _ _ := by funext α β; exact map_add _ _ _
  map_smul' r c := by funext α β; exact map_smul (deRhamSecRes sX inf_le_left p) r (c α)

/-- Row augmentation `C^b(D, Ω^p) →ₗ[K] pureDoubleCech^{0, b}`. -/
def pureDoubleCechAugD {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p b : ℕ) :
    cechObj sX D p b →ₗ[K] (pureDoubleCech sX V D p).obj 0 b where
  toFun c _ β := deRhamSecRes sX inf_le_right p (c β)
  map_add' _ _ := by funext α β; exact map_add _ _ _
  map_smul' r c := by funext α β; exact map_smul (deRhamSecRes sX inf_le_right p) r (c β)

private lemma pureDoubleCechAugV_dH {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p a : ℕ) :
    ((pureDoubleCech sX V D p).dH a 0).comp (pureDoubleCechAugV sX V D p a) =
      (pureDoubleCechAugV sX V D p (a + 1)).comp (cechDiff sX V p a) := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
        (deRhamSecRes sX inf_le_left p (c (α ∘ i.succAbove))) =
    deRhamSecRes sX inf_le_left p
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (opensInter_le_face V α i) p (c (α ∘ i.succAbove)))
  simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]

private lemma pureDoubleCechAugV_dV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p a : ℕ) :
    ((pureDoubleCech sX V D p).dV a 0).comp (pureDoubleCechAugV sX V D p a) = 0 := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
        (deRhamSecRes sX inf_le_left p (c α)) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    deRhamSecRes_comp_apply, add_neg_cancel]

private lemma pureDoubleCechAugD_dV {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p b : ℕ) :
    ((pureDoubleCech sX V D p).dV 0 b).comp (pureDoubleCechAugD sX V D p b) =
      (pureDoubleCechAugD sX V D p (b + 1)).comp (cechDiff sX D p b) := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
        (deRhamSecRes sX inf_le_right p (c (β ∘ j.succAbove))) =
    deRhamSecRes sX inf_le_right p
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (opensInter_le_face D β j) p (c (β ∘ j.succAbove)))
  simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]

private lemma pureDoubleCechAugD_dH {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p b : ℕ) :
    ((pureDoubleCech sX V D p).dH 0 b).comp (pureDoubleCechAugD sX V D p b) = 0 := by
  refine LinearMap.ext fun c => ?_; funext α β
  change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
        (deRhamSecRes sX inf_le_right p (c β)) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    deRhamSecRes_comp_apply, add_neg_cancel]

/-- Column augmentation chain map `C•(V, Ω^p) → Tot(pureDoubleCech V D p)`. -/
def pureDoubleCechColMap {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KChainMap (cechCohomComplex sX V p) (pureDoubleCech sX V D p).tot :=
  (pureDoubleCech sX V D p).augToTot (cechObj sX V p) (cechDiff sX V p)
    (cechDiff_comp_cechDiff sX V p) (pureDoubleCechAugV sX V D p)
    (pureDoubleCechAugV_dH sX V D p) (pureDoubleCechAugV_dV sX V D p)

/-- Row augmentation chain map `C•(D, Ω^p) → Tot(pureDoubleCech V D p)`. -/
def pureDoubleCechRowMap {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens) (p : ℕ) :
    KChainMap (cechCohomComplex sX D p) (pureDoubleCech sX V D p).tot :=
  (pureDoubleCech sX V D p).augRowToTot (cechObj sX D p) (cechDiff sX D p)
    (cechDiff_comp_cechDiff sX D p) (pureDoubleCechAugD sX V D p)
    (pureDoubleCechAugD_dV sX V D p) (pureDoubleCechAugD_dH sX V D p)

/-- If every `V_α` has exact augmented Čech complex for `{V_α ∩ D_j}`, then `pureDoubleCechColMap`
is a quasi-isomorphism. -/
theorem pureDoubleCechColMap_isQuasiIso {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
      CechAugExact sX (fun j => opensInter V α ⊓ D j) (opensInter V α) (fun _ => inf_le_left) p) :
    (pureDoubleCechColMap sX V D p).IsQuasiIso := by
  refine (pureDoubleCech sX V D p).augToTot_isQuasiIso (cechObj sX V p) (cechDiff sX V p)
    (cechDiff_comp_cechDiff sX V p) (pureDoubleCechAugV sX V D p) _ _ ?_ ?_ ?_
  · intro a c₁ c₂ hEq
    funext α
    refine (hcolExact a α).inj ?_
    funext β
    have h0 := congrFun (congrFun hEq α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p) h0
    change deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₁ α)) =
      deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₂ α)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  · intro a y hy
    have hpt : ∀ α : Fin (a + 1) → Fin m, ∃ x : deRhamSec sX (opensInter V α) p,
        ∀ β : Fin 1 → Fin k, deRhamSecRes sX inf_le_left p x = y α β := by
      intro α
      let colFam : Fin k → X.Opens := fun j => opensInter V α ⊓ D j
      let yα : cechObj sX colFam p 0 := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p (y α β)
      have hyα : cechDiff sX colFam p 0 yα = 0 := by
        funext β
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter colFam β) p)
        rw [← h1]
        change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face colFam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D (β ∘ j.succAbove))) p
                (y α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p
            (∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
                (y α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨x, hx⟩ := (hcolExact a α).exact0 yα hyα
      refine ⟨x, fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p)
        (congrFun hx β)
      change deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_left) β) p x) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p (y α β)) at hβ
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id,
          LinearMap.id_apply] at hβ
      exact hβ
    choose c hc using hpt
    exact ⟨c, by funext α β; exact hc α β⟩
  · intro a b y hy
    have hpt : ∀ α : Fin (a + 1) → Fin m, ∃ zα : (β : Fin (b + 1) → Fin k) →
        deRhamSec sX (opensInter V α ⊓ opensInter D β) p,
        ∀ β : Fin (b + 2) → Fin k,
          ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
              (zα (β ∘ j.succAbove)) = y α β := by
      intro α
      let colFam : Fin k → X.Opens := fun j => opensInter V α ⊓ D j
      let yα : cechObj sX colFam p (b + 1) := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p (y α β)
      have hyα : cechDiff sX colFam p (b + 1) yα = 0 := by
        funext β
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter colFam β) p)
        rw [← h1]
        change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face colFam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D (β ∘ j.succAbove))) p
                (y α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β)) p
            (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
                (y α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨zα', hzα'⟩ := (hcolExact a α).exactSucc b yα hyα
      refine ⟨fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p (zα' β),
        fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p)
        (congrFun hzα' β)
      have hβ' : deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (cechDiff sX colFam p b zα' β) = y α β := by
        simpa [yα, deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
      rw [← hβ']
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face D β j)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D (β ∘ j.succAbove)).symm) p
              (zα' (β ∘ j.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) D β).symm) p
          (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face colFam β j) p (zα' (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    choose z hz using hpt
    exact ⟨z, by funext α β; exact hz α β⟩

/-- If every `D_β` has exact augmented Čech complex for `{V_i ∩ D_β}`, then `pureDoubleCechRowMap`
is a quasi-isomorphism. -/
theorem pureDoubleCechRowMap_isQuasiIso {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin k),
      CechAugExact sX (fun i => V i ⊓ opensInter D β) (opensInter D β) (fun _ => inf_le_right) p) :
    (pureDoubleCechRowMap sX V D p).IsQuasiIso := by
  refine (pureDoubleCech sX V D p).augRowToTot_isQuasiIso (cechObj sX D p) (cechDiff sX D p)
    (cechDiff_comp_cechDiff sX D p) (pureDoubleCechAugD sX V D p) _ _ ?_ ?_ ?_
  · intro b c₁ c₂ hEq
    funext β
    refine (hrowExact b β).inj ?_
    funext α
    have h0 := congrFun (congrFun hEq α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p) h0
    change deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₁ β)) =
      deRhamSecRes sX _ p (deRhamSecRes sX _ p (c₂ β)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  · intro b y hy
    have hpt : ∀ β : Fin (b + 1) → Fin k, ∃ x : deRhamSec sX (opensInter D β) p,
        ∀ α : Fin 1 → Fin m, deRhamSecRes sX inf_le_right p x = y α β := by
      intro β
      let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter D β
      let yβ : cechObj sX rowFam p 0 := fun α =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p (y α β)
      have hyβ : cechDiff sX rowFam p 0 yβ = 0 := by
        funext α
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
        rw [← h1]
        change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face rowFam α i) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) (α ∘ i.succAbove))) p
                (y (α ∘ i.succAbove) β)) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p
            (∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
                (y (α ∘ i.succAbove) β))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨x, hx⟩ := (hrowExact b β).exact0 yβ hyβ
      refine ⟨x, fun α => ?_⟩
      have hα := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p)
        (congrFun hx α)
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_right) α) p x) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p (y α β)) at hα
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id,
          LinearMap.id_apply] at hα
      exact hα
    choose c hc using hpt
    exact ⟨c, by funext α β; exact hc β α⟩
  · intro a b y hy
    have hpt : ∀ β : Fin (b + 1) → Fin k, ∃ zβ : (α : Fin (a + 1) → Fin m) →
        deRhamSec sX (opensInter V α ⊓ opensInter D β) p,
        ∀ α : Fin (a + 2) → Fin m,
          ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
              (zβ (α ∘ i.succAbove)) = y α β := by
      intro β
      let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter D β
      let yβ : cechObj sX rowFam p (a + 1) := fun α =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p (y α β)
      have hyβ : cechDiff sX rowFam p (a + 1) yβ = 0 := by
        funext α
        have h0 := congrFun (congrFun hy α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
        rw [← h1]
        change ∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face rowFam α i) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) (α ∘ i.succAbove))) p
                (y (α ∘ i.succAbove) β)) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α)) p
            (∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
                (y (α ∘ i.succAbove) β))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨zβ', hzβ'⟩ := (hrowExact b β).exactSucc a yβ hyβ
      refine ⟨fun α =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p (zβ' α),
        fun α => ?_⟩
      have hα := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p)
        (congrFun hzβ' α)
      have hα' : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (cechDiff sX rowFam p a zβ' α) = y α β := by
        simpa [yβ, deRhamSecRes_comp_apply, deRhamSecRes_id] using hα
      rw [← hα']
      change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (opensInter D β) (opensInter_le_face V α i)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) (α ∘ i.succAbove)).symm) p
              (zβ' (α ∘ i.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter D β) α).symm) p
          (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face rowFam α i) p (zβ' (α ∘ i.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    choose z hz using hpt
    exact ⟨fun α β => z β α, by funext α β; exact hz β α⟩

/-- **General Affine-Cover Exactness:** On a separated `K`-scheme `X`, for any affine open `W`
and ANY finite affine open cover `{V_i}` of `W`, the augmented Čech complex
`0 → Ω^p(W) → C^0(V, Ω^p) → C^1(V, Ω^p) → …` is exact in every degree! -/
theorem cechAugExact_of_affine [X.IsSeparated] {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (V : Fin m → X.Opens) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i : Fin m, V i = W) (p : ℕ) :
    CechAugExact sX V W (fun i => by rw [← hcov]; exact le_iSup V i) p := by
  have hVW : ∀ i, V i ≤ W := fun i => by rw [← hcov]; exact le_iSup V i
  obtain ⟨k, s, ρ, hscov, hsle⟩ := exists_basicOpen_refinement sX hW V hcov
  let D : Fin k → X.Opens := basicOpenFam sX s
  have hDW : ∀ j, D j ≤ W := basicOpenFam_le sX s
  have hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
      CechAugExact sX (fun j => opensInter V α ⊓ D j) (opensInter V α) (fun _ => inf_le_left) p := by
    intro a α
    have hαAff : IsAffineOpen (opensInter V α) :=
      IsAffineOpen.iInf fun i => hVaff (α i)
    let sα : Fin k → Sec sX (opensInter V α) := fun j =>
      secRes sX (opensInter_le_of_le hVW α) (s j)
    have hEqFam : (fun j => X.basicOpen (secToΓ sX (opensInter V α) (sα j))) =
        (fun j => opensInter V α ⊓ D j) := by
      funext j
      exact Scheme.basicOpen_res X (secToΓ sX W (s j))
        (homOfLE (opensInter_le_of_le hVW α)).op
    have hcovα : ⨆ j : Fin k, X.basicOpen (secToΓ sX (opensInter V α) (sα j)) =
        opensInter V α := by
      rw [hEqFam]
      apply Opens.ext; ext x
      change x ∈ (⨆ j : Fin k, opensInter V α ⊓ D j) ↔ x ∈ opensInter V α
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨j, hx1, _⟩; exact hx1
      · intro hx
        have hDcov : ⨆ j : Fin k, D j = W := hscov
        have hxW : x ∈ ⨆ j : Fin k, D j := by rw [hDcov]; exact opensInter_le_of_le hVW α hx
        rw [Opens.mem_iSup] at hxW
        obtain ⟨j, hj⟩ := hxW
        exact ⟨j, hx, hj⟩
    exact (cechAugExact_of_basicOpen sX hαAff sα hcovα p).congr sX hEqFam
  have hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin k),
      CechAugExact sX (fun i => V i ⊓ opensInter D β) (opensInter D β) (fun _ => inf_le_right) p := by
    intro b β
    refine cechAugExact_of_split sX (fun i => V i ⊓ opensInter D β) (opensInter D β)
      (fun _ => inf_le_right) (ρ (β 0)) ?_ p
    exact le_inf ((opensInter_le D β 0).trans (hsle (β 0))) (le_refl _)
  have hqisV := pureDoubleCechColMap_isQuasiIso sX V D p hcolExact
  have hqisH := pureDoubleCechRowMap_isQuasiIso sX V D p hrowExact
  have hDexact : CechAugExact sX D W hDW p := cechAugExact_of_basicOpen sX hW s hscov p
  let φV := pureDoubleCechColMap sX V D p
  let φD := pureDoubleCechRowMap sX V D p
  have haug_eq : ∀ x : deRhamSec sX W p,
      φV.f 0 (cechAug sX V W hVW p x) = φD.f 0 (cechAug sX D W hDW p x) := by
    intro x
    funext a b hab
    have hd : a + b = 0 := hab.down
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    funext α β
    change deRhamSecRes sX inf_le_left p
        (deRhamSecRes sX (opensInter_le_of_le hVW α) p x) =
      (-1 : ℤ) ^ (0 * 0) • deRhamSecRes sX inf_le_right p
        (deRhamSecRes sX (opensInter_le_of_le hDW β) p x)
    simp only [mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ x₂ hEq
    apply hDexact.inj
    have hV0_eq : φV.f 0 (cechAug sX V W hVW p x₁) = φV.f 0 (cechAug sX V W hVW p x₂) :=
      congrArg (φV.f 0) hEq
    rw [haug_eq x₁, haug_eq x₂] at hV0_eq
    have hD_cls :
        φD.mapH 0 (KComplex.mkH (cechCohomComplex sX D p) 0 (cechAug sX D W hDW p x₁)
          (LinearMap.congr_fun (cechDiff_comp_cechAug sX D W hDW p) x₁)) =
        φD.mapH 0 (KComplex.mkH (cechCohomComplex sX D p) 0 (cechAug sX D W hDW p x₂)
          (LinearMap.congr_fun (cechDiff_comp_cechAug sX D W hDW p) x₂)) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; exact hV0_eq
    have hD_eq := (hqisH 0).1 hD_cls
    have hD_sub := (KComplex.mkH_eq_mkH_iff (cechCohomComplex sX D p) 0 _ _ _ _).mp hD_eq
    obtain ⟨y, hy⟩ := hD_sub
    have hy0 : y = PUnit.unit := rfl
    subst hy0
    have hzero : (cechCohomComplex sX D p).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
    rw [hzero] at hy
    exact sub_eq_zero.mp hy.symm
  · intro c hc
    have hc' : (cechCohomComplex sX V p).d 0 c = 0 := hc
    obtain ⟨dcls, hdcls⟩ := (hqisH 0).2 (φV.mapH 0 (KComplex.mkH (cechCohomComplex sX V p) 0 c hc'))
    induction dcls using Submodule.Quotient.induction_on with | H d =>
    obtain ⟨x, hx⟩ := hDexact.exact0 d.1 d.2
    refine ⟨x, ?_⟩
    have hcls :
        φV.mapH 0 (KComplex.mkH (cechCohomComplex sX V p) 0 (cechAug sX V W hVW p x)
          (LinearMap.congr_fun (cechDiff_comp_cechAug sX V W hVW p) x)) =
        φV.mapH 0 (KComplex.mkH (cechCohomComplex sX V p) 0 c hc') := by
      rw [← hdcls]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      change φV.f 0 (cechAug sX V W hVW p x) = φD.f 0 d.1
      rw [haug_eq x]
      exact congrArg (φD.f 0) hx
    have hEq := (hqisV 0).1 hcls
    have hV_sub := (KComplex.mkH_eq_mkH_iff (cechCohomComplex sX V p) 0 _ _ _ _).mp hEq
    obtain ⟨y, hy⟩ := hV_sub
    have hy0 : y = PUnit.unit := rfl
    subst hy0
    have hzero : (cechCohomComplex sX V p).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
    rw [hzero] at hy
    exact sub_eq_zero.mp hy.symm
  · intro q c hc
    have hDvanish : Subsingleton ((cechCohomComplex sX D p).H (Int.ofNat (q + 1))) := by
      rw [KComplex.H_subsingleton_iff]
      intro d hd
      obtain ⟨b, hb⟩ := hDexact.exactSucc q d hd
      exact (KComplex.mem_boundaries_succ_iff (cechCohomComplex sX D p) q d).mpr ⟨b, hb⟩
    have hBvanish : Subsingleton ((pureDoubleCech sX V D p).tot.H (Int.ofNat (q + 1))) :=
      @Equiv.subsingleton _ _ (hqisH.equiv (Int.ofNat (q + 1))).symm.toEquiv hDvanish
    have hVvanish : Subsingleton ((cechCohomComplex sX V p).H (Int.ofNat (q + 1))) :=
      @Equiv.subsingleton _ _ (hqisV.equiv (Int.ofNat (q + 1))).toEquiv hBvanish
    have hmem : c ∈ (cechCohomComplex sX V p).boundaries (Int.ofNat (q + 1)) :=
      (KComplex.H_subsingleton_iff (cechCohomComplex sX V p) (Int.ofNat (q + 1))).mp hVvanish hc
    exact (KComplex.mem_boundaries_succ_iff (cechCohomComplex sX V p) q c).mp hmem

end CechExact

end HodgeComputer.CechDeRham
