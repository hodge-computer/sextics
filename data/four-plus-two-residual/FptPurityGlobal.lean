import Proposal.FptGysinClass
import Proposal.FptPurityBadLocus
import HodgeComputer.Constructions.CechDeRham.PurityKunneth
import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# FptPurityGlobal: Curve Support Purity, Bad-Locus Open Geometry, and Global Gysin Extension

Establishes the global purity extension of the 5-open Gysin class `[M']` from `U₁ ×_K T_K`
to `C ×_K T_K`, parameterized by the 3-fold purity hypothesis `hTK_purity` on `T_K \ U_{FG}`:

1. **Curve Support Purity (`a = 2`):**
   - `curveC_H0_restrict_bijective` and `curveC_H1_restrict_injective` via the algebraic
     derivation `derL` on `L_Γ` and Nakayama/DVR differential regularity at every height-1 prime
     of `O0Ring` and `OInfRing`.
   - `curveC_support_vanish_below_two : ∀ p < 2, Subsingleton (H^p_{C \ U₁}(C))`.
2. **Open-Set Geometry on `C ×_K T_K`:**
   - `A0_open`, `U_FG_open`, `Y'_open`, `W_Z'_open` with `W_Z'_open_inf_U1`, `W_Z'_open_sup_U1`,
     `A0_le_W_Z'_open`, and `Nonempty (FinAffineCover ...)` witnesses.
3. **Parameterized Global Extension & Bi-Eigenprojection:**
   - `globalGysinSupportClass`, `globalGysinClass`, `globalGysinClass_restrict_U1`,
     `globalGysinClass_restrict_A0`, and `globalGysinClass_biEigen_restrict_A0`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

/-! ## Section 1: Curve Support Purity (`a = 2`) -/

section CurvePurity

/-! ### 1.1: Degree-0 and Degree-1 Algebraic de Rham Module Identifications -/

/-- Canonical `K`-linear equivalence `A ≃ₗ[K] Ω⁰_{A/K}` via `a ↦ algebraMap A (DeRhamAlg K A) a`. -/
private def deRham0Equiv (A : Type) [CommRing A] [Algebra K A] :
    A ≃ₗ[K] deRhamModule K A 0 := by
  let fwd : A →ₗ[K] deRhamModule K A 0 :=
    { toFun := fun a => ⟨algebraMap A (DeRhamAlg K A) a, by
        have h1 : (1 : DeRhamAlg K A) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
          simp [ExteriorAlgebra.ιMulti_apply]
        have hm : (1 : DeRhamAlg K A) ∈ ⋀[A]^0 (KaehlerDifferential K A) := by
          rw [h1]; exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ a hm⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun c a => Subtype.ext (by
        change algebraMap A (DeRhamAlg K A) (c • a) = c • algebraMap A (DeRhamAlg K A) a
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K A (DeRhamAlg K A),
          ← Algebra.smul_def]) }
  let aug : DeRhamAlg K A →ₐ[A] A :=
    ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩
  let bwd : deRhamModule K A 0 →ₗ[K] A :=
    { toFun := fun ω => aug ω.1
      map_add' := fun x y => map_add aug x.1 y.1
      map_smul' := fun c x => by
        change aug (c • x.1) = c • aug x.1
        rw [← algebraMap_smul A c x.1, map_smul, algebraMap_smul] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext ω
    change algebraMap A (DeRhamAlg K A) (aug ω.1) = ω.1
    have hmem : ω.1 ∈ ⋀[A]^0 (KaehlerDifferential K A) := ω.2
    generalize hval : ω.1 = y at hmem ⊢
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 0] at hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      simp [ExteriorAlgebra.ιMulti_apply]
    · simp
    · intro x z _ _ hx hz; rw [map_add, map_add, hx, hz]
    · intro a x _ hx
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, hx, Algebra.algebraMap_self,
        RingHom.id_apply]
  · ext a
    change aug (algebraMap A (DeRhamAlg K A) a) = a
    exact AlgHom.commutes aug a

private lemma deRham0Equiv_apply {A : Type} [CommRing A] [Algebra K A] (a : A) :
    (deRham0Equiv A a).1 = algebraMap A (DeRhamAlg K A) a := rfl

private lemma deRhamMap_deRham0Equiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (a : A) :
    deRhamMap f 0 (deRham0Equiv A a) = deRham0Equiv B (f a) :=
  Subtype.ext (deRhamAlgMap_algebraMap f a)

/-- Canonical `K`-linear equivalence `Ω¹_{A/K} ≃ₗ[K] deRhamModule K A 1` via `ω ↦ ι ω`. -/
private def deRham1Equiv (A : Type) [CommRing A] [Algebra K A] :
    KaehlerDifferential K A ≃ₗ[K] deRhamModule K A 1 := by
  let fwd : KaehlerDifferential K A →ₗ[K] deRhamModule K A 1 :=
    { toFun := fun ω => ⟨ExteriorAlgebra.ι A ω, by simp⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun c x => Subtype.ext (by
        change ExteriorAlgebra.ι A (c • x) = c • ExteriorAlgebra.ι A x
        rw [← algebraMap_smul A c x, map_smul, algebraMap_smul]) }
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · intro x y hxy
    exact (ExteriorAlgebra.ι_inj A x y).mp (congrArg Subtype.val hxy)
  · intro η
    have hmem : η.1 ∈ ⋀[A]^1 (KaehlerDifferential K A) := η.2
    suffices h : ∃ ω : KaehlerDifferential K A, ExteriorAlgebra.ι A ω = η.1 by
      obtain ⟨ω, hω⟩ := h
      exact ⟨ω, Subtype.ext hω⟩
    generalize hval : η.1 = y at hmem ⊢
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 1] at hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      exact ⟨v 0, by simp [ExteriorAlgebra.ιMulti_apply]⟩
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨ω₁, rfl⟩ ⟨ω₂, rfl⟩
      exact ⟨ω₁ + ω₂, map_add _ _ _⟩
    · rintro a _ _ ⟨ω, rfl⟩
      exact ⟨a • ω, map_smul _ _ _⟩

private lemma deRham1Equiv_apply {A : Type} [CommRing A] [Algebra K A]
    (ω : KaehlerDifferential K A) :
    (deRham1Equiv A ω).1 = ExteriorAlgebra.ι A ω := rfl

private lemma deRham1Equiv_smul {A : Type} [CommRing A] [Algebra K A]
    (a : A) (ω : KaehlerDifferential K A) :
    deRham1Equiv A (a • ω) = a • deRham1Equiv A ω :=
  Subtype.ext (map_smul (ExteriorAlgebra.ι A) a ω)

private lemma deRhamDiff_deRham0Equiv {A : Type} [CommRing A] [Algebra K A] (a : A) :
    deRhamDiff K A 0 (deRham0Equiv A a) = deRham1Equiv A (KaehlerDifferential.D K A a) :=
  Subtype.ext (deRhamTotalDiff_algebraMap K A a)

private lemma deRhamMap_deRham1Equiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (ω : KaehlerDifferential K A) :
    deRhamMap f 1 (deRham1Equiv A ω) = deRham1Equiv B (kaehlerMap f ω) :=
  Subtype.ext (deRhamAlgMap_ι f ω)

/-! ### 1.2: Universal `Spec A ↪ X` Section Equivalence & Curve Chart Identifications -/

/-- Universal `K`-algebra equivalence `A ≃ₐ[K] Sec sX U` for an open immersion
`ιA : Spec A ⟶ X` over `Spec K` with `opensRange = U`. -/
private def specOpenSecEquiv {X : Scheme.{0}} {sX : X ⟶ SpecK}
    (A : Type) [CommRing A] [Algebra K A]
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (hιA_s : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (U : X.Opens) (hU : ιA.opensRange = U) :
    A ≃ₐ[K] Sec sX U := by
  have hrange : ιA ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact hU
  have hle : ⊤ ≤ ιA ⁻¹ᵁ U := by
    rw [← hrange]; exact (ιA.preimage_image_eq ⊤).ge
  let φ : Sec sX U →+* A :=
    (ιA.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom
  have hφ_bij : Function.Bijective φ :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq ιA hrange hle)
  have hφ_K : ∀ c : K, φ (algebraMap K (Sec sX U) c) = algebraMap K A c := by
    intro c
    have h1 := KunnethPullbackAux.appLE_appLE_apply ιA sX ⊤ U ⊤
      (le_preimage_top sX U) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq hιA_s ⊤ ⊤
      (hle.trans (ιA.preimage_mono (le_preimage_top sX U)))
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap K A))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop :=
      Scheme.Hom.appLE_eq_app _
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
      ((ιA.appLE U ⊤ hle).hom ((sX.appLE ⊤ U (le_preimage_top sX U)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K A c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', h3]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K A) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K A))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    exact h4.trans (congrArg (algebraMap K A) hinv)
  exact (AlgEquiv.ofBijective { __ := φ, commutes' := hφ_K } hφ_bij).symm

private lemma specOpenSecEquiv_symm_apply {X : Scheme.{0}} {sX : X ⟶ SpecK}
    (A : Type) [CommRing A] [Algebra K A]
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (hιA_s : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (U : X.Opens) (hU : ιA.opensRange = U) (hle : ⊤ ≤ ιA ⁻¹ᵁ U) (x : Sec sX U) :
    (specOpenSecEquiv A ιA hιA_s U hU).symm x =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom ((ιA.appLE U ⊤ hle).hom x) := rfl

private lemma secRes_specOpenSecEquiv {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (hιA_s : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (U : X.Opens) (hU : ιA.opensRange = U)
    (ιB : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ιB]
    (hιB_s : ιB ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (V : X.Opens) (hV : ιB.opensRange = V)
    (hVU : V ≤ U) (φ : A →ₐ[K] B)
    (hfac : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ιA = ιB) (a : A) :
    secRes sX hVU (specOpenSecEquiv A ιA hιA_s U hU a) =
      specOpenSecEquiv B ιB hιB_s V hV (φ a) := by
  apply (specOpenSecEquiv B ιB hιB_s V hV).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  have hleA : ⊤ ≤ ιA ⁻¹ᵁ U := by rw [← hU]; exact ιA.preimage_opensRange.ge
  have hleB : ⊤ ≤ ιB ⁻¹ᵁ V := by rw [← hV]; exact ιB.preimage_opensRange.ge
  rw [specOpenSecEquiv_symm_apply B ιB hιB_s V hV hleB]
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
    ((X.presheaf.map (homOfLE hVU).op ≫ ιB.appLE V ⊤ hleB).hom
      (specOpenSecEquiv A ιA hιA_s U hU a)) = φ a
  rw [Scheme.Hom.map_appLE]
  have h2 := KunnethPullbackAux.appLE_eq_of_eq hfac.symm U ⊤ (hleB.trans (ιB.preimage_mono hVU))
  have h2' := congrArg (fun m => (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
    (m.hom (specOpenSecEquiv A ιA hιA_s U hU a))) h2
  rw [h2']
  have h1 := KunnethPullbackAux.appLE_appLE_apply (Spec.map (CommRingCat.ofHom φ.toRingHom)) ιA
    U ⊤ ⊤ hleA le_top (specOpenSecEquiv A ιA hιA_s U hU a)
  rw [← h1]
  have h3 : (Spec.map (CommRingCat.ofHom φ.toRingHom)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [h3]
  have hnat : ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom) =
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom φ.toRingHom :=
    Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)
  have h4 := congrArg (fun m => m.hom ((ιA.appLE U ⊤ hleA).hom (specOpenSecEquiv A ιA hιA_s U hU a))) hnat
  refine h4.trans (congrArg φ ?_)
  change (specOpenSecEquiv A ιA hιA_s U hU).symm (specOpenSecEquiv A ιA hιA_s U hU a) = a
  exact AlgEquiv.symm_apply_apply _ a

private lemma curveGlueData_ι_false_sC :
    (curveGlueData.ι false : Spec (CommRingCat.of O0Ring) ⟶ curveC) ≫ sC =
      Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
  curveOpenCover.ι_glueMorphisms _ _ false

private lemma curveGlueData_ι_true_sC :
    (curveGlueData.ι true : Spec (CommRingCat.of OInfRing) ⟶ curveC) ≫ sC =
      Spec.map (CommRingCat.ofHom (algebraMap K OInfRing)) :=
  curveOpenCover.ι_glueMorphisms _ _ true

/-- Open immersion `Spec O0AwayT ⟶ curveC` identifying `curveOpen false ⊓ curveOpen true`. -/
private def overlapToC : Spec (CommRingCat.of O0AwayT) ⟶ curveC :=
  Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) ≫ curveGlueData.ι false

private instance : IsOpenImmersion overlapToC :=
  @IsOpenImmersion.comp _ _ _ _ _ (curveGlueData.f_open false true)
    (curveGlueData.ι_isOpenImmersion false)

private lemma overlapToC_eq_true :
    overlapToC =
      Spec.map (CommRingCat.ofHom (overlapAlgEquiv.symm.toAlgHom.comp
        (IsScalarTower.toAlgHom K OInfRing OInfAwayT)).toRingHom) ≫
      curveGlueData.ι true := by
  have hg := curveGlueData.glue_condition false true
  change curveGlueData.f false true ≫ curveGlueData.ι false = _
  rw [← hg]
  change (Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT))) ≫ curveGlueData.ι true = _
  rw [← Spec.map_comp]
  rfl

private lemma overlapToC_opensRange :
    overlapToC.opensRange = curveOpen false ⊓ curveOpen true := by
  let iso : pullback (curveGlueData.ι false) (curveGlueData.ι true) ≅ Spec (CommRingCat.of O0AwayT) :=
    Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _)
      (curveGlueData.vPullbackConeIsLimit false true)
  have hfst : iso.inv ≫ pullback.fst (curveGlueData.ι false) (curveGlueData.ι true) =
      curveGlueData.f false true :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingCospan.left
  have hcomp : overlapToC =
      iso.inv ≫ pullback.fst (curveGlueData.ι false) (curveGlueData.ι true) ≫
        curveGlueData.ι false := by
    change curveGlueData.f false true ≫ curveGlueData.ι false = _
    rw [← Category.assoc, hfst]
  apply Opens.ext; ext x
  change x ∈ Set.range overlapToC ↔ x ∈ Set.range (curveGlueData.ι false) ∩ Set.range (curveGlueData.ι true)
  rw [← IsOpenImmersion.range_pullback_to_base_of_left (curveGlueData.ι false) (curveGlueData.ι true)]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨iso.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hcomp]
  · rintro ⟨y, rfl⟩
    refine ⟨iso.hom y, ?_⟩
    rw [← Scheme.Hom.comp_apply, hcomp, ← Category.assoc, iso.hom_inv_id, Category.id_comp]

private lemma overlapToC_sC :
    overlapToC ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0AwayT)) := by
  rw [overlapToC, Category.assoc, curveGlueData_ι_false_sC, ← Spec.map_comp]
  rfl

/-- `K`-algebra equivalence `O0Ring ≃ₐ[K] Sec sC (curveOpen false)`. -/
private def o0SecEquiv : O0Ring ≃ₐ[K] Sec sC (curveOpen false) :=
  specOpenSecEquiv O0Ring (curveGlueData.ι false) curveGlueData_ι_false_sC (curveOpen false) rfl

/-- `K`-algebra equivalence `OInfRing ≃ₐ[K] Sec sC (curveOpen true)`. -/
private def oInfSecEquiv : OInfRing ≃ₐ[K] Sec sC (curveOpen true) :=
  specOpenSecEquiv OInfRing (curveGlueData.ι true) curveGlueData_ι_true_sC (curveOpen true) rfl

/-- `K`-algebra equivalence `O0AwayT ≃ₐ[K] Sec sC (curveOpen false ⊓ curveOpen true)`. -/
private def o0AwayTSecEquiv : O0AwayT ≃ₐ[K] Sec sC (curveOpen false ⊓ curveOpen true) :=
  specOpenSecEquiv O0AwayT overlapToC overlapToC_sC
    (curveOpen false ⊓ curveOpen true) overlapToC_opensRange

private lemma curveU1Hom_sC :
    curveU1Hom ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K R1)) := by
  rw [curveU1Hom, Category.assoc, curveGlueData_ι_false_sC, ← Spec.map_comp]
  rfl

/-- `K`-algebra equivalence `R1 ≃ₐ[K] Sec sC curveU1`. -/
private def r1CurveSecEquiv : R1 ≃ₐ[K] Sec sC curveU1 :=
  specOpenSecEquiv R1 curveU1Hom curveU1Hom_sC curveU1 rfl

private lemma secRes_o0_to_overlap (a : O0Ring) :
    secRes sC (inf_le_left : curveOpen false ⊓ curveOpen true ≤ curveOpen false) (o0SecEquiv a) =
      o0AwayTSecEquiv (algebraMap O0Ring O0AwayT a) :=
  secRes_specOpenSecEquiv (curveGlueData.ι false) curveGlueData_ι_false_sC (curveOpen false) rfl
    overlapToC overlapToC_sC (curveOpen false ⊓ curveOpen true) overlapToC_opensRange
    inf_le_left (IsScalarTower.toAlgHom K O0Ring O0AwayT) rfl a

private lemma secRes_oInf_to_overlap (b : OInfRing) :
    secRes sC (inf_le_right : curveOpen false ⊓ curveOpen true ≤ curveOpen true) (oInfSecEquiv b) =
      o0AwayTSecEquiv (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) :=
  secRes_specOpenSecEquiv (curveGlueData.ι true) curveGlueData_ι_true_sC (curveOpen true) rfl
    overlapToC overlapToC_sC (curveOpen false ⊓ curveOpen true) overlapToC_opensRange
    inf_le_right (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT))
    overlapToC_eq_true.symm b

private lemma secRes_o0_to_u1 (a : O0Ring) :
    secRes sC curveU1_le_curveOpen_false (o0SecEquiv a) =
      r1CurveSecEquiv (algebraMap O0Ring R1 a) :=
  secRes_specOpenSecEquiv (curveGlueData.ι false) curveGlueData_ι_false_sC (curveOpen false) rfl
    curveU1Hom curveU1Hom_sC curveU1 rfl
    curveU1_le_curveOpen_false (IsScalarTower.toAlgHom K O0Ring R1) rfl a

private lemma top_le_preimage_curveU1 : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ curveU1 :=
  fun x _ => x.2

private lemma r1SecEquiv_eq_pullback (a : R1) :
    secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1 (r1CurveSecEquiv a) =
      r1SecEquiv a := by
  have h1 : ∀ x : Sec sC curveU1,
      secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1 x =
        KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤
          (secRes sC (le_of_eq (by rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι])) x) := by
    intro x
    change (curveU1.ι.appLE curveU1 ⊤ _).hom x =
      (curveC.presheaf.map _ ≫ curveU1.ι.appLE (curveU1.ι ''ᵁ ⊤) ⊤ _).hom x
    rw [Scheme.Hom.map_appLE]
  exact h1 (r1CurveSecEquiv a)

/-! ### 1.3: Algebraic Derivation `derL` on `LGamma` and Constants = Algebraic Elements over `K` -/

/-- Characteristic zero of `K = FptSymbols.GenericField`. -/
private instance instCharZeroK : CharZero K :=
  ⟨fun m n h => Nat.cast_injective
    (((IsFractionRing.injective FptSymbols.ParamPoly K).comp
      (MvPolynomial.C_injective (Fin 44) ℂ)) (by
        simp only [Function.comp_apply, map_natCast]
        exact h))⟩

private lemma exists_r1_frac (x : LGamma) :
    ∃ a b : R1, b ≠ 0 ∧ r1ToLGamma b * x = r1ToLGamma a := by
  obtain ⟨⟨a₀, s₀⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O0Ring) x
  dsimp only
  refine ⟨algebraMap O0Ring R1 a₀, algebraMap O0Ring R1 s₀.1, fun h0 => ?_, ?_⟩
  · have h1 : algebraMap O0Ring LGamma s₀.1 = 0 := by
      rw [← r1ToLGamma_algebraMap, h0, map_zero]
    exact (nonZeroDivisors.ne_zero s₀.2) (o0_algebraMap_injective (h1.trans (map_zero _).symm))
  · rw [r1ToLGamma_algebraMap, r1ToLGamma_algebraMap]
    exact IsLocalization.mk'_spec' LGamma a₀ s₀

private lemma derR1_frac_well_def {a₁ b₁ a₂ b₂ : R1} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : r1ToLGamma a₁ / r1ToLGamma b₁ = r1ToLGamma a₂ / r1ToLGamma b₂) :
    (r1ToLGamma b₁ * r1ToLGamma (derR1 a₁) - r1ToLGamma a₁ * r1ToLGamma (derR1 b₁)) /
        (r1ToLGamma b₁) ^ 2 =
      (r1ToLGamma b₂ * r1ToLGamma (derR1 a₂) - r1ToLGamma a₂ * r1ToLGamma (derR1 b₂)) /
        (r1ToLGamma b₂) ^ 2 := by
  have hb₁L : r1ToLGamma b₁ ≠ 0 := fun h0 => hb₁ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₂L : r1ToLGamma b₂ ≠ 0 := fun h0 => hb₂ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hcrossL : r1ToLGamma (a₁ * b₂) = r1ToLGamma (a₂ * b₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb₁L hb₂L).mp heq
  have hcross : a₁ * b₂ = a₂ * b₁ := r1ToLGamma_injective hcrossL
  have hD := congrArg (fun u => r1ToLGamma (derR1 u)) hcross
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hD
  rw [div_eq_div_iff (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L)]
  have hcrossL' : r1ToLGamma a₁ * r1ToLGamma b₂ = r1ToLGamma a₂ * r1ToLGamma b₁ := by
    simpa only [map_mul] using hcrossL
  linear_combination r1ToLGamma b₁ * r1ToLGamma b₂ * hD -
    (r1ToLGamma (derR1 b₁) * r1ToLGamma b₂ + r1ToLGamma b₁ * r1ToLGamma (derR1 b₂)) * hcrossL'

private def derLFun (x : LGamma) : LGamma :=
  let a := (exists_r1_frac x).choose
  let b := (exists_r1_frac x).choose_spec.choose
  (r1ToLGamma b * r1ToLGamma (derR1 a) - r1ToLGamma a * r1ToLGamma (derR1 b)) / (r1ToLGamma b) ^ 2

private lemma derLFun_eq {x : LGamma} {a b : R1} (hb : b ≠ 0) (hbx : r1ToLGamma b * x = r1ToLGamma a) :
    derLFun x = (r1ToLGamma b * r1ToLGamma (derR1 a) - r1ToLGamma a * r1ToLGamma (derR1 b)) /
      (r1ToLGamma b) ^ 2 := by
  let a₀ := (exists_r1_frac x).choose
  let b₀ := (exists_r1_frac x).choose_spec.choose
  have hb₀ : b₀ ≠ 0 := (exists_r1_frac x).choose_spec.choose_spec.1
  have hbx₀ : r1ToLGamma b₀ * x = r1ToLGamma a₀ := (exists_r1_frac x).choose_spec.choose_spec.2
  have hbL : r1ToLGamma b ≠ 0 := fun h0 => hb (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₀L : r1ToLGamma b₀ ≠ 0 := fun h0 => hb₀ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  apply derR1_frac_well_def hb₀ hb
  rw [← hbx₀, ← hbx, mul_div_cancel_left₀ _ hb₀L, mul_div_cancel_left₀ _ hbL]

private lemma derLFun_add (x y : LGamma) : derLFun (x + y) = derLFun x + derLFun y := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := exists_r1_frac x
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := exists_r1_frac y
  have hb₁₂ : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hsum : r1ToLGamma (b₁ * b₂) * (x + y) = r1ToLGamma (a₁ * b₂ + a₂ * b₁) := by
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination r1ToLGamma b₂ * h₁ + r1ToLGamma b₁ * h₂
  rw [derLFun_eq hb₁₂ hsum, derLFun_eq hb₁ h₁, derLFun_eq hb₂ h₂]
  have hb₁L : r1ToLGamma b₁ ≠ 0 := fun h0 => hb₁ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₂L : r1ToLGamma b₂ ≠ 0 := fun h0 => hb₂ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₁₂L : r1ToLGamma (b₁ * b₂) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hb₁L hb₂L
  rw [div_add_div _ _ (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L),
    div_eq_div_iff (pow_ne_zero 2 hb₁₂L)
      (mul_ne_zero (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L))]
  simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
  ring

private lemma derLFun_smul (c : K) (x : LGamma) : derLFun (c • x) = c • derLFun x := by
  obtain ⟨a, b, hb, hbx⟩ := exists_r1_frac x
  have hcx : r1ToLGamma b * (c • x) = r1ToLGamma (c • a) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, r1ToLGamma_algebraMap_K, ← mul_assoc,
      mul_comm (r1ToLGamma b), mul_assoc, hbx]
  rw [derLFun_eq hb hcx, derLFun_eq hb hbx, Derivation.map_smul]
  simp only [Algebra.smul_def, map_mul, r1ToLGamma_algebraMap_K]
  ring

private lemma derLFun_one : derLFun 1 = 0 := by
  rw [derLFun_eq one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero,
    map_zero, mul_zero, sub_self, zero_div]

private lemma derLFun_mul (x y : LGamma) : derLFun (x * y) = x • derLFun y + y • derLFun x := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := exists_r1_frac x
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := exists_r1_frac y
  have hb₁₂ : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hmul : r1ToLGamma (b₁ * b₂) * (x * y) = r1ToLGamma (a₁ * a₂) := by
    rw [map_mul, map_mul]
    calc r1ToLGamma b₁ * r1ToLGamma b₂ * (x * y)
        = (r1ToLGamma b₁ * x) * (r1ToLGamma b₂ * y) := by ring
      _ = r1ToLGamma a₁ * r1ToLGamma a₂ := by rw [h₁, h₂]
  rw [derLFun_eq hb₁₂ hmul, derLFun_eq hb₁ h₁, derLFun_eq hb₂ h₂]
  have hb₁L : r1ToLGamma b₁ ≠ 0 := fun h0 => hb₁ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₂L : r1ToLGamma b₂ ≠ 0 := fun h0 => hb₂ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₁₂L : r1ToLGamma (b₁ * b₂) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hb₁L hb₂L
  have hx : x = r1ToLGamma a₁ / r1ToLGamma b₁ := eq_div_of_mul_eq hb₁L (by rw [mul_comm]; exact h₁)
  have hy : y = r1ToLGamma a₂ / r1ToLGamma b₂ := eq_div_of_mul_eq hb₂L (by rw [mul_comm]; exact h₂)
  rw [hx, hy, smul_eq_mul, smul_eq_mul, div_mul_div_comm, div_mul_div_comm,
    div_add_div _ _ (mul_ne_zero hb₁L (pow_ne_zero 2 hb₂L)) (mul_ne_zero hb₂L (pow_ne_zero 2 hb₁L)),
    div_eq_div_iff (pow_ne_zero 2 hb₁₂L)
      (mul_ne_zero (mul_ne_zero hb₁L (pow_ne_zero 2 hb₂L)) (mul_ne_zero hb₂L (pow_ne_zero 2 hb₁L)))]
  simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
  ring

/-- The canonical `K`-derivation `d/dt : Derivation K LGamma LGamma` extending `derR1`. -/
private def derL : Derivation K LGamma LGamma where
  toFun := derLFun
  map_add' := derLFun_add
  map_smul' := derLFun_smul
  map_one_eq_zero' := derLFun_one
  leibniz' := derLFun_mul

private lemma derL_r1ToLGamma (a : R1) : derL (r1ToLGamma a) = r1ToLGamma (derR1 a) := by
  change derLFun (r1ToLGamma a) = _
  rw [derLFun_eq (a := a) (b := 1) one_ne_zero (by rw [map_one, one_mul]),
    Derivation.map_one_eq_zero, map_one, map_zero, one_mul, mul_zero, sub_zero, one_pow, div_one]

private lemma derL_tParamL : derL tParamL = 1 := by
  have ht : r1ToLGamma tParamR1 = tParamL := r1ToLGamma_zVarsR1 ⟨43, by omega⟩
  rw [← ht, derL_r1ToLGamma, derR1_tParamR1, map_one]

private lemma derL_algebraMap_poly (p : Polynomial K) :
    derL (algebraMap (Polynomial K) LGamma p) = algebraMap (Polynomial K) LGamma p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    have hX : algebraMap (Polynomial K) LGamma Polynomial.X = tParamL := by
      rw [← algebraMap_tO0, IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma]
      rfl
    have hm : algebraMap (Polynomial K) LGamma (Polynomial.monomial n c) =
        algebraMap K LGamma c * tParamL ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) LGamma]
    rw [hm, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Derivation.leibniz_pow, derL_tParamL, Polynomial.derivative_monomial]
    simp only [smul_eq_mul, mul_one]
    cases n with
    | zero => simp
    | succ k =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) LGamma, map_mul, map_natCast,
        nsmul_eq_mul]
      ring

private lemma derL_ktField_mem_range (c : KtField) :
    ∃ c' : KtField, derL (algebraMap KtField LGamma c) = algebraMap KtField LGamma c' := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) c
  dsimp only
  have hb_ne : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbK_ne : algebraMap (Polynomial K) KtField b.1 ≠ 0 := fun h0 =>
    hb_ne (IsFractionRing.injective (Polynomial K) KtField (h0.trans (map_zero _).symm))
  have hbL_ne : algebraMap (Polynomial K) LGamma b.1 ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma]
    exact fun h0 => hbK_ne (RingHom.injective (algebraMap KtField LGamma) (h0.trans (map_zero _).symm))
  let c' : KtField :=
    (algebraMap (Polynomial K) KtField (b.1 * a.derivative - a * b.1.derivative)) /
      (algebraMap (Polynomial K) KtField b.1) ^ 2
  refine ⟨c', ?_⟩
  have hspec := congrArg (algebraMap KtField LGamma) (IsLocalization.mk'_spec' KtField a b)
  rw [map_mul, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma,
    ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma] at hspec
  have hD := congrArg derL hspec
  rw [Derivation.leibniz, derL_algebraMap_poly, derL_algebraMap_poly, smul_eq_mul, smul_eq_mul] at hD
  have hc'L : algebraMap KtField LGamma c' =
      (algebraMap (Polynomial K) LGamma b.1 * algebraMap (Polynomial K) LGamma a.derivative -
        algebraMap (Polynomial K) LGamma a * algebraMap (Polynomial K) LGamma b.1.derivative) /
        (algebraMap (Polynomial K) LGamma b.1) ^ 2 := by
    simp only [c', map_div₀, map_pow, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma,
      map_sub, map_mul]
  rw [hc'L]
  apply mul_left_cancel₀ (pow_ne_zero 2 hbL_ne)
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hbL_ne)]
  linear_combination algebraMap (Polynomial K) LGamma b.1 * hD -
    algebraMap (Polynomial K) LGamma b.1.derivative * hspec

private lemma eq_C_of_derivative_eq_zero {p : Polynomial K} (hp : p.derivative = 0) :
    ∃ c : K, p = Polynomial.C c := by
  refine ⟨p.coeff 0, ?_⟩
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_C_succ]
    have hk : p.derivative.coeff k = 0 := by rw [hp]; rfl
    rw [Polynomial.coeff_derivative] at hk
    have hne : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact (mul_eq_zero.mp hk).resolve_right hne

private lemma ktField_mem_K_of_derL_eq_zero {c : KtField}
    (hc : derL (algebraMap KtField LGamma c) = 0) :
    ∃ k : K, c = algebraMap K KtField k := by
  classical
  have hex : ∃ n : ℕ, ∃ a b : Polynomial K, b ≠ 0 ∧ b.natDegree = n ∧
      algebraMap (Polynomial K) KtField b * c = algebraMap (Polynomial K) KtField a := by
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) c
    exact ⟨b.1.natDegree, a, b.1, nonZeroDivisors.ne_zero b.2, rfl, IsLocalization.mk'_spec' KtField a b⟩
  let nMin := Nat.find hex
  obtain ⟨a, b, hb_ne, hb_deg, hbc⟩ := Nat.find_spec hex
  have hspecL := congrArg (algebraMap KtField LGamma) hbc
  rw [map_mul, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma,
    ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma] at hspecL
  have hD := congrArg derL hspecL
  rw [Derivation.leibniz, hc, smul_zero, zero_add, smul_eq_mul,
    derL_algebraMap_poly, derL_algebraMap_poly] at hD
  have hba : b * a.derivative = a * b.derivative := by
    have hL : algebraMap (Polynomial K) LGamma (b * a.derivative) =
        algebraMap (Polynomial K) LGamma (a * b.derivative) := by
      rw [map_mul, map_mul]
      calc algebraMap (Polynomial K) LGamma b * algebraMap (Polynomial K) LGamma a.derivative
          = algebraMap (Polynomial K) LGamma b *
              (algebraMap KtField LGamma c * algebraMap (Polynomial K) LGamma b.derivative) := by
            rw [← hD]
        _ = (algebraMap (Polynomial K) LGamma b * algebraMap KtField LGamma c) *
              algebraMap (Polynomial K) LGamma b.derivative := by ring
        _ = algebraMap (Polynomial K) LGamma a * algebraMap (Polynomial K) LGamma b.derivative := by
            rw [hspecL]
    have hinj : Function.Injective (algebraMap (Polynomial K) LGamma) := by
      have hcomp : algebraMap (Polynomial K) LGamma =
          (algebraMap KtField LGamma).comp (algebraMap (Polynomial K) KtField) :=
        RingHom.ext fun p => IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma p
      rw [hcomp]
      exact (RingHom.injective (algebraMap KtField LGamma)).comp
        (IsFractionRing.injective (Polynomial K) KtField)
    exact hinj hL
  have hdeg0 : b.natDegree = 0 := by
    by_contra hpos
    have hb_nu : ¬ IsUnit b := fun hu => hpos (Polynomial.natDegree_eq_zero_of_isUnit hu)
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hb_nu hb_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_deg_pos : 0 < q.natDegree := by
      by_contra h0
      have hq0 : q.natDegree = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hqC, h, map_zero])
      exact hq_irr.not_isUnit (by rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have hq_ndvd_a : ¬ (q ∣ a) := by
      rintro ⟨a', ha'⟩
      obtain ⟨b', hb'⟩ := hq_dvd
      have hb'_ne : b' ≠ 0 := fun h => hb_ne (by rw [hb', h, mul_zero])
      have hlt : b'.natDegree < nMin := by
        change b'.natDegree < Nat.find hex
        rw [← hb_deg, hb', Polynomial.natDegree_mul hq_irr.ne_zero hb'_ne]
        omega
      have hbc' : algebraMap (Polynomial K) KtField b' * c = algebraMap (Polynomial K) KtField a' := by
        have hqK_ne : algebraMap (Polynomial K) KtField q ≠ 0 := fun h =>
          hq_irr.ne_zero (IsFractionRing.injective (Polynomial K) KtField (h.trans (map_zero _).symm))
        apply mul_left_cancel₀ hqK_ne
        rw [← mul_assoc, ← map_mul, ← hb', ← map_mul, ← ha']
        exact hbc
      exact Nat.find_min hex hlt ⟨a', b', hb'_ne, rfl, hbc'⟩
    have hpow_ex : ∃ m : ℕ, ¬ (q ^ (m + 1) ∣ b) := by
      refine ⟨b.natDegree, ?_⟩
      rintro ⟨w, hw⟩
      have hw_ne : w ≠ 0 := fun h => hb_ne (by rw [hw, h, mul_zero])
      have hd : b.natDegree = (q ^ (b.natDegree + 1)).natDegree + w.natDegree := by
        conv_lhs => rw [hw]
        rw [Polynomial.natDegree_mul (pow_ne_zero _ hq_irr.ne_zero) hw_ne]
      rw [Polynomial.natDegree_pow] at hd
      nlinarith
    let m := Nat.find hpow_ex
    have hm_ndvd : ¬ (q ^ (m + 1) ∣ b) := Nat.find_spec hpow_ex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, zero_add, pow_one] at hm_ndvd
      exact hm_ndvd hq_dvd
    have hm_dvd : q ^ m ∣ b := by
      have hlt : m - 1 < m := by omega
      have h := Nat.find_min hpow_ex hlt
      push Not at h
      rwa [show m - 1 + 1 = m by omega] at h
    obtain ⟨u, hu⟩ := hm_dvd
    have hq_ndvd_u : ¬ (q ∣ u) := by
      rintro ⟨v, rfl⟩
      exact hm_ndvd ⟨v, by rw [hu, pow_succ]; ring⟩
    have hq_ndvd_q' : ¬ (q ∣ q.derivative) := by
      have hq'_ne : q.derivative ≠ 0 := by
        intro h0
        obtain ⟨c₀, hc₀⟩ := eq_C_of_derivative_eq_zero h0
        rw [hc₀, Polynomial.natDegree_C] at hq_deg_pos
        omega
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hq'_ne
      have hlt := Polynomial.natDegree_derivative_lt (show q.natDegree ≠ 0 by omega)
      omega
    have hbd : b.derivative =
        q ^ (m - 1) * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative) := by
      rw [hu, Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hpow : q ^ m = q ^ (m - 1) * q := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      simp only [Polynomial.C_eq_natCast]
      ring
    have hdvd_rhs : q ^ m ∣ a * b.derivative := by
      rw [← hba, hu]; exact ⟨u * a.derivative, by ring⟩
    rw [hbd] at hdvd_rhs
    have hpow : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ]; congr 1; omega
    rw [hpow] at hdvd_rhs
    have hdvd_q : q ∣ a * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative) := by
      obtain ⟨w, hw⟩ := hdvd_rhs
      refine ⟨w, mul_left_cancel₀ (pow_ne_zero (m - 1) hq_irr.ne_zero) ?_⟩
      calc q ^ (m - 1) * (a * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative))
          = a * (q ^ (m - 1) * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative)) := by ring
        _ = q ^ (m - 1) * q * w := hw
        _ = q ^ (m - 1) * (q * w) := by ring
    have hdvd_term : q ∣ a * (Polynomial.C (m : K) * q.derivative * u) := by
      have h1 : a * (Polynomial.C (m : K) * q.derivative * u) =
          a * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative) -
            q * (a * u.derivative) := by ring
      rw [h1]
      exact dvd_sub hdvd_q (dvd_mul_right q _)
    have hm_ne : (m : K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hq_ndvd_m : ¬ (q ∣ Polynomial.C (m : K)) := fun hd =>
      hq_irr.not_isUnit (isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr hm_ne).map Polynomial.C))
    rcases hq_prime.dvd_or_dvd hdvd_term with h1 | h2
    · exact hq_ndvd_a h1
    · rcases hq_prime.dvd_or_dvd h2 with h21 | h22
      · rcases hq_prime.dvd_or_dvd h21 with h31 | h32
        · exact hq_ndvd_m h31
        · exact hq_ndvd_q' h32
      · exact hq_ndvd_u h22
  have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hb0_ne : b.coeff 0 ≠ 0 := fun h => hb_ne (by rw [hbC, h, map_zero])
  have ha'0 : a.derivative = 0 := by
    rw [hbC, Polynomial.derivative_C, mul_zero] at hba
    exact (mul_eq_zero.mp hba).resolve_left (by rw [← hbC]; exact hb_ne)
  obtain ⟨a₀, haC⟩ := eq_C_of_derivative_eq_zero ha'0
  refine ⟨a₀ / b.coeff 0, ?_⟩
  have hbK_ne : algebraMap K KtField (b.coeff 0) ≠ 0 :=
    fun h => hb0_ne (RingHom.injective (algebraMap K KtField) (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hbK_ne
  have h1 : algebraMap K KtField (b.coeff 0) * c = algebraMap K KtField a₀ := by
    have hC1 : algebraMap (Polynomial K) KtField b = algebraMap K KtField (b.coeff 0) := by
      conv_lhs => rw [hbC]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) KtField]
    have hC2 : algebraMap (Polynomial K) KtField a = algebraMap K KtField a₀ := by
      conv_lhs => rw [haC]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) KtField]
    rwa [hC1, hC2] at hbc
  rw [h1, ← map_mul, mul_div_cancel₀ _ hb0_ne]

private lemma poly_sum_coeff {R : Type} [Semiring R] (n : ℕ) (f : ℕ → Polynomial R) (i : ℕ) :
    (∑ j ∈ Finset.range n, f j).coeff i = ∑ j ∈ Finset.range n, (f j).coeff i :=
  map_sum (Polynomial.lcoeff R i) f (Finset.range n)

/-- Any `x : LGamma` with `derL x = 0` is integral (algebraic) over `K`. -/
private lemma isIntegral_K_of_derL_eq_zero {x : LGamma} (hx : derL x = 0) :
    IsIntegral K x := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  have hx_int : IsIntegral KtField x := Algebra.IsIntegral.isIntegral x
  let P : Polynomial KtField := minpoly KtField x
  have hP_monic : P.Monic := minpoly.monic hx_int
  have hP_aeval : Polynomial.aeval x P = 0 := minpoly.aeval KtField x
  choose derCoeff hderCoeff using fun i : ℕ => derL_ktField_mem_range (P.coeff i)
  let Q : Polynomial KtField :=
    ∑ i ∈ Finset.range P.natDegree, Polynomial.C (derCoeff i) * Polynomial.X ^ i
  have hQ_aeval : Polynomial.aeval x Q = 0 := by
    have hsum := Polynomial.aeval_eq_sum_range (p := P) x
    rw [hP_aeval] at hsum
    have hD := congrArg derL hsum.symm
    rw [map_zero, map_sum, Finset.sum_range_succ] at hD
    have htop : derL (P.coeff P.natDegree • x ^ P.natDegree) = 0 := by
      rw [show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff, one_smul,
        Derivation.leibniz_pow, hx, smul_eq_mul, mul_zero, nsmul_eq_mul, mul_zero]
    rw [htop, add_zero] at hD
    rw [map_sum, ← hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def,
      Derivation.leibniz, Derivation.leibniz_pow, hx, smul_eq_mul, smul_eq_mul, mul_zero,
      nsmul_eq_mul, mul_zero, mul_zero, zero_add, smul_eq_mul, hderCoeff i, mul_comm]
  have hQ_deg : Q.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr
    intro i hi
    have hil : i < P.natDegree := Finset.mem_range.mp hi
    calc (Polynomial.C (derCoeff i) * Polynomial.X ^ i).degree
        ≤ (Polynomial.C (derCoeff i)).degree + (Polynomial.X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ < (P.natDegree : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr hil
  have hQ0 : Q = 0 := by
    by_contra hne
    let Q₁ : Polynomial KtField := Polynomial.C Q.leadingCoeff⁻¹ * Q
    have hQ₁_monic : Q₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne)
    have hQ₁_ev : Polynomial.aeval x Q₁ = 0 := by
      rw [map_mul, hQ_aeval, mul_zero]
    have hQ₁_deg : Q₁.degree = Q.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne)),
        zero_add]
    exact absurd (hQ₁_deg.trans_lt hQ_deg) (not_lt_of_ge (minpoly.min KtField x hQ₁_monic hQ₁_ev))
  have hcoeff_K : ∀ i : ℕ, ∃ k : K, P.coeff i = algebraMap K KtField k := by
    intro i
    by_cases hi : i < P.natDegree
    · have hci0 : derCoeff i = 0 := by
        have h := congrArg (fun f : Polynomial KtField => f.coeff i) hQ0
        dsimp only [Q] at h
        rw [Polynomial.coeff_zero, poly_sum_coeff, Finset.sum_eq_single i] at h
        · simpa using h
        · intro j _ hji
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hji.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
      have hd0 : derL (algebraMap KtField LGamma (P.coeff i)) = 0 := by
        rw [hderCoeff i, hci0, map_zero]
      exact ktField_mem_K_of_derL_eq_zero hd0
    · by_cases heq : i = P.natDegree
      · subst heq; exact ⟨1, by rw [map_one]; exact hP_monic.leadingCoeff⟩
      · exact ⟨0, by rw [map_zero]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
  choose cK hcK using hcoeff_K
  let PK : Polynomial K :=
    Polynomial.X ^ P.natDegree +
      ∑ i ∈ Finset.range P.natDegree, Polynomial.C (cK i) * Polynomial.X ^ i
  have hPK_top : PK.coeff P.natDegree = 1 := by
    simp only [PK, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte]
    rw [poly_sum_coeff]
    have h0 : ∑ j ∈ Finset.range P.natDegree,
        (Polynomial.C (cK j) * Polynomial.X ^ j).coeff P.natDegree = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : P.natDegree ≠ j := by have := Finset.mem_range.mp hj; omega
      rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
    rw [h0, add_zero]
  have hPK_map : PK.map (algebraMap K KtField) = P := by
    ext i
    rw [Polynomial.coeff_map]
    by_cases hi : i < P.natDegree
    · rw [hcK i]
      congr 1
      simp only [PK, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        show i ≠ P.natDegree by omega, ↓reduceIte, zero_add]
      rw [poly_sum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Polynomial.coeff_C_mul_X_pow]; simp [hji.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    · by_cases heq : i = P.natDegree
      · subst heq
        rw [hPK_top, map_one]
        exact (show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff).symm
      · have hgt : P.natDegree < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have h0 : PK.coeff i = 0 := by
          simp only [PK, Polynomial.coeff_add, Polynomial.coeff_X_pow, show i ≠ P.natDegree by omega,
            ↓reduceIte, zero_add]
          rw [poly_sum_coeff]
          apply Finset.sum_eq_zero
          intro j hj
          have hne : i ≠ j := by have := Finset.mem_range.mp hj; omega
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
        rw [h0, map_zero]
  refine ⟨PK, ?_, ?_⟩
  · have hdeg : PK.natDegree = P.natDegree := by
      have h1 := Polynomial.natDegree_map_eq_of_injective
        (RingHom.injective (algebraMap K KtField)) (p := PK)
      rw [hPK_map] at h1
      exact h1.symm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hPK_top]
  · have h1 : Polynomial.aeval x PK = Polynomial.aeval x (PK.map (algebraMap K KtField)) := by
      rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval x PK = 0
    rw [h1, hPK_map]
    exact hP_aeval

private lemma kaehler_D_eq_zero_of_isIntegral_K {A : Type*} [CommRing A] [IsDomain A]
    [Algebra K A] {x : A} (hx : IsIntegral K x) :
    KaehlerDifferential.D K A x = 0 := by
  let P : Polynomial K := minpoly K x
  have hP_irr : Irreducible P := minpoly.irreducible hx
  have hP_aeval : Polynomial.aeval x P = 0 := minpoly.aeval K x
  have hP_deg : P.natDegree ≠ 0 := by
    intro h0
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP_irr.ne_zero (by rw [hC, h, map_zero])
    exact hP_irr.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := eq_C_of_derivative_eq_zero h0
    have hc0 : c ≠ 0 := fun h => hP_irr.ne_zero (by rw [hc, h, map_zero])
    exact hP_irr.not_isUnit (by rw [hc]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hndvd : ¬ (P ∣ P.derivative) := fun hd =>
    not_lt_of_ge (Polynomial.natDegree_le_of_dvd hd hP'_ne) (Polynomial.natDegree_derivative_lt hP_deg)
  have hcop : IsCoprime P P.derivative := hP_irr.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  have hD_aeval : ∀ f : Polynomial K,
      KaehlerDifferential.D K A (Polynomial.aeval x f) =
        Polynomial.aeval x f.derivative • KaehlerDifferential.D K A x := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_smul, hp, hq]
    | monomial n c =>
      rw [Polynomial.derivative_monomial]
      conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
        Derivation.leibniz_pow]
      cases n with
      | zero => simp
      | succ k =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul A (k + 1), smul_smul, smul_smul]
  have h0 := congrArg (KaehlerDifferential.D K A) hP_aeval
  rw [map_zero, hD_aeval P] at h0
  have hunit : Polynomial.aeval x v * Polynomial.aeval x P.derivative = 1 := by
    have h1 := congrArg (Polynomial.aeval x) huv
    rw [map_add, map_mul, map_mul, map_one, hP_aeval, mul_zero, zero_add] at h1
    exact h1
  calc KaehlerDifferential.D K A x
      = (1 : A) • KaehlerDifferential.D K A x := (one_smul A _).symm
    _ = (Polynomial.aeval x v * Polynomial.aeval x P.derivative) • KaehlerDifferential.D K A x := by
        rw [hunit]
    _ = Polynomial.aeval x v • (Polynomial.aeval x P.derivative • KaehlerDifferential.D K A x) :=
        mul_smul _ _ _
    _ = 0 := by rw [h0, smul_zero]

/-! ### 1.4: DVR Differential Regularity on Dedekind Domains Finite over `K[t]` -/

/-- For any `A` finite over `Polynomial K` and prime `p` of `A`,
`KaehlerDifferential K (Localization.AtPrime p)` is finitely generated over `Localization.AtPrime p`. -/
private lemma kaehler_atPrime_fg {A : Type} [CommRing A] [Algebra K A]
    [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A] (p : Ideal A) [p.IsPrime] :
    (⊤ : Submodule (Localization.AtPrime p) (KaehlerDifferential K (Localization.AtPrime p))).FG := by
  classical
  let Ov := Localization.AtPrime p
  have hfgA : (⊤ : Submodule (Polynomial K) A).FG := Module.Finite.fg_top
  obtain ⟨Bfin, hBfin⟩ := hfgA
  let tA : A := algebraMap (Polynomial K) A Polynomial.X
  let gen : Finset (KaehlerDifferential K Ov) :=
    insert (KaehlerDifferential.D K Ov (algebraMap A Ov tA))
      (Bfin.image fun b => KaehlerDifferential.D K Ov (algebraMap A Ov b))
  refine ⟨gen, ?_⟩
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  have hA : ∀ a : A, KaehlerDifferential.D K Ov (algebraMap A Ov a) ∈ Submodule.span Ov (gen : Set _) := by
    have hpoly : ∀ f : Polynomial K,
        KaehlerDifferential.D K Ov (algebraMap A Ov (algebraMap (Polynomial K) A f)) ∈
          Submodule.span Ov (gen : Set _) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        rw [map_add, map_add, map_add]
        exact Submodule.add_mem _ h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) A,
          ← IsScalarTower.algebraMap_apply K A Ov, Derivation.leibniz, Derivation.map_algebraMap,
          smul_zero, add_zero, Derivation.leibniz_pow]
        apply Submodule.smul_mem
        rw [← Nat.cast_smul_eq_nsmul Ov n]
        apply Submodule.smul_mem
        apply Submodule.smul_mem
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    intro a
    have ha : a ∈ Submodule.span (Polynomial K) (Bfin : Set A) := by rw [hBfin]; trivial
    rw [Submodule.mem_span_finset] at ha
    obtain ⟨f, _, hfa⟩ := ha
    rw [← hfa, map_sum, map_sum]
    apply Submodule.sum_mem
    intro b hb
    rw [Algebra.smul_def, map_mul, Derivation.leibniz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (hpoly (f b)))
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)))
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  dsimp only
  have hspec := congrArg (KaehlerDifferential.D K Ov) (IsLocalization.mk'_spec' Ov a s)
  rw [Derivation.leibniz] at hspec
  have hus : IsUnit (algebraMap A Ov s.1) := IsLocalization.map_units Ov s
  have hD : KaehlerDifferential.D K Ov (IsLocalization.mk' Ov a s) =
      hus.unit⁻¹.1 • (KaehlerDifferential.D K Ov (algebraMap A Ov a) -
        IsLocalization.mk' Ov a s • KaehlerDifferential.D K Ov (algebraMap A Ov s.1)) := by
    have h1 : algebraMap A Ov s.1 • KaehlerDifferential.D K Ov (IsLocalization.mk' Ov a s) =
        KaehlerDifferential.D K Ov (algebraMap A Ov a) -
          IsLocalization.mk' Ov a s • KaehlerDifferential.D K Ov (algebraMap A Ov s.1) :=
      eq_sub_of_add_eq hspec
    rw [← h1, smul_smul, hus.val_inv_mul, one_smul]
  rw [hD]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hA a) (Submodule.smul_mem _ _ (hA s.1)))

/-- **DVR Cyclicity of `Ω¹_{O_v/K}` via Nakayama's Lemma:** For any Dedekind domain `A` finite
over `Polynomial K` and nonzero prime `p` of `A`, `KaehlerDifferential K (Localization.AtPrime p)`
is generated as a module over `O_v = Localization.AtPrime p` by `D ϖ` for any uniformizer `ϖ`. -/
private lemma kaehler_atPrime_cyclic {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (ϖ : Localization.AtPrime p) (hϖ : Irreducible ϖ) :
    ∀ ω : KaehlerDifferential K (Localization.AtPrime p),
      ∃ c : Localization.AtPrime p, ω = c • KaehlerDifferential.D K (Localization.AtPrime p) ϖ := by
  have : p.IsPrime := hp
  have : p.IsMaximal := hp.isMaximal hp0
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  have : FiniteDimensional K (A ⧸ p) := finiteDimensional_quotient_of_finite_poly p hp hp0
  let Ov := Localization.AtPrime p
  have : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
  have hmax : IsLocalRing.maximalIdeal Ov = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let N : Submodule Ov (KaehlerDifferential K Ov) :=
    Submodule.span Ov {KaehlerDifferential.D K Ov ϖ}
  let mOv : Ideal Ov := IsLocalRing.maximalIdeal Ov
  have hle : (⊤ : Submodule Ov (KaehlerDifferential K Ov)) ≤ N ⊔ mOv • ⊤ := by
    conv_lhs => rw [← KaehlerDifferential.span_range_derivation]
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have huκ : ∀ y : p.primeCompl, IsUnit (Ideal.Quotient.mk p y.1) := fun y =>
      isUnit_iff_ne_zero.mpr fun h0 => y.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let redRing : Ov →+* (A ⧸ p) := IsLocalization.lift huκ
    have hker : ∀ z : Ov, redRing z = 0 ↔ z ∈ mOv := by
      intro z
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
      dsimp only
      have hspec := congrArg redRing (IsLocalization.mk'_spec' Ov a s)
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hspec
      have hs_ne : Ideal.Quotient.mk p s.1 ≠ 0 := fun h0 => s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      constructor
      · intro hz0
        rw [hz0, mul_zero] at hspec
        have hap : a ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hspec.symm
        change IsLocalization.mk' Ov a s ∈ IsLocalRing.maximalIdeal Ov
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Ov) (p := p)]
        have hmk : IsLocalization.mk' Ov a s = IsLocalization.mk' Ov 1 s * algebraMap A Ov a := by
          have h1 : IsLocalization.mk' Ov 1 s * algebraMap A Ov s.1 = 1 := by
            rw [mul_comm, IsLocalization.mk'_spec', map_one]
          calc IsLocalization.mk' Ov a s
              = (IsLocalization.mk' Ov 1 s * algebraMap A Ov s.1) * IsLocalization.mk' Ov a s := by
                rw [h1, one_mul]
            _ = IsLocalization.mk' Ov 1 s * (algebraMap A Ov s.1 * IsLocalization.mk' Ov a s) := by ring
            _ = IsLocalization.mk' Ov 1 s * algebraMap A Ov a := by rw [IsLocalization.mk'_spec']
        rw [hmk]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hap)
      · intro hzM
        have hap : a ∈ p := by
          have ha_mem : algebraMap A Ov a ∈ IsLocalRing.maximalIdeal Ov := by
            rw [← IsLocalization.mk'_spec' Ov a s]
            exact Ideal.mul_mem_left _ _ hzM
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Ov p a).mp ha_mem
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hap] at hspec
        exact (mul_eq_zero.mp hspec).resolve_left hs_ne
    have hred_K : ∀ c : K, redRing (algebraMap K Ov c) = algebraMap K (A ⧸ p) c := by
      intro c
      rw [IsScalarTower.algebraMap_apply K A Ov, IsLocalization.lift_eq]
      rfl
    let P : Polynomial K := minpoly K (redRing x)
    have hx_int : IsIntegral K (redRing x) := Algebra.IsIntegral.isIntegral (redRing x)
    have hP_irr : Irreducible P := minpoly.irreducible hx_int
    have hP_ev : Polynomial.aeval (redRing x) P = 0 := minpoly.aeval K (redRing x)
    have hP_deg : P.natDegree ≠ 0 := by
      intro h0
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : P.coeff 0 ≠ 0 := fun h => hP_irr.ne_zero (by rw [hC, h, map_zero])
      exact hP_irr.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have hP'_ne : P.derivative ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := eq_C_of_derivative_eq_zero h0
      have hc0 : c ≠ 0 := fun h => hP_irr.ne_zero (by rw [hc, h, map_zero])
      exact hP_irr.not_isUnit (by rw [hc]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have hP'_ev_ne : Polynomial.aeval (redRing x) P.derivative ≠ 0 := by
      intro h0
      have hdvd : P ∣ P.derivative := minpoly.dvd K (redRing x) h0
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hP'_ne)
        (Polynomial.natDegree_derivative_lt hP_deg)
    have hred_aeval : ∀ f : Polynomial K,
        redRing (Polynomial.aeval x f) = Polynomial.aeval (redRing x) f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, hred_K]
    have hPx_mem : Polynomial.aeval x P ∈ mOv := (hker _).mp (by rw [hred_aeval, hP_ev])
    rw [show mOv = Ideal.span {ϖ} from hmax, Ideal.mem_span_singleton] at hPx_mem
    obtain ⟨b, hb⟩ := hPx_mem
    have hP'x_unit : IsUnit (Polynomial.aeval x P.derivative) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      exact hP'_ev_ne (by rw [← hred_aeval]; exact (hker _).mpr hmem)
    have hD_aeval : ∀ f : Polynomial K,
        KaehlerDifferential.D K Ov (Polynomial.aeval x f) =
          Polynomial.aeval x f.derivative • KaehlerDifferential.D K Ov x := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]
      | monomial n c =>
        rw [Polynomial.derivative_monomial]
        conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
          Derivation.leibniz_pow]
        cases n with
        | zero => simp
        | succ k =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul Ov (k + 1), smul_smul, smul_smul]
    have hD_eq := congrArg (KaehlerDifferential.D K Ov) hb
    rw [hD_aeval P, Derivation.leibniz] at hD_eq
    have hDx : KaehlerDifferential.D K Ov x =
        (hP'x_unit.unit⁻¹.1 * b) • KaehlerDifferential.D K Ov ϖ +
          ϖ • (hP'x_unit.unit⁻¹.1 • KaehlerDifferential.D K Ov b) := by
      have h1 := congrArg (hP'x_unit.unit⁻¹.1 • ·) hD_eq
      rw [smul_smul, hP'x_unit.val_inv_mul, one_smul, smul_add, smul_smul, smul_smul,
        mul_comm hP'x_unit.unit⁻¹.1 ϖ, ← smul_smul] at h1
      rw [h1, add_comm]
    rw [hDx]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) ?_
    exact Submodule.smul_mem_smul
      (show ϖ ∈ mOv by rw [show mOv = Ideal.span {ϖ} from hmax]; exact Ideal.subset_span rfl)
      Submodule.mem_top
  have htop : N = ⊤ := by
    have hnak := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
      (kaehler_atPrime_fg p) (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle
    rw [sup_top_eq, Submodule.bot_smul, sup_bot_eq] at hnak
    exact hnak.symm
  intro ω
  have hmem : ω ∈ N := by rw [htop]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨c, rfl⟩

/-- Canonical `K`-algebra embedding `Localization.AtPrime p →ₐ[K] L` for any prime `p` of `A`. -/
private def atPrimeToFrac {A L : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (p : Ideal A) [p.IsPrime] : Localization.AtPrime p →ₐ[K] L :=
  let hu : ∀ y : p.primeCompl, IsUnit (algebraMap A L y.1) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors y.2))
        (IsFractionRing.injective A L (h0.trans (map_zero _).symm))
  { __ := IsLocalization.lift hu
    commutes' := fun c => by
      change IsLocalization.lift hu (algebraMap A (Localization.AtPrime p) (algebraMap K A c)) =
        algebraMap K L c
      rw [IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply K A L] }

private lemma atPrimeToFrac_algebraMap {A L : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (p : Ideal A) [p.IsPrime] (a : A) :
    atPrimeToFrac (L := L) p (algebraMap A (Localization.AtPrime p) a) = algebraMap A L a :=
  IsLocalization.lift_eq _ a

private lemma atPrimeToFrac_injective {A L : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (p : Ideal A) [p.IsPrime] :
    Function.Injective (atPrimeToFrac (L := L) p) := by
  intro x y hxy
  let Ov := Localization.AtPrime p
  obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  dsimp only at hxy ⊢
  have h1 := congrArg (atPrimeToFrac (L := L) p) (IsLocalization.mk'_spec' Ov a₁ s₁)
  have h2 := congrArg (atPrimeToFrac (L := L) p) (IsLocalization.mk'_spec' Ov a₂ s₂)
  rw [map_mul, atPrimeToFrac_algebraMap, atPrimeToFrac_algebraMap] at h1 h2
  have heq : algebraMap A L (a₁ * s₂.1) = algebraMap A L (a₂ * s₁.1) := by
    rw [map_mul, map_mul, ← h1, ← h2, hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap A Ov) (by
    have := IsFractionRing.injective A L heq
    change s₂.1 * a₁ = s₁.1 * a₂
    rw [mul_comm, mul_comm s₁.1, this])

private lemma der_uniformizer_ne_zero {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x)
    (p : Ideal A) (hp : p.IsPrime) (_hp0 : p ≠ ⊥)
    (ϖ : Localization.AtPrime p) (hϖ : Irreducible ϖ) :
    der (atPrimeToFrac (L := L) p ϖ) ≠ 0 := by
  intro h0
  have : p.IsPrime := hp
  let Ov := Localization.AtPrime p
  have hov_inj : Function.Injective (atPrimeToFrac (L := L) p) := atPrimeToFrac_injective p
  have hint : IsIntegral K (atPrimeToFrac (L := L) p ϖ) := hker_der _ h0
  let P : Polynomial K := minpoly K (atPrimeToFrac (L := L) p ϖ)
  have hP_irr : Irreducible P := minpoly.irreducible hint
  have hP_ev : Polynomial.aeval (atPrimeToFrac (L := L) p ϖ) P = 0 :=
    minpoly.aeval K (atPrimeToFrac (L := L) p ϖ)
  have hP0_ne : P.coeff 0 ≠ 0 := by
    intro h0'
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0'
    have hq_ev : Polynomial.aeval (atPrimeToFrac (L := L) p ϖ) q = 0 := by
      rw [hq, map_mul, Polynomial.aeval_X] at hP_ev
      have hϖL : atPrimeToFrac (L := L) p ϖ ≠ 0 :=
        fun hz => hϖ.ne_zero (hov_inj (hz.trans (map_zero _).symm))
      exact (mul_eq_zero.mp hP_ev).resolve_left hϖL
    have hq_ne : q ≠ 0 := fun hz => hP_irr.ne_zero (by rw [hq, hz, mul_zero])
    let q₁ : Polynomial K := Polynomial.C q.leadingCoeff⁻¹ * q
    have hq₁_monic : q₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
    have hq₁_ev : Polynomial.aeval (atPrimeToFrac (L := L) p ϖ) q₁ = 0 := by
      rw [map_mul, hq_ev, mul_zero]
    have hlt : q₁.degree < P.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)),
        zero_add, hq, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hq_ne]
      have h1 : (1 : WithBot ℕ) + (q.natDegree : WithBot ℕ) = ((q.natDegree + 1 : ℕ) : WithBot ℕ) := by
        rw [Nat.add_comm]; norm_cast
      rw [h1]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self q.natDegree)
    exact absurd hlt (not_lt_of_ge (minpoly.min K (atPrimeToFrac (L := L) p ϖ) hq₁_monic hq₁_ev))
  have hP_Ov : Polynomial.aeval ϖ P = 0 := by
    apply hov_inj
    rw [map_zero, ← Polynomial.aeval_algHom_apply (atPrimeToFrac (L := L) p), hP_ev]
  have hsum := Polynomial.aeval_eq_sum_range (p := P) ϖ
  rw [hP_Ov, Finset.sum_range_succ'] at hsum
  have hmem : algebraMap K Ov (P.coeff 0) ∈ Ideal.span ({ϖ} : Set Ov) := by
    have hneg : algebraMap K Ov (P.coeff 0) =
        -(∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) • ϖ ^ (i + 1)) := by
      have h1 : algebraMap K Ov (P.coeff 0) +
          ∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) • ϖ ^ (i + 1) = 0 := by
        simpa [Algebra.smul_def, add_comm] using hsum.symm
      exact eq_neg_of_add_eq_zero_left h1
    rw [hneg]
    apply Submodule.neg_mem
    apply Ideal.sum_mem
    intro i _
    rw [pow_succ, Algebra.smul_def, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hunit : IsUnit (algebraMap K Ov (P.coeff 0)) :=
    (isUnit_iff_ne_zero.mpr hP0_ne).map (algebraMap K Ov)
  have htop := Ideal.eq_top_of_isUnit_mem _ hmem hunit
  exact hϖ.not_isUnit (Ideal.span_singleton_eq_top.mp htop)

/-- Fact B: `kaehlerMap (A → L)` is injective on any Dedekind domain `A` finite over `K[t]`. -/
private lemma kaehlerMap_injective_of_der {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x) :
    Function.Injective (kaehlerMap (IsScalarTower.toAlgHom K A L)) := by
  rw [injective_iff_map_eq_zero]
  intro η hη0
  let I : Ideal A :=
    { carrier := {s : A | s • η = 0}
      add_mem' := fun ha hb => by show (_ + _) • η = 0; rw [add_smul, ha, hb, add_zero]
      zero_mem' := by show (0 : A) • η = 0; rw [zero_smul]
      smul_mem' := fun r _ hx => by show (r * _) • η = 0; rw [mul_smul, hx, smul_zero] }
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨p, hp_max, hIp⟩ := Ideal.exists_le_maximal I hne
    have hp : p.IsPrime := hp_max.isPrime
    by_cases hp0 : p = ⊥
    · have hAfield : ∀ a : A, a ≠ 0 → IsUnit a := fun a ha => by
        have ha_not : a ∉ p := by rw [hp0]; exact ha
        have htop : Ideal.span {a} = ⊤ := by
          by_contra hnt
          have hle' : p ≤ Ideal.span {a} := by rw [hp0]; exact bot_le
          exact ha_not ((hp_max.eq_of_le hnt hle') ▸ Ideal.subset_span rfl)
        exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (by rw [htop]; trivial))
      have hbij : Function.Bijective (algebraMap A L) := by
        refine ⟨IsFractionRing.injective A L, fun y => ?_⟩
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
        dsimp only
        have hus : IsUnit s.1 := hAfield s.1 (nonZeroDivisors.ne_zero s.2)
        refine ⟨a * hus.unit⁻¹.1, ?_⟩
        have hsL : algebraMap A L s.1 ≠ 0 := fun h =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (h.trans (map_zero _).symm))
        apply mul_left_cancel₀ hsL
        rw [IsLocalization.mk'_spec', ← map_mul, mul_comm s.1, mul_assoc, hus.val_inv_mul, mul_one]
      let eAL : A ≃ₐ[K] L := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K A L) hbij
      have h0 : η = 0 := by
        have hcomp : kaehlerMap eAL.symm.toAlgHom (kaehlerMap eAL.toAlgHom η) = η := by
          rw [← LinearMap.comp_apply, ← kaehlerMap_comp, AlgEquiv.symm_comp, kaehlerMap_id]; rfl
        rw [← hcomp]
        change kaehlerMap eAL.symm.toAlgHom (kaehlerMap (IsScalarTower.toAlgHom K A L) η) = 0
        rw [hη0, map_zero]
      have h1I : (1 : A) ∈ I := by show (1 : A) • η = 0; rw [one_smul, h0]
      exact hp_max.ne_top (Ideal.eq_top_of_isUnit_mem p (hIp h1I) isUnit_one)
    · let Ov := Localization.AtPrime p
      have : IsDiscreteValuationRing Ov :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
      let ηv := kaehlerMap (IsScalarTower.toAlgHom K A Ov) η
      obtain ⟨c, hc⟩ := kaehler_atPrime_cyclic p hp hp0 ϖ hϖ ηv
      have hcomp : (atPrimeToFrac (L := L) p).comp (IsScalarTower.toAlgHom K A Ov) =
          IsScalarTower.toAlgHom K A L := by
        ext a; exact atPrimeToFrac_algebraMap p a
      have hL0 : kaehlerMap (atPrimeToFrac (L := L) p) ηv = 0 := by
        rw [← LinearMap.comp_apply, ← kaehlerMap_comp, hcomp]; exact hη0
      rw [hc, kaehlerMap_smul, kaehlerMap_D] at hL0
      have hder0 := congrArg der.liftKaehlerDifferential hL0
      rw [map_zero, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at hder0
      have hcL0 : atPrimeToFrac (L := L) p c = 0 :=
        (mul_eq_zero.mp hder0).resolve_right (der_uniformizer_ne_zero der hker_der p hp hp0 ϖ hϖ)
      have hc0 : c = 0 := atPrimeToFrac_injective p (hcL0.trans (map_zero _).symm)
      have hηv0 : ηv = 0 := by rw [hc, hc0, zero_smul]
      have hloc := isLocalizedModule_deRhamModule K A Ov p.primeCompl 1
      have hdeR0 : deRhamMapA K A Ov 1 (deRham1Equiv A η) = deRhamMapA K A Ov 1 0 := by
        rw [map_zero, deRhamMapA_apply, deRhamMap_deRham1Equiv]
        change deRham1Equiv Ov ηv = 0
        rw [hηv0, map_zero]
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl (deRhamMapA K A Ov 1)).mp hdeR0
      change s.1 • deRham1Equiv A η = s.1 • (0 : deRhamModule K A 1) at hs
      rw [smul_zero, ← deRham1Equiv_smul] at hs
      have hsη : s.1 • η = 0 := (deRham1Equiv A).injective (hs.trans (map_zero _).symm)
      exact s.2 (hIp hsη)
  have h1 : (1 : A) ∈ I := by rw [hItop]; trivial
  simpa [I] using h1

/-- Fact A (char-0 DVR no-pole lemma): if `D_L x` comes from a regular 1-form `ω ∈ Ω¹_{A/K}`,
then `x` lies in `A`. -/
private lemma no_pole_of_der {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x)
    (ω : KaehlerDifferential K A) (x : L)
    (hωx : kaehlerMap (IsScalarTower.toAlgHom K A L) ω = KaehlerDifferential.D K L x) :
    ∃ a : A, algebraMap A L a = x := by
  let J : Ideal A :=
    { carrier := {a : A | ∃ b : A, algebraMap A L b = algebraMap A L a * x}
      add_mem' := fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ => ⟨b₁ + b₂, by rw [map_add, map_add, add_mul, hb₁, hb₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r _ ⟨b, hb⟩ => ⟨r * b, by
        show algebraMap A L (r * b) = algebraMap A L (r * _) * x
        rw [map_mul, map_mul, mul_assoc, hb]⟩ }
  have hJtop : J = ⊤ := by
    by_contra hne
    obtain ⟨p, hp_max, hJp⟩ := Ideal.exists_le_maximal J hne
    have hp : p.IsPrime := hp_max.isPrime
    by_cases hp0 : p = ⊥
    · have hAfield : ∀ a : A, a ≠ 0 → IsUnit a := fun a ha => by
        have ha_not : a ∉ p := by rw [hp0]; exact ha
        have htop : Ideal.span {a} = ⊤ := by
          by_contra hnt
          have hle' : p ≤ Ideal.span {a} := by rw [hp0]; exact bot_le
          exact ha_not ((hp_max.eq_of_le hnt hle') ▸ Ideal.subset_span rfl)
        exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (by rw [htop]; trivial))
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
      have hus : IsUnit s.1 := hAfield s.1 (nonZeroDivisors.ne_zero s.2)
      have h1J : (1 : A) ∈ J := ⟨a * hus.unit⁻¹.1, by
        rw [map_one, one_mul]
        have hsL : algebraMap A L s.1 ≠ 0 := fun h =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (h.trans (map_zero _).symm))
        apply mul_left_cancel₀ hsL
        rw [IsLocalization.mk'_spec', ← map_mul, mul_comm s.1, mul_assoc, hus.val_inv_mul, mul_one]⟩
      exact hp_max.ne_top (Ideal.eq_top_of_isUnit_mem p (hJp h1J) isUnit_one)
    · let Ov := Localization.AtPrime p
      have : IsDiscreteValuationRing Ov :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
      have hx_Ov : ∃ u : Ov, atPrimeToFrac (L := L) p u = x := by
        by_cases hx0 : x = 0
        · exact ⟨0, by rw [map_zero, hx0]⟩
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
        dsimp only at hx0 ⊢
        have hsL : algebraMap A L s.1 ≠ 0 := fun hz =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (hz.trans (map_zero _).symm))
        have ha_ne : a ≠ 0 := fun h => hx0 (by
          have hspec := IsLocalization.mk'_spec' L a s
          have haL : algebraMap A L a = 0 := by rw [h, map_zero]
          rw [haL] at hspec
          exact (mul_eq_zero.mp hspec).resolve_left hsL)
        have haOv_ne : algebraMap A Ov a ≠ 0 := fun h =>
          ha_ne (IsFractionRing.injective A L (by rw [← atPrimeToFrac_algebraMap (L := L) p, h, map_zero, map_zero]))
        have hsOv_ne : algebraMap A Ov s.1 ≠ 0 := fun h =>
          (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (by
            rw [← atPrimeToFrac_algebraMap (L := L) p, h, map_zero, map_zero]))
        obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.associated_pow_irreducible haOv_ne hϖ
        obtain ⟨ns, us, hus⟩ := IsDiscreteValuationRing.associated_pow_irreducible hsOv_ne hϖ
        by_cases hle : ns ≤ na
        · refine ⟨ϖ ^ (na - ns) * us.1 * ua⁻¹.1, ?_⟩
          apply mul_left_cancel₀ hsL
          rw [IsLocalization.mk'_spec', ← atPrimeToFrac_algebraMap (L := L) p s.1,
            ← atPrimeToFrac_algebraMap (L := L) p a, ← map_mul]
          congr 1
          have hpow : ϖ ^ ns * ϖ ^ (na - ns) = ϖ ^ na := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          calc algebraMap A Ov s.1 * (ϖ ^ (na - ns) * us.1 * ua⁻¹.1)
              = (algebraMap A Ov s.1 * us.1) * ϖ ^ (na - ns) * ua⁻¹.1 := by ring
            _ = (ϖ ^ ns * ϖ ^ (na - ns)) * ua⁻¹.1 := by rw [hus]
            _ = (algebraMap A Ov a * ua.1) * ua⁻¹.1 := by rw [hpow, ← hua]
            _ = algebraMap A Ov a * (ua.1 * ua⁻¹.1) := by ring
            _ = algebraMap A Ov a := by rw [ua.mul_inv, mul_one]
        · exfalso
          let n : ℕ := ns - na
          have hn_pos : 1 ≤ n := by omega
          let u : Ov := us.1 * ua⁻¹.1
          have hu_unit : IsUnit u := us.isUnit.mul ua⁻¹.isUnit
          have hpole : atPrimeToFrac (L := L) p (ϖ ^ n) * IsLocalization.mk' L a s =
              atPrimeToFrac (L := L) p u := by
            apply mul_left_cancel₀ hsL
            rw [mul_left_comm, IsLocalization.mk'_spec',
              ← atPrimeToFrac_algebraMap (L := L) p s.1, ← atPrimeToFrac_algebraMap (L := L) p a,
              ← map_mul, ← map_mul]
            congr 1
            have hpow : ϖ ^ n * ϖ ^ na = ϖ ^ ns := by rw [← pow_add]; congr 1; omega
            calc ϖ ^ n * algebraMap A Ov a
                = ϖ ^ n * (algebraMap A Ov a * (ua.1 * ua⁻¹.1)) := by rw [ua.mul_inv, mul_one]
              _ = (ϖ ^ n * (algebraMap A Ov a * ua.1)) * ua⁻¹.1 := by ring
              _ = (ϖ ^ n * ϖ ^ na) * ua⁻¹.1 := by rw [hua]
              _ = (algebraMap A Ov s.1 * us.1) * ua⁻¹.1 := by rw [hpow, ← hus]
              _ = algebraMap A Ov s.1 * u := by simp only [u]; ring
          obtain ⟨cω, hcω⟩ := kaehler_atPrime_cyclic p hp hp0 ϖ hϖ
            (kaehlerMap (IsScalarTower.toAlgHom K A Ov) ω)
          obtain ⟨cu, hcu⟩ := kaehler_atPrime_cyclic p hp hp0 ϖ hϖ (KaehlerDifferential.D K Ov u)
          have hcomp : (atPrimeToFrac (L := L) p).comp (IsScalarTower.toAlgHom K A Ov) =
              IsScalarTower.toAlgHom K A L := by
            ext z; exact atPrimeToFrac_algebraMap p z
          have hder_x : der (IsLocalization.mk' L a s) =
              atPrimeToFrac (L := L) p cω * der (atPrimeToFrac (L := L) p ϖ) := by
            have h1 := congrArg der.liftKaehlerDifferential hωx
            rw [Derivation.liftKaehlerDifferential_comp_D, ← hcomp, kaehlerMap_comp,
              LinearMap.comp_apply, hcω, kaehlerMap_smul, kaehlerMap_D, map_smul,
              Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at h1
            exact h1.symm
          have hder_u : der (atPrimeToFrac (L := L) p u) =
              atPrimeToFrac (L := L) p cu * der (atPrimeToFrac (L := L) p ϖ) := by
            have h1 := congrArg (fun η => der.liftKaehlerDifferential (kaehlerMap (atPrimeToFrac (L := L) p) η)) hcu
            rw [kaehlerMap_D, kaehlerMap_smul, kaehlerMap_D, map_smul,
              Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D,
              smul_eq_mul] at h1
            exact h1
          have hD_pole := congrArg der hpole
          rw [Derivation.leibniz, map_pow, Derivation.leibniz_pow, hder_x, hder_u] at hD_pole
          simp only [smul_eq_mul, nsmul_eq_mul, ← mul_assoc] at hD_pole
          have hmulL : atPrimeToFrac (L := L) p (ϖ * cu) * der (atPrimeToFrac (L := L) p ϖ) =
              atPrimeToFrac (L := L) p ((n : Ov) * u + ϖ ^ (n + 1) * cω) *
                der (atPrimeToFrac (L := L) p ϖ) := by
            have hpowL : atPrimeToFrac (L := L) p ϖ *
                ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) * der (atPrimeToFrac (L := L) p ϖ) *
                  IsLocalization.mk' L a s) =
                (n : L) * atPrimeToFrac (L := L) p u * der (atPrimeToFrac (L := L) p ϖ) := by
              have hp1 : atPrimeToFrac (L := L) p ϖ * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) =
                  atPrimeToFrac (L := L) p (ϖ ^ n) := by
                rw [map_pow, ← pow_succ']; congr 1; omega
              calc atPrimeToFrac (L := L) p ϖ * ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) *
                    der (atPrimeToFrac (L := L) p ϖ) * IsLocalization.mk' L a s)
                  = (n : L) * ((atPrimeToFrac (L := L) p ϖ * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1)) *
                      IsLocalization.mk' L a s) * der (atPrimeToFrac (L := L) p ϖ) := by ring
                _ = (n : L) * atPrimeToFrac (L := L) p u * der (atPrimeToFrac (L := L) p ϖ) := by
                    rw [hp1, hpole]
            simp only [map_add, map_mul, map_natCast, map_pow, pow_succ]
            calc atPrimeToFrac (L := L) p ϖ * atPrimeToFrac (L := L) p cu * der (atPrimeToFrac (L := L) p ϖ)
                = atPrimeToFrac (L := L) p ϖ * (atPrimeToFrac (L := L) p cu * der (atPrimeToFrac (L := L) p ϖ)) := by ring
              _ = atPrimeToFrac (L := L) p ϖ * ((atPrimeToFrac (L := L) p ϖ) ^ n *
                    (atPrimeToFrac (L := L) p cω * der (atPrimeToFrac (L := L) p ϖ)) +
                    IsLocalization.mk' L a s * ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) *
                      der (atPrimeToFrac (L := L) p ϖ))) := by rw [← hD_pole]; ring
              _ = atPrimeToFrac (L := L) p ϖ * ((n : L) * (atPrimeToFrac (L := L) p ϖ) ^ (n - 1) *
                    der (atPrimeToFrac (L := L) p ϖ) * IsLocalization.mk' L a s) +
                  (atPrimeToFrac (L := L) p ϖ) ^ n * atPrimeToFrac (L := L) p ϖ *
                    atPrimeToFrac (L := L) p cω * der (atPrimeToFrac (L := L) p ϖ) := by ring
              _ = ((n : L) * atPrimeToFrac (L := L) p u +
                    (atPrimeToFrac (L := L) p ϖ) ^ n * atPrimeToFrac (L := L) p ϖ *
                      atPrimeToFrac (L := L) p cω) * der (atPrimeToFrac (L := L) p ϖ) := by
                  rw [hpowL]; ring
          have hEqOv : ϖ * cu = (n : Ov) * u + ϖ ^ (n + 1) * cω :=
            atPrimeToFrac_injective p
              (mul_right_cancel₀ (der_uniformizer_ne_zero der hker_der p hp hp0 ϖ hϖ) hmulL)
          have hdvd_nu : ϖ ∣ (n : Ov) * u := ⟨cu - ϖ ^ n * cω, by rw [mul_sub, hEqOv, pow_succ']; ring⟩
          have hn_unit : IsUnit (n : Ov) := by
            have hne : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            have h1 : (n : Ov) = algebraMap K Ov (n : K) := by rw [map_natCast]
            rw [h1]
            exact (isUnit_iff_ne_zero.mpr hne).map (algebraMap K Ov)
          exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd_nu (hn_unit.mul hu_unit))
      obtain ⟨u, hu⟩ := hx_Ov
      obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl u
      dsimp only at hu
      have hsJ : s.1 ∈ J := ⟨b, by
        have hspec := congrArg (atPrimeToFrac (L := L) p) (IsLocalization.mk'_spec' Ov b s)
        rw [map_mul, atPrimeToFrac_algebraMap, atPrimeToFrac_algebraMap, hu] at hspec
        exact hspec.symm⟩
      exact s.2 (hJp hsJ)
  have h1 : (1 : A) ∈ J := by rw [hJtop]; trivial
  obtain ⟨a, ha⟩ := h1
  exact ⟨a, by rwa [map_one, one_mul] at ha⟩

/-- `K`-algebra equivalence `LGamma ≃ₐ[K] LGammaInf` upgrading `lGammaEquivInf`. -/
private def lGammaAlgEquivInf : LGamma ≃ₐ[K] LGammaInf :=
  { __ := lGammaEquivInf
    commutes' := fun _ => rfl }

private lemma o0AwayTToLGamma_alg (a : O0Ring) :
    o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a :=
  IsLocalization.Away.lift_eq tO0 _ a

private lemma oInfAwayTToLGammaInf_alg (b : OInfRing) :
    oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT b) = algebraMap OInfRing LGammaInf b :=
  IsLocalization.Away.lift_eq tOInf _ b

/-- Transported derivation `derLInf : Derivation K LGammaInf LGammaInf` along `lGammaAlgEquivInf`. -/
private def derLInf : Derivation K LGammaInf LGammaInf where
  toFun y := lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y))
  map_add' y₁ y₂ := by simp only [map_add]
  map_smul' c y := by
    change lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm (c • y))) =
      c • lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y))
    rw [map_smul, Derivation.map_smul, map_smul]
  map_one_eq_zero' := by
    change lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm 1)) = 0
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' y₁ y₂ := by
    change lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm (y₁ * y₂))) =
      y₁ • lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y₂)) +
        y₂ • lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y₁))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      lGammaAlgEquivInf.apply_symm_apply, lGammaAlgEquivInf.apply_symm_apply,
      smul_eq_mul, smul_eq_mul]

private lemma isIntegral_K_of_derLInf_eq_zero {y : LGammaInf} (hy : derLInf y = 0) :
    IsIntegral K y := by
  have h0 : derL (lGammaAlgEquivInf.symm y) = 0 :=
    lGammaAlgEquivInf.injective (hy.trans (map_zero _).symm)
  obtain ⟨P, hP_monic, hP_ev⟩ := isIntegral_K_of_derL_eq_zero h0
  refine ⟨P, hP_monic, ?_⟩
  change Polynomial.aeval y P = 0
  have h1 : lGammaAlgEquivInf.toAlgHom (Polynomial.aeval (lGammaAlgEquivInf.symm y) P) =
      Polynomial.aeval y P := by
    rw [← Polynomial.aeval_algHom_apply lGammaAlgEquivInf.toAlgHom]
    exact congrArg (fun z => Polynomial.aeval z P) (lGammaAlgEquivInf.apply_symm_apply y)
  rw [← h1]
  change lGammaAlgEquivInf (Polynomial.eval₂ (algebraMap K LGamma) (lGammaAlgEquivInf.symm y) P) = 0
  rw [hP_ev, map_zero]

/-! ### 1.5: `curveC_H0_restrict_bijective`, `curveC_H1_restrict_injective`, `curveC_support_vanish_below_two` -/

/-- Reducible 2-open cover `{V₀, V_∞}` of `curveC` (so `covC2.m` reduces to `2`). -/
private abbrev covC2 : FinAffineCover curveC where
  m := 2
  open_ i := if i.1 = 0 then curveOpen false else curveOpen true
  isAffine i := by split_ifs <;> exact isAffineOpen_curveOpen _
  covers := curveCover2.covers

/-- Reducible 1-open cover `{⊤}` of `curveU1.toScheme` (so `covU1.m` reduces to `1`). -/
private abbrev covU1 : FinAffineCover curveU1.toScheme where
  m := 1
  open_ _ := ⊤
  isAffine := curveU1Cover1.isAffine
  covers := curveU1Cover1.covers

/-- Canonical refinement map `Fin 1 → Fin 2` sending `0 ↦ 0` (`curveU1 ≤ curveOpen false`). -/
private def ρU1 : Fin 1 → Fin 2 := fun _ => 0

private lemma hρU1 (i : Fin 1) :
    covU1.open_ i ≤ curveU1.ι ⁻¹ᵁ covC2.open_ (ρU1 i) := fun x _ =>
  curveU1_le_curveOpen_false x.2

private lemma ρU1_comp_zero : ρU1 ∘ (![0] : Fin 1 → Fin 1) = ![0] := by
  funext i; fin_cases i; rfl

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma covC2_inter_0 :
    covC2.inter (![0] : Fin 1 → Fin 2) = curveOpen false := by
  ext x
  change x ∈ opensInter covC2.open_ ![0] ↔ x ∈ curveOpen false
  rw [mem_opensInter]
  simp

private lemma covC2_inter_1 :
    covC2.inter (![1] : Fin 1 → Fin 2) = curveOpen true := by
  ext x
  change x ∈ opensInter covC2.open_ ![1] ↔ x ∈ curveOpen true
  rw [mem_opensInter]
  simp

private lemma covC2_inter_01 :
    covC2.inter (![0, 1] : Fin 2 → Fin 2) = curveOpen false ⊓ curveOpen true := by
  ext x
  change x ∈ opensInter covC2.open_ ![0, 1] ↔ x ∈ curveOpen false ⊓ curveOpen true
  rw [mem_opensInter]
  simp [Fin.forall_fin_two]

private lemma covC2_inter_10 :
    covC2.inter (![1, 0] : Fin 2 → Fin 2) = curveOpen false ⊓ curveOpen true := by
  ext x
  change x ∈ opensInter covC2.open_ ![1, 0] ↔ x ∈ curveOpen false ⊓ curveOpen true
  rw [mem_opensInter]
  constructor
  · intro h; exact ⟨h 1, h 0⟩
  · rintro ⟨h0, h1⟩ k; fin_cases k <;> assumption

private lemma covU1_inter_0 :
    covU1.inter (![0] : Fin 1 → Fin 1) = ⊤ := by
  ext x
  change x ∈ opensInter covU1.open_ ![0] ↔ x ∈ (⊤ : curveU1.toScheme.Opens)
  rw [mem_opensInter]
  simp

/-- Transport sections across equal opens `U = V`. -/
private def secEq {X : Scheme.{0}} (sX : X ⟶ SpecK) {U V : X.Opens} (h : U = V) :
    Sec sX U ≃ₐ[K] Sec sX V :=
  AlgEquiv.ofAlgHom (secRes sX (le_of_eq h.symm)) (secRes sX (le_of_eq h))
    (by
      ext x
      exact (AlgHom.congr_fun (secRes_comp sX (le_of_eq h.symm) (le_of_eq h)) x).trans
        (AlgHom.congr_fun (secRes_id sX V) x))
    (by
      ext x
      exact (AlgHom.congr_fun (secRes_comp sX (le_of_eq h) (le_of_eq h.symm)) x).trans
        (AlgHom.congr_fun (secRes_id sX U) x))

private def eCov0 : O0Ring ≃ₐ[K] Sec sC (covC2.inter (![0] : Fin 1 → Fin 2)) :=
  o0SecEquiv.trans (secEq sC covC2_inter_0.symm)

private def eCov1 : OInfRing ≃ₐ[K] Sec sC (covC2.inter (![1] : Fin 1 → Fin 2)) :=
  oInfSecEquiv.trans (secEq sC covC2_inter_1.symm)

private def eCov01 : O0AwayT ≃ₐ[K] Sec sC (covC2.inter (![0, 1] : Fin 2 → Fin 2)) :=
  o0AwayTSecEquiv.trans (secEq sC covC2_inter_01.symm)

private def eCovU1 : R1 ≃ₐ[K] Sec (curveU1.ι ≫ sC) (covU1.inter (![0] : Fin 1 → Fin 1)) :=
  r1SecEquiv.trans (secEq (curveU1.ι ≫ sC) covU1_inter_0.symm)

private lemma covU1_inter_0_le_preimage :
    covU1.inter (![0] : Fin 1 → Fin 1) ≤ curveU1.ι ⁻¹ᵁ covC2.inter (![0] : Fin 1 → Fin 2) := by
  rw [covU1_inter_0, covC2_inter_0]
  exact top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_false)

private lemma pullbackChainMap_U1_at_0_deg0
    (c : (cechDeRhamComplex sC covC2).obj 0) :
    (pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).f 0 c 0 0 ⟨rfl⟩ ![0] =
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 0
        (c 0 0 ⟨rfl⟩ ![0]) := by
  have haux : ∀ (β : Fin 1 → Fin 2) (hβ : β = ![0])
      (h1 : covU1.inter (![0] : Fin 1 → Fin 1) ≤ curveU1.ι ⁻¹ᵁ covC2.inter β),
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl h1) 0 (c 0 0 ⟨rfl⟩ β) =
        deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 0
          (c 0 0 ⟨rfl⟩ ![0]) := by
    intro β hβ h1; subst hβ; rfl
  exact haux (ρU1 ∘ ![0]) ρU1_comp_zero _

private lemma pullbackChainMap_U1_at_0_deg1
    (c : (cechDeRhamComplex sC covC2).obj 1) :
    (pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).f 1 c (0 + 1) 0 ⟨rfl⟩ ![0] =
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 1
        (c 1 0 ⟨rfl⟩ ![0]) := by
  have haux : ∀ (β : Fin 1 → Fin 2) (hβ : β = ![0])
      (h1 : covU1.inter (![0] : Fin 1 → Fin 1) ≤ curveU1.ι ⁻¹ᵁ covC2.inter β),
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl h1) 1 (c 1 0 ⟨rfl⟩ β) =
        deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 1
          (c 1 0 ⟨rfl⟩ ![0]) := by
    intro β hβ h1; subst hβ; rfl
  exact haux (ρU1 ∘ ![0]) ρU1_comp_zero _

private lemma deRhamSecRes_face_congr {X : Scheme.{0}} {sX : X ⟶ SpecK} {U : FinAffineCover X}
    {q p : ℕ} {α : Fin (q + 2) → Fin U.m} {k : Fin (q + 2)} {β : Fin (q + 1) → Fin U.m}
    (hβ : α ∘ k.succAbove = β) (hle : U.inter α ≤ U.inter β)
    (f : ∀ γ : Fin (q + 1) → Fin U.m, deRhamModule K (Sec sX (U.inter γ)) p) :
    deRhamSecRes sX (opensInter_le_face U.open_ α k) p (f (α ∘ k.succAbove)) =
      deRhamSecRes sX hle p (f β) := by
  subst hβ; rfl

private lemma secPullback_eCov0 (hle : covU1.inter (![0] : Fin 1 → Fin 1) ≤
      curveU1.ι ⁻¹ᵁ covC2.inter (![0] : Fin 1 → Fin 2)) (a : O0Ring) :
    secPullback (f := curveU1.ι) (sY := sC) rfl hle (eCov0 a) =
      eCovU1 (algebraMap O0Ring R1 a) := by
  change secPullback rfl hle (secRes sC (le_of_eq covC2_inter_0) (o0SecEquiv a)) =
    secRes (curveU1.ι ≫ sC) (le_of_eq covU1_inter_0) (r1SecEquiv (algebraMap O0Ring R1 a))
  rw [← r1SecEquiv_eq_pullback, ← secRes_o0_to_u1]
  have h1 : secPullback (f := curveU1.ι) (sY := sC) rfl hle
      (secRes sC (le_of_eq covC2_inter_0) (o0SecEquiv a)) =
    secPullback (f := curveU1.ι) (sY := sC) rfl
      (hle.trans (curveU1.ι.preimage_mono (le_of_eq covC2_inter_0))) (o0SecEquiv a) := by
    change (curveC.presheaf.map _ ≫ curveU1.ι.appLE _ _ _).hom (o0SecEquiv a) = _
    rw [Scheme.Hom.map_appLE]; rfl
  have h2 : secRes (curveU1.ι ≫ sC) (le_of_eq covU1_inter_0)
      (secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1
        (secRes sC curveU1_le_curveOpen_false (o0SecEquiv a))) =
    secPullback (f := curveU1.ι) (sY := sC) rfl
      ((le_of_eq covU1_inter_0).trans
        (top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_false)))
      (o0SecEquiv a) := by
    change ((curveC.presheaf.map _ ≫ curveU1.ι.appLE _ _ _) ≫
      curveU1.toScheme.presheaf.map _).hom (o0SecEquiv a) = _
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]; rfl
  rw [h1, h2]

private lemma secRes_eCov0_to_01
    (hle : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter (![0] : Fin 1 → Fin 2)) (a : O0Ring) :
    secRes sC hle (eCov0 a) = eCov01 (algebraMap O0Ring O0AwayT a) := by
  change secRes sC hle (secRes sC (le_of_eq covC2_inter_0) (o0SecEquiv a)) =
    secRes sC (le_of_eq covC2_inter_01) (o0AwayTSecEquiv _)
  rw [← secRes_o0_to_overlap]
  exact (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv a)).trans
    (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv a)).symm

private lemma secRes_eCov1_to_01
    (hle : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter (![1] : Fin 1 → Fin 2)) (b : OInfRing) :
    secRes sC hle (eCov1 b) =
      eCov01 (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) := by
  change secRes sC hle (secRes sC (le_of_eq covC2_inter_1) (oInfSecEquiv b)) =
    secRes sC (le_of_eq covC2_inter_01) (o0AwayTSecEquiv _)
  rw [← secRes_oInf_to_overlap]
  exact (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv b)).trans
    (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv b)).symm

/-- Build a 0-cochain on `covC2` from a pair `(g₀ ∈ O0Ring, gInf ∈ OInfRing)`. -/
private def mkCurve0Cochain (g₀ : O0Ring) (gInf : OInfRing) :
    (cechDeRhamBicomplex sC covC2).totObj 0 := fun p q hpq =>
  match p, q, hpq with
  | 0, 0, _ => fun α =>
      if h0 : α 0 = 0 then
        have hα : covC2.inter α = curveOpen false := by
          have h : α = ![0] := by funext i; fin_cases i; exact h0
          rw [h, covC2_inter_0]
        deRhamMap (secEq sC hα.symm).toAlgHom 0 (deRham0Equiv _ (o0SecEquiv g₀))
      else
        have hα : covC2.inter α = curveOpen true := by
          have h1 : α 0 = 1 := (fin_two_cases (α 0)).resolve_left h0
          have h : α = ![1] := by funext i; fin_cases i; exact h1
          rw [h, covC2_inter_1]
        deRhamMap (secEq sC hα.symm).toAlgHom 0 (deRham0Equiv _ (oInfSecEquiv gInf))
  | _ + 1, _, h => absurd h.down (by omega)
  | 0, _ + 1, h => absurd h.down (by omega)

private lemma mkCurve0Cochain_zero (g₀ : O0Ring) (gInf : OInfRing) :
    mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCov0 g₀) := by
  dsimp [mkCurve0Cochain]; rw [deRhamMap_deRham0Equiv]; rfl

private lemma mkCurve0Cochain_one (g₀ : O0Ring) (gInf : OInfRing) :
    mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![1] = deRham0Equiv _ (eCov1 gInf) := by
  dsimp [mkCurve0Cochain]; rw [deRhamMap_deRham0Equiv]; rfl

private lemma mkCurve0Cochain_totD_10_0 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 1 0 ⟨rfl⟩ ![0] =
      deRham1Equiv _ (kaehlerMap eCov0.toAlgHom (KaehlerDifferential.D K O0Ring g₀)) := by
  rw [KBicomplex.totD_succ_zero]
  change deRhamDiff K _ 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![0]) = _
  rw [mkCurve0Cochain_zero, deRhamDiff_deRham0Equiv]
  change deRham1Equiv _ (KaehlerDifferential.D K _ (eCov0.toAlgHom g₀)) = _
  rw [← kaehlerMap_D]

private lemma mkCurve0Cochain_totD_10_1 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 1 0 ⟨rfl⟩ ![1] =
      deRham1Equiv _ (kaehlerMap eCov1.toAlgHom (KaehlerDifferential.D K OInfRing gInf)) := by
  rw [KBicomplex.totD_succ_zero]
  change deRhamDiff K _ 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![1]) = _
  rw [mkCurve0Cochain_one, deRhamDiff_deRham0Equiv]
  change deRham1Equiv _ (KaehlerDifferential.D K _ (eCov1.toAlgHom gInf)) = _
  rw [← kaehlerMap_D]

private lemma mkCurve0Cochain_totD_01_00 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![0, 0] = 0 := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![0, 0] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![0, 0] ∘ k.succAbove)) = 0
  rw [Fin.sum_univ_two]
  have hf0 : (![0, 0] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 0] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![0, 0] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![0, 0] 0
  rw [deRhamSecRes_face_congr hf0 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp

private lemma mkCurve0Cochain_totD_01_11 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![1, 1] = 0 := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![1, 1] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![1, 1] ∘ k.succAbove)) = 0
  rw [Fin.sum_univ_two]
  have hf0 : (![1, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![1, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hle1 : covC2.inter (![1, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![1, 1] 0
  rw [deRhamSecRes_face_congr hf0 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp

private lemma mkCurve0Cochain_totD_01_01 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![0, 1] =
      deRham0Equiv _ (eCov01 (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) -
        algebraMap O0Ring O0AwayT g₀)) := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![0, 1] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![0, 1] ∘ k.succAbove)) = _
  rw [Fin.sum_univ_two]
  have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![0, 1] 0
  have hle1 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf1]; exact opensInter_le_face covC2.open_ ![0, 1] 1
  rw [deRhamSecRes_face_congr hf0 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul,
    one_smul, ← sub_eq_add_neg]
  change deRhamMap (secRes sC hle0) 0 (deRham0Equiv _ (eCov1 gInf)) -
    deRhamMap (secRes sC hle1) 0 (deRham0Equiv _ (eCov0 g₀)) = _
  rw [deRhamMap_deRham0Equiv, deRhamMap_deRham0Equiv, secRes_eCov1_to_01, secRes_eCov0_to_01,
    ← map_sub, ← map_sub]

private lemma mkCurve0Cochain_totD_01_10 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv
        (algebraMap O0Ring O0AwayT g₀ - overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf)))) := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![1, 0] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![1, 0] ∘ k.succAbove)) = _
  rw [Fin.sum_univ_two]
  have hf0 : (![1, 0] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hf1 : (![1, 0] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![1, 0] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![1, 0] 0
  have hle1 : covC2.inter (![1, 0] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf1]; exact opensInter_le_face covC2.open_ ![1, 0] 1
  rw [deRhamSecRes_face_congr hf0 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul,
    one_smul, ← sub_eq_add_neg]
  change deRhamMap (secRes sC hle0) 0 (deRham0Equiv _ (eCov0 g₀)) -
    deRhamMap (secRes sC hle1) 0 (deRham0Equiv _ (eCov1 gInf)) = _
  rw [deRhamMap_deRham0Equiv, deRhamMap_deRham0Equiv, ← map_sub]
  have h0 : secRes sC hle0 (eCov0 g₀) =
      secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (algebraMap O0Ring O0AwayT g₀)) := by
    rw [← secRes_o0_to_overlap]
    exact (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv g₀)).trans
      (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv g₀)).symm
  have h1 : secRes sC hle1 (eCov1 gInf) =
      secRes sC (le_of_eq covC2_inter_10)
        (o0AwayTSecEquiv (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf))) := by
    rw [← secRes_oInf_to_overlap]
    exact (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv gInf)).trans
      (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv gInf)).symm
  rw [h0, h1, ← map_sub, ← map_sub]

/-- Total differential of `mkCurve0Cochain g₀ gInf` vanishes when `D g₀ = 0`, `D gInf = 0`,
and `g₀, gInf` agree on the overlap `O0AwayT`. -/
private lemma mkCurve0Cochain_d_eq_zero (g₀ : O0Ring) (gInf : OInfRing)
    (hDg₀ : KaehlerDifferential.D K O0Ring g₀ = 0)
    (hDgInf : KaehlerDifferential.D K OInfRing gInf = 0)
    (hagree : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) =
      algebraMap O0Ring O0AwayT g₀) :
    (cechDeRhamComplex sC covC2).d 0 (mkCurve0Cochain g₀ gInf) = 0 := by
  change KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) = 0
  funext p q hpq
  match p, q, hpq with
  | 1, 0, _ =>
    funext α
    have hα : α = ![0] ∨ α = ![1] := by
      rcases fin_two_cases (α 0) with h0 | h1
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h1
    rcases hα with rfl | rfl
    · rw [mkCurve0Cochain_totD_10_0, hDg₀, map_zero, map_zero]; rfl
    · rw [mkCurve0Cochain_totD_10_1, hDgInf, map_zero, map_zero]; rfl
  | 0, 1, _ =>
    funext α
    have hcase : α = ![0, 0] ∨ α = ![1, 1] ∨ α = ![0, 1] ∨ α = ![1, 0] := by
      rcases fin_two_cases (α 0) with h0 | h1 <;>
        rcases fin_two_cases (α 1) with k0 | k1
      · left; funext i; fin_cases i <;> assumption
      · right; right; left; funext i; fin_cases i <;> assumption
      · right; right; right; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
    rcases hcase with rfl | rfl | rfl | rfl
    · exact mkCurve0Cochain_totD_01_00 g₀ gInf
    · exact mkCurve0Cochain_totD_01_11 g₀ gInf
    · rw [mkCurve0Cochain_totD_01_01, hagree, sub_self, map_zero, map_zero]; rfl
    · rw [mkCurve0Cochain_totD_01_10, hagree, sub_self, map_zero, map_zero, map_zero]; rfl
  | _ + 2, _, h => exact absurd h.down (by omega)
  | 1, _ + 1, h => exact absurd h.down (by omega)
  | 0, _ + 2, h => exact absurd h.down (by omega)
  | 0, 0, h => exact absurd h.down (by omega)

private lemma curveC_H0_restrict_injective :
    Function.Injective
      ((pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).mapH 0) := by
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  intro x₁ x₂ hxeq
  induction x₁ using Submodule.Quotient.induction_on with | H c₁ =>
  induction x₂ using Submodule.Quotient.induction_on with | H c₂ =>
  rw [Submodule.Quotient.eq]
  have hdiff : φ.mapH 0 ((cechDeRhamComplex sC covC2).mkH 0 (c₁.1 - c₂.1)
      (by rw [map_sub, LinearMap.mem_ker.mp c₁.2, LinearMap.mem_ker.mp c₂.2, sub_self])) = 0 := by
    change φ.mapH 0 (Submodule.Quotient.mk c₁ - Submodule.Quotient.mk c₂) = 0
    rw [map_sub, sub_eq_zero]; exact hxeq
  rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hdiff
  obtain ⟨y, hy⟩ := hdiff
  have hφ0 : φ.f 0 (c₁.1 - c₂.1) = 0 := by rw [← hy]; rfl
  set d := c₁.1 - c₂.1
  have hd_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 d = 0 := by
    change (cechDeRhamComplex sC covC2).d 0 d = 0
    rw [map_sub, LinearMap.mem_ker.mp c₁.2, LinearMap.mem_ker.mp c₂.2, sub_self]
  have hd0 : d = 0 := by
    funext p q hpq
    have hp0 : p = 0 := (Nat.add_eq_zero_iff.mp hpq.down).1
    have hq0 : q = 0 := (Nat.add_eq_zero_iff.mp hpq.down).2
    subst hp0; subst hq0
    funext α
    let a₀ : O0Ring := eCov0.symm ((deRham0Equiv _).symm (d 0 0 ⟨rfl⟩ ![0]))
    let b₀ : OInfRing := eCov1.symm ((deRham0Equiv _).symm (d 0 0 ⟨rfl⟩ ![1]))
    have ha₀_eq : d 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCov0 a₀) := by simp [a₀]
    have hb₀_eq : d 0 0 ⟨rfl⟩ ![1] = deRham0Equiv _ (eCov1 b₀) := by simp [b₀]
    have ha₀_zero : a₀ = 0 := by
      have hpt := congrFun (congrFun (congrFun (congrFun hφ0 0) 0) ⟨rfl⟩) ![0]
      dsimp only [φ] at hpt
      rw [pullbackChainMap_U1_at_0_deg0 d] at hpt
      rw [ha₀_eq, deRhamMap_deRham0Equiv, secPullback_eCov0] at hpt
      have hR1 : algebraMap O0Ring R1 a₀ = 0 :=
        eCovU1.injective (((deRham0Equiv _).injective (hpt.trans (map_zero _).symm)).trans (map_zero _).symm)
      exact o0_algebraMap_injective (by rw [← r1ToLGamma_algebraMap, hR1, map_zero, map_zero])
    have hb₀_zero : b₀ = 0 := by
      have h01_fn := congrFun (congrFun (congrFun hd_cyc 0) (0 + 1)) ⟨rfl⟩
      rw [KBicomplex.totD_zero_succ (cechDeRhamBicomplex sC covC2) 0 0 ⟨rfl⟩ d] at h01_fn
      have h01 := congrFun h01_fn ![0, 1]
      change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
          (opensInter_le_face covC2.open_ ![0, 1] k) 0 (d 0 0 ⟨rfl⟩ (![0, 1] ∘ k.succAbove)) = 0 at h01
      rw [Fin.sum_univ_two] at h01
      have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
      have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
      have hle0 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
        rw [← hf0]; exact opensInter_le_face covC2.open_ ![0, 1] 0
      have hle1 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
        rw [← hf1]; exact opensInter_le_face covC2.open_ ![0, 1] 1
      rw [deRhamSecRes_face_congr hf0 hle0 (d 0 0 ⟨rfl⟩),
        deRhamSecRes_face_congr hf1 hle1 (d 0 0 ⟨rfl⟩)] at h01
      simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul,
        ← sub_eq_add_neg] at h01
      rw [hb₀_eq, ha₀_eq, ha₀_zero, map_zero, map_zero, map_zero, sub_zero] at h01
      change deRhamMap (secRes sC hle0) 0 (deRham0Equiv _ (eCov1 b₀)) = 0 at h01
      rw [deRhamMap_deRham0Equiv, secRes_eCov1_to_01] at h01
      have hO0T : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b₀) = 0 :=
        eCov01.injective (((deRham0Equiv _).injective (h01.trans (map_zero _).symm)).trans (map_zero _).symm)
      have hInfT : algebraMap OInfRing OInfAwayT b₀ = 0 :=
        overlapAlgEquiv.symm.injective (hO0T.trans (map_zero _).symm)
      have hL : algebraMap OInfRing LGammaInf b₀ = 0 := by
        have := congrArg oInfAwayTToLGammaInf hInfT
        rw [oInfAwayTToLGammaInf_alg, map_zero] at this
        exact this
      exact IsFractionRing.injective OInfRing LGammaInf (hL.trans (map_zero _).symm)
    have hα : α = ![0] ∨ α = ![1] := by
      rcases fin_two_cases (α 0) with h0 | h1
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h1
    rcases hα with rfl | rfl
    · rw [ha₀_eq, ha₀_zero, map_zero, map_zero]; rfl
    · rw [hb₀_eq, hb₀_zero, map_zero, map_zero]; rfl
  change d ∈ (cechDeRhamComplex sC covC2).boundaries 0
  rw [hd0]; exact Submodule.zero_mem _

private lemma curveC_H0_restrict_surjective :
    Function.Surjective
      ((pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).mapH 0) := by
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  intro y
  induction y using Submodule.Quotient.induction_on with | H cy =>
  let g : R1 := eCovU1.symm ((deRham0Equiv _).symm (cy.1 0 0 ⟨rfl⟩ ![0]))
  have hg_eq : cy.1 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCovU1 g) := by simp [g]
  have hDg0 : KaehlerDifferential.D K R1 g = 0 := by
    have hcy_d : KBicomplex.totD (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 cy.1 = 0 :=
      LinearMap.mem_ker.mp cy.2
    have h10_fn := congrFun (congrFun (congrFun hcy_d (0 + 1)) 0) ⟨rfl⟩
    rw [KBicomplex.totD_succ_zero (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 0 ⟨rfl⟩ cy.1] at h10_fn
    have h10 := congrFun h10_fn ![0]
    change deRhamDiff K _ 0 (cy.1 0 0 ⟨rfl⟩ ![0]) = 0 at h10
    rw [hg_eq, deRhamDiff_deRham0Equiv] at h10
    have hD_sec : KaehlerDifferential.D K _ (eCovU1 g) = 0 :=
      (deRham1Equiv _).injective (h10.trans (map_zero _).symm)
    have hback := congrArg (kaehlerMap eCovU1.symm.toAlgHom) hD_sec
    rw [kaehlerMap_D, map_zero] at hback
    change KaehlerDifferential.D K R1 (eCovU1.symm (eCovU1 g)) = 0 at hback
    rwa [AlgEquiv.symm_apply_apply] at hback
  have hder_g : derR1 g = 0 := by
    have h := congrArg derR1.liftKaehlerDifferential hDg0
    rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at h
    exact h
  have hderL_g : derL (r1ToLGamma g) = 0 := by rw [derL_r1ToLGamma, hder_g, map_zero]
  have hg_int : IsIntegral K (r1ToLGamma g) := isIntegral_K_of_derL_eq_zero hderL_g
  let g₀ : O0Ring := ⟨r1ToLGamma g, hg_int.tower_top⟩
  have hg₀_R1 : algebraMap O0Ring R1 g₀ = g :=
    r1ToLGamma_injective (by rw [r1ToLGamma_algebraMap]; rfl)
  have hgInf_int : IsIntegral K (lGammaEquivInf (r1ToLGamma g)) := by
    obtain ⟨P, hPm, hPv⟩ := hg_int
    exact ⟨P, hPm, by
      change Polynomial.aeval (lGammaAlgEquivInf.toAlgHom (r1ToLGamma g)) P = 0
      rw [Polynomial.aeval_algHom_apply lGammaAlgEquivInf.toAlgHom]
      change lGammaAlgEquivInf (Polynomial.eval₂ (algebraMap K LGamma) (r1ToLGamma g) P) = 0
      rw [hPv, map_zero]⟩
  let gInf : OInfRing := ⟨lGammaEquivInf (r1ToLGamma g), hgInf_int.tower_top⟩
  have hDg₀ : KaehlerDifferential.D K O0Ring g₀ = 0 := by
    apply kaehler_D_eq_zero_of_isIntegral_K
    obtain ⟨P, hPm, hPv⟩ := hg_int
    refine ⟨P, hPm, o0_algebraMap_injective ?_⟩
    change algebraMap O0Ring LGamma (Polynomial.aeval g₀ P) = algebraMap O0Ring LGamma 0
    rw [map_zero]
    change (IsScalarTower.toAlgHom K O0Ring LGamma) (Polynomial.aeval g₀ P) = 0
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K O0Ring LGamma)]
    exact hPv
  have hDgInf : KaehlerDifferential.D K OInfRing gInf = 0 := by
    apply kaehler_D_eq_zero_of_isIntegral_K
    obtain ⟨P, hPm, hPv⟩ := hgInf_int
    refine ⟨P, hPm, IsFractionRing.injective OInfRing LGammaInf ?_⟩
    change algebraMap OInfRing LGammaInf (Polynomial.aeval gInf P) = algebraMap OInfRing LGammaInf 0
    rw [map_zero]
    change (IsScalarTower.toAlgHom K OInfRing LGammaInf) (Polynomial.aeval gInf P) = 0
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K OInfRing LGammaInf)]
    exact hPv
  have hagree : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) =
      algebraMap O0Ring O0AwayT g₀ := by
    apply o0AwayTToLGamma_injective
    apply lGammaEquivInf.injective
    rw [← oInfAwayTToLGammaInf_overlapHom]
    have h1 : overlapHom (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf)) =
        algebraMap OInfRing OInfAwayT gInf := overlapEquiv.apply_symm_apply _
    rw [h1, oInfAwayTToLGammaInf_alg, o0AwayTToLGamma_alg]
    rfl
  let x : (cechDeRhamComplex sC covC2).obj 0 := mkCurve0Cochain g₀ gInf
  have hx_0 : x 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCov0 g₀) := mkCurve0Cochain_zero g₀ gInf
  have hx_cyc : (cechDeRhamComplex sC covC2).d 0 x = 0 :=
    mkCurve0Cochain_d_eq_zero g₀ gInf hDg₀ hDgInf hagree
  refine ⟨(cechDeRhamComplex sC covC2).mkH 0 x hx_cyc, ?_⟩
  rw [KChainMap.mapH_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk cy
  rw [Submodule.Quotient.eq]
  have heq : φ.f 0 x = cy.1 := by
    funext p q hpq
    have hp0 : p = 0 := (Nat.add_eq_zero_iff.mp hpq.down).1
    have hq0 : q = 0 := (Nat.add_eq_zero_iff.mp hpq.down).2
    subst hp0; subst hq0
    funext α
    have hα : α = ![0] := by funext i; fin_cases i; exact Fin.eq_zero _
    subst hα
    dsimp only [φ]
    rw [pullbackChainMap_U1_at_0_deg0 x]
    rw [hx_0, hg_eq, deRhamMap_deRham0Equiv, secPullback_eCov0, hg₀_R1]
  change φ.f 0 x - cy.1 ∈ (cechDeRhamComplex (curveU1.ι ≫ sC) covU1).boundaries 0
  rw [heq, sub_self]; exact Submodule.zero_mem _

/-- Restriction of `H⁰_{dR}` along `curveU1.ι : U₁ ↪ C` is bijective. -/
theorem curveC_H0_restrict_bijective :
    Function.Bijective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 0) := by
  rw [H_dR_pullback_eq_pullbackChainMap (f := curveU1.ι) (sY := sC) rfl
    ⟨curveU1Cover1⟩ ⟨curveCover2⟩ covU1 covC2 ρU1 hρU1 0]
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  change Function.Bijective (⇑(H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 0).toLinearMap ∘
    ⇑(φ.mapH 0) ∘ ⇑(H_dR_equiv sC ⟨curveCover2⟩ covC2 0).symm.toLinearMap)
  exact (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 0).bijective.comp
    (Function.Bijective.comp ⟨curveC_H0_restrict_injective, curveC_H0_restrict_surjective⟩
      (H_dR_equiv sC ⟨curveCover2⟩ covC2 0).symm.bijective)

private lemma deRhamSecRes_eq_injective {U V : curveC.Opens} (hUV : U = V) (p : ℕ) :
    Function.Injective (deRhamSecRes sC (le_of_eq hUV) p) := by
  subst hUV
  rw [deRhamSecRes_id]
  exact Function.injective_id

private lemma curveC_1cocycle_d02
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (α : Fin 3 → Fin 2) :
    ∑ k : Fin 3, (-1 : ℤ) ^ k.1 • deRhamSecRes sC (opensInter_le_face covC2.open_ α k) 0
      (c 0 1 ⟨rfl⟩ (α ∘ k.succAbove)) = 0 := by
  have h_fn := congrFun (congrFun (congrFun hc_cyc 0) (1 + 1)) ⟨rfl⟩
  rw [KBicomplex.totD_zero_succ (cechDeRhamBicomplex sC covC2) 1 1 ⟨rfl⟩ c] at h_fn
  exact congrFun h_fn α

private lemma curveC_1cocycle_entry_00
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0) :
    c 0 1 ⟨rfl⟩ ![0, 0] = 0 := by
  have h := curveC_1cocycle_d02 c hc_cyc ![0, 0, 0]
  rw [Fin.sum_univ_three] at h
  have hf : ∀ k : Fin 3, (![0, 0, 0] : Fin 3 → Fin 2) ∘ k.succAbove = ![0, 0] := fun k => by
    funext i; fin_cases i <;> fin_cases k <;> rfl
  have hle : covC2.inter (![0, 0, 0] : Fin 3 → Fin 2) = covC2.inter (![0, 0] : Fin 2 → Fin 2) := by
    ext x
    change x ∈ opensInter covC2.open_ ![0, 0, 0] ↔ x ∈ opensInter covC2.open_ ![0, 0]
    rw [mem_opensInter, mem_opensInter]
    constructor
    · intro hx k; fin_cases k <;> exact hx 0
    · intro hx k; fin_cases k <;> exact hx 0
  rw [deRhamSecRes_face_congr (hf 0) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 1) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 2) (le_of_eq hle) (c 0 1 ⟨rfl⟩)] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul,
    Fin.val_two, neg_one_sq, add_neg_cancel, zero_add] at h
  exact deRhamSecRes_eq_injective hle 0 (h.trans (map_zero _).symm)

private lemma curveC_1cocycle_entry_11
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0) :
    c 0 1 ⟨rfl⟩ ![1, 1] = 0 := by
  have h := curveC_1cocycle_d02 c hc_cyc ![1, 1, 1]
  rw [Fin.sum_univ_three] at h
  have hf : ∀ k : Fin 3, (![1, 1, 1] : Fin 3 → Fin 2) ∘ k.succAbove = ![1, 1] := fun k => by
    funext i; fin_cases i <;> fin_cases k <;> rfl
  have hle : covC2.inter (![1, 1, 1] : Fin 3 → Fin 2) = covC2.inter (![1, 1] : Fin 2 → Fin 2) := by
    ext x
    change x ∈ opensInter covC2.open_ ![1, 1, 1] ↔ x ∈ opensInter covC2.open_ ![1, 1]
    rw [mem_opensInter, mem_opensInter]
    constructor
    · intro hx k; fin_cases k <;> exact hx 0
    · intro hx k; fin_cases k <;> exact hx 0
  rw [deRhamSecRes_face_congr (hf 0) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 1) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 2) (le_of_eq hle) (c 0 1 ⟨rfl⟩)] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul,
    Fin.val_two, neg_one_sq, add_neg_cancel, zero_add] at h
  exact deRhamSecRes_eq_injective hle 0 (h.trans (map_zero _).symm)

private lemma curveC_1cocycle_entry_10
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (f01 : O0AwayT) (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01))
    (hf00_zero : c 0 1 ⟨rfl⟩ ![0, 0] = 0) :
    c 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))) := by
  have h := curveC_1cocycle_d02 c hc_cyc ![0, 1, 0]
  rw [Fin.sum_univ_three] at h
  have hf0 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (0 : Fin 3).succAbove = ![1, 0] := by funext i; fin_cases i <;> rfl
  have hf1 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (1 : Fin 3).succAbove = ![0, 0] := by funext i; fin_cases i <;> rfl
  have hf2 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (2 : Fin 3).succAbove = ![0, 1] := by funext i; fin_cases i <;> rfl
  have hle : covC2.inter (![0, 1, 0] : Fin 3 → Fin 2) = covC2.inter (![1, 0] : Fin 2 → Fin 2) := by
    ext x
    change x ∈ opensInter covC2.open_ ![0, 1, 0] ↔ x ∈ opensInter covC2.open_ ![1, 0]
    rw [mem_opensInter, mem_opensInter]
    constructor
    · intro hx k; fin_cases k
      · exact hx 1
      · exact hx 0
    · intro hx k; fin_cases k
      · exact hx 1
      · exact hx 0
      · exact hx 1
  have hle1 : covC2.inter (![0, 1, 0] : Fin 3 → Fin 2) ≤ covC2.inter ![0, 0] := by
    rw [← hf1]; exact opensInter_le_face covC2.open_ ![0, 1, 0] 1
  have hle2 : covC2.inter (![0, 1, 0] : Fin 3 → Fin 2) ≤ covC2.inter ![0, 1] := by
    rw [← hf2]; exact opensInter_le_face covC2.open_ ![0, 1, 0] 2
  rw [deRhamSecRes_face_congr hf0 (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr hf2 hle2 (c 0 1 ⟨rfl⟩)] at h
  simp only [hf00_zero, map_zero, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one, neg_smul, one_smul, Fin.val_two, neg_one_sq, neg_zero, add_zero] at h
  have hneg : deRhamSecRes sC (le_of_eq hle) 0 (c 0 1 ⟨rfl⟩ ![1, 0]) =
      -deRhamSecRes sC hle2 0 (c 0 1 ⟨rfl⟩ ![0, 1]) :=
    eq_neg_of_add_eq_zero_left h
  apply deRhamSecRes_eq_injective hle 0
  rw [hneg, hf01_eq]
  change -(deRhamMap (secRes sC hle2) 0 (deRham0Equiv _ (eCov01 f01))) =
    deRhamMap (secRes sC (le_of_eq hle)) 0
      (deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))))
  rw [deRhamMap_deRham0Equiv, deRhamMap_deRham0Equiv, ← map_neg, ← map_neg]
  congr 1
  change secRes sC hle2 (-(secRes sC (le_of_eq covC2_inter_01) (o0AwayTSecEquiv f01))) =
    secRes sC (le_of_eq hle) (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01)))
  rw [← map_neg, ← map_neg]
  exact (AlgHom.congr_fun (secRes_comp sC hle2 (le_of_eq covC2_inter_01)) _).trans
    (AlgHom.congr_fun (secRes_comp sC (le_of_eq hle) (le_of_eq covC2_inter_10)) _).symm

private lemma curveC_1cocycle_offdiag_entries
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (f01 : O0AwayT) (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01)) :
    c 0 1 ⟨rfl⟩ ![0, 0] = 0 ∧
    c 0 1 ⟨rfl⟩ ![1, 1] = 0 ∧
    c 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))) :=
  have h00 := curveC_1cocycle_entry_00 c hc_cyc
  ⟨h00, curveC_1cocycle_entry_11 c hc_cyc, curveC_1cocycle_entry_10 c hc_cyc f01 hf01_eq h00⟩

private lemma mkCurve0Cochain_d_eq_1cocycle
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (g₀ : O0Ring) (gInf : OInfRing) (f01 : O0AwayT)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hω₀_eq : c 1 0 ⟨rfl⟩ ![0] = deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀))
    (hωInf_eq : c 1 0 ⟨rfl⟩ ![1] = deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf))
    (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01))
    (hf00_zero : c 0 1 ⟨rfl⟩ ![0, 0] = 0)
    (hf11_zero : c 0 1 ⟨rfl⟩ ![1, 1] = 0)
    (hf10_eq : c 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))))
    (hDg₀ : KaehlerDifferential.D K O0Ring g₀ = ω₀)
    (hDgInf : KaehlerDifferential.D K OInfRing gInf = ωInf)
    (hf01_eq_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) -
      algebraMap O0Ring O0AwayT g₀ = f01) :
    (cechDeRhamComplex sC covC2).d 0 (mkCurve0Cochain g₀ gInf) = c := by
  change KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) = c
  funext p q hpq
  match p, q, hpq with
  | 1, 0, _ =>
    funext α
    have hα : α = ![0] ∨ α = ![1] := by
      rcases fin_two_cases (α 0) with h0 | h1
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h1
    rcases hα with rfl | rfl
    · rw [mkCurve0Cochain_totD_10_0, hDg₀, hω₀_eq]
    · rw [mkCurve0Cochain_totD_10_1, hDgInf, hωInf_eq]
  | 0, 1, _ =>
    funext α
    have hcase : α = ![0, 0] ∨ α = ![1, 1] ∨ α = ![0, 1] ∨ α = ![1, 0] := by
      rcases fin_two_cases (α 0) with h0 | h1 <;>
        rcases fin_two_cases (α 1) with k0 | k1
      · left; funext i; fin_cases i <;> assumption
      · right; right; left; funext i; fin_cases i <;> assumption
      · right; right; right; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
    rcases hcase with rfl | rfl | rfl | rfl
    · rw [mkCurve0Cochain_totD_01_00, hf00_zero]
    · rw [mkCurve0Cochain_totD_01_11, hf11_zero]
    · rw [mkCurve0Cochain_totD_01_01, hf01_eq_diff, hf01_eq]
    · rw [mkCurve0Cochain_totD_01_10, hf10_eq]
      congr 3; rw [← hf01_eq_diff]; ring
  | _ + 2, _, h => exact absurd h.down (by omega)
  | 1, _ + 1, h => exact absurd h.down (by omega)
  | 0, _ + 2, h => exact absurd h.down (by omega)
  | 0, 0, h => exact absurd h.down (by omega)

private lemma curveC_1cocycle_overlap_d11
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (hle0 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1])
    (hle1 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0]) :
    deRhamDiff K _ 0 (c 0 1 ⟨rfl⟩ ![0, 1]) =
      deRhamSecRes sC hle0 1 (c 1 0 ⟨rfl⟩ ![1]) -
        deRhamSecRes sC hle1 1 (c 1 0 ⟨rfl⟩ ![0]) := by
  have h11_fn := congrFun (congrFun (congrFun hc_cyc (0 + 1)) (0 + 1)) ⟨rfl⟩
  rw [KBicomplex.totD_succ_succ (cechDeRhamBicomplex sC covC2) 1 0 0 ⟨rfl⟩ c] at h11_fn
  have h11 := congrFun h11_fn ![0, 1]
  change deRhamDiff K _ 0 (c 0 1 ⟨rfl⟩ ![0, 1]) +
    (-1 : ℤ) ^ 1 • ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![0, 1] k) 1
      (c 1 0 ⟨rfl⟩ (![0, 1] ∘ k.succAbove)) = 0 at h11
  rw [Fin.sum_univ_two] at h11
  have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  rw [deRhamSecRes_face_congr hf0 hle0 (c 1 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (c 1 0 ⟨rfl⟩)] at h11
  simp only [pow_one, neg_smul, one_smul, Fin.val_zero, pow_zero,
    Fin.val_one, ← sub_eq_add_neg] at h11
  exact sub_eq_zero.mp h11

private lemma curveC_1cocycle_overlap_D_eq
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing) (f01 : O0AwayT)
    (hω₀_eq : c 1 0 ⟨rfl⟩ ![0] = deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀))
    (hωInf_eq : c 1 0 ⟨rfl⟩ ![1] = deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf))
    (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01)) :
    KaehlerDifferential.D K O0AwayT f01 =
      kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf -
        kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ := by
  have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![0, 1] 0
  have hle1 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf1]; exact opensInter_le_face covC2.open_ ![0, 1] 1
  have h11' := curveC_1cocycle_overlap_d11 c hc_cyc hle0 hle1
  rw [hf01_eq, hωInf_eq, hω₀_eq, deRhamDiff_deRham0Equiv] at h11'
  change deRham1Equiv _ (KaehlerDifferential.D K _ (eCov01 f01)) =
    deRhamMap (secRes sC hle0) 1 (deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf)) -
      deRhamMap (secRes sC hle1) 1 (deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀)) at h11'
  rw [deRhamMap_deRham1Equiv, deRhamMap_deRham1Equiv, ← map_sub] at h11'
  have hK := (deRham1Equiv _).injective h11'
  have hback := congrArg (kaehlerMap eCov01.symm.toAlgHom) hK
  rw [kaehlerMap_D, map_sub] at hback
  change KaehlerDifferential.D K O0AwayT (eCov01.symm (eCov01 f01)) = _ at hback
  rw [AlgEquiv.symm_apply_apply] at hback
  have hcomp0 : (eCov01.symm.toAlgHom.comp (secRes sC hle1)).comp eCov0.toAlgHom =
      IsScalarTower.toAlgHom K O0Ring O0AwayT := by
    ext a; exact (congrArg eCov01.symm (secRes_eCov0_to_01 hle1 a)).trans (eCov01.symm_apply_apply _)
  have hcomp1 : (eCov01.symm.toAlgHom.comp (secRes sC hle0)).comp eCov1.toAlgHom =
      overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT) := by
    ext b; exact (congrArg eCov01.symm (secRes_eCov1_to_01 hle0 b)).trans (eCov01.symm_apply_apply _)
  have ht0 : kaehlerMap eCov01.symm.toAlgHom (kaehlerMap (secRes sC hle1) (kaehlerMap eCov0.toAlgHom ω₀)) =
      kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ := by
    rw [← hcomp0, kaehlerMap_comp, kaehlerMap_comp]; rfl
  have ht1 : kaehlerMap eCov01.symm.toAlgHom (kaehlerMap (secRes sC hle0) (kaehlerMap eCov1.toAlgHom ωInf)) =
      kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf := by
    rw [← hcomp1, kaehlerMap_comp, kaehlerMap_comp]; rfl
  rw [ht0, ht1] at hback
  exact hback

private lemma curveC_1cocycle_push_LGamma
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (f01 : O0AwayT) (g : R1)
    (hω₀_R1 : kaehlerMap (IsScalarTower.toAlgHom K O0Ring R1) ω₀ = KaehlerDifferential.D K R1 g)
    (hf01_diff : KaehlerDifferential.D K O0AwayT f01 =
      kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf -
        kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀) :
    kaehlerMap (IsScalarTower.toAlgHom K O0Ring LGamma) ω₀ =
      KaehlerDifferential.D K LGamma (r1ToLGamma g) ∧
    kaehlerMap (IsScalarTower.toAlgHom K OInfRing LGammaInf) ωInf =
      KaehlerDifferential.D K LGammaInf (lGammaEquivInf (r1ToLGamma g + o0AwayTToLGamma f01)) := by
  let r1ToLAlg : R1 →ₐ[K] LGamma := { __ := r1ToLGamma, commutes' := r1ToLGamma_algebraMap_K }
  let o0TToLAlg : O0AwayT →ₐ[K] LGamma :=
    { __ := o0AwayTToLGamma
      commutes' := fun c => by
        change o0AwayTToLGamma (algebraMap K O0AwayT c) = algebraMap K LGamma c
        rw [IsScalarTower.algebraMap_apply K O0Ring O0AwayT, o0AwayTToLGamma_alg,
          ← IsScalarTower.algebraMap_apply K O0Ring LGamma] }
  have hω₀_L : kaehlerMap (IsScalarTower.toAlgHom K O0Ring LGamma) ω₀ =
      KaehlerDifferential.D K LGamma (r1ToLGamma g) := by
    have hcomp : r1ToLAlg.comp (IsScalarTower.toAlgHom K O0Ring R1) =
        IsScalarTower.toAlgHom K O0Ring LGamma := by
      ext a; exact r1ToLGamma_algebraMap a
    rw [← hcomp, kaehlerMap_comp, LinearMap.comp_apply, hω₀_R1, kaehlerMap_D]
    rfl
  have hωInf_L : kaehlerMap (IsScalarTower.toAlgHom K OInfRing LGammaInf) ωInf =
      KaehlerDifferential.D K LGammaInf (lGammaEquivInf (r1ToLGamma g + o0AwayTToLGamma f01)) := by
    have hcInf : (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg).comp
        (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) =
        IsScalarTower.toAlgHom K OInfRing LGammaInf := by
      ext b
      change lGammaEquivInf (o0AwayTToLGamma (overlapEquiv.symm (algebraMap OInfRing OInfAwayT b))) = _
      rw [← oInfAwayTToLGammaInf_overlapHom]
      have hinv : overlapHom (overlapEquiv.symm (algebraMap OInfRing OInfAwayT b)) =
          algebraMap OInfRing OInfAwayT b := overlapEquiv.apply_symm_apply _
      rw [hinv]
      exact oInfAwayTToLGammaInf_alg b
    have hc0 : (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg).comp (IsScalarTower.toAlgHom K O0Ring O0AwayT) =
        lGammaAlgEquivInf.toAlgHom.comp (IsScalarTower.toAlgHom K O0Ring LGamma) := by
      ext a
      change lGammaEquivInf (o0AwayTToLGamma (algebraMap O0Ring O0AwayT a)) = _
      rw [o0AwayTToLGamma_alg]; rfl
    have h1 := congrArg (kaehlerMap (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg)) hf01_diff
    rw [kaehlerMap_D, map_sub] at h1
    have hInf_eq : kaehlerMap (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg)
        (kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf) =
        kaehlerMap (IsScalarTower.toAlgHom K OInfRing LGammaInf) ωInf := by
      rw [← LinearMap.comp_apply, ← kaehlerMap_comp, hcInf]
    have h0_eq : kaehlerMap (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg)
        (kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀) =
        KaehlerDifferential.D K LGammaInf (lGammaEquivInf (r1ToLGamma g)) := by
      rw [← LinearMap.comp_apply, ← kaehlerMap_comp, hc0, kaehlerMap_comp, LinearMap.comp_apply,
        hω₀_L, kaehlerMap_D]
      rfl
    rw [hInf_eq, h0_eq] at h1
    rw [map_add, map_add, eq_add_of_sub_eq h1.symm, add_comm]
    rfl
  exact ⟨hω₀_L, hωInf_L⟩

/-- Restriction of `H¹_{dR}` along `curveU1.ι : U₁ ↪ C` is injective. -/
theorem curveC_H1_restrict_injective :
    Function.Injective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1) := by
  rw [H_dR_pullback_eq_pullbackChainMap (f := curveU1.ι) (sY := sC) rfl
    ⟨curveU1Cover1⟩ ⟨curveCover2⟩ covU1 covC2 ρU1 hρU1 1]
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  change Function.Injective (⇑(H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 1).toLinearMap ∘
    ⇑(φ.mapH 1) ∘ ⇑(H_dR_equiv sC ⟨curveCover2⟩ covC2 1).symm.toLinearMap)
  refine (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 1).injective.comp
    (Function.Injective.comp ?_ (H_dR_equiv sC ⟨curveCover2⟩ covC2 1).symm.injective)
  rw [injective_iff_map_eq_zero]
  intro z hz0
  induction z using Submodule.Quotient.induction_on with | H cz =>
  have hcz_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 cz.1 = 0 :=
    LinearMap.mem_ker.mp cz.2
  change φ.mapH 1 ((cechDeRhamComplex sC covC2).mkH 1 cz.1 (LinearMap.mem_ker.mp cz.2)) = 0 at hz0
  rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hz0
  change φ.f 1 cz.1 ∈ (cechDeRhamComplex (curveU1.ι ≫ sC) covU1).boundaries (0 + 1) at hz0
  rw [KComplex.mem_boundaries_succ_iff] at hz0
  obtain ⟨y, hy⟩ := hz0
  let ω₀ : KaehlerDifferential K O0Ring :=
    kaehlerMap eCov0.symm.toAlgHom ((deRham1Equiv _).symm (cz.1 1 0 ⟨rfl⟩ ![0]))
  let ωInf : KaehlerDifferential K OInfRing :=
    kaehlerMap eCov1.symm.toAlgHom ((deRham1Equiv _).symm (cz.1 1 0 ⟨rfl⟩ ![1]))
  let f01 : O0AwayT := eCov01.symm ((deRham0Equiv _).symm (cz.1 0 1 ⟨rfl⟩ ![0, 1]))
  let g : R1 := eCovU1.symm ((deRham0Equiv _).symm (y 0 0 ⟨rfl⟩ ![0]))
  have hω₀_eq : cz.1 1 0 ⟨rfl⟩ ![0] = deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀) := by
    simp only [ω₀, ← LinearMap.comp_apply, ← kaehlerMap_comp, AlgEquiv.comp_symm, kaehlerMap_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have hωInf_eq : cz.1 1 0 ⟨rfl⟩ ![1] = deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf) := by
    simp only [ωInf, ← LinearMap.comp_apply, ← kaehlerMap_comp, AlgEquiv.comp_symm, kaehlerMap_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have hf01_eq : cz.1 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01) := by simp [f01]
  have hg_eq : y 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCovU1 g) := by simp [g]
  -- (1) From `hy` at `(1, 0)`: `kaehlerMap (O0Ring → R1) ω₀ = D g` in `Ω¹(R1)`.
  have hω₀_R1 : kaehlerMap (IsScalarTower.toAlgHom K O0Ring R1) ω₀ = KaehlerDifferential.D K R1 g := by
    have hy' : KBicomplex.totD (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 y = φ.f 1 cz.1 := hy
    have h10_fn := congrFun (congrFun (congrFun hy' (0 + 1)) 0) ⟨rfl⟩
    rw [KBicomplex.totD_succ_zero (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 0 ⟨rfl⟩ y] at h10_fn
    have h10 := congrFun h10_fn ![0]
    dsimp only [φ] at h10
    rw [pullbackChainMap_U1_at_0_deg1 cz.1] at h10
    change deRhamDiff K _ 0 (y 0 0 ⟨rfl⟩ ![0]) =
      deRhamMap (secPullback rfl covU1_inter_0_le_preimage) 1 (cz.1 1 0 ⟨rfl⟩ ![0]) at h10
    rw [hg_eq, hω₀_eq, deRhamDiff_deRham0Equiv, deRhamMap_deRham1Equiv] at h10
    have hK := (deRham1Equiv _).injective h10
    have hback := congrArg (kaehlerMap eCovU1.symm.toAlgHom) hK
    rw [kaehlerMap_D, ← LinearMap.comp_apply, ← kaehlerMap_comp,
      ← LinearMap.comp_apply, ← kaehlerMap_comp] at hback
    change KaehlerDifferential.D K R1 (eCovU1.symm (eCovU1 g)) = _ at hback
    rw [AlgEquiv.symm_apply_apply] at hback
    have hcomp : (eCovU1.symm.toAlgHom.comp (secPullback rfl covU1_inter_0_le_preimage)).comp
        eCov0.toAlgHom = IsScalarTower.toAlgHom K O0Ring R1 := by
      ext a; exact (congrArg eCovU1.symm (secPullback_eCov0 _ a)).trans (eCovU1.symm_apply_apply _)
    rw [hcomp] at hback
    exact hback.symm
  -- (2) & (3) Overlap differential and pushforward to `LGamma` / `LGammaInf`:
  have hf01_diff := curveC_1cocycle_overlap_D_eq cz.1 hcz_cyc ω₀ ωInf f01 hω₀_eq hωInf_eq hf01_eq
  obtain ⟨hω₀_L, hωInf_L⟩ := curveC_1cocycle_push_LGamma ω₀ ωInf f01 g hω₀_R1 hf01_diff
  have hinj0 := kaehlerMap_injective_of_der (A := O0Ring) (L := LGamma) derL
    (fun _ hx => isIntegral_K_of_derL_eq_zero hx)
  have hinjInf := kaehlerMap_injective_of_der (A := OInfRing) (L := LGammaInf) derLInf
    (fun _ hx => isIntegral_K_of_derLInf_eq_zero hx)
  obtain ⟨g₀, hg₀L⟩ := no_pole_of_der (A := O0Ring) (L := LGamma) derL
    (fun _ hx => isIntegral_K_of_derL_eq_zero hx) ω₀ (r1ToLGamma g) hω₀_L
  obtain ⟨gInf, hgInfL⟩ := no_pole_of_der (A := OInfRing) (L := LGammaInf) derLInf
    (fun _ hx => isIntegral_K_of_derLInf_eq_zero hx) ωInf
    (lGammaEquivInf (r1ToLGamma g + o0AwayTToLGamma f01)) hωInf_L
  have hDg₀ : KaehlerDifferential.D K O0Ring g₀ = ω₀ := by
    apply hinj0
    rw [kaehlerMap_D, hω₀_L]
    exact congrArg (KaehlerDifferential.D K LGamma) hg₀L
  have hDgInf : KaehlerDifferential.D K OInfRing gInf = ωInf := by
    apply hinjInf
    rw [kaehlerMap_D, hωInf_L]
    exact congrArg (KaehlerDifferential.D K LGammaInf) hgInfL
  have hf01_eq_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) -
      algebraMap O0Ring O0AwayT g₀ = f01 := by
    apply o0AwayTToLGamma_injective
    apply lGammaEquivInf.injective
    have hL1 : lGammaEquivInf (o0AwayTToLGamma (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf))) =
        algebraMap OInfRing LGammaInf gInf := by
      rw [← oInfAwayTToLGammaInf_overlapHom]
      have hinv : overlapHom (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf)) =
          algebraMap OInfRing OInfAwayT gInf := overlapEquiv.apply_symm_apply _
      rw [hinv, oInfAwayTToLGammaInf_alg]
    rw [map_sub, map_sub, hL1, o0AwayTToLGamma_alg, hgInfL, hg₀L, map_add]
    ring
  obtain ⟨hf00_zero, hf11_zero, hf10_eq⟩ := curveC_1cocycle_offdiag_entries cz.1 hcz_cyc f01 hf01_eq
  change (cechDeRhamComplex sC covC2).mkH 1 cz.1 (LinearMap.mem_ker.mp cz.2) = 0
  rw [KComplex.mkH_eq_zero_iff]
  exact (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sC covC2) 0 cz.1).mpr
    ⟨mkCurve0Cochain g₀ gInf, mkCurve0Cochain_d_eq_1cocycle cz.1 g₀ gInf f01 ω₀ ωInf
      hω₀_eq hωInf_eq hf01_eq hf00_zero hf11_zero hf10_eq hDg₀ hDgInf hf01_eq_diff⟩

/-- **Curve Support Purity (`a = 2`):** `H^p_{C \ U₁}(C, Ω•) = 0` for all `p < 2`. -/
theorem curveC_support_vanish_below_two :
    ∀ p : ℤ, p < 2 →
      Subsingleton (H_dR_support (j := curveU1.ι) (sX := sC) rfl ⟨curveCover2⟩ ⟨curveU1Cover1⟩ p) :=
  H_dR_support_vanish_below_two sC curveU1 ⟨curveCover2⟩ ⟨curveU1Cover1⟩
    curveC_H0_restrict_bijective curveC_H1_restrict_injective

end CurvePurity

/-! ## Section 2: Open-Set Geometry on `C ×_K T_K` -/

section OpenGeometry

/-! ### 2.1: Opens on `T_K` and `C ×_K T_K` -/

/-- The `G₆`-invariant off-graph affine open `A₀ = D_+(H · F_Z) ⊂ T_K`. -/
def A0_open : T_K.Opens := A_0

lemma G_mem_TKGrad :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) G ∈ TKGrad G_deg := by
  refine ⟨G_isHomogeneous, ?_, ?_⟩
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]

/-- The bad-locus avoidance affine open `D_+(G) ⊂ T_K`. -/
def G_open : T_K.Opens :=
  Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) G)

lemma isAffineOpen_G_open : IsAffineOpen G_open :=
  Proj.isAffineOpen_basicOpen TKGrad _ G_mem_TKGrad G_deg_pos

/-- The union `U_{FG} = A₀ ∪ D_+(G) ⊂ T_K` (complement has codimension ≥ 2 in `T_K`). -/
def U_FG_open : T_K.Opens := A0_open ⊔ G_open

/-- The product-complement open `Y' = (U₁ × T_K) ∪ (C × U_{FG}) ⊂ C ×_K T_K`. -/
def Y'_open : C_x_TK.Opens :=
  prodComplementOpen prodDataCxTK.π₁ prodDataCxTK.π₂ curveU1 U_FG_open

/-! ### 2.2: Chart Intersections `D_+(P) ∩ D_+(x_k)` on `T_K` and `curveU1 ⊆ curveOpen true` -/

private lemma eval₂_tkCoordAlg_eq_away_mk {d : ℕ} (k : Fin 4) (P : MvPolynomial (Fin 4) K)
    (hP : P.IsHomogeneous d) :
    MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P =
      HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
        (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) := by
  apply HomogeneousLocalization.val_injective
  change (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P).val =
    Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
      (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
        Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)))
  rw [P.as_sum, map_sum, MvPolynomial.eval₂_sum]
  have hterm : ∀ m ∈ P.support,
      (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
          (MvPolynomial.monomial m (P.coeff m))).val =
        Localization.mk
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
    intro m hm
    have hdeg : ∑ i : Fin 4, m i = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      rw [← hw]
      exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi)).symm
    rw [MvPolynomial.eval₂_monomial, HomogeneousLocalization.val_mul]
    have hc : (algebraMap K (TKChartRing k) (P.coeff m)).val =
        Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (P.coeff m))) 1 :=
      rfl
    have hprod : (m.prod fun i e => tkCoordAlg k i ^ e).val =
        Localization.mk
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) (m.prod fun i e => (MvPolynomial.X i) ^ e))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      have hstep : ∀ s : Finset (Fin 4),
          (∏ i ∈ s, tkCoordAlg k i ^ m i).val =
            Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (∏ i ∈ s, (MvPolynomial.X i) ^ m i))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ (∑ i ∈ s, m i),
                Submonoid.pow_mem _ (Submonoid.mem_powers _) (∑ i ∈ s, m i)⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, HomogeneousLocalization.val_mul, ih,
            Finset.prod_insert hi, Finset.sum_insert hi, map_mul]
          have hpow : (tkCoordAlg k i ^ m i).val =
              Localization.mk
                (CyclicGradRing.ofBase (H := FptSymbols.genericH) ((MvPolynomial.X i) ^ m i))
                (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ m i,
                  Submonoid.pow_mem _ (Submonoid.mem_powers _) (m i)⟩ :
                  Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
            rw [HomogeneousLocalization.val_pow, tkCoordAlg, HomogeneousLocalization.Away.mk,
              HomogeneousLocalization.val_mk, Localization.mk_pow, map_pow]
            congr 1; apply Subtype.ext; simp [pow_one]
          rw [hpow, Localization.mk_mul]
          congr 1; apply Subtype.ext; exact (pow_add _ _ _).symm
      have hsup := hstep m.support
      have hsum_eq : ∑ i ∈ m.support, m i = d := by
        rw [← hdeg]
        exact Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi)
      rw [hsum_eq] at hsup
      simpa only [map_prod] using hsup
    rw [hc, hprod, Localization.mk_mul, one_mul, ← map_mul, MvPolynomial.monomial_eq]
  have hsum_val : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → TKChartRing k),
      (∑ m ∈ s, g m).val = ∑ m ∈ s, (g m).val := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp [HomogeneousLocalization.val_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
  rw [hsum_val]
  calc ∑ m ∈ P.support, (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
          (MvPolynomial.monomial m (P.coeff m))).val
      = ∑ m ∈ P.support, Localization.mk
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
        Finset.sum_congr rfl hterm
    _ = Localization.mk
          (∑ m ∈ P.support, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
        clear hterm hP
        induction P.support using Finset.induction_on with
        | empty => simp [Localization.mk_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]

/-- On the standard chart `tkOpen4 k = D_+(x_k)`, intersecting `D_+(ofBase P)` (for a positive-degree
homogeneous polynomial `P ∈ K[x₀,x₁,x₂,x₃]`) with `tkOpen4 k` equals the scheme `basicOpen` of its
dehomogenization `eval₂ _ (tkCoordAlg k) P`. -/
private lemma basicOpen_ofBase_inf_tkOpen4 {d : ℕ} (hd : 0 < d) (k : Fin 4)
    (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k =
      T_K.basicOpen (secToΓ sTK (tkOpen4 k)
        (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P))) := by
  let ιk := Proj.awayι TKGrad
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrange : ιk.opensRange = tkOpen4 k :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hP_grad : CyclicGradRing.ofBase (H := FptSymbols.genericH) P ∈ TKGrad d := by
    refine ⟨hP, ?_, ?_⟩
    · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
    · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
  have hpre_eq :
      ιk ⁻¹ᵁ (Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k) =
      ιk ⁻¹ᵁ (T_K.basicOpen (secToΓ sTK (tkOpen4 k)
        (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)))) := by
    have hpre_tk : ιk ⁻¹ᵁ tkOpen4 k = ⊤ := by
      rw [← hrange]; exact ιk.preimage_opensRange
    have hL : ιk ⁻¹ᵁ (Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k) =
        PrimeSpectrum.basicOpen
          (HomogeneousLocalization.Away.isLocalizationElem (ofBase_X_mem_TKGrad k) hP_grad) := by
      change (ιk ⁻¹ᵁ Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)) ⊓
          (ιk ⁻¹ᵁ tkOpen4 k) = _
      rw [hpre_tk, inf_top_eq]
      exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one hP_grad hd
    have hle : (⊤ : (Spec (CommRingCat.of (TKChartRing k))).Opens) ≤ ιk ⁻¹ᵁ tkOpen4 k :=
      hpre_tk.ge
    have hR : ιk ⁻¹ᵁ (T_K.basicOpen (secToΓ sTK (tkOpen4 k)
          (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)))) =
        PrimeSpectrum.basicOpen (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P) := by
      have h1 := Scheme.basicOpen_appLE ιk ⊤ (tkOpen4 k) hle
        (secToΓ sTK (tkOpen4 k)
          (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)))
      rw [top_inf_eq, basicOpen_eq_of_affine'] at h1
      rw [← h1]
      congr 1
      exact (tkChartSecEquiv k).symm_apply_apply
        (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)
    rw [hL, hR]
    congr 1
    rw [eval₂_tkCoordAlg_eq_away_mk k P hP]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.val_mk, pow_one]
  have h1 := congrArg (ιk ''ᵁ ·) hpre_eq
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    hrange, inf_eq_right.mpr inf_le_right, inf_eq_right.mpr (T_K.basicOpen_le _)] at h1
  exact h1

private lemma isUnit_algebraMap_O0Ring_R1_tO0_pg : IsUnit (algebraMap O0Ring R1 tO0) := by
  obtain ⟨a, ha⟩ := sOpen_div_tParam
  have hs_eq : sOpen = a * tO0 := by
    apply o0_algebraMap_injective
    rw [map_mul, algebraMap_tO0, ha]
  have hu : IsUnit (algebraMap O0Ring R1 sOpen) :=
    IsLocalization.Away.algebraMap_isUnit (S := R1) sOpen
  rw [hs_eq, map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

private def o0AwayTToR1_pg : O0AwayT →ₐ[K] R1 where
  __ := IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1) isUnit_algebraMap_O0Ring_R1_tO0_pg
  commutes' c := by
    change IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1) isUnit_algebraMap_O0Ring_R1_tO0_pg
      (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c)) = algebraMap K R1 c
    rw [IsLocalization.Away.lift_eq]; rfl

private lemma o0AwayTToR1_pg_comp_oInf :
    o0AwayTToR1_pg.comp (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) =
      oInfToR1 := by
  have hrL : r1ToLGamma.comp o0AwayTToR1_pg.toRingHom = o0AwayTToLGamma := by
    apply IsLocalization.ringHom_ext (Submonoid.powers tO0)
    ext a
    change r1ToLGamma (IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1)
      isUnit_algebraMap_O0Ring_R1_tO0_pg (algebraMap O0Ring O0AwayT a)) =
      o0AwayTToLGamma (algebraMap O0Ring O0AwayT a)
    rw [IsLocalization.Away.lift_eq, r1ToLGamma_algebraMap, o0AwayTToLGamma_alg]
  ext b
  apply r1ToLGamma_injective
  rw [r1ToLGamma_oInfToR1]
  change r1ToLGamma (o0AwayTToR1_pg (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b))) = _
  have h1 : r1ToLGamma (o0AwayTToR1_pg (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b))) =
      o0AwayTToLGamma (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) :=
    congrArg (fun f : O0AwayT →+* LGamma => f _) hrL
  rw [h1]
  apply lGammaEquivInf.injective
  rw [lGammaEquivInf.apply_symm_apply, ← oInfAwayTToLGammaInf_overlapHom]
  have hinv : overlapHom (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) =
      algebraMap OInfRing OInfAwayT b := overlapEquiv.apply_symm_apply _
  rw [hinv, oInfAwayTToLGammaInf_alg]

private lemma curveU1Hom_eq_oInfToR1 :
    curveU1Hom = Spec.map (CommRingCat.ofHom oInfToR1.toRingHom) ≫ curveGlueData.ι true := by
  have hfact : algebraMap O0Ring R1 = o0AwayTToR1_pg.toRingHom.comp (algebraMap O0Ring O0AwayT) :=
    RingHom.ext fun a => by
      change algebraMap O0Ring R1 a =
        IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1)
          isUnit_algebraMap_O0Ring_R1_tO0_pg (algebraMap O0Ring O0AwayT a)
      exact (IsLocalization.Away.lift_eq tO0 isUnit_algebraMap_O0Ring_R1_tO0_pg a).symm
  calc curveU1Hom
      = Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) ≫ curveGlueData.ι false := rfl
    _ = Spec.map (CommRingCat.ofHom o0AwayTToR1_pg.toRingHom) ≫ overlapToC := by
        rw [hfact, overlapToC, ← Category.assoc, ← Spec.map_comp]; rfl
    _ = Spec.map (CommRingCat.ofHom oInfToR1.toRingHom) ≫ curveGlueData.ι true := by
        rw [overlapToC_eq_true, ← Category.assoc, ← Spec.map_comp]
        exact congrArg (· ≫ curveGlueData.ι true)
          (congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom o0AwayTToR1_pg_comp_oInf)))

private lemma curveU1_le_curveOpen_true : curveU1 ≤ curveOpen true := by
  rintro x ⟨z, rfl⟩
  change curveU1Hom z ∈ Set.range (curveGlueData.ι true)
  rw [curveU1Hom_eq_oInfToR1]
  exact ⟨Spec.map (CommRingCat.ofHom oInfToR1.toRingHom) z, rfl⟩

private lemma secRes_oInf_to_u1 (b : OInfRing) :
    secRes sC curveU1_le_curveOpen_true (oInfSecEquiv b) = r1CurveSecEquiv (oInfToR1 b) :=
  secRes_specOpenSecEquiv (curveGlueData.ι true) curveGlueData_ι_true_sC (curveOpen true) rfl
    curveU1Hom curveU1Hom_sC curveU1 rfl curveU1_le_curveOpen_true oInfToR1
    curveU1Hom_eq_oInfToR1.symm b

/-! ### 2.3: Affine Rectangles on `C ×_K T_K` and Global Lifts `openTildeG0`, `openTildeGInf`, `W_Z'_open` -/

/-- Affine rectangle `V₀ × D_+(x_k) ⊂ C ×_K T_K`. -/
def rect0 (k : Fin 4) : C_x_TK.Opens :=
  prodRect prodDataCxTK.π₁ prodDataCxTK.π₂ (curveOpen false) (tkOpen4 k)

/-- Affine rectangle `V_∞ × D_+(x_k) ⊂ C ×_K T_K`. -/
def rectInf (k : Fin 4) : C_x_TK.Opens :=
  prodRect prodDataCxTK.π₁ prodDataCxTK.π₂ (curveOpen true) (tkOpen4 k)

lemma isAffineOpen_rect0 (k : Fin 4) : IsAffineOpen (rect0 k) :=
  prodDataCxTK.rect_affine (isAffineOpen_curveOpen false) (isAffineOpen_tkOpen4 k)

lemma isAffineOpen_rectInf (k : Fin 4) : IsAffineOpen (rectInf k) :=
  prodDataCxTK.rect_affine (isAffineOpen_curveOpen true) (isAffineOpen_tkOpen4 k)

private def fromO0 (k : Fin 4) : O0Ring →ₐ[K] Sec sCxTK (rect0 k) :=
  (secPullback prodDataCxTK.h₁ (prodRect_le_fst _ _ _ _)).comp o0SecEquiv.toAlgHom

private def fromOInf (k : Fin 4) : OInfRing →ₐ[K] Sec sCxTK (rectInf k) :=
  (secPullback prodDataCxTK.h₁ (prodRect_le_fst _ _ _ _)).comp oInfSecEquiv.toAlgHom

private def fromTK0 (k : Fin 4) : TKChartRing k →ₐ[K] Sec sCxTK (rect0 k) :=
  (secPullback prodDataCxTK.h₂ (prodRect_le_snd _ _ _ _)).comp (tkChartSecEquiv k).toAlgHom

private def fromTKInf (k : Fin 4) : TKChartRing k →ₐ[K] Sec sCxTK (rectInf k) :=
  (secPullback prodDataCxTK.h₂ (prodRect_le_snd _ _ _ _)).comp (tkChartSecEquiv k).toAlgHom

private def coord0 (k j : Fin 4) : Sec sCxTK (rect0 k) := fromTK0 k (tkCoordAlg k j)

private def coordInf (k j : Fin 4) : Sec sCxTK (rectInf k) := fromTKInf k (tkCoordAlg k j)

private def dehom0 (k : Fin 4) : MvPolynomial (Fin 4) O0Ring →+* Sec sCxTK (rect0 k) :=
  MvPolynomial.eval₂Hom (fromO0 k).toRingHom (coord0 k)

private def dehomInf (k : Fin 4) : MvPolynomial (Fin 4) OInfRing →+* Sec sCxTK (rectInf k) :=
  MvPolynomial.eval₂Hom (fromOInf k).toRingHom (coordInf k)

/-- Basic affine open `D_+(dehom0 k (tildeG0 i)) ⊂ V₀ × D_+(x_k) ⊂ C ×_K T_K`. -/
def openTildeG0 (i : Fin n0) (k : Fin 4) : C_x_TK.Opens :=
  C_x_TK.basicOpen (secToΓ sCxTK (rect0 k) (dehom0 k (tildeG0 i)))

/-- Basic affine open `D_+(dehomInf k (tildeGInf j)) ⊂ V_∞ × D_+(x_k) ⊂ C ×_K T_K`. -/
def openTildeGInf (j : Fin nInf) (k : Fin 4) : C_x_TK.Opens :=
  C_x_TK.basicOpen (secToΓ sCxTK (rectInf k) (dehomInf k (tildeGInf j)))

lemma isAffineOpen_openTildeG0 (i : Fin n0) (k : Fin 4) : IsAffineOpen (openTildeG0 i k) :=
  (isAffineOpen_rect0 k).basicOpen _

lemma isAffineOpen_openTildeGInf (j : Fin nInf) (k : Fin 4) : IsAffineOpen (openTildeGInf j k) :=
  (isAffineOpen_rectInf k).basicOpen _

/-- Unintersected union of `W_{M'}`, `C × A₀`, and the `n0 + nInf` bad-locus lift opens. -/
def W_Z'_raw : C_x_TK.Opens :=
  (U1_x_TK_open.ι ''ᵁ WM'_open) ⊔ (prodDataCxTK.π₂ ⁻¹ᵁ A0_open) ⊔
    (⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2) ⊔
    (⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2)

/-- The extended open complement `W_{Z'} ⊆ Y' ⊂ C ×_K T_K` of the closure `Z'` of `M'` inside `Y'`. -/
def W_Z'_open : C_x_TK.Opens := W_Z'_raw ⊓ Y'_open

lemma W_Z'_open_le_Y'_open : W_Z'_open ≤ Y'_open := inf_le_right

lemma U1_x_TK_open_le_Y'_open : U1_x_TK_open ≤ Y'_open := le_sup_left

lemma A0_le_W_Z'_open : prodDataCxTK.π₂ ⁻¹ᵁ A0_open ≤ W_Z'_open :=
  le_inf (le_sup_right.trans (le_sup_left.trans le_sup_left))
    ((prodDataCxTK.π₂.preimage_mono (le_sup_left : A0_open ≤ U_FG_open)).trans le_sup_right)

/-! ### 2.4: Restriction Compatibility `U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open` -/

private lemma preimage_rect0_eq (k : Fin 4) : U1_x_TK_open.ι ⁻¹ᵁ rect0 k = rectOpen k := by
  apply Opens.ext; ext x
  rw [rectOpen_eq_preimage k]
  change (prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen false ∧
      prodDataCxTK.π₂ (U1_x_TK_open.ι x) ∈ tkOpen4 k) ↔
    prodDataU1xTK.π₂ x ∈ tkOpen4 k
  have hx1 : prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen false :=
    curveU1_le_curveOpen_false x.2
  simp only [hx1, true_and]
  rfl

private lemma preimage_rectInf_eq (k : Fin 4) : U1_x_TK_open.ι ⁻¹ᵁ rectInf k = rectOpen k := by
  apply Opens.ext; ext x
  rw [rectOpen_eq_preimage k]
  change (prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen true ∧
      prodDataCxTK.π₂ (U1_x_TK_open.ι x) ∈ tkOpen4 k) ↔
    prodDataU1xTK.π₂ x ∈ tkOpen4 k
  have hx1 : prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen true :=
    curveU1_le_curveOpen_true x.2
  simp only [hx1, true_and]
  rfl

private lemma secPullback_fromO0 (k : Fin 4) (a : O0Ring) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)
        (fromO0 k a) =
      fromR1 k (algebraMap O0Ring R1 a) := by
  have hle_fst : rect0 k ≤ prodDataCxTK.π₁ ⁻¹ᵁ curveOpen false := prodRect_le_fst _ _ _ _
  have hle_comp : rectOpen k ≤ (U1_x_TK_open.ι ≫ prodDataCxTK.π₁) ⁻¹ᵁ curveOpen false :=
    (le_of_eq (preimage_rect0_eq k).symm).trans (U1_x_TK_open.ι.preimage_mono hle_fst)
  have h1 : (prodDataCxTK.π₁.appLE (curveOpen false) (rect0 k) hle_fst ≫
      U1_x_TK_open.ι.appLE (rect0 k) (rectOpen k) (le_of_eq (preimage_rect0_eq k).symm)).hom
        (o0SecEquiv a) =
      ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen false) (rectOpen k) hle_comp).hom
        (o0SecEquiv a) :=
    congrArg (fun m => m.hom (o0SecEquiv a))
      (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₁ (curveOpen false) (rect0 k) (rectOpen k)
        hle_fst (le_of_eq (preimage_rect0_eq k).symm))
  have hmor : U1_x_TK_open.ι ≫ prodDataCxTK.π₁ = prodDataU1xTK.π₁ ≫ curveU1.ι :=
    (prodDataCxTK.restrictLeft_π₁_ι curveU1).symm
  have hle_u : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ curveOpen false :=
    top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_false)
  have hle_comp2 : rectOpen k ≤ (prodDataU1xTK.π₁ ≫ curveU1.ι) ⁻¹ᵁ curveOpen false := by
    rw [← hmor]; exact hle_comp
  have h2 : ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen false) (rectOpen k) hle_comp).hom
        (o0SecEquiv a) =
      ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen false) (rectOpen k) hle_comp2).hom
        (o0SecEquiv a) :=
    congrArg (fun m => m.hom (o0SecEquiv a)) (KunnethPullbackAux.appLE_eq_of_eq hmor _ _ hle_comp)
  have hle_r : rectOpen k ≤ prodDataU1xTK.π₁ ⁻¹ᵁ ⊤ := prodRect_le_fst _ _ _ _
  have h3 : ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen false) (rectOpen k) hle_comp2).hom
        (o0SecEquiv a) =
      (prodDataU1xTK.π₁.appLE ⊤ (rectOpen k) hle_r).hom
        ((curveU1.ι.appLE (curveOpen false) ⊤ hle_u).hom (o0SecEquiv a)) :=
    (congrArg (fun m => m.hom (o0SecEquiv a))
      (Scheme.Hom.appLE_comp_appLE prodDataU1xTK.π₁ curveU1.ι (curveOpen false) ⊤ (rectOpen k) hle_u hle_r)).symm
  have h4 : (curveU1.ι.appLE (curveOpen false) ⊤ hle_u).hom (o0SecEquiv a) =
      r1SecEquiv (algebraMap O0Ring R1 a) := by
    have hmap : curveU1.ι.appLE (curveOpen false) ⊤ hle_u =
        curveC.presheaf.map (homOfLE curveU1_le_curveOpen_false).op ≫
          curveU1.ι.appLE curveU1 ⊤ top_le_preimage_curveU1 :=
      (Scheme.Hom.map_appLE curveU1.ι top_le_preimage_curveU1 (homOfLE curveU1_le_curveOpen_false).op).symm
    rw [hmap]
    change secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1
        (secRes sC curveU1_le_curveOpen_false (o0SecEquiv a)) = _
    rw [secRes_o0_to_u1, r1SecEquiv_eq_pullback]
  exact h1.trans (h2.trans (h3.trans (congrArg _ h4)))

private lemma secPullback_fromOInf (k : Fin 4) (b : OInfRing) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)
        (fromOInf k b) =
      fromR1 k (oInfToR1 b) := by
  have hle_fst : rectInf k ≤ prodDataCxTK.π₁ ⁻¹ᵁ curveOpen true := prodRect_le_fst _ _ _ _
  have hle_comp : rectOpen k ≤ (U1_x_TK_open.ι ≫ prodDataCxTK.π₁) ⁻¹ᵁ curveOpen true :=
    (le_of_eq (preimage_rectInf_eq k).symm).trans (U1_x_TK_open.ι.preimage_mono hle_fst)
  have h1 : (prodDataCxTK.π₁.appLE (curveOpen true) (rectInf k) hle_fst ≫
      U1_x_TK_open.ι.appLE (rectInf k) (rectOpen k) (le_of_eq (preimage_rectInf_eq k).symm)).hom
        (oInfSecEquiv b) =
      ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen true) (rectOpen k) hle_comp).hom
        (oInfSecEquiv b) :=
    congrArg (fun m => m.hom (oInfSecEquiv b))
      (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₁ (curveOpen true) (rectInf k) (rectOpen k)
        hle_fst (le_of_eq (preimage_rectInf_eq k).symm))
  have hmor : U1_x_TK_open.ι ≫ prodDataCxTK.π₁ = prodDataU1xTK.π₁ ≫ curveU1.ι :=
    (prodDataCxTK.restrictLeft_π₁_ι curveU1).symm
  have hle_u : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ curveOpen true :=
    top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_true)
  have hle_comp2 : rectOpen k ≤ (prodDataU1xTK.π₁ ≫ curveU1.ι) ⁻¹ᵁ curveOpen true := by
    rw [← hmor]; exact hle_comp
  have h2 : ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen true) (rectOpen k) hle_comp).hom
        (oInfSecEquiv b) =
      ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen true) (rectOpen k) hle_comp2).hom
        (oInfSecEquiv b) :=
    congrArg (fun m => m.hom (oInfSecEquiv b)) (KunnethPullbackAux.appLE_eq_of_eq hmor _ _ hle_comp)
  have hle_r : rectOpen k ≤ prodDataU1xTK.π₁ ⁻¹ᵁ ⊤ := prodRect_le_fst _ _ _ _
  have h3 : ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen true) (rectOpen k) hle_comp2).hom
        (oInfSecEquiv b) =
      (prodDataU1xTK.π₁.appLE ⊤ (rectOpen k) hle_r).hom
        ((curveU1.ι.appLE (curveOpen true) ⊤ hle_u).hom (oInfSecEquiv b)) :=
    (congrArg (fun m => m.hom (oInfSecEquiv b))
      (Scheme.Hom.appLE_comp_appLE prodDataU1xTK.π₁ curveU1.ι (curveOpen true) ⊤ (rectOpen k) hle_u hle_r)).symm
  have h4 : (curveU1.ι.appLE (curveOpen true) ⊤ hle_u).hom (oInfSecEquiv b) =
      r1SecEquiv (oInfToR1 b) := by
    have hmap : curveU1.ι.appLE (curveOpen true) ⊤ hle_u =
        curveC.presheaf.map (homOfLE curveU1_le_curveOpen_true).op ≫
          curveU1.ι.appLE curveU1 ⊤ top_le_preimage_curveU1 :=
      (Scheme.Hom.map_appLE curveU1.ι top_le_preimage_curveU1 (homOfLE curveU1_le_curveOpen_true).op).symm
    rw [hmap]
    change secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1
        (secRes sC curveU1_le_curveOpen_true (oInfSecEquiv b)) = _
    rw [secRes_oInf_to_u1, r1SecEquiv_eq_pullback]
  exact h1.trans (h2.trans (h3.trans (congrArg _ h4)))

private lemma secPullback_fromTK0 (k : Fin 4) (z : TKChartRing k) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)
        (fromTK0 k z) =
      fromTK k z := by
  have hle_snd : rect0 k ≤ prodDataCxTK.π₂ ⁻¹ᵁ tkOpen4 k := prodRect_le_snd _ _ _ _
  exact congrArg (fun m => m.hom (tkChartSecEquiv k z))
    (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₂ (tkOpen4 k) (rect0 k) (rectOpen k)
      hle_snd (le_of_eq (preimage_rect0_eq k).symm))

private lemma secPullback_fromTKInf (k : Fin 4) (z : TKChartRing k) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)
        (fromTKInf k z) =
      fromTK k z := by
  have hle_snd : rectInf k ≤ prodDataCxTK.π₂ ⁻¹ᵁ tkOpen4 k := prodRect_le_snd _ _ _ _
  exact congrArg (fun m => m.hom (tkChartSecEquiv k z))
    (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₂ (tkOpen4 k) (rectInf k) (rectOpen k)
      hle_snd (le_of_eq (preimage_rectInf_eq k).symm))

private lemma secPullback_dehom0 (k : Fin 4) (P : MvPolynomial (Fin 4) O0Ring) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)
        (dehom0 k P) =
      dehom k (MvPolynomial.map (algebraMap O0Ring R1) P) := by
  rw [dehom0, dehom, MvPolynomial.eval₂Hom_map_hom]
  change (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)).toRingHom
      (MvPolynomial.eval₂ (fromO0 k).toRingHom (coord0 k) P) = _
  rw [MvPolynomial.hom_eval₂]
  have hf : (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)).toRingHom.comp
        (fromO0 k).toRingHom =
      (fromR1 k).toRingHom.comp (algebraMap O0Ring R1) :=
    RingHom.ext fun a => secPullback_fromO0 k a
  have hg : (fun j => (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)).toRingHom
        (coord0 k j)) = coordRect k :=
    funext fun j => secPullback_fromTK0 k (tkCoordAlg k j)
  rw [hf, hg]
  rfl

private lemma secPullback_dehomInf (k : Fin 4) (P : MvPolynomial (Fin 4) OInfRing) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)
        (dehomInf k P) =
      dehom k (MvPolynomial.map oInfToR1.toRingHom P) := by
  rw [dehomInf, dehom, MvPolynomial.eval₂Hom_map_hom]
  change (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)).toRingHom
      (MvPolynomial.eval₂ (fromOInf k).toRingHom (coordInf k) P) = _
  rw [MvPolynomial.hom_eval₂]
  have hf : (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)).toRingHom.comp
        (fromOInf k).toRingHom =
      (fromR1 k).toRingHom.comp oInfToR1.toRingHom :=
    RingHom.ext fun b => secPullback_fromOInf k b
  have hg : (fun j => (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)).toRingHom
        (coordInf k j)) = coordRect k :=
    funext fun j => secPullback_fromTKInf k (tkCoordAlg k j)
  rw [hf, hg]
  rfl

/-- Pulling `W_Z'_open` back to `U₁ ×_K T_K` recovers `WM'_open` identically! -/
theorem W_Z'_open_inf_U1 : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open := by
  apply le_antisymm
  · -- `≤`: check each of the 4 pieces of `W_Z'_raw` pulls back into `WM'_open`.
    have hle_raw : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open ≤ U1_x_TK_open.ι ⁻¹ᵁ W_Z'_raw :=
      U1_x_TK_open.ι.preimage_mono inf_le_left
    refine hle_raw.trans ?_
    change (U1_x_TK_open.ι ⁻¹ᵁ (U1_x_TK_open.ι ''ᵁ WM'_open)) ⊔
        (U1_x_TK_open.ι ⁻¹ᵁ (prodDataCxTK.π₂ ⁻¹ᵁ A0_open)) ⊔
        (U1_x_TK_open.ι ⁻¹ᵁ (⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2)) ⊔
        (U1_x_TK_open.ι ⁻¹ᵁ (⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2)) ≤ WM'_open
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · rw [U1_x_TK_open.ι.preimage_image_eq]
    · -- Piece 2: `U1_x_TK_open.ι ⁻¹ᵁ (π₂ ⁻¹ᵁ A0_open) ≤ WM'_open` via `F_Z_mem_ideal_R1`!
      intro x hx
      have hx_cov : x ∈ ⨆ k : Fin 4, rectOpen k := by rw [iSup_rectOpen_eq_top]; trivial
      obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp hx_cov
      have hA0_le_FZ : A0_open ≤ Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) F_Z) := by
        rw [A0_open, A_0, map_mul, Proj.basicOpen_mul]
        exact inf_le_right
      have hx_tk : prodDataU1xTK.π₂ x ∈
          Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) F_Z) ⊓ tkOpen4 k :=
        ⟨hA0_le_FZ hx, by rw [rectOpen_eq_preimage k] at hxk; exact hxk⟩
      rw [basicOpen_ofBase_inf_tkOpen4 F_Z_deg_pos k F_Z F_Z_isHomogeneous] at hx_tk
      have hx_bas : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
          (fromTK k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) F_Z))) := by
        have happ := Scheme.basicOpen_appLE prodDataU1xTK.π₂ (rectOpen k) (tkOpen4 k)
          (prodRect_le_snd _ _ _ _)
          (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) F_Z)))
        change x ∈ U1_x_TK.basicOpen (prodDataU1xTK.π₂.appLE (tkOpen4 k) (rectOpen k) (prodRect_le_snd _ _ _ _)
          (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) F_Z))))
        rw [happ]
        exact ⟨hxk, hx_tk⟩
      rw [← dehom_map_K k F_Z] at hx_bas
      obtain ⟨A, B, _, _, hAB⟩ := F_Z_mem_ideal_R1
      have hmem : MvPolynomial.map (algebraMap K R1) F_Z ∈
          Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1)) :=
        Ideal.mem_span_pair.mpr ⟨A, B, hAB.symm⟩
      exact basicOpen_dehom_le_WM'_of_mem_ideal k _ hmem hx_bas
    · -- Piece 3: `openTildeG0 i k` pulls back to `basicOpen (dehom k (map _ (tildeG0 i))) ≤ WM'_open`!
      intro x hx
      obtain ⟨⟨i, k⟩, hxik⟩ := Opens.mem_iSup.mp hx
      have hxk : x ∈ rectOpen k := by
        rw [← preimage_rect0_eq k]
        exact C_x_TK.basicOpen_le _ hxik
      have hbas : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
            (dehom k (MvPolynomial.map (algebraMap O0Ring R1) (tildeG0 i)))) =
          rectOpen k ⊓ U1_x_TK_open.ι ⁻¹ᵁ openTildeG0 i k := by
        rw [← secPullback_dehom0 k (tildeG0 i)]
        exact Scheme.basicOpen_appLE U1_x_TK_open.ι (rectOpen k) (rect0 k)
          (le_of_eq (preimage_rect0_eq k).symm) _
      have hx_bas : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
          (dehom k (MvPolynomial.map (algebraMap O0Ring R1) (tildeG0 i)))) := by
        rw [hbas]; exact ⟨hxk, hxik⟩
      exact basicOpen_dehom_le_WM'_of_mem_ideal k _ (tildeG0_mem_ideal_R1 i) hx_bas
    · -- Piece 4: `openTildeGInf j k` pulls back to `basicOpen (dehom k (map oInfToR1 (tildeGInf j))) ≤ WM'_open`!
      intro x hx
      obtain ⟨⟨j, k⟩, hxjk⟩ := Opens.mem_iSup.mp hx
      have hxk : x ∈ rectOpen k := by
        rw [← preimage_rectInf_eq k]
        exact C_x_TK.basicOpen_le _ hxjk
      have hbas : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
            (dehom k (MvPolynomial.map oInfToR1.toRingHom (tildeGInf j)))) =
          rectOpen k ⊓ U1_x_TK_open.ι ⁻¹ᵁ openTildeGInf j k := by
        rw [← secPullback_dehomInf k (tildeGInf j)]
        exact Scheme.basicOpen_appLE U1_x_TK_open.ι (rectOpen k) (rectInf k)
          (le_of_eq (preimage_rectInf_eq k).symm) _
      have hx_bas : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
          (dehom k (MvPolynomial.map oInfToR1.toRingHom (tildeGInf j)))) := by
        rw [hbas]; exact ⟨hxk, hxjk⟩
      exact basicOpen_dehom_le_WM'_of_mem_ideal k _ (tildeGInf_mem_ideal_R1 j) hx_bas
  · -- `≥`: `U1_x_TK_open.ι ''ᵁ WM'_open ≤ W_Z'_raw` and `≤ U1_x_TK_open ≤ Y'_open`.
    intro x hx
    exact ⟨Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)), Or.inl x.2⟩

/-! ### 2.5: Covering Compatibility `W_Z'_open ⊔ U1_x_TK_open = Y'_open` -/

private lemma mem_W_Z'_of_curveOpen_false {x : C_x_TK} (hxY : x ∈ Y'_open)
    (hxU1 : prodDataCxTK.π₁ x ∉ curveU1) (hx0 : prodDataCxTK.π₁ x ∈ curveOpen false)
    (k : Fin 4) (hxk : prodDataCxTK.π₂ x ∈ tkOpen4 k) (hxG : prodDataCxTK.π₂ x ∈ G_open) :
    x ∈ W_Z'_open := by
  have hx_rect0 : x ∈ rect0 k := ⟨hx0, hxk⟩
  obtain ⟨p, hp_eq⟩ : ∃ p : PrimeSpectrum O0Ring, curveGlueData.ι false p = prodDataCxTK.π₁ x := hx0
  have hsOpen : sOpen ∈ p.asIdeal := by
    by_contra hnot
    have hp_bas : p ∈ PrimeSpectrum.basicOpen sOpen := hnot
    rw [← SetLike.mem_coe, ← PrimeSpectrum.localization_away_comap_range R1 sOpen] at hp_bas
    obtain ⟨q, hq⟩ := hp_bas
    apply hxU1
    refine ⟨q, ?_⟩
    change curveGlueData.ι false (Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) q) = prodDataCxTK.π₁ x
    rw [← hp_eq]
    exact congrArg (curveGlueData.ι false) hq
  let κx := IsLocalRing.ResidueField (C_x_TK.presheaf.stalk x)
  let ev : Sec sCxTK (rect0 k) →+* κx :=
    (IsLocalRing.residue _).comp (C_x_TK.presheaf.germ (rect0 k) x hx_rect0).hom
  have hev_iff : ∀ f : Sec sCxTK (rect0 k),
      x ∈ C_x_TK.basicOpen (secToΓ sCxTK (rect0 k) f) ↔ ev f ≠ 0 := fun f =>
    (Scheme.mem_basicOpen _ _ _ hx_rect0).trans (IsLocalRing.residue_ne_zero_iff_isUnit _).symm
  let φO0 : O0Ring →+* κx := ev.comp (fromO0 k).toRingHom
  have hφO0_iff : ∀ a : O0Ring, φO0 a ≠ 0 ↔ a ∉ p.asIdeal := fun a => by
    change ev (fromO0 k a) ≠ 0 ↔ a ∉ p.asIdeal
    rw [← hev_iff (fromO0 k a)]
    have h1 : C_x_TK.basicOpen (secToΓ sCxTK (rect0 k) (fromO0 k a)) =
        rect0 k ⊓ prodDataCxTK.π₁ ⁻¹ᵁ curveC.basicOpen (secToΓ sC (curveOpen false) (o0SecEquiv a)) :=
      Scheme.basicOpen_appLE prodDataCxTK.π₁ (rect0 k) (curveOpen false) (prodRect_le_fst _ _ _ _) _
    rw [h1]
    change (x ∈ rect0 k ∧ prodDataCxTK.π₁ x ∈ curveC.basicOpen (secToΓ sC (curveOpen false) (o0SecEquiv a))) ↔ _
    rw [and_iff_right hx_rect0, ← hp_eq]
    have hle0 : (⊤ : (Spec (CommRingCat.of O0Ring)).Opens) ≤ (curveGlueData.ι false) ⁻¹ᵁ curveOpen false :=
      (curveGlueData.ι false).preimage_opensRange.ge
    have h2 := Scheme.basicOpen_appLE (curveGlueData.ι false) ⊤ (curveOpen false) hle0
      (secToΓ sC (curveOpen false) (o0SecEquiv a))
    rw [top_inf_eq] at h2
    change (Spec (CommRingCat.of O0Ring)).basicOpen
        ((curveGlueData.ι false).appLE (curveOpen false) ⊤ hle0 (secToΓ sC (curveOpen false) (o0SecEquiv a))) = _ at h2
    rw [basicOpen_eq_of_affine'] at h2
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of O0Ring)).hom
        ((curveGlueData.ι false).appLE (curveOpen false) ⊤ hle0 (secToΓ sC (curveOpen false) (o0SecEquiv a))) = a :=
      o0SecEquiv.symm_apply_apply a
    rw [hinv] at h2
    change p ∈ (curveGlueData.ι false) ⁻¹ᵁ curveC.basicOpen _ ↔ _
    rw [← h2]
    exact Iff.rfl
  have hker : ∀ a ∈ p.asIdeal, φO0 a = 0 := fun a ha =>
    by_contra fun hne => (hφO0_iff a).mp hne ha
  let ψ : O0Ring ⧸ p.asIdeal →+* κx := Ideal.Quotient.lift p.asIdeal φO0 hker
  have hψ_K : ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal)) =
      ev.comp ((fromTK0 k).toRingHom.comp (algebraMap K (TKChartRing k))) := by
    ext c
    change ev (fromO0 k (algebraMap K O0Ring c)) = ev (fromTK0 k (algebraMap K (TKChartRing k) c))
    rw [(fromO0 k).commutes c, (fromTK0 k).commutes c]
  obtain ⟨i, s, R, hs_not, hmod⟩ := exists_tildeG0_at_prime p hsOpen
  have heval := congrArg (MvPolynomial.eval₂Hom ψ (fun j => ev (coord0 k j))) hmod
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_map_hom] at heval
  have hLHS1 : MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk p.asIdeal)) (fun j => ev (coord0 k j)) (tildeG0 i) =
      ev (dehom0 k (tildeG0 i)) := by
    change MvPolynomial.eval₂ (ev.comp (fromO0 k).toRingHom) (fun j => ev (coord0 k j)) (tildeG0 i) = _
    exact (MvPolynomial.hom_eval₂ (tildeG0 i) (fromO0 k).toRingHom ev (coord0 k)).symm
  have hRHS_G : MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) G =
      ev (fromTK0 k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) := by
    rw [hψ_K]
    change MvPolynomial.eval₂ ((ev.comp (fromTK0 k).toRingHom).comp (algebraMap K (TKChartRing k)))
        (fun j => (ev.comp (fromTK0 k).toRingHom) (tkCoordAlg k j)) G = _
    exact (MvPolynomial.hom_eval₂ G (algebraMap K (TKChartRing k)) (ev.comp (fromTK0 k).toRingHom) (tkCoordAlg k)).symm
  have hG_ne : ev (fromTK0 k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) ≠ 0 := by
    rw [← hev_iff]
    have happ := Scheme.basicOpen_appLE prodDataCxTK.π₂ (rect0 k) (tkOpen4 k)
      (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)))
    change x ∈ C_x_TK.basicOpen (prodDataCxTK.π₂.appLE (tkOpen4 k) (rect0 k) (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G))))
    rw [happ]
    refine ⟨hx_rect0, ?_⟩
    change prodDataCxTK.π₂ x ∈ T_K.basicOpen _
    rw [← basicOpen_ofBase_inf_tkOpen4 G_deg_pos k G G_isHomogeneous]
    exact ⟨hxG, hxk⟩
  have hs_ne : ψ (Ideal.Quotient.mk p.asIdeal s) ≠ 0 := (hφO0_iff s).mpr hs_not
  have hprod_ne : ev (dehom0 k (tildeG0 i)) *
      MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) R ≠ 0 := by
    change MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk p.asIdeal)) (fun j => ev (coord0 k j)) (tildeG0 i) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) R =
      ψ (Ideal.Quotient.mk p.asIdeal s) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) G at heval
    rw [hLHS1, hRHS_G] at heval
    rw [heval]
    exact mul_ne_zero hs_ne hG_ne
  have hti_ne : ev (dehom0 k (tildeG0 i)) ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hx_open : x ∈ openTildeG0 i k := (hev_iff (dehom0 k (tildeG0 i))).mpr hti_ne
  exact ⟨Or.inl (Or.inr (Opens.mem_iSup.mpr ⟨(i, k), hx_open⟩)), hxY⟩

private lemma mem_W_Z'_of_curveOpen_true {x : C_x_TK} (hxY : x ∈ Y'_open)
    (hxnot0 : prodDataCxTK.π₁ x ∉ curveOpen false) (hxInf : prodDataCxTK.π₁ x ∈ curveOpen true)
    (k : Fin 4) (hxk : prodDataCxTK.π₂ x ∈ tkOpen4 k) (hxG : prodDataCxTK.π₂ x ∈ G_open) :
    x ∈ W_Z'_open := by
  have hx_rectInf : x ∈ rectInf k := ⟨hxInf, hxk⟩
  obtain ⟨q, hq_eq⟩ : ∃ q : PrimeSpectrum OInfRing, curveGlueData.ι true q = prodDataCxTK.π₁ x := hxInf
  have htOInf : tOInf ∈ q.asIdeal := by
    by_contra hnot
    have hq_bas : q ∈ PrimeSpectrum.basicOpen tOInf := hnot
    rw [← SetLike.mem_coe, ← PrimeSpectrum.localization_away_comap_range OInfAwayT tOInf] at hq_bas
    obtain ⟨z', hz'⟩ := hq_bas
    let z'' : Spec (CommRingCat.of OInfAwayT) := z'
    let z : Spec (CommRingCat.of O0AwayT) := Spec.map (CommRingCat.ofHom overlapAlgEquiv.toRingHom) z''
    have hz_eq : overlapToC z = prodDataCxTK.π₁ x := by
      rw [overlapToC_eq_true]
      have hmor : Spec.map (CommRingCat.ofHom overlapAlgEquiv.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (overlapAlgEquiv.symm.toAlgHom.comp
              (IsScalarTower.toAlgHom K OInfRing OInfAwayT)).toRingHom) =
          Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) := by
        rw [← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext b
        exact overlapAlgEquiv.apply_symm_apply _
      have hpt : (Spec.map (CommRingCat.ofHom (overlapAlgEquiv.symm.toAlgHom.comp
            (IsScalarTower.toAlgHom K OInfRing OInfAwayT)).toRingHom) ≫ curveGlueData.ι true) z =
          (Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) ≫ curveGlueData.ι true) z'' := by
        dsimp only [z]
        rw [← Scheme.Hom.comp_apply, ← Category.assoc, hmor]
      rw [hpt]
      change curveGlueData.ι true (PrimeSpectrum.comap (algebraMap OInfRing OInfAwayT) z') = prodDataCxTK.π₁ x
      rw [hz', hq_eq]
    have hmem_ov : prodDataCxTK.π₁ x ∈ overlapToC.opensRange := ⟨z, hz_eq⟩
    rw [overlapToC_opensRange] at hmem_ov
    exact hxnot0 hmem_ov.1
  let κx := IsLocalRing.ResidueField (C_x_TK.presheaf.stalk x)
  let ev : Sec sCxTK (rectInf k) →+* κx :=
    (IsLocalRing.residue _).comp (C_x_TK.presheaf.germ (rectInf k) x hx_rectInf).hom
  have hev_iff : ∀ f : Sec sCxTK (rectInf k),
      x ∈ C_x_TK.basicOpen (secToΓ sCxTK (rectInf k) f) ↔ ev f ≠ 0 := fun f =>
    (Scheme.mem_basicOpen _ _ _ hx_rectInf).trans (IsLocalRing.residue_ne_zero_iff_isUnit _).symm
  let φOInf : OInfRing →+* κx := ev.comp (fromOInf k).toRingHom
  have hφOInf_iff : ∀ b : OInfRing, φOInf b ≠ 0 ↔ b ∉ q.asIdeal := fun b => by
    change ev (fromOInf k b) ≠ 0 ↔ b ∉ q.asIdeal
    rw [← hev_iff (fromOInf k b)]
    have h1 : C_x_TK.basicOpen (secToΓ sCxTK (rectInf k) (fromOInf k b)) =
        rectInf k ⊓ prodDataCxTK.π₁ ⁻¹ᵁ curveC.basicOpen (secToΓ sC (curveOpen true) (oInfSecEquiv b)) :=
      Scheme.basicOpen_appLE prodDataCxTK.π₁ (rectInf k) (curveOpen true) (prodRect_le_fst _ _ _ _) _
    rw [h1]
    change (x ∈ rectInf k ∧ prodDataCxTK.π₁ x ∈ curveC.basicOpen (secToΓ sC (curveOpen true) (oInfSecEquiv b))) ↔ _
    rw [and_iff_right hx_rectInf, ← hq_eq]
    have hleInf : (⊤ : (Spec (CommRingCat.of OInfRing)).Opens) ≤ (curveGlueData.ι true) ⁻¹ᵁ curveOpen true :=
      (curveGlueData.ι true).preimage_opensRange.ge
    have h2 := Scheme.basicOpen_appLE (curveGlueData.ι true) ⊤ (curveOpen true) hleInf
      (secToΓ sC (curveOpen true) (oInfSecEquiv b))
    rw [top_inf_eq] at h2
    change (Spec (CommRingCat.of OInfRing)).basicOpen
        ((curveGlueData.ι true).appLE (curveOpen true) ⊤ hleInf (secToΓ sC (curveOpen true) (oInfSecEquiv b))) = _ at h2
    rw [basicOpen_eq_of_affine'] at h2
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of OInfRing)).hom
        ((curveGlueData.ι true).appLE (curveOpen true) ⊤ hleInf (secToΓ sC (curveOpen true) (oInfSecEquiv b))) = b :=
      oInfSecEquiv.symm_apply_apply b
    rw [hinv] at h2
    change q ∈ (curveGlueData.ι true) ⁻¹ᵁ curveC.basicOpen _ ↔ _
    rw [← h2]
    exact Iff.rfl
  have hker : ∀ b ∈ q.asIdeal, φOInf b = 0 := fun b hb =>
    by_contra fun hne => (hφOInf_iff b).mp hne hb
  let ψ : OInfRing ⧸ q.asIdeal →+* κx := Ideal.Quotient.lift q.asIdeal φOInf hker
  have hψ_K : ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal)) =
      ev.comp ((fromTKInf k).toRingHom.comp (algebraMap K (TKChartRing k))) := by
    ext c
    change ev (fromOInf k (algebraMap K OInfRing c)) = ev (fromTKInf k (algebraMap K (TKChartRing k) c))
    rw [(fromOInf k).commutes c, (fromTKInf k).commutes c]
  obtain ⟨j, s, R, hs_not, hmod⟩ := exists_tildeGInf_at_prime q htOInf
  have heval := congrArg (MvPolynomial.eval₂Hom ψ (fun m => ev (coordInf k m))) hmod
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_map_hom] at heval
  have hLHS1 : MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk q.asIdeal)) (fun m => ev (coordInf k m)) (tildeGInf j) =
      ev (dehomInf k (tildeGInf j)) := by
    change MvPolynomial.eval₂ (ev.comp (fromOInf k).toRingHom) (fun m => ev (coordInf k m)) (tildeGInf j) = _
    exact (MvPolynomial.hom_eval₂ (tildeGInf j) (fromOInf k).toRingHom ev (coordInf k)).symm
  have hRHS_G : MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) G =
      ev (fromTKInf k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) := by
    rw [hψ_K]
    change MvPolynomial.eval₂ ((ev.comp (fromTKInf k).toRingHom).comp (algebraMap K (TKChartRing k)))
        (fun m => (ev.comp (fromTKInf k).toRingHom) (tkCoordAlg k m)) G = _
    exact (MvPolynomial.hom_eval₂ G (algebraMap K (TKChartRing k)) (ev.comp (fromTKInf k).toRingHom) (tkCoordAlg k)).symm
  have hG_ne : ev (fromTKInf k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) ≠ 0 := by
    rw [← hev_iff]
    have happ := Scheme.basicOpen_appLE prodDataCxTK.π₂ (rectInf k) (tkOpen4 k)
      (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)))
    change x ∈ C_x_TK.basicOpen (prodDataCxTK.π₂.appLE (tkOpen4 k) (rectInf k) (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G))))
    rw [happ]
    refine ⟨hx_rectInf, ?_⟩
    change prodDataCxTK.π₂ x ∈ T_K.basicOpen _
    rw [← basicOpen_ofBase_inf_tkOpen4 G_deg_pos k G G_isHomogeneous]
    exact ⟨hxG, hxk⟩
  have hs_ne : ψ (Ideal.Quotient.mk q.asIdeal s) ≠ 0 := (hφOInf_iff s).mpr hs_not
  have hprod_ne : ev (dehomInf k (tildeGInf j)) *
      MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) R ≠ 0 := by
    change MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk q.asIdeal)) (fun m => ev (coordInf k m)) (tildeGInf j) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) R =
      ψ (Ideal.Quotient.mk q.asIdeal s) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) G at heval
    rw [hLHS1, hRHS_G] at heval
    rw [heval]
    exact mul_ne_zero hs_ne hG_ne
  have htj_ne : ev (dehomInf k (tildeGInf j)) ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hx_open : x ∈ openTildeGInf j k := (hev_iff (dehomInf k (tildeGInf j))).mpr htj_ne
  exact ⟨Or.inr (Opens.mem_iSup.mpr ⟨(j, k), hx_open⟩), hxY⟩

/-- `W_Z'_open` and `U₁ ×_K T_K` jointly cover all of `Y'_open`! -/
theorem W_Z'_open_sup_U1 : W_Z'_open ⊔ U1_x_TK_open = Y'_open := by
  apply le_antisymm
  · exact sup_le W_Z'_open_le_Y'_open U1_x_TK_open_le_Y'_open
  · intro x hxY
    by_cases hxU1 : x ∈ U1_x_TK_open
    · exact Or.inr hxU1
    · left
      have hxUFG : prodDataCxTK.π₂ x ∈ U_FG_open := hxY.resolve_left hxU1
      rcases hxUFG with hxA0 | hxG
      · exact A0_le_W_Z'_open hxA0
      · have htk_cov : prodDataCxTK.π₂ x ∈ ⨆ k : Fin 4, tkOpen4 k := by
          rw [iSup_tkOpen4_eq_top]; trivial
        obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp htk_cov
        by_cases hx0 : prodDataCxTK.π₁ x ∈ curveOpen false
        · exact mem_W_Z'_of_curveOpen_false hxY hxU1 hx0 k hxk hxG
        · have hc_cov : prodDataCxTK.π₁ x ∈ ⨆ b : Bool, curveOpen b := by
            rw [iSup_curveOpen_eq_top]; trivial
          obtain ⟨b, hxb⟩ := Opens.mem_iSup.mp hc_cov
          cases b
          · exact (hx0 hxb).elim
          · exact mem_W_Z'_of_curveOpen_true hxY hx0 hxb k hxk hxG

/-! ### 2.6: Finite Affine Cover Witnesses -/

theorem hA0_cov : Nonempty (FinAffineCover A0_open.toScheme) :=
  ⟨FinAffineCover.ofIsAffineOpen isAffineOpen_A_0⟩

theorem hG_cov : Nonempty (FinAffineCover G_open.toScheme) :=
  ⟨FinAffineCover.ofIsAffineOpen isAffineOpen_G_open⟩

theorem hU_FG_cov : Nonempty (FinAffineCover U_FG_open.toScheme) :=
  ⟨(FinAffineCover.ofIsAffineOpen isAffineOpen_A_0).sumOpens
    (FinAffineCover.ofIsAffineOpen isAffineOpen_G_open)⟩

theorem hCxTK_cov : Nonempty (FinAffineCover C_x_TK) :=
  ⟨prodDataCxTK.cover curveCover2 tkCover4⟩

theorem hY'_cov : Nonempty (FinAffineCover Y'_open.toScheme) :=
  prodComplementOpen_nonempty_cover prodDataCxTK curveU1 U_FG_open
    ⟨curveCover2⟩ ⟨tkCover4⟩ ⟨curveU1Cover1⟩ hU_FG_cov

theorem hCxA0_cov : Nonempty (FinAffineCover (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).toScheme) :=
  ⟨(prodDataCxTK.restrictRight A0_open).cover curveCover2 (FinAffineCover.ofIsAffineOpen isAffineOpen_A_0)⟩

private def covWM'_ambient : FinAffineCover (U1_x_TK_open.ι ''ᵁ WM'_open).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun a : Fin covWM'.m => U1_x_TK_open.ι ''ᵁ (WM'_open.ι ''ᵁ covWM'.open_ a))
    (fun a x hx => by
      rcases hx with ⟨y, ⟨z, _, rfl⟩, rfl⟩
      exact ⟨WM'_open.ι z, z.2, rfl⟩)
    (fun a =>
      U1_x_TK_open.ι.isAffineOpen_iff_of_isOpenImmersion.mpr
        (WM'_open.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (covWM'.isAffine a)))
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ a : Fin covWM'.m, U1_x_TK_open.ι ''ᵁ (WM'_open.ι ''ᵁ covWM'.open_ a) ↔
        x ∈ U1_x_TK_open.ι ''ᵁ WM'_open
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨a, y, ⟨z, _, rfl⟩, rfl⟩
        exact ⟨WM'_open.ι z, z.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hmem : (⟨y, hy⟩ : WM') ∈ ⨆ a : Fin covWM'.m, covWM'.open_ a := by
          rw [covWM'.covers]; trivial
        obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hmem
        exact ⟨a, y, ⟨⟨y, hy⟩, ha, rfl⟩, rfl⟩)

private def covTildeG0 :
    FinAffineCover (⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun a : Fin (n0 * 4) => openTildeG0 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
    (fun a => le_iSup_of_le (finProdFinEquiv.symm a) (le_refl _))
    (fun a => isAffineOpen_openTildeG0 _ _)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ a : Fin (n0 * 4), openTildeG0 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 ↔
        x ∈ ⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨finProdFinEquiv.symm a, ha⟩
      · rintro ⟨ik, hik⟩
        refine ⟨finProdFinEquiv ik, ?_⟩
        simpa only [Equiv.symm_apply_apply] using hik)

private def covTildeGInf :
    FinAffineCover (⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun a : Fin (nInf * 4) => openTildeGInf (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
    (fun a => le_iSup_of_le (finProdFinEquiv.symm a) (le_refl _))
    (fun a => isAffineOpen_openTildeGInf _ _)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ a : Fin (nInf * 4), openTildeGInf (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 ↔
        x ∈ ⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨finProdFinEquiv.symm a, ha⟩
      · rintro ⟨jk, hjk⟩
        refine ⟨finProdFinEquiv jk, ?_⟩
        simpa only [Equiv.symm_apply_apply] using hjk)

theorem hWZ'_cov : Nonempty (FinAffineCover W_Z'_open.toScheme) :=
  let covRaw : FinAffineCover W_Z'_raw.toScheme :=
    ((covWM'_ambient.sumOpens (Classical.choice hCxA0_cov)).sumOpens covTildeG0).sumOpens covTildeGInf
  ⟨covRaw.interOpens (Classical.choice hY'_cov)⟩

theorem hU1xTK_cov : Nonempty (FinAffineCover U1_x_TK) := ⟨cov20⟩

theorem hWM'_cov : Nonempty (FinAffineCover WM') := ⟨covWM'⟩

end OpenGeometry

/-! ## Section 3: Parameterized Global Extension & Bi-Eigenprojection -/

section GlobalExtension

/-! ### 3.1: Naturality of `H_dR_support_to_H_dR` under Iso and Excision -/

private abbrev coverPullbackIso {A B : Scheme.{0}} (e : A ≅ B) (CovB : FinAffineCover B) :
    FinAffineCover A where
  m := CovB.m
  open_ i := e.hom ⁻¹ᵁ CovB.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hrange : e.hom.opensRange = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ Set.range e.hom ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨e.inv x, by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩⟩
    rw [hrange, top_inf_eq]
    exact CovB.isAffine i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ CovB.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : e.hom x ∈ ⨆ i, CovB.open_ i := by rw [CovB.covers]; trivial
    rw [Opens.mem_iSup] at hx; exact hx

private lemma H_dR_pullback_congr {K' : Type} [CommRing K'] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')} {sY : Y ⟶ Spec (CommRingCat.of K')} {f g : X ⟶ Y}
    (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  subst hfg; rfl

private lemma H_dR_pullback_iso_injective {K' : Type} [CommRing K'] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')} {sY : Y ⟶ Spec (CommRingCat.of K')}
    (e : X ≅ Y) (he : e.hom ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    Function.Injective (H_dR_pullback he hX hY n) := by
  have hinv : e.inv ≫ sX = sY := by rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  refine Function.LeftInverse.injective (g := H_dR_pullback hinv hY hX n) fun x => ?_
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  rw [H_dR_pullback_congr e.inv_hom_id _ (Category.id_comp sY) hY hY n, H_dR_pullback_id]
  rfl

private lemma H_dR_support_to_H_dR_iso {K' : Type} [CommRing K'] {X₁ X₂ U₁ U₂ : Scheme.{0}}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K')} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K')}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    (z : H_dR_support hj₂ hX₂ hU₂ n) :
    H_dR_support_to_H_dR hj₁ hX₁ hU₁ n
        (H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z) =
      H_dR_pullback heX hX₁ hX₂ n (H_dR_support_to_H_dR hj₂ hX₂ hU₂ n z) := by
  let CovX₂ := Classical.choice hX₂
  let exU₂ := FinAffineCover.exists_refining_preimage hU₂ j₂ CovX₂
  let CovU₂ := exU₂.choose
  let ρ₂ := exU₂.choose_spec.choose
  let hρ₂ := exU₂.choose_spec.choose_spec
  let CovX₁ := coverPullbackIso eX CovX₂
  let CovU₁ := coverPullbackIso eU CovU₂
  let hρ₁ : ∀ i, CovU₁.open_ i ≤ j₁ ⁻¹ᵁ CovX₁.open_ (ρ₂ i) := fun i x hx => by
    change eX.hom (j₁ x) ∈ CovX₂.open_ (ρ₂ i)
    rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]
    exact hρ₂ i hx
  let e2 := H_dR_support_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n
  let e1 := H_dR_support_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₂ hρ₁ n
  let pX := pullbackChainMap heX CovX₁ CovX₂ id (fun _ => le_refl _)
  let pU := pullbackChainMap heU CovU₁ CovU₂ id (fun _ => le_refl _)
  have hsq_chain : (pullbackChainMap hj₁ CovU₁ CovX₁ ρ₂ hρ₁).comp pX =
      pU.comp (pullbackChainMap hj₂ CovU₂ CovX₂ ρ₂ hρ₂) := by
    apply KChainMap.ext; intro d; cases d with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat deg =>
      refine LinearMap.ext fun c => ?_; funext p q h α
      change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
        deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
      rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
      refine congrArg (fun φ => deRhamMap φ p _) ?_
      ext a
      change (eX.hom.appLE _ _ _ ≫ j₁.appLE _ _ _).hom a =
        (j₂.appLE _ _ _ ≫ eU.hom.appLE _ _ _).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have haux : ∀ (f₁ f₂ : U₁ ⟶ X₂) (hf : f₁ = f₂)
          (p1 : CovU₁.inter α ≤ f₁ ⁻¹ᵁ CovX₂.inter (ρ₂ ∘ α))
          (p2 : CovU₁.inter α ≤ f₂ ⁻¹ᵁ CovX₂.inter (ρ₂ ∘ α)),
          (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
        intro f₁ f₂ hf p1 p2; subst hf; rfl
      exact haux _ _ hsq.symm _ _
  set z' := e2.symm z
  have hz : e2 z' = z := e2.apply_symm_apply z
  rw [← hz]
  have hiso_apply :
      H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n (e2 z') =
        e1 ((KComplex.fibMap pX pU hsq_chain).mapH n z') := by
    change e1 ((KComplex.fibMap pX pU hsq_chain).mapH n (e2.symm (e2 z'))) = _
    rw [e2.symm_apply_apply]
  rw [hiso_apply]
  refine (H_dR_support_to_H_dR_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₂ hρ₁ n _).trans ?_
  rw [H_dR_support_to_H_dR_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n z',
    H_dR_pullback_eq_pullbackChainMap heX hX₁ hX₂ CovX₁ CovX₂ id (fun _ => le_refl _) n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact KComplex.fibMap_proj_mapH pX pU hsq_chain n z'

private lemma H_dR_support_to_H_dR_excision_aux {K' : Type} [CommRing K'] {X : Scheme.{0}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K')) {U V : X.Opens} (Q : ExcisionCoverQuad U V)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) (z' : (supportComplex (j := U.ι) (sX := sX) rfl Q.CovX Q.CovU Q.ρX Q.hρX).H n) :
    H_dR_support_to_H_dR (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n
        (H_dR_support_equiv (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov Q.CovV Q.CovUV Q.ρV Q.hρV n
          ((Q.map sX).mapH n z')) =
      H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
        (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n
          (H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n z')) := by
  rw [H_dR_support_to_H_dR_equiv (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov Q.CovV Q.CovUV Q.ρV Q.hρV n,
    H_dR_support_to_H_dR_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n,
    H_dR_pullback_eq_pullbackChainMap (f := V.ι) (sY := sX) rfl hV hX Q.CovV Q.CovX Q.πV Q.hπV n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact KComplex.fibMap_proj_mapH
    (pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV) _ (Q.comm_sq sX) n z'

private lemma H_dR_support_to_H_dR_excision {K' : Type} [CommRing K'] {X : Scheme.{0}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K')) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) (z : H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) :
    H_dR_support_to_H_dR (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n
        (H_dR_support_excision sX hUV hX hU hV hUVcov n z) =
      H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
        (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n z) := by
  dsimp only [H_dR_support_excision, LinearEquiv.trans_apply,
    KChainMap.IsQuasiIso.equiv, LinearEquiv.ofBijective_apply]
  generalize hQ : ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV) = Q
  clear hQ
  let e1 := H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n
  exact (H_dR_support_to_H_dR_excision_aux sX Q hX hU hV hUVcov n (e1.symm z)).trans
    (congrArg (fun t => H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
      (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n t)) (e1.apply_symm_apply z))

/-! ### 3.2: Product Support Vanishing and Global Gysin Extension -/

/-- Product support vanishing on `C ×_K T_K \ Y'_open` below degree `6 = 2 + 4`, parameterized
by 3-fold purity `hTK_purity` on `T_K \ U_{FG}` below degree `4`. -/
theorem Y'_support_vanish_below_six
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    ∀ n : ℤ, n < 6 →
      Subsingleton (H_dR_support (j := Y'_open.ι) (sX := sCxTK) rfl hCxTK_cov hY'_cov n) :=
  H_dR_support_vanish_prod prodDataCxTK curveU1 U_FG_open
    ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov ⟨curveU1Cover1⟩ hU_FG_cov hY'_cov 2 4
    curveC_support_vanish_below_two hTK_purity

private def U_Y : Y'_open.toScheme.Opens := Y'_open.ι ⁻¹ᵁ W_Z'_open

private def V_Y : Y'_open.toScheme.Opens := Y'_open.ι ⁻¹ᵁ U1_x_TK_open

private lemma U_Y_sup_V_Y : U_Y ⊔ V_Y = ⊤ := by
  apply Opens.ext; ext x
  change x.1 ∈ W_Z'_open ∨ x.1 ∈ U1_x_TK_open ↔ True
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have hx : x.1 ∈ W_Z'_open ⊔ U1_x_TK_open := by rw [W_Z'_open_sup_U1]; exact x.2
  exact hx

private def eW_Y : U_Y.toScheme ≅ W_Z'_open.toScheme :=
  IsOpenImmersion.isoOfRangeEq (U_Y.ι ≫ Y'_open.ι) W_Z'_open.ι (by
    have hrange : (U_Y.ι ≫ Y'_open.ι).opensRange = W_Z'_open.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, U_Y,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr W_Z'_open_le_Y'_open]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : C_x_TK.Opens => (O : Set C_x_TK)) hrange).trans (Scheme.Hom.coe_opensRange _)))

private lemma eW_Y_hom_fac : eW_Y.hom ≫ W_Z'_open.ι = U_Y.ι ≫ Y'_open.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma eW_Y_hom_homOfLE : eW_Y.hom ≫ C_x_TK.homOfLE W_Z'_open_le_Y'_open = U_Y.ι := by
  rw [← cancel_mono Y'_open.ι, Category.assoc, Scheme.homOfLE_ι, eW_Y_hom_fac]

private def eV_Y : V_Y.toScheme ≅ U1_x_TK :=
  IsOpenImmersion.isoOfRangeEq (V_Y.ι ≫ Y'_open.ι) U1_x_TK_open.ι (by
    have hrange : (V_Y.ι ≫ Y'_open.ι).opensRange = U1_x_TK_open.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, V_Y,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr U1_x_TK_open_le_Y'_open]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : C_x_TK.Opens => (O : Set C_x_TK)) hrange).trans (Scheme.Hom.coe_opensRange _)))

private lemma eV_Y_hom_fac : eV_Y.hom ≫ U1_x_TK_open.ι = V_Y.ι ≫ Y'_open.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private def eUV_Y : (U_Y ⊓ V_Y).toScheme ≅ WM' :=
  IsOpenImmersion.isoOfRangeEq ((U_Y ⊓ V_Y).ι ≫ Y'_open.ι) (WM'_open.ι ≫ U1_x_TK_open.ι) (by
    have hL : ((U_Y ⊓ V_Y).ι ≫ Y'_open.ι).opensRange = W_Z'_open ⊓ U1_x_TK_open := by
      have hpre : U_Y ⊓ V_Y = Y'_open.ι ⁻¹ᵁ (W_Z'_open ⊓ U1_x_TK_open) := rfl
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, hpre,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr (inf_le_left.trans W_Z'_open_le_Y'_open)]
    have hR : (WM'_open.ι ≫ U1_x_TK_open.ι).opensRange = W_Z'_open ⊓ U1_x_TK_open := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, ← W_Z'_open_inf_U1,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : C_x_TK.Opens => (O : Set C_x_TK)) (hL.trans hR.symm)).trans
        (Scheme.Hom.coe_opensRange _)))

private lemma eUV_Y_hom_fac :
    eUV_Y.hom ≫ WM'_open.ι ≫ U1_x_TK_open.ι = (U_Y ⊓ V_Y).ι ≫ Y'_open.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma eUV_Y_hom_sq :
    eUV_Y.hom ≫ WM'_open.ι =
      Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y) ≫ eV_Y.hom := by
  rw [← cancel_mono U1_x_TK_open.ι, Category.assoc, Category.assoc, eUV_Y_hom_fac,
    eV_Y_hom_fac, ← Category.assoc, Scheme.homOfLE_ι]

private lemma hUY_cov : Nonempty (FinAffineCover U_Y.toScheme) :=
  ⟨coverPullbackIso eW_Y (Classical.choice hWZ'_cov)⟩

private lemma hVY_cov : Nonempty (FinAffineCover V_Y.toScheme) :=
  ⟨coverPullbackIso eV_Y cov20⟩

private lemma hUVY_cov : Nonempty (FinAffineCover (U_Y ⊓ V_Y).toScheme) :=
  ⟨coverPullbackIso eUV_Y covWM'⟩

private def globalSupportIso0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_support (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4 ≃ₗ[K]
      H_dR_support (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open) (sX := Y'_open.ι ≫ sCxTK)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4 :=
  let e_id := H_dR_support_iso
    (sX₁ := sCxTK) (sX₂ := sCxTK)
    (sU₁ := W_Z'_open.ι ≫ sCxTK) (sU₂ := W_Z'_open.ι ≫ sCxTK)
    (j₁ := C_x_TK.homOfLE W_Z'_open_le_Y'_open ≫ Y'_open.ι) (j₂ := W_Z'_open.ι)
    (by rw [Category.assoc, ← Category.assoc, Scheme.homOfLE_ι]) rfl
    (Iso.refl C_x_TK) (Iso.refl W_Z'_open.toScheme) (Category.id_comp _) (Category.id_comp _)
    (by simp [Scheme.homOfLE_ι]) hCxTK_cov hCxTK_cov hWZ'_cov hWZ'_cov 4
  let e_res := LinearEquiv.ofBijective
    (H_dR_support_restrict (jU := Y'_open.ι) (jW := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
      (sX := sCxTK) (sU := Y'_open.ι ≫ sCxTK) (sW := W_Z'_open.ι ≫ sCxTK)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) hCxTK_cov hY'_cov hWZ'_cov 4)
    (H_dR_support_restrict_bijective (jU := Y'_open.ι) (jW := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
      (sX := sCxTK) (sU := Y'_open.ι ≫ sCxTK) (sW := W_Z'_open.ι ≫ sCxTK)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) hCxTK_cov hY'_cov hWZ'_cov 4
      (Y'_support_vanish_below_six hTK_purity 4 (by omega))
      (Y'_support_vanish_below_six hTK_purity 5 (by omega)))
  e_id.trans e_res

private def globalSupportIso1 :
    H_dR_support (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open) (sX := Y'_open.ι ≫ sCxTK)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4 ≃ₗ[K]
      H_dR_support (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 :=
  H_dR_support_iso
    (sX₁ := Y'_open.ι ≫ sCxTK) (sX₂ := Y'_open.ι ≫ sCxTK)
    (sU₁ := U_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := W_Z'_open.ι ≫ sCxTK)
    (j₁ := U_Y.ι) (j₂ := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl Y'_open.toScheme) eW_Y (Category.id_comp _)
    (by rw [← Category.assoc, eW_Y_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact eW_Y_hom_homOfLE)
    hY'_cov hY'_cov hUY_cov hWZ'_cov 4

private def globalSupportIso2 :
    H_dR_support (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 ≃ₗ[K]
      H_dR_support (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hVY_cov hUVY_cov 4 :=
  H_dR_support_excision (Y'_open.ι ≫ sCxTK) U_Y_sup_V_Y hY'_cov hUY_cov hVY_cov hUVY_cov 4

/-- Definitional structure-morphism compatibility `WM'_open.ι ≫ sU1xTK = sWM'`. -/
lemma sWM'_eq : WM'_open.ι ≫ sU1xTK = sWM' := rfl

/-- Definitional structure-morphism compatibility `U1_x_TK_open.ι ≫ sCxTK = sU1xTK`. -/
lemma sU1xTK_eq : U1_x_TK_open.ι ≫ sCxTK = sU1xTK := rfl

private def globalSupportIso3 :
    H_dR_support sWM'_eq hU1xTK_cov hWM'_cov 4 ≃ₗ[K]
      H_dR_support (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hVY_cov hUVY_cov 4 :=
  H_dR_support_iso
    (sX₁ := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sX₂ := sU1xTK)
    (sU₁ := (U_Y ⊓ V_Y).ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := sWM')
    (j₁ := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y)) (j₂ := WM'_open.ι)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) sWM'_eq
    eV_Y eUV_Y
    (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc])
    (by
      rw [sWM', sU1xTK]
      simpa only [Category.assoc] using congrArg (· ≫ sCxTK) eUV_Y_hom_fac)
    eUV_Y_hom_sq hVY_cov hU1xTK_cov hUVY_cov hWM'_cov 4

/-- Canonical purity-excision isomorphism
`H⁴_{C×T \ W_{Z'}}(C ×_K T_K) ≃ₗ[K] H⁴_{M'}(U₁ ×_K T_K)` given `hTK_purity`. -/
def globalGysinSupportEquiv
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_support (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4 ≃ₗ[K]
      H_dR_support sWM'_eq hU1xTK_cov hWM'_cov 4 :=
  (globalSupportIso0 hTK_purity).trans
    (globalSupportIso1.trans (globalSupportIso2.trans globalSupportIso3.symm))

/-- **Global Supported Gysin Class** `[\bar M'] ∈ H⁴_{C×T \ W_{Z'}}(C ×_K T_K / K)`. -/
def globalGysinSupportClass
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_support (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4 :=
  (globalGysinSupportEquiv hTK_purity).symm gysinClassM'

/-- **Global de Rham Gysin Class** `γ_glob ∈ H⁴_{dR}(C ×_K T_K / K)`. -/
def globalGysinClass
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR sCxTK hCxTK_cov 4 :=
  H_dR_support_to_H_dR (j := W_Z'_open.ι) (sX := sCxTK) rfl hCxTK_cov hWZ'_cov 4
    (globalGysinSupportClass hTK_purity)

/-- Pulling `globalGysinClass hTK_purity` back to `U₁ ×_K T_K` recovers the supported Gysin class
`gysinClassM'` in `H⁴_{dR}(U₁ ×_K T_K / K)`! -/
theorem globalGysinClass_restrict_U1
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) =
      H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM' := by
  set z := globalGysinSupportClass hTK_purity
  let w : H_dR_support (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 :=
    globalSupportIso1 (globalSupportIso0 hTK_purity z)
  have hz_eq : globalSupportIso3 gysinClassM' = globalSupportIso2 w := by
    have h1 := (globalGysinSupportEquiv hTK_purity).apply_symm_apply gysinClassM'
    change globalSupportIso3.symm (globalSupportIso2 w) = gysinClassM' at h1
    exact (congrArg globalSupportIso3 h1).symm.trans (globalSupportIso3.apply_symm_apply _)
  have hto := congrArg (H_dR_support_to_H_dR
    (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
    (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
    hVY_cov hUVY_cov 4) hz_eq
  have hLHS := H_dR_support_to_H_dR_iso
    (sX₁ := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sX₂ := sU1xTK)
    (sU₁ := (U_Y ⊓ V_Y).ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := sWM')
    (j₁ := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y)) (j₂ := WM'_open.ι)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) sWM'_eq
    eV_Y eUV_Y
    (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc])
    (by
      rw [sWM', sU1xTK]
      simpa only [Category.assoc] using congrArg (· ≫ sCxTK) eUV_Y_hom_fac)
    eUV_Y_hom_sq hVY_cov hU1xTK_cov hUVY_cov hWM'_cov 4 gysinClassM'
  have hRHS2 : H_dR_support_to_H_dR
        (j := Y'_open.toScheme.homOfLE (inf_le_right : U_Y ⊓ V_Y ≤ V_Y))
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hVY_cov hUVY_cov 4 (globalSupportIso2 w) =
      H_dR_pullback (f := V_Y.ι) (sY := Y'_open.ι ≫ sCxTK) rfl hVY_cov hY'_cov 4
        (H_dR_support_to_H_dR (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 w) := by
    unfold globalSupportIso2
    exact H_dR_support_to_H_dR_excision (Y'_open.ι ≫ sCxTK) U_Y_sup_V_Y hY'_cov hUY_cov hVY_cov hUVY_cov 4 w
  have hRHS1 : H_dR_support_to_H_dR (j := U_Y.ι) (sX := Y'_open.ι ≫ sCxTK) rfl hY'_cov hUY_cov 4 w =
      H_dR_support_to_H_dR (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open) (sX := Y'_open.ι ≫ sCxTK)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4
        (globalSupportIso0 hTK_purity z) := by
    dsimp only [w]
    unfold globalSupportIso1
    have h := H_dR_support_to_H_dR_iso
      (sX₁ := Y'_open.ι ≫ sCxTK) (sX₂ := Y'_open.ι ≫ sCxTK)
      (sU₁ := U_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sU₂ := W_Z'_open.ι ≫ sCxTK)
      (j₁ := U_Y.ι) (j₂ := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (Iso.refl Y'_open.toScheme) eW_Y (Category.id_comp _)
      (by rw [← Category.assoc, eW_Y_hom_fac, Category.assoc])
      (by simp only [Iso.refl_hom, Category.comp_id]; exact eW_Y_hom_homOfLE)
      hY'_cov hY'_cov hUY_cov hWZ'_cov 4 (globalSupportIso0 hTK_purity z)
    rw [H_dR_pullback_id] at h
    exact h
  have hRHS0 : H_dR_support_to_H_dR (j := C_x_TK.homOfLE W_Z'_open_le_Y'_open)
        (sX := Y'_open.ι ≫ sCxTK) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hY'_cov hWZ'_cov 4
        (globalSupportIso0 hTK_purity z) =
      H_dR_pullback (f := Y'_open.ι) (sY := sCxTK) rfl hY'_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) := by
    dsimp only [globalSupportIso0, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
    rw [H_dR_support_to_H_dR_restrict]
    congr 1
    have h := H_dR_support_to_H_dR_iso
      (sX₁ := sCxTK) (sX₂ := sCxTK)
      (sU₁ := W_Z'_open.ι ≫ sCxTK) (sU₂ := W_Z'_open.ι ≫ sCxTK)
      (j₁ := C_x_TK.homOfLE W_Z'_open_le_Y'_open ≫ Y'_open.ι) (j₂ := W_Z'_open.ι)
      (by rw [Category.assoc, ← Category.assoc, Scheme.homOfLE_ι]) rfl
      (Iso.refl C_x_TK) (Iso.refl W_Z'_open.toScheme) (Category.id_comp _) (Category.id_comp _)
      (by simp [Scheme.homOfLE_ι]) hCxTK_cov hCxTK_cov hWZ'_cov hWZ'_cov 4 z
    rw [H_dR_pullback_id] at h
    exact h
  dsimp only [globalSupportIso3] at hto
  rw [hLHS, hRHS2, hRHS1, hRHS0] at hto
  have hcomp_R : H_dR_pullback (f := V_Y.ι) (sY := Y'_open.ι ≫ sCxTK) rfl hVY_cov hY'_cov 4
        (H_dR_pullback (f := Y'_open.ι) (sY := sCxTK) rfl hY'_cov hCxTK_cov 4
          (globalGysinClass hTK_purity)) =
      H_dR_pullback (f := eV_Y.hom) (sY := sU1xTK)
        (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc]) hVY_cov hU1xTK_cov 4
        (H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
          (globalGysinClass hTK_purity)) := by
    have h1 := LinearMap.congr_fun
      (H_dR_pullback_comp (f := V_Y.ι) (g := Y'_open.ι)
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sY := Y'_open.ι ≫ sCxTK) (sZ := sCxTK)
        rfl rfl hVY_cov hY'_cov hCxTK_cov 4)
      (globalGysinClass hTK_purity)
    have h2 := LinearMap.congr_fun
      (H_dR_pullback_comp (f := eV_Y.hom) (g := U1_x_TK_open.ι)
        (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sY := sU1xTK) (sZ := sCxTK)
        (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc])
        sU1xTK_eq
        hVY_cov hU1xTK_cov hCxTK_cov 4)
      (globalGysinClass hTK_purity)
    have h3 := LinearMap.congr_fun
      (H_dR_pullback_congr (sX := V_Y.ι ≫ Y'_open.ι ≫ sCxTK) (sY := sCxTK)
        eV_Y_hom_fac.symm (by rw [Category.assoc]) (by rw [eV_Y_hom_fac, Category.assoc])
        hVY_cov hCxTK_cov 4)
      (globalGysinClass hTK_purity)
    exact h1.symm.trans (h3.trans h2)
  rw [hcomp_R] at hto
  exact (H_dR_pullback_iso_injective eV_Y
    (by rw [sU1xTK, ← Category.assoc, eV_Y_hom_fac, Category.assoc]) hVY_cov hU1xTK_cov 4 hto).symm

/-- Corollary: pulling `globalGysinClass hTK_purity` back to `U₁ ×_K T_K` equals the explicit
20-open cocycle class `gysinDataU1xTK.cocycle` (`gysinClassM'_to_H_dR`)! -/
theorem globalGysinClass_restrict_U1_eq_cocycle
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) =
      H_dR_equiv sU1xTK hU1xTK_cov cov20 4
        ((cechDeRhamComplex sU1xTK cov20).mkH 4 gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed) :=
  (globalGysinClass_restrict_U1 hTK_purity).trans gysinClassM'_to_H_dR

/-- Pulling `globalGysinClass hTK_purity` back to the off-graph open `C ×_K A₀` vanishes! -/
theorem globalGysinClass_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) = 0 := by
  have hfac : C_x_TK.homOfLE A0_le_W_Z'_open ≫ W_Z'_open.ι = (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι :=
    Scheme.homOfLE_ι C_x_TK A0_le_W_Z'_open
  have heq := LinearMap.congr_fun
    (H_dR_pullback_congr hfac.symm rfl (by rw [Category.assoc, ← Category.assoc, Scheme.homOfLE_ι])
      hCxA0_cov hCxTK_cov 4)
    (globalGysinClass hTK_purity)
  rw [heq, H_dR_pullback_comp (hf := (by rw [← Category.assoc, Scheme.homOfLE_ι])) (hg := rfl)
    hCxA0_cov hWZ'_cov hCxTK_cov 4]
  simp only [LinearMap.comp_apply, globalGysinClass,
    H_dR_pullback_support_to_H_dR, map_zero]

/-! ### 3.3: `K`-Morphisms `omegaTK`, `sigmaTK` and Bi-Eigenprojection Invariance on `C ×_K A₀` -/

private theorem projMap_comp_sTK {φ : TKGrad →+*ᵍ TKGrad}
    {hφ_irr : HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map φ}
    (hφ_K : ∀ c : K, φ (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C c)) :
    Proj.map φ hφ_irr ≫ sTK = sTK := by
  refine (Proj.mapAffineOpenCover φ hφ_irr).openCover.hom_ext _ _ fun s => ?_
  let n : ℕ := s.1.1
  have hn : 0 < n := s.1.2
  let x : CyclicGradRing K FptSymbols.genericH := s.2.1
  have hx : x ∈ TKGrad n := s.2.2
  change Proj.awayι TKGrad (φ x) (φ.map_mem hx) hn ≫ Proj.map φ hφ_irr ≫ sTK =
    Proj.awayι TKGrad (φ x) (φ.map_mem hx) hn ≫ sTK
  rw [Proj.awayι_comp_map_assoc φ hφ_irr hn x hx,
    sTK, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  have h1 : (HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers x)) (tkZeroEquiv c) =
      HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
  have h2 : (HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers (φ x))) (tkZeroEquiv c) =
      HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
  change (HomogeneousLocalization.Away.map φ x
      ((HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers x)) (tkZeroEquiv c))).val =
    ((HomogeneousLocalization.fromZeroRingHom TKGrad (Submonoid.powers (φ x))) (tkZeroEquiv c)).val
  rw [h1, h2, HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  simp only [tkZeroEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, hφ_K c]
  congr 1
  exact Subtype.ext (by change φ 1 = 1; exact map_one φ)

/-- `omegaTK : T_K ⟶ T_K` is a `K`-morphism over `Spec K`. -/
theorem omegaTK_comp_sTK : omegaTK ≫ sTK = sTK :=
  projMap_comp_sTK fun _ => by
    apply CyclicGradRing.ext
    · rfl
    · exact smul_zero zeta3K
    · exact smul_zero (zeta3K ^ 2)

/-- `sigmaTK : T_K ⟶ T_K` is a `K`-morphism over `Spec K`. -/
theorem sigmaTK_comp_sTK : sigmaTK ≫ sTK = sTK :=
  projMap_comp_sTK fun c => by
    apply CyclicGradRing.ext
    · change CyclicGradRing.sigmaPoly K (MvPolynomial.C c) = MvPolynomial.C c
      exact MvPolynomial.eval₂Hom_C _ _ c
    · exact map_zero (CyclicGradRing.sigmaPoly K)
    · exact map_zero (CyclicGradRing.sigmaPoly K)

/-- Product endomorphism `id_C × f : C ×_K T_K ⟶ C ×_K T_K` induced by any `K`-endomorphism
`f : T_K ⟶ T_K`. -/
def prodIdMap (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) : C_x_TK ⟶ C_x_TK :=
  pullback.map sC sTK sC sTK (𝟙 curveC) f (𝟙 SpecK) (by simp) (by simp [hf])

lemma prodIdMap_comp_sCxTK (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) :
    prodIdMap f hf ≫ sCxTK = sCxTK := by
  dsimp only [prodIdMap, sCxTK]
  rw [← Category.assoc, pullback.lift_fst, Category.comp_id]

lemma prodIdMap_comp_π₂ (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) :
    prodIdMap f hf ≫ prodDataCxTK.π₂ = prodDataCxTK.π₂ ≫ f :=
  pullback.lift_snd _ _ _

lemma prodIdMap_comp (f g : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) (hg : g ≫ sTK = sTK) :
    prodIdMap f hf ≫ prodIdMap g hg = prodIdMap (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  apply pullback.hom_ext
  · simp [prodIdMap]
  · simp [prodIdMap]

lemma prodIdMap_id : prodIdMap (𝟙 T_K) (Category.id_comp sTK) = 𝟙 C_x_TK := by
  apply pullback.hom_ext <;> simp [prodIdMap]

/-- Any `K`-endomorphism `f : T_K ⟶ T_K` preserving `A0_open` (`A0_open ≤ f ⁻¹ᵁ A0_open`)
preserves the kernel of restriction from `H^n(C ×_K T_K)` to `H^n(C ×_K A₀)`. -/
theorem prodIdMap_pullback_restrict_A0_eq_zero (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK)
    (hA0 : A0_open ≤ f ⁻¹ᵁ A0_open) (n : ℤ) (α : H_dR sCxTK hCxTK_cov n)
    (hα : H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n α = 0) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n
        (H_dR_pullback (prodIdMap_comp_sCxTK f hf) hCxTK_cov hCxTK_cov n α) = 0 := by
  let A0_pb : C_x_TK.Opens := prodDataCxTK.π₂ ⁻¹ᵁ A0_open
  have hrange : Set.range ((A0_pb.ι ≫ prodIdMap f hf).base) ⊆ Set.range A0_pb.ι.base := by
    rintro _ ⟨x, rfl⟩
    have hxA0 : prodDataCxTK.π₂ (A0_pb.ι x) ∈ A0_open := x.2
    have hfx : prodDataCxTK.π₂ (prodIdMap f hf (A0_pb.ι x)) ∈ A0_open := by
      rw [← Scheme.Hom.comp_apply, prodIdMap_comp_π₂, Scheme.Hom.comp_apply]
      exact hA0 hxA0
    exact ⟨⟨prodIdMap f hf (A0_pb.ι x), hfx⟩, rfl⟩
  let f_lift : A0_pb.toScheme ⟶ A0_pb.toScheme :=
    IsOpenImmersion.lift A0_pb.ι (A0_pb.ι ≫ prodIdMap f hf) hrange
  have hf_lift_fac : f_lift ≫ A0_pb.ι = A0_pb.ι ≫ prodIdMap f hf :=
    IsOpenImmersion.lift_fac _ _ _
  have hf_lift_s : f_lift ≫ (A0_pb.ι ≫ sCxTK) = A0_pb.ι ≫ sCxTK := by
    rw [← Category.assoc, hf_lift_fac, Category.assoc, prodIdMap_comp_sCxTK]
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  have hcongr := LinearMap.congr_fun
    (H_dR_pullback_congr (sX := A0_pb.ι ≫ sCxTK) (sY := sCxTK) hf_lift_fac.symm
      (by rw [Category.assoc, prodIdMap_comp_sCxTK])
      (by rw [Category.assoc, hf_lift_s])
      hCxA0_cov hCxTK_cov n) α
  rw [hcongr, H_dR_pullback_comp hf_lift_s rfl hCxA0_cov hCxA0_cov hCxTK_cov n,
    LinearMap.comp_apply, hα, map_zero]

/-- The `(ζ₃, -)` bi-eigenprojection
`(1/2)(1 - (id × σ_T)^*) ∘ (1/3)(1 + ζ₃²(id × ω_T)^* + ζ₃(id × ω_T²)^*)`
on `H^n_{dR}(C ×_K T_K / K)`. -/
def biEigenProj (ω_T σ_T : T_K ⟶ T_K) (hω : ω_T ≫ sTK = sTK) (hσ : σ_T ≫ sTK = sTK) (n : ℤ) :
    H_dR sCxTK hCxTK_cov n →ₗ[K] H_dR sCxTK hCxTK_cov n :=
  let pσ := H_dR_pullback (prodIdMap_comp_sCxTK σ_T hσ) hCxTK_cov hCxTK_cov n
  let pω := H_dR_pullback (prodIdMap_comp_sCxTK ω_T hω) hCxTK_cov hCxTK_cov n
  let pω2 := H_dR_pullback (prodIdMap_comp_sCxTK (ω_T ≫ ω_T) (by rw [Category.assoc, hω, hω]))
    hCxTK_cov hCxTK_cov n
  ((2 : K)⁻¹ • (LinearMap.id - pσ)).comp
    ((3 : K)⁻¹ • (LinearMap.id + (zeta3K ^ 2) • pω + zeta3K • pω2))

/-- **Bi-Eigenprojection Vanishing on `C ×_K A₀` (General Form):**
For ANY `K`-endomorphisms `(ω_T, σ_T)` of `T_K` preserving `A0_open`, the `(ζ₃, -)`
bi-eigenprojection of `globalGysinClass hTK_purity` pulls back to `0` on `C ×_K A₀`! -/
theorem globalGysinClass_biEigen_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q))
    (ω_T σ_T : T_K ⟶ T_K) (hω : ω_T ≫ sTK = sTK) (hσ : σ_T ≫ sTK = sTK)
    (hωA0 : ω_T ⁻¹ᵁ A0_open = A0_open) (hσA0 : σ_T ⁻¹ᵁ A0_open = A0_open) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (biEigenProj ω_T σ_T hω hσ 4 (globalGysinClass hTK_purity)) = 0 := by
  have hω_le : A0_open ≤ ω_T ⁻¹ᵁ A0_open := hωA0.symm.le
  have hσ_le : A0_open ≤ σ_T ⁻¹ᵁ A0_open := hσA0.symm.le
  have hω2_le : A0_open ≤ (ω_T ≫ ω_T) ⁻¹ᵁ A0_open := by
    rw [Scheme.Hom.comp_preimage, hωA0, hωA0]
  let resA0 := H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
  let α := globalGysinClass hTK_purity
  let pω := H_dR_pullback (prodIdMap_comp_sCxTK ω_T hω) hCxTK_cov hCxTK_cov 4
  let pω2 := H_dR_pullback (prodIdMap_comp_sCxTK (ω_T ≫ ω_T) (by rw [Category.assoc, hω, hω]))
    hCxTK_cov hCxTK_cov 4
  let pσ := H_dR_pullback (prodIdMap_comp_sCxTK σ_T hσ) hCxTK_cov hCxTK_cov 4
  have h0 : resA0 α = 0 := globalGysinClass_restrict_A0 hTK_purity
  have hpω : resA0 (pω α) = 0 := prodIdMap_pullback_restrict_A0_eq_zero ω_T hω hω_le 4 α h0
  have hpω2 : resA0 (pω2 α) = 0 :=
    prodIdMap_pullback_restrict_A0_eq_zero (ω_T ≫ ω_T) (by rw [Category.assoc, hω, hω]) hω2_le 4 α h0
  let β := (3 : K)⁻¹ • (α + (zeta3K ^ 2) • pω α + zeta3K • pω2 α)
  have hβ : resA0 β = 0 := by
    dsimp only [β]
    rw [map_smul, map_add, map_add, map_smul, map_smul, h0, hpω, hpω2,
      smul_zero, smul_zero, add_zero, add_zero, smul_zero]
  have hpσ : resA0 (pσ β) = 0 := prodIdMap_pullback_restrict_A0_eq_zero σ_T hσ hσ_le 4 β hβ
  have hbi : biEigenProj ω_T σ_T hω hσ 4 α = (2 : K)⁻¹ • (β - pσ β) := by
    dsimp only [biEigenProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply, β, pω, pω2, pσ, α]
  change resA0 (biEigenProj ω_T σ_T hω hσ 4 α) = 0
  rw [hbi, map_smul, map_sub, hβ, hpσ, sub_zero, smul_zero]

/-- **Concrete `(omegaTK, sigmaTK)` Bi-Eigenprojection Vanishing on `C ×_K A₀`!** -/
theorem globalGysinClass_omegaSigma_biEigen_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (biEigenProj omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK 4
          (globalGysinClass hTK_purity)) = 0 :=
  globalGysinClass_biEigen_restrict_A0 hTK_purity omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK
    omegaTK_preimage_A_0 sigmaTK_preimage_A_0

end GlobalExtension

end FptPurityGlobal
