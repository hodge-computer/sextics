import HodgeComputer.Constructions.CechDeRham.PurityLocal
import HodgeComputer.Constructions.CechDeRham.PermRegularTools
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# FptPurityAffine3: Local Support-Vanishing Engine & 3-Variable Étale Codim-2 Purity

Algebraic geometry and commutative algebra over a characteristic-0 field `K`:

1. **Section 1 (`SupportVanishesLocally` & `SpecSupportVanishes`):**
   A local-to-global engine turning scheme-level supported de Rham cohomology vanishing
   (`H^n_{X \ W}(X) = 0` for `n < N`) into 7 purely algebraic rules on `Spec R`
   (zero-locus invariance, empty locus, smooth complete intersection, `K`-algebra equivalence,
   principal open cover, single-element stratification, degree monotonicity).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

/-! ## Section 1: `SupportVanishesLocally` & `SpecSupportVanishes` Engine -/

section LocalSupportEngine

variable {K : Type u} [CommRing K]

/-- Supported de Rham cohomology vanishes below degree `N` on every affine open `O ⊆ X`. -/
def SupportVanishesLocally {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens) (N : ℤ) : Prop :=
  ∀ (O : X.Opens) (_hOaff : IsAffineOpen O)
    (hO : Nonempty (FinAffineCover O.toScheme))
    (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
    Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
      (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n)

lemma SupportVanishesLocally.mono {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N₁ N₂ : ℤ}
    (hN : N₁ ≤ N₂) (h : SupportVanishesLocally sX W N₂) :
    SupportVanishesLocally sX W N₁ :=
  fun O hOaff hO hWO n hn => h O hOaff hO hWO n (lt_of_lt_of_le hn hN)

lemma SupportVanishesLocally.congr {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W₁ W₂ : X.Opens} {N : ℤ}
    (hW : W₁ = W₂) (h : SupportVanishesLocally sX W₁ N) :
    SupportVanishesLocally sX W₂ N :=
  hW ▸ h

/-- Global supported cohomology vanishing from `SupportVanishesLocally`. -/
theorem SupportVanishesLocally.global {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N : ℤ}
    (h : SupportVanishesLocally sX W N)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  let Cov := Classical.choice hX
  refine H_dR_support_vanish_of_affine_cover sX Cov.open_ Cov.isAffine
    (by rw [Cov.covers, sup_top_eq]) hX hW N ?_ n hn
  intro O hOaff _ hO hWO d hd
  exact h O hOaff hO hWO d hd

/-- Empty support (`W = ⊤`): supported cohomology vanishes in all degrees. -/
lemma SupportVanishesLocally.top {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (N : ℤ) :
    SupportVanishesLocally sX ⊤ N := by
  intro O _ hO hWO n _
  have heq : (⊤ : X.Opens) ⊓ O = O := top_inf_eq O
  let e : ((⊤ : X.Opens) ⊓ O).toScheme ≅ O.toScheme := X.isoOfEq heq
  have hj : X.homOfLE (inf_le_right : (⊤ : X.Opens) ⊓ O ≤ O) = e.hom := by
    rw [← cancel_mono O.ι, Scheme.homOfLE_ι]
    simp [e]
  have : IsIso (X.homOfLE (inf_le_right : (⊤ : X.Opens) ⊓ O ≤ O)) := by
    rw [hj]; infer_instance
  exact H_dR_support_vanish_of_isIso (j := X.homOfLE (inf_le_right : (⊤ : X.Opens) ⊓ O ≤ O))
    (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n

/-- Helper: pullback of a `FinAffineCover` along a scheme isomorphism. -/
private def pullbackCoverOfIso {X Y : Scheme.{u}} (Cov : FinAffineCover Y) (e : X ≅ Y) :
    FinAffineCover X where
  m := Cov.m
  open_ i := e.hom ⁻¹ᵁ Cov.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Hom.opensRange_of_isIso, top_inf_eq]
    exact Cov.isAffine i
  covers := by
    refine le_antisymm le_top ?_
    intro x _
    have hx : e.hom x ∈ ⨆ i : Fin Cov.m, Cov.open_ i := by rw [Cov.covers]; trivial
    rw [Opens.mem_iSup] at hx ⊢
    exact hx

/-- Helper: canonical isomorphism `(V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme` for `W ≤ V`. -/
private def openPreimageIso {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) W.ι (by
    have hr : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = W.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))

@[reassoc]
private lemma openPreimageIso_hom_fac {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (openPreimageIso hWV).hom ≫ W.ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma openPreimageIso_hom_homOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (openPreimageIso hWV).hom ≫ X.homOfLE hWV = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, openPreimageIso_hom_fac]

/-- Transport `SupportVanishesLocally` along a `K`-scheme isomorphism. -/
theorem SupportVanishesLocally.of_iso {X₁ X₂ : Scheme.{u}} [X₁.IsSeparated] [X₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    (e : X₁ ≅ X₂) (he : e.hom ≫ sX₂ = sX₁) {W₂ : X₂.Opens} {N : ℤ}
    (h : SupportVanishesLocally sX₂ W₂ N) :
    SupportVanishesLocally sX₁ (e.hom ⁻¹ᵁ W₂) N := by
  intro O₁ hO₁aff hO₁ hWO₁ n hn
  let O₂ : X₂.Opens := e.hom ''ᵁ O₁
  have hO₂aff : IsAffineOpen O₂ := e.hom.isAffineOpen_iff_of_isOpenImmersion.mpr hO₁aff
  have hWO_img : e.hom ''ᵁ (e.hom ⁻¹ᵁ W₂ ⊓ O₁) = W₂ ⊓ O₂ := by
    apply Opens.ext; ext y
    change (∃ x ∈ e.hom ⁻¹ᵁ W₂ ⊓ O₁, e.hom x = y) ↔ y ∈ W₂ ∧ ∃ x ∈ O₁, e.hom x = y
    constructor
    · rintro ⟨x, ⟨hxW, hxO⟩, rfl⟩
      exact ⟨hxW, x, hxO, rfl⟩
    · rintro ⟨hyW, x, hxO, rfl⟩
      exact ⟨x, ⟨hyW, hxO⟩, rfl⟩
  let eO : O₁.toScheme ≅ O₂.toScheme :=
    IsOpenImmersion.isoOfRangeEq (O₁.ι ≫ e.hom) O₂.ι (by
      have hr : (O₁.ι ≫ e.hom).opensRange = O₂.ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun S : X₂.Opens => (S : Set X₂)) hr).trans (Scheme.Hom.coe_opensRange _)))
  let eWO : (e.hom ⁻¹ᵁ W₂ ⊓ O₁).toScheme ≅ (W₂ ⊓ O₂).toScheme :=
    IsOpenImmersion.isoOfRangeEq ((e.hom ⁻¹ᵁ W₂ ⊓ O₁).ι ≫ e.hom) (W₂ ⊓ O₂).ι (by
      have hr : ((e.hom ⁻¹ᵁ W₂ ⊓ O₁).ι ≫ e.hom).opensRange = (W₂ ⊓ O₂).ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
          hWO_img]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun S : X₂.Opens => (S : Set X₂)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have hO₂ : Nonempty (FinAffineCover O₂.toScheme) :=
    ⟨pullbackCoverOfIso (Classical.choice hO₁) eO.symm⟩
  have hWO₂ : Nonempty (FinAffineCover (W₂ ⊓ O₂).toScheme) :=
    ⟨pullbackCoverOfIso (Classical.choice hWO₁) eWO.symm⟩
  have hvan₂ := h O₂ hO₂aff hO₂ hWO₂ n hn
  let iso := H_dR_support_iso
    (sX₁ := O₁.ι ≫ sX₁) (sX₂ := O₂.ι ≫ sX₂)
    (sU₁ := (e.hom ⁻¹ᵁ W₂ ⊓ O₁).ι ≫ sX₁) (sU₂ := (W₂ ⊓ O₂).ι ≫ sX₂)
    (j₁ := X₁.homOfLE (inf_le_right : e.hom ⁻¹ᵁ W₂ ⊓ O₁ ≤ O₁))
    (j₂ := X₂.homOfLE (inf_le_right : W₂ ⊓ O₂ ≤ O₂))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
    eO eWO
    (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, he])
    (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, he])
    (by
      rw [← cancel_mono O₂.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
        ← Category.assoc, Scheme.homOfLE_ι])
    hO₁ hO₂ hWO₁ hWO₂ n
  exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvan₂

/-- Affine open cover descent for `SupportVanishesLocally`. -/
theorem SupportVanishesLocally.of_affine_cover {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤) {N : ℤ}
    (hloc : ∀ i, SupportVanishesLocally ((V i).ι ≫ sX) ((V i).ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N := by
  intro O hOaff hO hWO n hn
  let WO : O.toScheme.Opens := O.ι ⁻¹ᵁ (W ⊓ O)
  let VO : Fin m → O.toScheme.Opens := fun i => O.ι ⁻¹ᵁ (V i ⊓ O)
  have hVOaff : ∀ i, IsAffineOpen (VO i) := fun i => by
    rw [← O.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr inf_le_right]
    exact (hVaff i).inf hOaff
  have hVOcov : WO ⊔ ⨆ i, VO i = ⊤ := by
    apply Opens.ext; ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : (O.ι x : X) ∈ W ⊔ ⨆ i, V i := by rw [hcov]; trivial
    rcases hx with hxW | hxV
    · exact Or.inl ⟨hxW, x.2⟩
    · have hxV' : (O.ι x : X) ∈ ⨆ i, V i := hxV
      rw [Opens.mem_iSup] at hxV'
      obtain ⟨i, hi⟩ := hxV'
      exact Or.inr (Opens.mem_iSup.mpr ⟨i, hi, x.2⟩)
  let eWO := openPreimageIso (inf_le_right : W ⊓ O ≤ O)
  have hWO_cov : Nonempty (FinAffineCover WO.toScheme) :=
    ⟨pullbackCoverOfIso (Classical.choice hWO) eWO⟩
  have hvanO : Subsingleton (H_dR_support (j := WO.ι) (sX := O.ι ≫ sX) rfl hO hWO_cov n) := by
    refine H_dR_support_vanish_of_affine_cover (O.ι ≫ sX) VO hVOaff hVOcov hO hWO_cov N ?_ n hn
    intro O' hO'aff ⟨i, hO'le⟩ hO' hWO' d hd
    let A : X.Opens := O.ι ''ᵁ O'
    have hAaff : IsAffineOpen A := O.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hO'aff
    have hA_le_Vi : A ≤ V i := by
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      exact (hO'le hy).1
    let OV : (V i).toScheme.Opens := (V i).ι ⁻¹ᵁ A
    have hOVaff : IsAffineOpen OV := by
      rw [← (V i).ι.isAffineOpen_iff_of_isOpenImmersion,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hA_le_Vi]
      exact hAaff
    let e1 : O'.toScheme ≅ OV.toScheme :=
      IsOpenImmersion.isoOfRangeEq (O'.ι ≫ O.ι) (OV.ι ≫ (V i).ι) (by
        have hr : (O'.ι ≫ O.ι).opensRange = (OV.ι ≫ (V i).ι).opensRange := by
          rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
            Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr hA_le_Vi]
        exact (Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))
    have hWO'_range : ((WO ⊓ O').ι ≫ O.ι).opensRange =
        (((V i).ι ⁻¹ᵁ W ⊓ OV).ι ≫ (V i).ι).opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
        Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      apply Opens.ext; ext x
      change (∃ y : O.toScheme, ((O.ι y ∈ W ∧ O.ι y ∈ O) ∧ y ∈ O') ∧ O.ι y = x) ↔
        ∃ z : (V i).toScheme, ((V i).ι z ∈ W ∧ (V i).ι z ∈ A) ∧ (V i).ι z = x
      constructor
      · rintro ⟨y, ⟨⟨hyW, _⟩, hyO'⟩, rfl⟩
        exact ⟨⟨O.ι y, hA_le_Vi ⟨y, hyO', rfl⟩⟩, ⟨hyW, y, hyO', rfl⟩, rfl⟩
      · rintro ⟨z, ⟨hzW, y, hyO', hyz⟩, rfl⟩
        exact ⟨y, ⟨⟨hyz ▸ hzW, y.2⟩, hyO'⟩, hyz⟩
    let e2 : (WO ⊓ O').toScheme ≅ (((V i).ι ⁻¹ᵁ W) ⊓ OV).toScheme :=
      IsOpenImmersion.isoOfRangeEq ((WO ⊓ O').ι ≫ O.ι) ((((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι)
        ((Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hWO'_range).trans
            (Scheme.Hom.coe_opensRange _)))
    have hOV_cov : Nonempty (FinAffineCover OV.toScheme) :=
      ⟨pullbackCoverOfIso (Classical.choice hO') e1.symm⟩
    have hWOV_cov : Nonempty (FinAffineCover ((((V i).ι ⁻¹ᵁ W) ⊓ OV).toScheme)) :=
      ⟨pullbackCoverOfIso (Classical.choice hWO') e2.symm⟩
    have hvanV := hloc i OV hOVaff hOV_cov hWOV_cov d hd
    have he1_fac : e1.hom ≫ OV.ι ≫ (V i).ι = O'.ι ≫ O.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have he2_fac : e2.hom ≫ (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι = (WO ⊓ O').ι ≫ O.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    let iso := H_dR_support_iso
      (sX₁ := O'.ι ≫ O.ι ≫ sX) (sX₂ := OV.ι ≫ (V i).ι ≫ sX)
      (sU₁ := (WO ⊓ O').ι ≫ O.ι ≫ sX) (sU₂ := (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι ≫ sX)
      (j₁ := O.toScheme.homOfLE (inf_le_right : WO ⊓ O' ≤ O'))
      (j₂ := (V i).toScheme.homOfLE (inf_le_right : ((V i).ι ⁻¹ᵁ W) ⊓ OV ≤ OV))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      e1 e2
      (by
        calc e1.hom ≫ OV.ι ≫ (V i).ι ≫ sX
            = (e1.hom ≫ OV.ι ≫ (V i).ι) ≫ sX := by simp only [Category.assoc]
          _ = (O'.ι ≫ O.ι) ≫ sX := by rw [he1_fac]
          _ = O'.ι ≫ O.ι ≫ sX := Category.assoc _ _ _)
      (by
        calc e2.hom ≫ (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι ≫ sX
            = (e2.hom ≫ (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι) ≫ sX := by simp only [Category.assoc]
          _ = ((WO ⊓ O').ι ≫ O.ι) ≫ sX := by rw [he2_fac]
          _ = (WO ⊓ O').ι ≫ O.ι ≫ sX := Category.assoc _ _ _)
      (by
        rw [← cancel_mono (OV.ι ≫ (V i).ι), Category.assoc, Category.assoc,
          ← Category.assoc ((V i).toScheme.homOfLE _), Scheme.homOfLE_ι, he2_fac, he1_fac,
          ← Category.assoc, Scheme.homOfLE_ι])
      hO' hOV_cov hWO' hWOV_cov d
    exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvanV
  let isoO := H_dR_support_iso
    (sX₁ := O.ι ≫ sX) (sX₂ := O.ι ≫ sX)
    (sU₁ := WO.ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ O).ι ≫ sX)
    (j₁ := WO.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl O.toScheme) eWO (Category.id_comp _)
    (by rw [← Category.assoc, openPreimageIso_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact openPreimageIso_hom_homOfLE _)
    hO hO hWO_cov hWO n
  exact @Equiv.subsingleton _ _ isoO.toEquiv hvanO

/-- Stratification (`W ≤ U ≤ X`) for `SupportVanishesLocally`. -/
theorem SupportVanishesLocally.of_strat {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W U : X.Opens} (hWU : W ≤ U)
    (hUcov : Nonempty (FinAffineCover U.toScheme)) {N : ℤ}
    (hXU : SupportVanishesLocally sX U N)
    (hUW : SupportVanishesLocally (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N := by
  intro O hOaff hO hWO n hn
  let CovU := Classical.choice hUcov
  have hUO_cov : Nonempty (FinAffineCover (U ⊓ O).toScheme) := by
    refine ⟨FinAffineCover.ofOpensFamily
      (fun i : Fin CovU.m => (U.ι ''ᵁ CovU.open_ i) ⊓ O)
      (fun i => inf_le_inf_right O
        ((U.ι.image_le_opensRange (CovU.open_ i)).trans_eq U.opensRange_ι))
      (fun i => (U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (CovU.isAffine i)).inf hOaff) ?_⟩
    apply Opens.ext; ext x
    change x ∈ ⨆ i : Fin CovU.m, (U.ι ''ᵁ CovU.open_ i) ⊓ O ↔ x ∈ U ⊓ O
    rw [Opens.mem_iSup]
    constructor
    · rintro ⟨i, ⟨y, _, rfl⟩, hxO⟩; exact ⟨y.2, hxO⟩
    · rintro ⟨hxU, hxO⟩
      let y0 : U.toScheme := ⟨x, hxU⟩
      have hy : y0 ∈ ⨆ i : Fin CovU.m, CovU.open_ i := by rw [CovU.covers]; trivial
      rw [Opens.mem_iSup] at hy
      obtain ⟨i, hi⟩ := hy
      exact ⟨i, ⟨y0, hi, rfl⟩, hxO⟩
  have h1 : Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : U ⊓ O ≤ O))
      (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hUO_cov n) :=
    hXU O hOaff hO hUO_cov n hn
  have h2 : Subsingleton (H_dR_support (j := X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O))
      (sX := (U ⊓ O).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hUO_cov hWO n) := by
    let UO : U.toScheme.Opens := U.ι ⁻¹ᵁ (U ⊓ O)
    let eUO := openPreimageIso (inf_le_left : U ⊓ O ≤ U)
    let eWO_U := openPreimageIso ((inf_le_inf_right O hWU).trans inf_le_left : W ⊓ O ≤ U)
    have hWO_eq : (U.ι ⁻¹ᵁ W) ⊓ UO = U.ι ⁻¹ᵁ (W ⊓ O) := by
      apply Opens.ext; ext y
      change (y.1 ∈ W ∧ (y.1 ∈ U ∧ y.1 ∈ O)) ↔ y.1 ∈ W ∧ y.1 ∈ O
      exact ⟨fun ⟨hw, _, ho⟩ => ⟨hw, ho⟩, fun ⟨hw, ho⟩ => ⟨hw, y.2, ho⟩⟩
    have hUO_cov' : Nonempty (FinAffineCover UO.toScheme) :=
      ⟨pullbackCoverOfIso (Classical.choice hUO_cov) eUO⟩
    have hWO_cov' : Nonempty (FinAffineCover (((U.ι ⁻¹ᵁ W) ⊓ UO).toScheme)) :=
      ⟨pullbackCoverOfIso (Classical.choice hWO) ((U.toScheme.isoOfEq hWO_eq).trans eWO_U)⟩
    let Vcov : Fin CovU.m → UO.toScheme.Opens := fun i => UO.ι ⁻¹ᵁ (CovU.open_ i ⊓ UO)
    have hVcov_aff : ∀ i, IsAffineOpen (Vcov i) := fun i => by
      have hUOaff : IsAffineOpen (CovU.open_ i ⊓ UO) := by
        rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion]
        have himg : U.ι ''ᵁ (CovU.open_ i ⊓ UO) = (U.ι ''ᵁ CovU.open_ i) ⊓ O := by
          apply Opens.ext; ext x
          change (∃ y : U, (y ∈ CovU.open_ i ∧ (y.1 ∈ U ∧ y.1 ∈ O)) ∧ y.1 = x) ↔
            (∃ y : U, y ∈ CovU.open_ i ∧ y.1 = x) ∧ x ∈ O
          constructor
          · rintro ⟨y, ⟨hy1, _, hyO⟩, rfl⟩; exact ⟨⟨y, hy1, rfl⟩, hyO⟩
          · rintro ⟨⟨y, hy1, rfl⟩, hyO⟩; exact ⟨y, ⟨hy1, y.2, hyO⟩, rfl⟩
        rw [himg]
        exact (U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (CovU.isAffine i)).inf hOaff
      rw [← UO.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr inf_le_right]
      exact hUOaff
    let W_UO : UO.toScheme.Opens := UO.ι ⁻¹ᵁ ((U.ι ⁻¹ᵁ W) ⊓ UO)
    have hVcov_top : W_UO ⊔ ⨆ i, Vcov i = ⊤ := by
      apply Opens.ext; ext y
      refine ⟨fun _ => trivial, fun _ => Or.inr ?_⟩
      have hy : (UO.ι y : U.toScheme) ∈ ⨆ i : Fin CovU.m, CovU.open_ i := by
        rw [CovU.covers]; trivial
      rw [Opens.mem_iSup] at hy
      obtain ⟨i, hi⟩ := hy
      exact Opens.mem_iSup.mpr ⟨i, hi, y.2⟩
    let eW_UO := openPreimageIso (inf_le_right : (U.ι ⁻¹ᵁ W) ⊓ UO ≤ UO)
    have hW_UO_cov : Nonempty (FinAffineCover W_UO.toScheme) :=
      ⟨pullbackCoverOfIso (Classical.choice hWO_cov') eW_UO⟩
    have hvan_UO : Subsingleton (H_dR_support (j := W_UO.ι) (sX := UO.ι ≫ U.ι ≫ sX)
        rfl hUO_cov' hW_UO_cov n) := by
      refine H_dR_support_vanish_of_affine_cover (UO.ι ≫ U.ι ≫ sX) Vcov hVcov_aff hVcov_top
        hUO_cov' hW_UO_cov N ?_ n hn
      intro O' hO'aff _ hO' hWO' d hd
      let O_U : U.toScheme.Opens := UO.ι ''ᵁ O'
      have hO_Uaff : IsAffineOpen O_U := UO.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hO'aff
      have hWO'_img : UO.ι ''ᵁ (W_UO ⊓ O') = (U.ι ⁻¹ᵁ W) ⊓ O_U := by
        apply Opens.ext; ext y
        change (∃ z : UO, ((z.1 ∈ U.ι ⁻¹ᵁ W ∧ z.1 ∈ UO) ∧ z ∈ O') ∧ z.1 = y) ↔
          y ∈ U.ι ⁻¹ᵁ W ∧ ∃ z : UO, z ∈ O' ∧ z.1 = y
        constructor
        · rintro ⟨z, ⟨⟨hzW, _⟩, hzO'⟩, rfl⟩; exact ⟨hzW, z, hzO', rfl⟩
        · rintro ⟨hyW, z, hzO', rfl⟩; exact ⟨z, ⟨⟨hyW, z.2⟩, hzO'⟩, rfl⟩
      let eO' : O'.toScheme ≅ O_U.toScheme :=
        IsOpenImmersion.isoOfRangeEq (O'.ι ≫ UO.ι) O_U.ι (by
          have hr : (O'.ι ≫ UO.ι).opensRange = O_U.ι.opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : U.toScheme.Opens => (S : Set U)) hr).trans
              (Scheme.Hom.coe_opensRange _)))
      let eWO' : (W_UO ⊓ O').toScheme ≅ (((U.ι ⁻¹ᵁ W) ⊓ O_U).toScheme) :=
        IsOpenImmersion.isoOfRangeEq ((W_UO ⊓ O').ι ≫ UO.ι) (((U.ι ⁻¹ᵁ W) ⊓ O_U).ι) (by
          have hr : ((W_UO ⊓ O').ι ≫ UO.ι).opensRange = (((U.ι ⁻¹ᵁ W) ⊓ O_U).ι).opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
              hWO'_img]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : U.toScheme.Opens => (S : Set U)) hr).trans
              (Scheme.Hom.coe_opensRange _)))
      have hO_Ucov : Nonempty (FinAffineCover O_U.toScheme) :=
        ⟨pullbackCoverOfIso (Classical.choice hO') eO'.symm⟩
      have hWO_Ucov : Nonempty (FinAffineCover (((U.ι ⁻¹ᵁ W) ⊓ O_U).toScheme)) :=
        ⟨pullbackCoverOfIso (Classical.choice hWO') eWO'.symm⟩
      have hvanU := hUW O_U hO_Uaff hO_Ucov hWO_Ucov d hd
      let iso := H_dR_support_iso
        (sX₁ := O'.ι ≫ UO.ι ≫ U.ι ≫ sX) (sX₂ := O_U.ι ≫ U.ι ≫ sX)
        (sU₁ := (W_UO ⊓ O').ι ≫ UO.ι ≫ U.ι ≫ sX) (sU₂ := ((U.ι ⁻¹ᵁ W) ⊓ O_U).ι ≫ U.ι ≫ sX)
        (j₁ := UO.toScheme.homOfLE (inf_le_right : W_UO ⊓ O' ≤ O'))
        (j₂ := U.toScheme.homOfLE (inf_le_right : (U.ι ⁻¹ᵁ W) ⊓ O_U ≤ O_U))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        eO' eWO'
        (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
        (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
        (by
          rw [← cancel_mono O_U.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
            ← Category.assoc, Scheme.homOfLE_ι])
        hO' hO_Ucov hWO' hWO_Ucov d
      exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvanU
    let eW_to : W_UO.toScheme ≅ (W ⊓ O).toScheme :=
      eW_UO.trans ((U.toScheme.isoOfEq hWO_eq).trans eWO_U)
    have heW_to_fac : eW_to.hom ≫ (W ⊓ O).ι = W_UO.ι ≫ UO.ι ≫ U.ι := by
      dsimp only [eW_to]
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
        openPreimageIso_hom_fac, Scheme.isoOfEq_hom_ι_assoc, openPreimageIso_hom_fac_assoc]
    let isoAll := H_dR_support_iso
      (sX₁ := UO.ι ≫ U.ι ≫ sX) (sX₂ := (U ⊓ O).ι ≫ sX)
      (sU₁ := W_UO.ι ≫ UO.ι ≫ U.ι ≫ sX) (sU₂ := (W ⊓ O).ι ≫ sX)
      (j₁ := W_UO.ι) (j₂ := X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O))
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      eUO eW_to
      (by rw [← Category.assoc, openPreimageIso_hom_fac, Category.assoc])
      (by rw [← Category.assoc, heW_to_fac, Category.assoc, Category.assoc])
      (by
        rw [← cancel_mono (U ⊓ O).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          heW_to_fac, openPreimageIso_hom_fac])
      hUO_cov' hUO_cov hW_UO_cov hWO n
    exact @Equiv.subsingleton _ _ isoAll.toEquiv hvan_UO
  have hcomp : X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O) ≫
      X.homOfLE (inf_le_right : U ⊓ O ≤ O) =
      X.homOfLE (inf_le_right : W ⊓ O ≤ O) := by
    rw [← cancel_mono O.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hstrat := H_dR_support_vanish_of_strat
    (jU := X.homOfLE (inf_le_right : U ⊓ O ≤ O))
    (jW := X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O))
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    hO hUO_cov hWO n h1 h2
  have haux : ∀ (f : (W ⊓ O).toScheme ⟶ O.toScheme)
      (hf : f ≫ O.ι ≫ sX = (W ⊓ O).ι ≫ sX),
      X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O) ≫
        X.homOfLE (inf_le_right : U ⊓ O ≤ O) = f →
      Subsingleton (H_dR_support (j := f) (sX := O.ι ≫ sX) hf hO hWO n) := by
    intro f hf hfeq; subst hfeq; exact hstrat
  exact haux _ _ hcomp

/-! ### Pure-Algebraic Interface `SpecSupportVanishes` -/

/-- Canonical structure morphism `Spec R ⟶ Spec K` of a `K`-algebra `R`. -/
abbrev specHom (K : Type u) [CommRing K] (R : Type u) [CommRing R] [Algebra K R] :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K R))

/-- Open complement `Spec R \ V(fs)` of the closed subset cut out by `fs : Fin m → R`. -/
abbrev specOpen {R : Type u} [CommRing R] {m : ℕ} (fs : Fin m → R) :
    (Spec (CommRingCat.of R)).Opens :=
  ⨆ i : Fin m, PrimeSpectrum.basicOpen (R := R) (fs i)

/-- Supported de Rham cohomology of `Spec R` along `V(fs)` vanishes locally below degree `N`. -/
def SpecSupportVanishes (K : Type u) [CommRing K]
    (R : Type u) [CommRing R] [Algebra K R] {m : ℕ} (fs : Fin m → R) (N : ℤ) : Prop :=
  SupportVanishesLocally (specHom K R) (specOpen fs) N

lemma SpecSupportVanishes.mono {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} {fs : Fin m → R} {N₁ N₂ : ℤ} (hN : N₁ ≤ N₂)
    (h : SpecSupportVanishes K R fs N₂) : SpecSupportVanishes K R fs N₁ :=
  SupportVanishesLocally.mono hN h

private lemma mem_specOpen_iff {R : Type u} [CommRing R] {m : ℕ} (fs : Fin m → R)
    (p : PrimeSpectrum R) :
    p ∈ (specOpen fs : Opens (PrimeSpectrum R)) ↔ ∃ i : Fin m, fs i ∉ p.asIdeal := by
  change p ∈ ⨆ i : Fin m, PrimeSpectrum.basicOpen (fs i) ↔ _
  rw [Opens.mem_iSup]
  rfl

/-- Zero-locus / radical invariance of `SpecSupportVanishes`. -/
lemma SpecSupportVanishes.of_zeroLocus_eq {R : Type u} [CommRing R] [Algebra K R]
    {m₁ m₂ : ℕ} {fs : Fin m₁ → R} {gs : Fin m₂ → R} {N : ℤ}
    (heq : ∀ p : PrimeSpectrum R, (∀ i, fs i ∈ p.asIdeal) ↔ (∀ j, gs j ∈ p.asIdeal))
    (h : SpecSupportVanishes K R fs N) : SpecSupportVanishes K R gs N := by
  have hop : specOpen fs = specOpen gs := by
    apply Opens.ext; ext (p : PrimeSpectrum R)
    change p ∈ (specOpen fs : Opens (PrimeSpectrum R)) ↔ p ∈ (specOpen gs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff, mem_specOpen_iff, ← not_iff_not]
    push Not
    exact heq p
  exact SupportVanishesLocally.congr hop h

/-- Empty zero locus (`1 ∈ Ideal.span (Set.range fs)`): vanishes in all degrees. -/
lemma SpecSupportVanishes.of_one_mem {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} {fs : Fin m → R} {N : ℤ}
    (h1 : (1 : R) ∈ Ideal.span (Set.range fs)) : SpecSupportVanishes K R fs N := by
  have htop : specOpen fs = ⊤ := by
    apply Opens.ext; ext (p : PrimeSpectrum R)
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    change p ∈ (specOpen fs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff]
    by_contra hnot
    push Not at hnot
    have hle : Ideal.span (Set.range fs) ≤ p.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hnot i
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal (hle h1) isUnit_one)
  exact SupportVanishesLocally.congr htop.symm (SupportVanishesLocally.top (specHom K R) N)

/-- Invariance of `SpecSupportVanishes` under `K`-algebra isomorphisms. -/
theorem SpecSupportVanishes.algEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Algebra K R₁] [Algebra K R₂] (e : R₁ ≃ₐ[K] R₂) {m : ℕ} {fs : Fin m → R₁} {N : ℤ}
    (h : SpecSupportVanishes K R₁ fs N) :
    SpecSupportVanishes K R₂ (e ∘ fs) N := by
  let iso : Spec (CommRingCat.of R₂) ≅ Spec (CommRingCat.of R₁) :=
    { hom := Spec.map (CommRingCat.ofHom e.toRingHom)
      inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have h1 : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ := by
          ext x; exact e.apply_symm_apply x
        rw [h1, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp]
        have h1 : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
          ext x; exact e.symm_apply_apply x
        rw [h1, Spec.map_id] }
  have he : iso.hom ≫ specHom K R₁ = specHom K R₂ := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R₂))
    rw [← Spec.map_comp]
    congr 1
    ext k
    exact e.commutes k
  have hpre : iso.hom ⁻¹ᵁ specOpen fs = specOpen (e ∘ fs) := by
    apply Opens.ext; ext (p : PrimeSpectrum R₂)
    change PrimeSpectrum.comap e.toRingHom p ∈ (specOpen fs : Opens (PrimeSpectrum R₁)) ↔
      p ∈ (specOpen (e ∘ fs) : Opens (PrimeSpectrum R₂))
    rw [mem_specOpen_iff, mem_specOpen_iff]
    rfl
  exact SupportVanishesLocally.congr hpre (SupportVanishesLocally.of_iso iso he h)

/-- Principal open cover rule on `Spec R`: if `1 ∈ (fs) + (a_0, …, a_{k-1})` and
`SpecSupportVanishes` holds on every `Localization.Away (a j)`, then it holds on `R`. -/
theorem SpecSupportVanishes.of_cover {R : Type u} [CommRing R] [Algebra K R]
    {m k : ℕ} {fs : Fin m → R} (a : Fin k → R) {N : ℤ}
    (hcov : (1 : R) ∈ Ideal.span (Set.range fs) ⊔ Ideal.span (Set.range a))
    (hloc : ∀ j : Fin k,
      SpecSupportVanishes K (Localization.Away (a j))
        (algebraMap R (Localization.Away (a j)) ∘ fs) N) :
    SpecSupportVanishes K R fs N := by
  let V : Fin k → (Spec (CommRingCat.of R)).Opens := fun j => PrimeSpectrum.basicOpen (a j)
  have hVaff : ∀ j, IsAffineOpen (V j) := fun j =>
    IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) (a j)
  have hVcov : specOpen fs ⊔ ⨆ j, V j = ⊤ := by
    apply Opens.ext; ext (p : PrimeSpectrum R)
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_contra hnot
    change ¬(p ∈ (specOpen fs : Opens (PrimeSpectrum R)) ∨
      p ∈ (specOpen a : Opens (PrimeSpectrum R))) at hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    rw [mem_specOpen_iff] at h1 h2
    push Not at h1 h2
    have hle1 : Ideal.span (Set.range fs) ≤ p.asIdeal := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact h1 i
    have hle2 : Ideal.span (Set.range a) ≤ p.asIdeal := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact h2 j
    exact p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem p.asIdeal ((sup_le hle1 hle2) hcov) isUnit_one)
  refine SupportVanishesLocally.of_affine_cover V hVaff hVcov fun j => ?_
  let iso : (V j).toScheme ≅ Spec (CommRingCat.of (Localization.Away (a j))) :=
    AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of R) (a j)
  have hiso_s : iso.hom ≫ specHom K (Localization.Away (a j)) = (V j).ι ≫ specHom K R := by
    have h1 : specHom K (Localization.Away (a j)) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a j)))) ≫ specHom K R := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (by
        ext c
        exact (IsScalarTower.algebraMap_apply K R (Localization.Away (a j)) c).symm)
    rw [h1, ← Category.assoc, AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap]
  have hpre : iso.hom ⁻¹ᵁ specOpen (algebraMap R (Localization.Away (a j)) ∘ fs) =
      (V j).ι ⁻¹ᵁ specOpen fs := by
    have hcomp : iso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a j)))) =
        (V j).ι := AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) (a j)
    rw [← hcomp, Scheme.Hom.comp_preimage]
    congr 1
    apply Opens.ext; ext (p : PrimeSpectrum (Localization.Away (a j)))
    change p ∈ (specOpen (algebraMap R (Localization.Away (a j)) ∘ fs) :
        Opens (PrimeSpectrum (Localization.Away (a j)))) ↔
      PrimeSpectrum.comap (algebraMap R (Localization.Away (a j))) p ∈
        (specOpen fs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff, mem_specOpen_iff]
    rfl
  exact SupportVanishesLocally.congr hpre
    (SupportVanishesLocally.of_iso iso hiso_s (hloc j))

/-- Single-element stratification rule on `Spec R`:
if supported cohomology vanishes along `V(fs, a)` on `Spec R` AND along `V(fs)` on
`Spec (Localization.Away a)`, then it vanishes along `V(fs)` on `Spec R`! -/
theorem SpecSupportVanishes.of_strat {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} {fs : Fin m → R} (a : R) {N : ℤ}
    (hclosed : SpecSupportVanishes K R (Fin.snoc (α := fun _ => R) fs a) N)
    (hopen : SpecSupportVanishes K (Localization.Away a)
      (algebraMap R (Localization.Away a) ∘ fs) N) :
    SpecSupportVanishes K R fs N := by
  let fs' : Fin (m + 1) → R := Fin.snoc (α := fun _ => R) fs a
  let W := specOpen fs
  let U := specOpen fs'
  have hWU : W ≤ U := by
    refine iSup_le fun i => ?_
    have hi : PrimeSpectrum.basicOpen (fs i) = PrimeSpectrum.basicOpen (fs' i.castSucc) := by
      dsimp only [fs']; rw [Fin.snoc_castSucc]
    rw [hi]
    exact le_iSup (fun j : Fin (m + 1) => PrimeSpectrum.basicOpen (fs' j)) i.castSucc
  have hUcov : Nonempty (FinAffineCover U.toScheme) := by
    refine ⟨FinAffineCover.ofOpensFamily
      (fun j : Fin (m + 1) => (PrimeSpectrum.basicOpen (fs' j) : (Spec (CommRingCat.of R)).Opens))
      (fun j => le_iSup (fun l => PrimeSpectrum.basicOpen (fs' l)) j)
      (fun j => IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) (fs' j)) rfl⟩
  refine SupportVanishesLocally.of_strat hWU hUcov hclosed ?_
  let Da : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen a
  have hDa_le : Da ≤ U := by
    have hlast : Da = PrimeSpectrum.basicOpen (fs' (Fin.last m)) := by
      dsimp only [fs', Da]; rw [Fin.snoc_last]
    rw [hlast]
    exact le_iSup (fun l : Fin (m + 1) => PrimeSpectrum.basicOpen (fs' l)) (Fin.last m)
  let V1 : Fin 1 → U.toScheme.Opens := fun _ => U.ι ⁻¹ᵁ Da
  have hV1aff : ∀ i, IsAffineOpen (V1 i) := fun _ => by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hDa_le]
    exact IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) a
  have hV1cov : (U.ι ⁻¹ᵁ W) ⊔ ⨆ i : Fin 1, V1 i = ⊤ := by
    apply Opens.ext; ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    let p : PrimeSpectrum R := U.ι x
    have hx : p ∈ (specOpen fs' : Opens (PrimeSpectrum R)) := x.2
    rw [mem_specOpen_iff] at hx
    obtain ⟨j, hj⟩ := hx
    refine Fin.lastCases ?_ (fun i hi => ?_) j hj
    · intro hlast
      dsimp only [fs'] at hlast
      rw [Fin.snoc_last] at hlast
      exact Or.inr (Opens.mem_iSup.mpr ⟨0, hlast⟩)
    · dsimp only [fs'] at hi
      rw [Fin.snoc_castSucc] at hi
      exact Or.inl (show p ∈ (specOpen fs : Opens (PrimeSpectrum R)) from
        (mem_specOpen_iff fs p).mpr ⟨i, hi⟩)
  refine SupportVanishesLocally.of_affine_cover V1 hV1aff hV1cov fun _ => ?_
  let iso : (V1 0).toScheme ≅ Spec (CommRingCat.of (Localization.Away a)) :=
    (openPreimageIso hDa_le).trans
      (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of R) a)
  have hiso_fac : iso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))) =
      (V1 0).ι ≫ U.ι := by
    dsimp only [iso]
    rw [Iso.trans_hom, Category.assoc,
      AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap, openPreimageIso_hom_fac]
  have hiso_s : iso.hom ≫ specHom K (Localization.Away a) = (V1 0).ι ≫ U.ι ≫ specHom K R := by
    have h1 : specHom K (Localization.Away a) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))) ≫ specHom K R := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (by
        ext c
        exact (IsScalarTower.algebraMap_apply K R (Localization.Away a) c).symm)
    rw [h1, ← Category.assoc, hiso_fac, Category.assoc]
  have hpre : iso.hom ⁻¹ᵁ specOpen (algebraMap R (Localization.Away a) ∘ fs) =
      (V1 0).ι ⁻¹ᵁ (U.ι ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← hiso_fac, Scheme.Hom.comp_preimage]
    congr 1
    apply Opens.ext; ext (p : PrimeSpectrum (Localization.Away a))
    change p ∈ (specOpen (algebraMap R (Localization.Away a) ∘ fs) :
        Opens (PrimeSpectrum (Localization.Away a))) ↔
      PrimeSpectrum.comap (algebraMap R (Localization.Away a)) p ∈
        (specOpen fs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff, mem_specOpen_iff]
    rfl
  exact SupportVanishesLocally.congr hpre
    (SupportVanishesLocally.of_iso iso hiso_s hopen)

end LocalSupportEngine

section SmoothCI

variable {K : Type u} [Field K] [CharZero K]

/-- Smooth complete intersection on `Spec R` (`IsPermRegular` + free `Ω¹`-basis extending `dt_j`). -/
theorem SpecSupportVanishes.of_permRegular {R : Type u} [CommRing R] [Algebra K R]
    {c r : ℕ} (t : Fin c → R) (hreg : IsPermRegular R t)
    (b : Module.Basis (Fin c ⊕ Fin r) R (KaehlerDifferential K R))
    (hb : ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K R (t j)) :
    SpecSupportVanishes K R t (2 * (c : ℤ)) := by
  let X := Spec (CommRingCat.of R)
  let sX := specHom K R
  let eSec : R ≃ₐ[K] Sec sX ⊤ :=
    { toRingEquiv := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
      commutes' := fun k => by
        change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv).hom (algebraMap K R k) =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ ⊤ (le_preimage_top sX ⊤)).hom k
        have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K R))
        have happ : sX.appLE ⊤ ⊤ (le_preimage_top sX ⊤) = sX.appTop := Scheme.Hom.appLE_eq_app _
        rw [happ]
        exact congrArg (fun φ => φ.hom k) hnat }
  let tSec : Fin c → Sec sX ⊤ := fun j => eSec (t j)
  have hregSec : IsPermRegular (Sec sX ⊤) tSec :=
    IsPermRegular.ringEquiv eSec.toRingEquiv hreg
  let _ : Algebra R (Sec sX ⊤) := eSec.toRingHom.toAlgebra
  have _ : IsScalarTower K R (Sec sX ⊤) :=
    IsScalarTower.of_algebraMap_eq fun k => (eSec.commutes k).symm
  let eR : R ≃ₐ[R] Sec sX ⊤ :=
    { toRingEquiv := eSec.toRingEquiv
      commutes' := fun _ => rfl }
  have _ : Algebra.FormallyEtale R (Sec sX ⊤) := Algebra.FormallyEtale.of_equiv eR
  let bSec : Module.Basis (Fin c ⊕ Fin r) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)) :=
    (b.baseChange (Sec sX ⊤)).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R (Sec sX ⊤))
  have hbSec : ∀ j : Fin c, bSec (Sum.inl j) = KaehlerDifferential.D K (Sec sX ⊤) (tSec j) := by
    intro j
    simp only [bSec, Module.Basis.map_apply, Module.Basis.baseChange_apply, hb j]
    have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K R
      (Sec sX ⊤) (t j)
    exact ((LinearEquiv.symm_apply_eq _).mp h1).symm
  have hWtop : specOpen t ⊓ (⊤ : X.Opens) = ⨆ j : Fin c, X.basicOpen (secToΓ sX ⊤ (tSec j)) := by
    rw [inf_top_eq]
    apply iSup_congr fun j => ?_
    exact (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of R) (t j)).symm
  let _ : LinearOrder (Fin c ⊕ Fin r) :=
    LinearOrder.lift' (finSumFinEquiv (m := c) (n := r)) finSumFinEquiv.injective
  intro O hOaff hO hWO n hn
  exact H_dR_support_vanish_of_permRegular_open sX (isAffineOpen_top X) tSec hregSec bSec hbSec
    hWtop hOaff le_top hO hWO n hn

end SmoothCI

/-! ## Section 2: Polynomial, Squarefree, Localization, and `Poly3` Algebra Toolkit -/

section AlgebraToolkit

open scoped Polynomial BigOperators

/-- The empty sequence `Fin 0 → R` is trivially permutably regular. -/
lemma IsPermRegular.empty {R : Type u} [CommRing R] :
    IsPermRegular R (Fin.elim0 : Fin 0 → R) :=
  fun _ i => Fin.elim0 i

/-- Scaling a permutable regular sequence by units preserves permutable regularity. -/
lemma IsPermRegular.mul_units {R : Type u} [CommRing R] {c : ℕ} {t : Fin c → R}
    (ht : IsPermRegular R t) (u : Fin c → Rˣ) :
    IsPermRegular R (fun i => (u i : R) * t i) := by
  have hspan : ∀ S : Finset (Fin c),
      Ideal.span ((fun i => (u i : R) * t i) '' (S : Set (Fin c))) =
        Ideal.span (t '' (S : Set (Fin c))) := fun S => by
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨j, hj, rfl⟩
      exact Ideal.mul_mem_left _ (u j : R) (Ideal.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      have h1 : t j = (↑(u j)⁻¹ : R) * ((u j : R) * t j) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  intro S i hi x hx
  rw [hspan S] at hx ⊢
  have hx' : t i * x ∈ Ideal.span (t '' (S : Set (Fin c))) := by
    have h1 : t i * x = (↑(u i)⁻¹ : R) * ((u i : R) * t i * x) := by
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1]
    exact Ideal.mul_mem_left _ _ hx
  exact ht S i hi x hx'

/-- In an integral domain, if `a ≠ 0`, `b ≠ 0`, and `b` is regular mod `(a)`,
then `![a, b]` is permutably regular. -/
theorem IsPermRegular.of_domain_snoc2 {R : Type u} [CommRing R] [IsDomain R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : ∀ x : R, b * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R)) :
    IsPermRegular R ![a, b] := by
  refine IsPermRegular.of_coprime_mul ha hb fun x y hxy => ?_
  have hy : y ∈ Ideal.span ({a} : Set R) := hba y (Ideal.mem_span_singleton.mpr ⟨x, hxy.symm⟩)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hy
  refine ⟨q, mul_left_cancel₀ ha ?_⟩
  calc a * x = b * y := hxy
    _ = b * (a * q) := by rw [hq]
    _ = a * (b * q) := by ring

/-- In an integral domain, if `![a, b]` is permutably regular, `h ≠ 0`, and `h` is regular
mod `(a)`, mod `(b)`, and mod `(a, b)`, then `![a, b, h]` is permutably regular. -/
theorem IsPermRegular.of_domain_snoc3 {R : Type u} [CommRing R] [IsDomain R] {a b h : R}
    (hab : IsPermRegular R ![a, b]) (hh : h ≠ 0)
    (hha : ∀ x : R, h * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R))
    (hhb : ∀ x : R, h * x ∈ Ideal.span ({b} : Set R) → x ∈ Ideal.span ({b} : Set R))
    (hhab : ∀ x : R, h * x ∈ Ideal.span ({a, b} : Set R) → x ∈ Ideal.span ({a, b} : Set R)) :
    IsPermRegular R ![a, b, h] := by
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : (1 : R) ∈ Ideal.span (![a, b] '' ((∅ : Finset (Fin 2)) : Set (Fin 2))) :=
      hab ∅ 0 (by simp) 1 (by simp [h0])
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hb0 : b ≠ 0 := by
    intro h0
    have h1 : (1 : R) ∈ Ideal.span (![a, b] '' ((∅ : Finset (Fin 2)) : Set (Fin 2))) :=
      hab ∅ 1 (by simp) 1 (by simp [h0])
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have h_a_mod_b : ∀ x : R, a * x ∈ Ideal.span ({b} : Set R) → x ∈ Ideal.span ({b} : Set R) := by
    intro x hx
    have hx' : ![a, b] 0 * x ∈ Ideal.span (![a, b] '' (({1} : Finset (Fin 2)) : Set (Fin 2))) := by
      simpa using hx
    have hres := hab {1} 0 (by decide) x hx'
    simpa using hres
  have h_b_mod_a : ∀ x : R, b * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R) := by
    intro x hx
    have hx' : ![a, b] 1 * x ∈ Ideal.span (![a, b] '' (({0} : Finset (Fin 2)) : Set (Fin 2))) := by
      simpa using hx
    have hres := hab {0} 1 (by decide) x hx'
    simpa using hres
  have h_a_mod_h : ∀ x : R, a * x ∈ Ideal.span ({h} : Set R) → x ∈ Ideal.span ({h} : Set R) := by
    intro x hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have hy' : y ∈ Ideal.span ({a} : Set R) := hha y (Ideal.mem_span_singleton.mpr ⟨x, hy.symm⟩)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hy'
    refine Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ ha0 ?_⟩
    calc a * x = h * y := hy
      _ = h * (a * q) := by rw [hq]
      _ = a * (h * q) := by ring
  have h_b_mod_h : ∀ x : R, b * x ∈ Ideal.span ({h} : Set R) → x ∈ Ideal.span ({h} : Set R) := by
    intro x hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have hy' : y ∈ Ideal.span ({b} : Set R) := hhb y (Ideal.mem_span_singleton.mpr ⟨x, hy.symm⟩)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hy'
    refine Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ hb0 ?_⟩
    calc b * x = h * y := hy
      _ = h * (b * q) := by rw [hq]
      _ = b * (h * q) := by ring
  have h_a_mod_bh : ∀ x : R, a * x ∈ Ideal.span ({b, h} : Set R) →
      x ∈ Ideal.span ({b, h} : Set R) := by
    intro x hx
    rw [Ideal.mem_span_pair] at hx ⊢
    obtain ⟨w₁, w₂, hw⟩ := hx
    have hw₂ : h * w₂ ∈ Ideal.span ({a, b} : Set R) := by
      rw [Ideal.mem_span_pair]
      exact ⟨x, -w₁, by linear_combination -hw⟩
    obtain ⟨u₁, u₂, hu⟩ := Ideal.mem_span_pair.mp (hhab w₂ hw₂)
    have hbx : a * (x - h * u₁) ∈ Ideal.span ({b} : Set R) := by
      refine Ideal.mem_span_singleton.mpr ⟨w₁ + h * u₂, ?_⟩
      linear_combination -hw - h * hu
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (h_a_mod_b _ hbx)
    exact ⟨q, u₁, by linear_combination -hq⟩
  have h_b_mod_ah : ∀ x : R, b * x ∈ Ideal.span ({a, h} : Set R) →
      x ∈ Ideal.span ({a, h} : Set R) := by
    intro x hx
    rw [Ideal.mem_span_pair] at hx ⊢
    obtain ⟨w₁, w₂, hw⟩ := hx
    have hw₂ : h * w₂ ∈ Ideal.span ({a, b} : Set R) := by
      rw [Ideal.mem_span_pair]
      exact ⟨-w₁, x, by linear_combination -hw⟩
    obtain ⟨u₁, u₂, hu⟩ := Ideal.mem_span_pair.mp (hhab w₂ hw₂)
    have hax : b * (x - h * u₂) ∈ Ideal.span ({a} : Set R) := by
      refine Ideal.mem_span_singleton.mpr ⟨w₁ + h * u₁, ?_⟩
      linear_combination -hw - h * hu
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (h_b_mod_a _ hax)
    exact ⟨q, u₂, by linear_combination -hq⟩
  intro S i hi x hx
  fin_cases i
  · have hi0 : (0 : Fin 3) ∉ S := hi
    change a * x ∈ Ideal.span (![a, b, h] '' (S : Set (Fin 3))) at hx
    by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {1, 2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have hset : (![a, b, h] '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) = {b, h} := by
        ext z; simp
      rw [hset] at hx ⊢
      exact h_a_mod_bh x hx
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have hset : (![a, b, h] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by ext z; simp
      rw [hset] at hx ⊢
      exact h_a_mod_b x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have hset : (![a, b, h] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {h} := by ext z; simp
      rw [hset] at hx ⊢
      exact h_a_mod_h x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left ha0
  · have hi1 : (1 : Fin 3) ∉ S := hi
    change b * x ∈ Ideal.span (![a, b, h] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {0, 2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have hset : (![a, b, h] '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) = {a, h} := by
        ext z; simp
      rw [hset] at hx ⊢
      exact h_b_mod_ah x hx
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have hset : (![a, b, h] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by ext z; simp
      rw [hset] at hx ⊢
      exact h_b_mod_a x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have hset : (![a, b, h] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {h} := by ext z; simp
      rw [hset] at hx ⊢
      exact h_b_mod_h x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left hb0
  · have hi2 : (2 : Fin 3) ∉ S := hi
    change h * x ∈ Ideal.span (![a, b, h] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S
    · have hS : S = {0, 1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have hset : (![a, b, h] '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) = {a, b} := by
        ext z; simp
      rw [hset] at hx ⊢
      exact hhab x hx
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have hset : (![a, b, h] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by ext z; simp
      rw [hset] at hx ⊢
      exact hha x hx
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have hset : (![a, b, h] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by ext z; simp
      rw [hset] at hx ⊢
      exact hhb x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left hh

/-- Over a char-0 field `F`, every irreducible polynomial has positive degree. -/
lemma natDegree_pos_of_irreducible {F : Type u} [Field F] {r : F[X]} (hr : Irreducible r) :
    0 < r.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 => hr.not_isUnit ?_
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
  exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc => hr.ne_zero (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))

/-- Over a char-0 field `F`, every irreducible polynomial is coprime to its derivative. -/
lemma irreducible_isCoprime_derivative {F : Type u} [Field F] [CharZero F] {r : F[X]}
    (hr : Irreducible r) : IsCoprime r r.derivative := by
  have hdeg : 0 < r.natDegree := natDegree_pos_of_irreducible hr
  have hder_ne : r.derivative ≠ 0 := by
    intro h0
    have hc : r.derivative.coeff (r.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative] at hc
    have hsub : r.natDegree - 1 + 1 = r.natDegree := Nat.sub_add_cancel hdeg
    have hcast : ((r.natDegree - 1 : ℕ) : F) + 1 = (r.natDegree : F) := by
      exact_mod_cast hsub
    rw [hsub, hcast] at hc
    have hlc : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr.ne_zero
    have hnat : ((r.natDegree : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg)
    exact mul_ne_zero hlc hnat hc
  have hnot_dvd : ¬(r ∣ r.derivative) := by
    intro hdvd
    have hle : r.natDegree ≤ r.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt : r.derivative.natDegree < r.natDegree :=
      Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg)
    exact not_lt_of_ge hle hlt
  exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hr).coprime_iff_not_dvd.mpr hnot_dvd

/-- Over a char-0 field `F`, every nonzero polynomial `p : F[X]` admits a monic squarefree part
`q : F[X]` (`IsCoprime q q.derivative`, `q ∣ p`, and `p ∣ q ^ N` for some `N`). -/
theorem exists_sqfreePart {F : Type u} [Field F] [CharZero F] (p : F[X]) (hp : p ≠ 0) :
    ∃ (q : F[X]) (N : ℕ), q.Monic ∧ IsCoprime q q.derivative ∧ q ∣ p ∧ p ∣ q ^ N ∧
      q.natDegree ≤ p.natDegree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h0 : d = 0
    · refine ⟨1, 0, Polynomial.monic_one, isCoprime_one_left, one_dvd p, ?_, by simp⟩
      have hunit : IsUnit p := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero (hn.trans h0)]
        exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc => hp (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (hn.trans h0), hc, map_zero])))
      simpa using hunit.dvd
    · have hnotu : ¬IsUnit p := fun hu => h0 (hn.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
      obtain ⟨r0, hr0_irr, hr0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hp
      let r : F[X] := Polynomial.C r0.leadingCoeff⁻¹ * r0
      have hr_monic : r.Monic := Polynomial.monic_mul_leadingCoeff_inv hr0_irr.ne_zero |> fun h => by
        rwa [mul_comm] at h
      let uinv : F[X]ˣ :=
        (Polynomial.isUnit_C.mpr (Ne.isUnit (inv_ne_zero
          (Polynomial.leadingCoeff_ne_zero.mpr hr0_irr.ne_zero)))).unit
      have huinv : (uinv : F[X]) = Polynomial.C r0.leadingCoeff⁻¹ := IsUnit.unit_spec _
      have hr_assoc : Associated r0 r := ⟨uinv, by rw [huinv]; dsimp only [r]; ring⟩
      have hr_irr : Irreducible r := hr_assoc.irreducible hr0_irr
      have hr_dvd : r ∣ p := hr_assoc.dvd_iff_dvd_left.mp hr0_dvd
      obtain ⟨p₁, hp₁⟩ := hr_dvd
      have hp₁_ne : p₁ ≠ 0 := fun h => hp (by rw [hp₁, h, mul_zero])
      have hr_deg : 0 < r.natDegree := natDegree_pos_of_irreducible hr_irr
      have hp₁_deg : p₁.natDegree < d := by
        rw [← hn, hp₁, Polynomial.natDegree_mul hr_irr.ne_zero hp₁_ne]
        omega
      obtain ⟨q₁, N₁, hq₁_mon, hq₁_cop, hq₁_dvd, hp₁_dvd, hq₁_deg⟩ :=
        ih p₁.natDegree hp₁_deg p₁ hp₁_ne rfl
      by_cases hrq : r ∣ q₁
      · refine ⟨q₁, N₁ + 1, hq₁_mon, hq₁_cop, hq₁_dvd.trans ⟨r, by rw [hp₁, mul_comm]⟩, ?_,
          hq₁_deg.trans (le_of_lt hp₁_deg)⟩
        rw [hp₁, pow_succ']
        exact mul_dvd_mul hrq hp₁_dvd
      · have hcop_rq : IsCoprime r q₁ :=
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr).coprime_iff_not_dvd.mpr hrq
        have hcop_rr' : IsCoprime r r.derivative := irreducible_isCoprime_derivative hr_irr
        have hcop_der : IsCoprime (r * q₁) (r * q₁).derivative := by
          rw [Polynomial.derivative_mul]
          refine IsCoprime.mul_left ?_ ?_
          · obtain ⟨a, b, hab⟩ := hcop_rr'.mul_right hcop_rq
            exact ⟨a - b * q₁.derivative, b, by linear_combination hab⟩
          · obtain ⟨a, b, hab⟩ := hcop_rq.symm.mul_right hq₁_cop
            exact ⟨a - b * r.derivative, b, by linear_combination hab⟩
        refine ⟨r * q₁, N₁ + 1, hr_monic.mul hq₁_mon, hcop_der, ?_, ?_, ?_⟩
        · rw [hp₁]
          exact mul_dvd_mul_left r hq₁_dvd
        · rw [hp₁, mul_pow, pow_succ', pow_succ']
          have h1 : r ∣ r * r ^ N₁ := dvd_mul_right r _
          have h2 : p₁ ∣ q₁ * q₁ ^ N₁ := hp₁_dvd.trans (dvd_mul_left _ _)
          exact mul_dvd_mul h1 h2
        · rw [← hn, hp₁, Polynomial.natDegree_mul hr_monic.ne_zero hq₁_mon.ne_zero,
            Polynomial.natDegree_mul hr_monic.ne_zero hp₁_ne]
          omega

/-- Binary splitting of a monic separable polynomial over a field:
either degree 0 (`q = 1`), irreducible, or splits into two strictly smaller coprime monic
separable factors. -/
theorem monic_separable_split {F : Type u} [Field F] {q : F[X]}
    (hq : q.Monic) (hcop : IsCoprime q q.derivative) :
    q.natDegree = 0 ∨ Irreducible q ∨
      ∃ q₁ q₂ : F[X], q₁.Monic ∧ q₂.Monic ∧ q = q₁ * q₂ ∧
        q₁.natDegree < q.natDegree ∧ q₂.natDegree < q.natDegree ∧
        IsCoprime q₁ q₂ ∧ IsCoprime q₁ q₁.derivative ∧ IsCoprime q₂ q₂.derivative := by
  by_cases h0 : q.natDegree = 0
  · exact Or.inl h0
  by_cases hirr : Irreducible q
  · exact Or.inr (Or.inl hirr)
  refine Or.inr (Or.inr ?_)
  have hnotu : ¬IsUnit q := fun hu => h0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨a, b, hab, ha, hb⟩ := hirr hnotu
  have ha_ne : a ≠ 0 := fun h => hq.ne_zero (by rw [hab, h, zero_mul])
  have hb_ne : b ≠ 0 := fun h => hq.ne_zero (by rw [hab, h, mul_zero])
  let q₁ : F[X] := Polynomial.C a.leadingCoeff⁻¹ * a
  let q₂ : F[X] := Polynomial.C b.leadingCoeff⁻¹ * b
  have hq₁ : q₁.Monic := by
    simpa [q₁, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv ha_ne
  have hq₂ : q₂.Monic := by
    simpa [q₂, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hb_ne
  have hlc_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hq.leadingCoeff]
  have hprod : q = q₁ * q₂ := by
    dsimp only [q₁, q₂]
    calc q = a * b := hab
      _ = Polynomial.C (a.leadingCoeff⁻¹ * b.leadingCoeff⁻¹) * (a * b) := by
          rw [← mul_inv, hlc_mul, inv_one, map_one, one_mul]
      _ = Polynomial.C a.leadingCoeff⁻¹ * a * (Polynomial.C b.leadingCoeff⁻¹ * b) := by
          rw [map_mul]; ring
  have hq₁_pos : 0 < q₁.natDegree := by
    by_contra hle
    have hdeg0 : a.natDegree = 0 := by
      have : q₁.natDegree = a.natDegree := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha_ne))]
      omega
    exact ha (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc => ha_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]))))
  have hq₂_pos : 0 < q₂.natDegree := by
    by_contra hle
    have hdeg0 : b.natDegree = 0 := by
      have : q₂.natDegree = b.natDegree := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb_ne))]
      omega
    exact hb (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc => hb_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]))))
  have hdeg_add : q.natDegree = q₁.natDegree + q₂.natDegree := by
    rw [hprod, Polynomial.natDegree_mul hq₁.ne_zero hq₂.ne_zero]
  have hcop' : IsCoprime (q₁ * q₂) (q₁.derivative * q₂ + q₁ * q₂.derivative) := by
    rwa [hprod, Polynomial.derivative_mul] at hcop
  have hcop1 : IsCoprime q₁ (q₁.derivative * q₂ + q₁ * q₂.derivative) := hcop'.of_mul_left_left
  have hcop1' : IsCoprime q₁ (q₁.derivative * q₂) := by
    obtain ⟨u, v, huv⟩ := hcop1
    exact ⟨u + v * q₂.derivative, v, by linear_combination huv⟩
  have hcop2 : IsCoprime q₂ (q₁.derivative * q₂ + q₁ * q₂.derivative) := hcop'.of_mul_left_right
  have hcop2' : IsCoprime q₂ (q₁ * q₂.derivative) := by
    obtain ⟨u, v, huv⟩ := hcop2
    exact ⟨u + v * q₁.derivative, v, by linear_combination huv⟩
  exact ⟨q₁, q₂, hq₁, hq₂, hprod, by omega, by omega,
    hcop1'.of_mul_right_right, hcop1'.of_mul_right_left, hcop2'.of_mul_right_right⟩

/-- Lifting a monic polynomial along a surjective ring hom preserves monicity. -/
lemma exists_monic_lift_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {q : B[X]} (hq : q.Monic) :
    ∃ Q : A[X], Q.Monic ∧ Q.map f = q := by
  classical
  let d := q.natDegree
  have hchoose : ∀ n : ℕ, ∃ a : A, f a = q.coeff n := fun n => hf (q.coeff n)
  choose g hg using hchoose
  let Q' : A[X] := ∑ i ∈ Finset.range d, Polynomial.monomial i (g i) + Polynomial.monomial d 1
  have hQ'_coeff : ∀ n : ℕ, Q'.coeff n = if n = d then 1 else if n < d then g n else 0 := by
    intro n
    have hsum_coeff : (∑ i ∈ Finset.range d, Polynomial.monomial i (g i)).coeff n =
        ∑ i ∈ Finset.range d, (Polynomial.monomial i (g i)).coeff n :=
      map_sum (Polynomial.lcoeff A n) _ _
    rw [Polynomial.coeff_add, hsum_coeff, Polynomial.coeff_monomial_apply]
    simp_rw [Polynomial.coeff_monomial_apply]
    by_cases hnd : n = d
    · rw [hnd]
      have hsum0 : ∑ i ∈ Finset.range d, (if i = d then g i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne : i ≠ d := ne_of_lt (Finset.mem_range.mp hi)
          simp only [hne, ↓reduceIte]
      simp only [hsum0, ↓reduceIte, zero_add]
    · have hdn : d ≠ n := Ne.symm hnd
      by_cases hlt : n < d
      · have hsum1 : ∑ i ∈ Finset.range d, (if i = n then g i else 0) = g n := by
          rw [Finset.sum_ite_eq' (Finset.range d) n g]
          have hmem : n ∈ Finset.range d := Finset.mem_range.mpr hlt
          simp only [hmem, ↓reduceIte]
        simp only [hnd, hdn, hlt, ↓reduceIte, hsum1, add_zero]
      · have hsum0 : ∑ i ∈ Finset.range d, (if i = n then g i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hne : i ≠ n := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi)
              (le_of_not_gt hlt))
            simp only [hne, ↓reduceIte]
        simp only [hnd, hdn, hlt, ↓reduceIte, hsum0, add_zero]
  have hQ'_deg : Q'.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hnd : n ≠ d := ne_of_gt hn
    have hlt : ¬(n < d) := not_lt.mpr (le_of_lt hn)
    rw [hQ'_coeff]
    simp only [hnd, hlt, ↓reduceIte]
  have hQ'_monic : Q'.Monic := by
    by_cases hnt : Nontrivial A
    · have hQ'_deg_eq : Q'.natDegree = d := by
        refine le_antisymm hQ'_deg (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [hQ'_coeff]
        simp only [↓reduceIte]
        exact one_ne_zero
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ'_deg_eq, hQ'_coeff]
      simp only [↓reduceIte]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  refine ⟨Q', hQ'_monic, ?_⟩
  ext n
  rw [Polynomial.coeff_map, hQ'_coeff]
  by_cases hnd : n = d
  · subst hnd
    simp only [↓reduceIte, map_one]
    exact hq.leadingCoeff.symm
  · by_cases hlt : n < d
    · simp only [hnd, hlt, ↓reduceIte, hg n]
    · simp only [hnd, hlt, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hnd))).symm

/-- Clearing denominators of a polynomial over `FractionRing B` to `B[X]`. -/
lemma exists_clear_denom_poly {B : Type u} [CommRing B] [IsDomain B] (p : (FractionRing B)[X]) :
    ∃ (c : B) (P : B[X]), c ≠ 0 ∧
      P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p := by
  classical
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (S := FractionRing B)
    (nonZeroDivisors B) p.support p.coeff
  have hc_ne : (c : B) ≠ 0 := nonZeroDivisors.ne_zero c.2
  have hcoeff : ∀ n : ℕ, ∃ a : B, algebraMap B (FractionRing B) a =
      algebraMap B (FractionRing B) (c : B) * p.coeff n := by
    intro n
    by_cases hn : n ∈ p.support
    · obtain ⟨a, ha⟩ := hc n hn
      exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
    · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      exact ⟨0, by simp [hp0]⟩
  choose coeffB hcoeffB using hcoeff
  let P : B[X] := ∑ n ∈ p.support, Polynomial.monomial n (coeffB n)
  refine ⟨(c : B), P, hc_ne, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hsum_coeff : P.coeff n = ∑ i ∈ p.support, (Polynomial.monomial i (coeffB i)).coeff n :=
    map_sum (Polynomial.lcoeff B n) _ _
  rw [hsum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_ite_eq' p.support n coeffB]
    simp only [hn, ↓reduceIte, hcoeffB n]
  · rw [Finset.sum_ite_eq' p.support n coeffB]
    simp only [hn, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]

/-- Clearing denominators of a MONIC polynomial over `FractionRing B` so that `P.leadingCoeff = c`. -/
lemma exists_clear_denom_poly_monic {B : Type u} [CommRing B] [IsDomain B]
    {p : (FractionRing B)[X]} (hp : p.Monic) :
    ∃ (c : B) (P : B[X]), c ≠ 0 ∧ P.leadingCoeff = c ∧ P.natDegree = p.natDegree ∧
      P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p := by
  obtain ⟨c, P, hc, hmap⟩ := exists_clear_denom_poly p
  have hinj : Function.Injective (algebraMap B (FractionRing B)) :=
    IsFractionRing.injective B (FractionRing B)
  have hcF : algebraMap B (FractionRing B) c ≠ 0 := by
    intro h0; exact hc (hinj (by simpa using h0))
  have hdeg : P.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hmap, Polynomial.natDegree_C_mul hcF]
  have hlc : P.leadingCoeff = c := by
    apply hinj
    have h1 : (P.map (algebraMap B (FractionRing B))).coeff P.natDegree =
        algebraMap B (FractionRing B) P.leadingCoeff := Polynomial.coeff_map _ _
    rw [← h1, hmap, hdeg, Polynomial.coeff_C_mul]
    change algebraMap B (FractionRing B) c * p.leadingCoeff = algebraMap B (FractionRing B) c
    rw [hp.leadingCoeff, mul_one]
  exact ⟨c, P, hc, hlc, hdeg, hmap⟩

/-- `Localization.Away (Polynomial.C s) B[X] ≃ₐ[B[X]] (Localization.Away s)[X]`. -/
lemma isLocalization_polynomial_away (B : Type u) [CommRing B] (s : B) :
    let _ : Algebra B[X] (Localization.Away s)[X] :=
      (Polynomial.mapRingHom (algebraMap B (Localization.Away s))).toAlgebra
    IsLocalization.Away (Polynomial.C s) (Localization.Away s)[X] := by
  classical
  let φ : B[X] →+* (Localization.Away s)[X] :=
    Polynomial.mapRingHom (algebraMap B (Localization.Away s))
  let _ : Algebra B[X] (Localization.Away s)[X] := φ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    change IsUnit (φ (Polynomial.C s ^ k))
    rw [map_pow]
    refine IsUnit.pow k ?_
    dsimp only [φ]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
    exact Polynomial.isUnit_C.mpr (IsLocalization.Away.algebraMap_isUnit s)
  · intro q
    have hcoeff : ∀ n : ℕ, ∃ (k : ℕ) (a : B),
        q.coeff n * algebraMap B (Localization.Away s) s ^ k =
          algebraMap B (Localization.Away s) a :=
      fun n => IsLocalization.Away.surj s (q.coeff n)
    choose kfun afun hfun using hcoeff
    let M : ℕ := q.support.sup kfun
    let P : B[X] := ∑ n ∈ q.support, Polynomial.monomial n (afun n * s ^ (M - kfun n))
    refine ⟨⟨P, ⟨Polynomial.C s ^ M, M, rfl⟩⟩, ?_⟩
    change q * φ (Polynomial.C s ^ M) = φ P
    ext n
    rw [map_pow]
    dsimp only [φ]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C, ← map_pow, Polynomial.coeff_mul_C,
      Polynomial.coeff_map]
    have hsum_coeff : P.coeff n =
        ∑ i ∈ q.support, (Polynomial.monomial i (afun i * s ^ (M - kfun i))).coeff n :=
      map_sum (Polynomial.lcoeff B n) _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_monomial_apply]
    by_cases hn : n ∈ q.support
    · rw [Finset.sum_ite_eq' q.support n (fun i => afun i * s ^ (M - kfun i))]
      simp only [hn, ↓reduceIte, map_mul, map_pow]
      have hkle : kfun n ≤ M := Finset.le_sup hn
      calc q.coeff n * algebraMap B (Localization.Away s) s ^ M
          = q.coeff n * (algebraMap B (Localization.Away s) s ^ kfun n *
              algebraMap B (Localization.Away s) s ^ (M - kfun n)) := by
            rw [← pow_add, Nat.add_sub_cancel' hkle]
        _ = (q.coeff n * algebraMap B (Localization.Away s) s ^ kfun n) *
              algebraMap B (Localization.Away s) s ^ (M - kfun n) := by ring
        _ = algebraMap B (Localization.Away s) (afun n) *
              algebraMap B (Localization.Away s) s ^ (M - kfun n) := by rw [hfun n]
    · rw [Finset.sum_ite_eq' q.support n (fun i => afun i * s ^ (M - kfun i))]
      simp only [hn, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hn, zero_mul]
  · intro x y hxy
    have hcoeff : ∀ n : ℕ, ∃ k : ℕ, s ^ k * x.coeff n = s ^ k * y.coeff n := by
      intro n
      have hn : algebraMap B (Localization.Away s) (x.coeff n) =
          algebraMap B (Localization.Away s) (y.coeff n) := by
        have h0 := congrArg (fun p : (Localization.Away s)[X] => p.coeff n) hxy
        simpa [φ] using h0
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
        (Localization.Away s)).mp hn
      exact ⟨k, hk⟩
    choose kfun hkfun using hcoeff
    let M : ℕ := (x.support ∪ y.support).sup kfun
    refine ⟨⟨Polynomial.C s ^ M, M, rfl⟩, ?_⟩
    ext n
    change (Polynomial.C s ^ M * x).coeff n = (Polynomial.C s ^ M * y).coeff n
    rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    by_cases hn : n ∈ x.support ∪ y.support
    · have hkle : kfun n ≤ M := Finset.le_sup hn
      have hpow : s ^ M = s ^ (M - kfun n) * s ^ kfun n := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      rw [hpow, mul_assoc, mul_assoc, hkfun n]
    · rw [Finset.mem_union, not_or] at hn
      rw [Polynomial.notMem_support_iff.mp hn.1, Polynomial.notMem_support_iff.mp hn.2]

/-- Bézout elimination in `B[X]` for any UFD `B`: coprime `f, g : B[X]` satisfy
`u * f + v * g = C r` for some nonzero `r : B`. -/
theorem bezout_elim_ufd {B : Type u} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    [NormalizationMonoid B] {f g : B[X]} (hfg : IsRelPrime f g) :
    ∃ (u v : B[X]) (r : B), r ≠ 0 ∧ u * f + v * g = Polynomial.C r := by
  classical
  let _ : NormalizedGCDMonoid B := UniqueFactorizationMonoid.toNormalizedGCDMonoid B
  let F := FractionRing B
  let fF : F[X] := f.map (algebraMap B F)
  let gF : F[X] := g.map (algebraMap B F)
  let d : F[X] := EuclideanDomain.gcd fF gF
  have hd_ne : d ≠ 0 := by
    intro h0
    have hf0 : fF = 0 := eq_zero_of_zero_dvd (h0 ▸ EuclideanDomain.gcd_dvd_left fF gF)
    have hg0 : gF = 0 := eq_zero_of_zero_dvd (h0 ▸ EuclideanDomain.gcd_dvd_right fF gF)
    have hinj := Polynomial.map_injective (algebraMap B F) (IsFractionRing.injective B F)
    have hfB : f = 0 := hinj (by simpa [fF] using hf0)
    have hgB : g = 0 := hinj (by simpa [gF] using hg0)
    have hu : IsUnit (0 : B[X]) := hfg (hfB ▸ dvd_rfl) (hgB ▸ dvd_rfl)
    exact not_isUnit_zero hu
  have hd_deg : d.natDegree = 0 := by
    by_contra hpos
    obtain ⟨c, D, hc, hDmap⟩ := exists_clear_denom_poly d
    have hinj : Function.Injective (algebraMap B F) := IsFractionRing.injective B F
    have hcF : algebraMap B F c ≠ 0 := fun h0 => hc (hinj (by simpa using h0))
    have hD_deg : D.natDegree = d.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective hinj, hDmap, Polynomial.natDegree_C_mul hcF]
    let P := D.primPart
    have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_primPart D
    have hP_deg : P.natDegree = d.natDegree := (Polynomial.natDegree_primPart D).trans hD_deg
    have hP_map_dvd : P.map (algebraMap B F) ∣ d := by
      have hD_eq := Polynomial.eq_C_content_mul_primPart D
      have hD_ne : D ≠ 0 := fun h => hpos (hD_deg ▸ by simp [h])
      have hcont_ne : D.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hD_ne
      have hcontF : algebraMap B F D.content ≠ 0 := fun h0 => hcont_ne (hinj (by simpa using h0))
      refine ⟨Polynomial.C ((algebraMap B F c)⁻¹ * algebraMap B F D.content), ?_⟩
      have h1 : Polynomial.C (algebraMap B F c) * d =
          Polynomial.C (algebraMap B F D.content) * P.map (algebraMap B F) := by
        rw [← hDmap, ← Polynomial.map_C, ← Polynomial.map_mul, ← hD_eq]
      calc d = Polynomial.C (algebraMap B F c)⁻¹ * (Polynomial.C (algebraMap B F c) * d) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul]
        _ = Polynomial.C (algebraMap B F c)⁻¹ *
              (Polynomial.C (algebraMap B F D.content) * P.map (algebraMap B F)) := by rw [h1]
        _ = P.map (algebraMap B F) *
              Polynomial.C ((algebraMap B F c)⁻¹ * algebraMap B F D.content) := by
            rw [map_mul]; ring
    have hPf : P ∣ f :=
      hP_prim.dvd_of_fraction_map_dvd_fraction_map
        (hP_map_dvd.trans (EuclideanDomain.gcd_dvd_left fF gF))
    have hPg : P ∣ g :=
      hP_prim.dvd_of_fraction_map_dvd_fraction_map
        (hP_map_dvd.trans (EuclideanDomain.gcd_dvd_right fF gF))
    have hPu : IsUnit P := hfg hPf hPg
    exact hpos (hP_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hPu)
  have hd_unit : IsUnit d := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun h0 => hd_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg, h0, map_zero])))
  obtain ⟨u0, hu0⟩ := hd_unit
  let aF : F[X] := (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdA fF gF
  let bF : F[X] := (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdB fF gF
  have hbezF : aF * fF + bF * gF = 1 := by
    have hgcd : d = fF * EuclideanDomain.gcdA fF gF + gF * EuclideanDomain.gcdB fF gF :=
      EuclideanDomain.gcd_eq_gcd_ab fF gF
    dsimp only [aF, bF]
    calc (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdA fF gF * fF +
          (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdB fF gF * gF
        = (↑u0⁻¹ : F[X]) * (fF * EuclideanDomain.gcdA fF gF + gF * EuclideanDomain.gcdB fF gF) := by
          ring
      _ = (↑u0⁻¹ : F[X]) * d := by rw [← hgcd]
      _ = (↑u0⁻¹ : F[X]) * (u0 : F[X]) := by rw [hu0]
      _ = 1 := Units.inv_mul u0
  obtain ⟨c₁, U, hc₁, hU⟩ := exists_clear_denom_poly aF
  obtain ⟨c₂, V, hc₂, hV⟩ := exists_clear_denom_poly bF
  refine ⟨Polynomial.C c₂ * U, Polynomial.C c₁ * V, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  apply Polynomial.map_injective (algebraMap B F) (IsFractionRing.injective B F)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, map_mul]
  change Polynomial.C (algebraMap B F c₂) * U.map (algebraMap B (FractionRing B)) * fF +
      Polynomial.C (algebraMap B F c₁) * V.map (algebraMap B (FractionRing B)) * gF =
    Polynomial.C (algebraMap B F c₁ * algebraMap B F c₂)
  rw [hU, hV]
  calc Polynomial.C (algebraMap B F c₂) * (Polynomial.C (algebraMap B F c₁) * aF) * fF +
        Polynomial.C (algebraMap B F c₁) * (Polynomial.C (algebraMap B F c₂) * bF) * gF
      = Polynomial.C (algebraMap B F c₁ * algebraMap B F c₂) * (aF * fF + bF * gF) := by
        rw [map_mul]; ring
    _ = Polynomial.C (algebraMap B F c₁ * algebraMap B F c₂) := by rw [hbezF, mul_one]

/-! ### Iterated 3-Variable Polynomial Ring `Poly3 K` & `KaehlerDifferential` Chain Rule -/

/-- 1-variable polynomials `K[y₀]`. -/
abbrev Poly1 (K : Type u) [CommRing K] := Polynomial K

/-- 2-variable iterated polynomials `K[y₀][y₁]`. -/
abbrev Poly2 (K : Type u) [CommRing K] := Polynomial (Polynomial K)

/-- 3-variable iterated polynomials `K[y₀][y₁][y₂]`. -/
abbrev Poly3 (K : Type u) [CommRing K] := Polynomial (Polynomial (Polynomial K))

/-- Coordinate `y₀` in `Poly3 K`. -/
abbrev poly3Y0 (K : Type u) [CommRing K] : Poly3 K := Polynomial.C (Polynomial.C Polynomial.X)

/-- Coordinate `y₁` in `Poly3 K`. -/
abbrev poly3Y1 (K : Type u) [CommRing K] : Poly3 K := Polynomial.C Polynomial.X

/-- Coordinate `y₂` in `Poly3 K`. -/
abbrev poly3Y2 (K : Type u) [CommRing K] : Poly3 K := Polynomial.X

/-- Partial derivative `∂/∂y₀` on `Poly2 K = K[y₀][y₁]`. -/
def poly2Deriv0 {K : Type u} [CommRing K] (p : Poly2 K) : Poly2 K :=
  ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n).derivative

lemma poly2Deriv0_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly1 K) :
    poly2Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative := by
  classical
  unfold poly2Deriv0
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma poly2Deriv0_add {K : Type u} [CommRing K] (p q : Poly2 K) :
    poly2Deriv0 (p + q) = poly2Deriv0 p + poly2Deriv0 q := by
  classical
  have haux : ∀ (s : Finset ℕ) (f : Poly2 K), f.support ⊆ s →
      poly2Deriv0 f = ∑ n ∈ s, Polynomial.monomial n (f.coeff n).derivative := fun s f hsub => by
    unfold poly2Deriv0
    refine Finset.sum_subset hsub fun n _ hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn, map_zero, Polynomial.monomial_zero_right]
  rw [haux (p.support ∪ q.support) (p + q) (Polynomial.support_add),
    haux (p.support ∪ q.support) p Finset.subset_union_left,
    haux (p.support ∪ q.support) q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add, map_add, map_add]

/-- Partial derivative `∂/∂y₀` on `Poly3 K = K[y₀][y₁][y₂]`. -/
def poly3Deriv0 {K : Type u} [CommRing K] (p : Poly3 K) : Poly3 K :=
  ∑ n ∈ p.support, Polynomial.monomial n (poly2Deriv0 (p.coeff n))

/-- Partial derivative `∂/∂y₁` on `Poly3 K = K[y₀][y₁][y₂]`. -/
def poly3Deriv1 {K : Type u} [CommRing K] (p : Poly3 K) : Poly3 K :=
  ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n).derivative

lemma poly3Deriv0_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K) :
    poly3Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n (poly2Deriv0 a) := by
  classical
  unfold poly3Deriv0
  by_cases ha : a = 0
  · subst ha; simp [poly2Deriv0]
  · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma poly3Deriv1_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K) :
    poly3Deriv1 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative := by
  classical
  unfold poly3Deriv1
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma poly3Deriv0_add {K : Type u} [CommRing K] (p q : Poly3 K) :
    poly3Deriv0 (p + q) = poly3Deriv0 p + poly3Deriv0 q := by
  classical
  have haux : ∀ (s : Finset ℕ) (f : Poly3 K), f.support ⊆ s →
      poly3Deriv0 f = ∑ n ∈ s, Polynomial.monomial n (poly2Deriv0 (f.coeff n)) := fun s f hsub => by
    unfold poly3Deriv0
    refine Finset.sum_subset hsub fun n _ hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn]
    simp [poly2Deriv0]
  rw [haux (p.support ∪ q.support) (p + q) (Polynomial.support_add),
    haux (p.support ∪ q.support) p Finset.subset_union_left,
    haux (p.support ∪ q.support) q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add, poly2Deriv0_add, map_add]

lemma poly3Deriv1_add {K : Type u} [CommRing K] (p q : Poly3 K) :
    poly3Deriv1 (p + q) = poly3Deriv1 p + poly3Deriv1 q := by
  classical
  have haux : ∀ (s : Finset ℕ) (f : Poly3 K), f.support ⊆ s →
      poly3Deriv1 f = ∑ n ∈ s, Polynomial.monomial n (f.coeff n).derivative := fun s f hsub => by
    unfold poly3Deriv1
    refine Finset.sum_subset hsub fun n _ hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn, map_zero, Polynomial.monomial_zero_right]
  rw [haux (p.support ∪ q.support) (p + q) (Polynomial.support_add),
    haux (p.support ∪ q.support) p Finset.subset_union_left,
    haux (p.support ∪ q.support) q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add, map_add, map_add]

/-- `K`-algebra chain rule for `Poly1 K ↪ Poly3 K ⟶ R` into `KaehlerDifferential K R`. -/
lemma kaehlerD_poly1 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (a : Poly1 K) :
    KaehlerDifferential.D K R (φ (Polynomial.C (Polynomial.C a))) =
      φ (Polynomial.C (Polynomial.C a.derivative)) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    have hC : φ (Polynomial.C (Polynomial.C (Polynomial.C c))) = algebraMap K R c := φ.commutes c
    have hpow : φ (Polynomial.C (Polynomial.C (Polynomial.C c * Polynomial.X ^ n))) =
        algebraMap K R c * (φ (poly3Y0 K)) ^ n := by
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hC]
    rw [hpow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Derivation.leibniz_pow]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, zero_smul, smul_zero]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hC3 : φ (Polynomial.C (Polynomial.C (Polynomial.C (c * ((m + 1 : ℕ) : K))))) =
          algebraMap K R (c * ((m + 1 : ℕ) : K)) := φ.commutes _
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hC3, map_mul, map_natCast,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul]

/-- `K`-algebra chain rule for `Poly2 K ↪ Poly3 K ⟶ R` into `KaehlerDifferential K R`. -/
lemma kaehlerD_poly2 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (p : Poly2 K) :
    KaehlerDifferential.D K R (φ (Polynomial.C p)) =
      φ (Polynomial.C (poly2Deriv0 p)) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (Polynomial.C p.derivative) •
        KaehlerDifferential.D K R (φ (poly3Y1 K)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [poly2Deriv0_add]
    simp only [map_add, hf, hg, add_smul]
    abel
  | monomial n a =>
    rw [poly2Deriv0_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow, Derivation.leibniz,
      kaehlerD_poly1, Derivation.leibniz_pow]
    cases n with
    | zero =>
      simp only [pow_zero, one_smul, zero_smul, Nat.cast_zero, mul_zero, zero_mul,
        map_zero, smul_zero, zero_add, add_zero, mul_one]
    | succ m =>
      simp only [Nat.add_sub_cancel, map_mul, map_pow,
        map_natCast, ← Nat.cast_smul_eq_nsmul R, smul_smul]
      rw [add_comm]
      congr 1
      · congr 1; ring
      · congr 1; ring

/-- `K`-algebra chain rule for `Poly3 K ⟶ R` into `KaehlerDifferential K R`. -/
lemma kaehlerD_poly3 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (q : Poly3 K) :
    KaehlerDifferential.D K R (φ q) =
      φ (poly3Deriv0 q) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (poly3Deriv1 q) •
        KaehlerDifferential.D K R (φ (poly3Y1 K)) +
      φ q.derivative •
        KaehlerDifferential.D K R (φ (poly3Y2 K)) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [poly3Deriv0_add, poly3Deriv1_add]
    simp only [map_add, hf, hg, add_smul]
    abel
  | monomial n p =>
    rw [poly3Deriv0_monomial, poly3Deriv1_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [map_mul, map_pow, Derivation.leibniz, kaehlerD_poly2, Derivation.leibniz_pow]
    cases n with
    | zero =>
      simp only [pow_zero, one_smul, zero_smul, Nat.cast_zero, mul_zero, zero_mul,
        map_zero, smul_zero, zero_add, add_zero, mul_one]
    | succ m =>
      simp only [Nat.add_sub_cancel, map_mul, map_pow, map_natCast, ← Nat.cast_smul_eq_nsmul R,
        smul_add, smul_smul]
      rw [add_comm]
      congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring

/-- Forward `K`-algebra hom `MvPolynomial (Fin 3) K →ₐ[K] Poly3 K`. -/
def mvPoly3ToPoly3 (K : Type u) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] Poly3 K :=
  MvPolynomial.aeval ![poly3Y0 K, poly3Y1 K, poly3Y2 K]

/-- Inverse `K`-algebra hom `Poly3 K →ₐ[K] MvPolynomial (Fin 3) K`. -/
def poly3ToMvPoly3 (K : Type u) [CommRing K] : Poly3 K →ₐ[K] MvPolynomial (Fin 3) K where
  toRingHom := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (MvPolynomial.X 1))
    (MvPolynomial.X 2)
  commutes' c := by
    change Polynomial.eval₂ _ (MvPolynomial.X 2) (Polynomial.C (Polynomial.C (Polynomial.C c))) =
      MvPolynomial.C c
    rw [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

lemma poly3ToMvPoly3_Y0 (K : Type u) [CommRing K] :
    poly3ToMvPoly3 K (poly3Y0 K) = MvPolynomial.X 0 := by
  change Polynomial.eval₂ _ (MvPolynomial.X 2) (Polynomial.C (Polynomial.C Polynomial.X)) =
    MvPolynomial.X 0
  rw [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma poly3ToMvPoly3_Y1 (K : Type u) [CommRing K] :
    poly3ToMvPoly3 K (poly3Y1 K) = MvPolynomial.X 1 := by
  change Polynomial.eval₂ _ (MvPolynomial.X 2) (Polynomial.C Polynomial.X) = MvPolynomial.X 1
  rw [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma poly3ToMvPoly3_Y2 (K : Type u) [CommRing K] :
    poly3ToMvPoly3 K (poly3Y2 K) = MvPolynomial.X 2 := by
  change Polynomial.eval₂ _ (MvPolynomial.X 2) Polynomial.X = MvPolynomial.X 2
  rw [Polynomial.eval₂_X]

lemma mvPoly3ToPoly3_poly3ToMvPoly3_poly1 (K : Type u) [CommRing K] (a : Poly1 K) :
    mvPoly3ToPoly3 K (poly3ToMvPoly3 K (Polynomial.C (Polynomial.C a))) =
      Polynomial.C (Polynomial.C a) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.C_add, Polynomial.C_add, map_add, map_add, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_mul,
      Polynomial.C_pow, Polynomial.C_pow, map_mul, map_mul, map_pow, map_pow]
    have hX0 : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (poly3Y0 K)) = poly3Y0 K := by
      rw [poly3ToMvPoly3_Y0]
      exact MvPolynomial.aeval_X _ 0
    have hC : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (Polynomial.C (Polynomial.C (Polynomial.C c)))) =
        Polynomial.C (Polynomial.C (Polynomial.C c)) := by
      change mvPoly3ToPoly3 K (poly3ToMvPoly3 K (algebraMap K (Poly3 K) c)) =
        algebraMap K (Poly3 K) c
      rw [(poly3ToMvPoly3 K).commutes c, (mvPoly3ToPoly3 K).commutes c]
    rw [hX0, hC]

lemma mvPoly3ToPoly3_poly3ToMvPoly3_poly2 (K : Type u) [CommRing K] (p : Poly2 K) :
    mvPoly3ToPoly3 K (poly3ToMvPoly3 K (Polynomial.C p)) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
      map_mul, map_mul, map_pow, map_pow, mvPoly3ToPoly3_poly3ToMvPoly3_poly1]
    have hX1 : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (poly3Y1 K)) = poly3Y1 K := by
      rw [poly3ToMvPoly3_Y1]
      exact MvPolynomial.aeval_X _ 1
    rw [hX1]

lemma mvPoly3ToPoly3_poly3ToMvPoly3 (K : Type u) [CommRing K] (q : Poly3 K) :
    mvPoly3ToPoly3 K (poly3ToMvPoly3 K q) = q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      mvPoly3ToPoly3_poly3ToMvPoly3_poly2]
    have hX2 : mvPoly3ToPoly3 K (poly3ToMvPoly3 K (poly3Y2 K)) = poly3Y2 K := by
      rw [poly3ToMvPoly3_Y2]
      exact MvPolynomial.aeval_X _ 2
    rw [hX2]

/-- Explicit `K`-algebra equivalence `MvPolynomial (Fin 3) K ≃ₐ[K] Poly3 K` sending
`X 0 ↦ y₀`, `X 1 ↦ y₁`, `X 2 ↦ y₂`. -/
def mvPoly3Equiv (K : Type u) [CommRing K] : MvPolynomial (Fin 3) K ≃ₐ[K] Poly3 K :=
  AlgEquiv.ofAlgHom (mvPoly3ToPoly3 K) (poly3ToMvPoly3 K)
    (AlgHom.ext (mvPoly3ToPoly3_poly3ToMvPoly3 K))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change poly3ToMvPoly3 K (MvPolynomial.aeval ![poly3Y0 K, poly3Y1 K, poly3Y2 K]
        (MvPolynomial.X i)) = MvPolynomial.X i
      rw [MvPolynomial.aeval_X]
      fin_cases i
      · exact poly3ToMvPoly3_Y0 K
      · exact poly3ToMvPoly3_Y1 K
      · exact poly3ToMvPoly3_Y2 K)

lemma mvPoly3Equiv_X0 {K : Type u} [CommRing K] :
    mvPoly3Equiv K (MvPolynomial.X 0) = poly3Y0 K :=
  MvPolynomial.aeval_X _ 0

lemma mvPoly3Equiv_X1 {K : Type u} [CommRing K] :
    mvPoly3Equiv K (MvPolynomial.X 1) = poly3Y1 K :=
  MvPolynomial.aeval_X _ 1

lemma mvPoly3Equiv_X2 {K : Type u} [CommRing K] :
    mvPoly3Equiv K (MvPolynomial.X 2) = poly3Y2 K :=
  MvPolynomial.aeval_X _ 2

/-- Any field receiving a ring homomorphism from a characteristic-zero field has char 0. -/
lemma charZero_of_ringHom {F₁ F₂ : Type u} [Field F₁] [CharZero F₁] [Field F₂]
    (f : F₁ →+* F₂) : CharZero F₂ :=
  ⟨fun m n h => Nat.cast_injective (R := F₁) (f.injective (by rw [map_natCast, map_natCast, h]))⟩

/-- Lifting a nonzero polynomial along a surjective ring hom while preserving `natDegree` and
mapping `leadingCoeff` to `leadingCoeff`. -/
lemma exists_lift_same_natDegree_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {q : B[X]} (hq : q ≠ 0) :
    ∃ Q : A[X], Q.map f = q ∧ Q.natDegree = q.natDegree ∧ f Q.leadingCoeff = q.leadingCoeff := by
  classical
  let d := q.natDegree
  have hchoose : ∀ n : ℕ, ∃ a : A, f a = q.coeff n := fun n => hf (q.coeff n)
  choose g hg using hchoose
  let Q' : A[X] := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (g i)
  have hQ'_coeff : ∀ n : ℕ, Q'.coeff n = if n ≤ d then g n else 0 := by
    intro n
    have hsum_coeff : Q'.coeff n =
        ∑ i ∈ Finset.range (d + 1), (Polynomial.monomial i (g i)).coeff n :=
      map_sum (Polynomial.lcoeff A n) _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' (Finset.range (d + 1)) n g]
    have hiff : n ∈ Finset.range (d + 1) ↔ n ≤ d := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
    by_cases hle : n ≤ d
    · simp only [hiff.mpr hle, hle, ↓reduceIte]
    · simp only [mt hiff.mp hle, hle, ↓reduceIte]
  have hQ'_deg_le : Q'.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hQ'_coeff]
    have hnot : ¬(n ≤ d) := not_le.mpr hn
    simp only [hnot, ↓reduceIte]
  have hgd_ne : g d ≠ 0 := fun h0 => Polynomial.leadingCoeff_ne_zero.mpr hq (by
    change q.coeff d = 0
    rw [← hg d, h0, map_zero])
  have hQ'_deg : Q'.natDegree = d := by
    refine le_antisymm hQ'_deg_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hQ'_coeff]
    simp only [le_refl, ↓reduceIte]
    exact hgd_ne
  refine ⟨Q', ?_, hQ'_deg, ?_⟩
  · ext n
    rw [Polynomial.coeff_map, hQ'_coeff]
    by_cases hle : n ≤ d
    · simp only [hle, ↓reduceIte, hg n]
    · simp only [hle, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hle)).symm
  · rw [Polynomial.leadingCoeff, hQ'_deg, hQ'_coeff]
    simp only [le_refl, ↓reduceIte, hg d]
    rfl

/-- Single-step polynomial extensionality (avoids nested `ext` recursion and deprecated lemmas). -/
lemma poly_ext {A : Type u} [Semiring A] {p q : A[X]} (h : ∀ n : ℕ, p.coeff n = q.coeff n) :
    p = q := by
  ext n; exact h n

/-- Divisibility characterization of `Poly3 K →+* K₁[X][X]` for any ring hom `π₁ : Poly1 K →+* K₁`
with kernel `(a)` (avoids `Ideal (Poly3 K)` `Semiring` diamond). -/
lemma dvd_CC_iff_map_eq_zero_of_ker {K K₁ : Type u} [CommRing K] [CommRing K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hker : RingHom.ker π₁ = Ideal.span {a}) (q : Poly3 K) :
    Polynomial.C (Polynomial.C a) ∣ q ↔ q.map (Polynomial.mapRingHom π₁) = 0 := by
  classical
  constructor
  · rintro ⟨r, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have ha0 : π₁ a = 0 := by
      rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
    rw [ha0, map_zero, map_zero, zero_mul]
  · intro h
    have hcoeff : ∀ n k : ℕ, ∃ c : Poly1 K, (q.coeff n).coeff k = a * c := fun n k => by
      have hn : (q.map (Polynomial.mapRingHom π₁)).coeff n = 0 := by rw [h, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom] at hn
      have hnk : ((q.coeff n).map π₁).coeff k = 0 := by rw [hn, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker, Ideal.mem_span_singleton] at hnk
      exact hnk
    choose cf hcf using hcoeff
    let rf : ℕ → Poly2 K := fun n =>
      ∑ k ∈ (q.coeff n).support, Polynomial.monomial k (cf n k)
    have hrf : ∀ n : ℕ, q.coeff n = Polynomial.C a * rf n := fun n => by
      refine poly_ext fun k => ?_
      rw [Polynomial.coeff_C_mul]
      have hsum : (rf n).coeff k = ∑ j ∈ (q.coeff n).support, (Polynomial.monomial j (cf n j)).coeff k :=
        map_sum (Polynomial.lcoeff (Poly1 K) k) _ _
      rw [hsum]
      simp_rw [Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq' (q.coeff n).support k]
      by_cases hk : k ∈ (q.coeff n).support
      · simp only [hk, ↓reduceIte, hcf n k]
      · simp only [hk, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hk]
    refine ⟨∑ n ∈ q.support, Polynomial.monomial n (rf n), ?_⟩
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_C_mul]
    have hsum : (∑ i ∈ q.support, Polynomial.monomial i (rf i)).coeff n =
        ∑ i ∈ q.support, (Polynomial.monomial i (rf i)).coeff n :=
      map_sum (Polynomial.lcoeff (Poly2 K) n) _ _
    rw [hsum]
    simp_rw [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' q.support n]
    by_cases hn : n ∈ q.support
    · simp only [hn, ↓reduceIte, hrf n]
    · simp only [hn, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hn]

/-- Nonvanishing of `B.map π₁` depends only on `RingHom.ker π₁ = Ideal.span {a}`. -/
lemma map_ne_zero_iff_quotient {K K₁ : Type u} [CommRing K] [CommRing K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hker : RingHom.ker π₁ = Ideal.span {a}) (B : Poly2 K) :
    B.map π₁ ≠ 0 ↔ B.map (Ideal.Quotient.mk (Ideal.span {a})) ≠ 0 := by
  rw [not_iff_not]
  constructor
  · intro h
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem, ← hker,
      RingHom.mem_ker]
    have hn : (B.map π₁).coeff n = 0 := by rw [h, Polynomial.coeff_zero]
    rwa [Polynomial.coeff_map] at hn
  · intro h
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← RingHom.mem_ker, hker,
      ← Ideal.Quotient.eq_zero_iff_mem]
    have hn : (B.map (Ideal.Quotient.mk (Ideal.span {a}))).coeff n = 0 := by
      rw [h, Polynomial.coeff_zero]
    rwa [Polynomial.coeff_map] at hn

/-- Level-1 denominator clearing (parameterized by an opaque field `K₁ ≅ Poly1 K ⧸ (a)`):
an ideal membership in `(FractionRing (K₁[X]))[X]` pulls back to an explicit equation in `Poly3 K`
after multiplying by `C B` for some `B : Poly2 K` with `B.map π₁ ≠ 0`. -/
lemma exists_clear_denom_poly3_level1 {K K₁ : Type u} [Field K] [Field K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) target ∈
      Ideal.span (Set.range fun i =>
        ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (hs i))) :
    ∃ (B : Poly2 K) (W : Poly3 K) (U : Fin m → Poly3 K), B.map π₁ ≠ 0 ∧
      Polynomial.C B * target = W * Polynomial.C (Polynomial.C a) + ∑ i : Fin m, U i * hs i := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let ι₁ : K₁[X] →+* FractionRing K₁[X] := algebraMap K₁[X] (FractionRing K₁[X])
  let Ψ₁F : Poly3 K →+* (FractionRing K₁[X])[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hclear : ∀ i : Fin m, ∃ (bi : K₁[X]) (Ci : K₁[X][X]), bi ≠ 0 ∧
      Ci.map ι₁ = Polynomial.C (ι₁ bi) * c i := fun i => exists_clear_denom_poly (c i)
  choose bf Cf hbf hCf using hclear
  let b : K₁[X] := ∏ i : Fin m, bf i
  have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hbf i
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hΨ₁_surj : Function.Surjective Ψ₁ := Polynomial.map_surjective Φ₁ hΦ₁_surj
  obtain ⟨B, hB⟩ := hΦ₁_surj b
  have hU_ex : ∀ i : Fin m, ∃ U : Poly3 K,
      Ψ₁ U = Polynomial.C (∏ j ∈ Finset.univ.erase i, bf j) * Cf i :=
    fun i => hΨ₁_surj _
  choose U hU using hU_ex
  have hdiff_F : Ψ₁F (Polynomial.C B * target - ∑ i : Fin m, U i * hs i) = 0 := by
    rw [map_sub, map_mul, map_sum]
    have hCB : Ψ₁F (Polynomial.C B) = Polynomial.C (ι₁ b) := by
      change (Polynomial.mapRingHom ι₁) (Ψ₁ (Polynomial.C B)) = Polynomial.C (ι₁ b)
      have h1 : Ψ₁ (Polynomial.C B) = Polynomial.C (Φ₁ B) := Polynomial.map_C Φ₁
      rw [h1, hB, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [hCB, ← hc, Finset.mul_sum]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← mul_assoc]
    congr 1
    symm
    change (Ψ₁ (U i)).map ι₁ = Polynomial.C (ι₁ b) * c i
    rw [hU i, Polynomial.map_mul, Polynomial.map_C, hCf i, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    exact congrArg ι₁ (Finset.prod_erase_mul Finset.univ bf (Finset.mem_univ i))
  have hdiff_1 : Ψ₁ (Polynomial.C B * target - ∑ i : Fin m, U i * hs i) = 0 := by
    apply Polynomial.map_injective ι₁ (IsFractionRing.injective K₁[X] (FractionRing K₁[X]))
    rw [Polynomial.map_zero]
    exact hdiff_F
  obtain ⟨W, hW⟩ := (dvd_CC_iff_map_eq_zero_of_ker π₁ hker _).mpr hdiff_1
  have hB_ne : B.map π₁ ≠ 0 := by
    change Φ₁ B ≠ 0
    rwa [hB]
  refine ⟨B, W, U, hB_ne, ?_⟩
  linear_combination hW

/-- Clearing `Poly1 K`-denominators of a polynomial in `(FractionRing (Poly1 K))[X][X]`. -/
lemma exists_clear_denom_poly3_poly1 {K : Type u} [Field K]
    (h : Polynomial (Polynomial (FractionRing (Poly1 K)))) :
    let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
    ∃ (c : Poly1 K) (H : Poly3 K), c ≠ 0 ∧
      H.map (Polynomial.mapRingHom ι₀) = Polynomial.C (Polynomial.C (ι₀ c)) * h := by
  classical
  dsimp only
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  have hcoeff : ∀ n : ℕ, ∃ (cn : Poly1 K) (Pn : Poly2 K), cn ≠ 0 ∧
      Pn.map ι₀ = Polynomial.C (ι₀ cn) * h.coeff n :=
    fun n => exists_clear_denom_poly (h.coeff n)
  choose cf Pf hcf hPf using hcoeff
  let c : Poly1 K := ∏ n ∈ h.support, cf n
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hcf n
  let H : Poly3 K :=
    ∑ n ∈ h.support, Polynomial.monomial n (Polynomial.C (∏ k ∈ h.support.erase n, cf k) * Pf n)
  refine ⟨c, H, hc_ne, ?_⟩
  refine poly_ext fun n => ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hsum_coeff : H.coeff n = ∑ i ∈ h.support,
      (Polynomial.monomial i (Polynomial.C (∏ k ∈ h.support.erase i, cf k) * Pf i)).coeff n :=
    map_sum (Polynomial.lcoeff (Poly2 K) n) _ _
  rw [hsum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq' h.support n]
  by_cases hn : n ∈ h.support
  · simp only [hn, ↓reduceIte, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C]
    change Polynomial.C (ι₀ (∏ k ∈ h.support.erase n, cf k)) * (Pf n).map ι₀ =
      Polynomial.C (ι₀ c) * h.coeff n
    rw [hPf n, ← mul_assoc, ← Polynomial.C_mul, ← map_mul]
    congr 2
    exact congrArg ι₀ (Finset.prod_erase_mul h.support cf hn)
  · simp only [hn, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]

/-- Level-2 denominator clearing (parameterized by an opaque field `E₁ ≅ F₀[X] ⧸ (p)`):
an ideal membership in `E₁[X]` pulls back to an explicit equation in `Poly3 K` after multiplying
by `C (C c)` for some nonzero `c : Poly1 K`. -/
lemma exists_clear_denom_poly3_mod {K E₁ : Type u} [Field K] [CommRing E₁]
    {P : Poly2 K} {c₀ : Poly1 K} (hc₀ : c₀ ≠ 0) {p : Polynomial (FractionRing (Poly1 K))}
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : target.map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))) ∈
      Ideal.span (Set.range fun i =>
        (hs i).map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))))) :
    ∃ (c : Poly1 K) (W : Poly3 K) (U : Fin m → Poly3 K), c ≠ 0 ∧
      Polynomial.C (Polynomial.C c) * target = W * Polynomial.C P + ∑ i : Fin m, U i * hs i := by
  classical
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  let Ψ₀ : Poly3 K →+* F₀[X][X] := Polynomial.mapRingHom Φ₀
  let π₀ : Poly2 K →+* E₁ := qP.comp Φ₀
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨e, he⟩ := hmem
  have hqP_poly_surj : Function.Surjective (Polynomial.mapRingHom qP) :=
    Polynomial.map_surjective qP hqP_surj
  have hu_ex : ∀ i : Fin m, ∃ u : F₀[X][X], u.map qP = e i := fun i => hqP_poly_surj (e i)
  choose u hu using hu_ex
  let diff : F₀[X][X] := Ψ₀ target - ∑ i : Fin m, u i * Ψ₀ (hs i)
  have hdiff0 : diff.map qP = 0 := by
    dsimp only [diff]
    rw [Polynomial.map_sub, Polynomial.map_sum, sub_eq_zero]
    have hmap_comp : ∀ g : Poly3 K, (Ψ₀ g).map qP = g.map π₀ := fun g => by
      change (g.map Φ₀).map qP = g.map (qP.comp Φ₀)
      rw [Polynomial.map_map]
    rw [hmap_comp target, ← he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, hu i, hmap_comp (hs i)]
  have hdiff_coeff : ∀ n : ℕ, ∃ wn : F₀[X], diff.coeff n = p * wn := fun n => by
    have hn : (diff.map qP).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at hn
    exact hn
  choose wf hwf using hdiff_coeff
  let w : F₀[X][X] := ∑ n ∈ diff.support, Polynomial.monomial n (wf n)
  have hw : diff = Polynomial.C p * w := by
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_C_mul]
    have hsum_coeff : w.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (wf i)).coeff n :=
      map_sum (Polynomial.lcoeff F₀[X] n) _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' diff.support n]
    by_cases hn : n ∈ diff.support
    · simp only [hn, ↓reduceIte, hwf n]
    · simp only [hn, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hn]
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 =>
    hc₀ (IsFractionRing.injective (Poly1 K) F₀ (by rw [← map_zero ι₀] at h0; exact h0))
  let w' : F₀[X][X] := Polynomial.C (Polynomial.C (ι₀ c₀)⁻¹) * w
  have hlin : ∑ i : Fin m, u i * Ψ₀ (hs i) + w' * Ψ₀ (Polynomial.C P) = Ψ₀ target := by
    have hCP : Ψ₀ (Polynomial.C P) = Polynomial.C (Polynomial.C (ι₀ c₀) * p) := by
      change (Polynomial.C P).map Φ₀ = _
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C hPmap
    have hwp : w' * Ψ₀ (Polynomial.C P) = Polynomial.C p * w := by
      dsimp only [w']
      rw [hCP, Polynomial.C_mul]
      calc Polynomial.C (Polynomial.C (ι₀ c₀)⁻¹) * w *
              (Polynomial.C (Polynomial.C (ι₀ c₀)) * Polynomial.C p)
          = (Polynomial.C (Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ c₀))) * (Polynomial.C p * w) := by
            rw [map_mul, map_mul]; ring
        _ = Polynomial.C p * w := by rw [inv_mul_cancel₀ hc₀F, map_one, map_one, one_mul]
    rw [hwp, ← hw]
    dsimp only [diff]
    ring
  have hclear_u : ∀ i : Fin m, ∃ (ci : Poly1 K) (Ui : Poly3 K), ci ≠ 0 ∧
      Ψ₀ Ui = Polynomial.C (Polynomial.C (ι₀ ci)) * u i :=
    fun i => exists_clear_denom_poly3_poly1 (u i)
  choose cf Uf hcf hUf using hclear_u
  obtain ⟨cw, W, hcw, hW⟩ := exists_clear_denom_poly3_poly1 w'
  let cU : Poly1 K := ∏ i : Fin m, cf i
  have hcU : cU ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hcf i
  let c : Poly1 K := cw * cU
  have hc_ne : c ≠ 0 := mul_ne_zero hcw hcU
  have hEq : ∑ i : Fin m,
        (Polynomial.C (Polynomial.C (cw * ∏ j ∈ Finset.univ.erase i, cf j)) * Uf i) * hs i +
      (Polynomial.C (Polynomial.C cU) * W) * Polynomial.C P =
      Polynomial.C (Polynomial.C c) * target := by
    have hΨ₀_inj : Function.Injective Ψ₀ :=
      Polynomial.map_injective Φ₀ (Polynomial.map_injective ι₀ (IsFractionRing.injective (Poly1 K) F₀))
    apply hΨ₀_inj
    have hCC : ∀ r : Poly1 K, Ψ₀ (Polynomial.C (Polynomial.C r)) = Polynomial.C (Polynomial.C (ι₀ r)) := by
      intro r
      change (Polynomial.C (Polynomial.C r)).map Φ₀ = _
      rw [Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [map_add, map_sum, map_mul, map_mul, map_mul, hCC c, ← hlin, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, hCC, hUf i]
      have hprod_i : ι₀ (cw * ∏ j ∈ Finset.univ.erase i, cf j) * ι₀ (cf i) = ι₀ c := by
        rw [← map_mul]
        congr 1
        dsimp only [c, cU]
        rw [mul_assoc, Finset.prod_erase_mul Finset.univ cf (Finset.mem_univ i)]
      calc Polynomial.C (Polynomial.C (ι₀ (cw * ∏ j ∈ Finset.univ.erase i, cf j))) *
              (Polynomial.C (Polynomial.C (ι₀ (cf i))) * u i) * Ψ₀ (hs i)
          = Polynomial.C (Polynomial.C (ι₀ (cw * ∏ j ∈ Finset.univ.erase i, cf j) * ι₀ (cf i))) *
              (u i * Ψ₀ (hs i)) := by
            rw [Polynomial.C_mul, Polynomial.C_mul]; ring
        _ = Polynomial.C (Polynomial.C (ι₀ c)) * (u i * Ψ₀ (hs i)) := by rw [hprod_i]
    · have hW' : Ψ₀ W = Polynomial.C (Polynomial.C (ι₀ cw)) * w' := hW
      rw [hCC, hW']
      have hprod_w : ι₀ cU * ι₀ cw = ι₀ c := by
        rw [← map_mul, mul_comm cU cw]
      calc Polynomial.C (Polynomial.C (ι₀ cU)) *
              (Polynomial.C (Polynomial.C (ι₀ cw)) * w') * Ψ₀ (Polynomial.C P)
          = Polynomial.C (Polynomial.C (ι₀ cU * ι₀ cw)) * (w' * Ψ₀ (Polynomial.C P)) := by
            rw [Polynomial.C_mul, Polynomial.C_mul]; ring
        _ = Polynomial.C (Polynomial.C (ι₀ c)) * (w' * Ψ₀ (Polynomial.C P)) := by rw [hprod_w]
  refine ⟨c, Polynomial.C (Polynomial.C cU) * W,
    fun i => Polynomial.C (Polynomial.C (cw * ∏ j ∈ Finset.univ.erase i, cf j)) * Uf i,
    hc_ne, ?_⟩
  rw [← hEq, add_comm]

end AlgebraToolkit

/-! ## Section 3: Part 1 — 3-Variable Étale Codimension-2 Purity -/

section EtalePoly3Base

variable {K : Type u} [CommRing K]

/-- Canonical localization map `A →+* Localization.Away s`, avoiding `Algebra` diamond
elaboration on nested polynomial rings. -/
def awayMap {A : Type u} [CommRing A] (s : A) : A →+* Localization.Away s :=
  algebraMap A (Localization.Away s)

/-- Base-change of a `KaehlerDifferential K R` basis to `Localization.Away a`. -/
def kaehlerBasisLocalizationAway {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    (b : Module.Basis ι R (KaehlerDifferential K R)) (a : R) :
    Module.Basis ι (Localization.Away a) (KaehlerDifferential K (Localization.Away a)) :=
  have _ : Algebra.FormallyEtale R (Localization.Away a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  (b.baseChange (Localization.Away a)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R (Localization.Away a))

lemma kaehlerBasisLocalizationAway_apply {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    (b : Module.Basis ι R (KaehlerDifferential K R)) (a : R) (i : ι) (x : R)
    (hi : b i = KaehlerDifferential.D K R x) :
    kaehlerBasisLocalizationAway b a i =
      KaehlerDifferential.D K (Localization.Away a) (algebraMap R (Localization.Away a) x) := by
  have _ : Algebra.FormallyEtale R (Localization.Away a) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  unfold kaehlerBasisLocalizationAway
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, hi]
  have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K R
    (Localization.Away a) x
  exact ((LinearEquiv.symm_apply_eq _).mp h1).symm

/-- If `s` is already a unit in `A`, `IsPermRegular` descends from `Localization.Away s` to `A`. -/
lemma IsPermRegular.of_localization_away_isUnit {A : Type u} [CommRing A] {s : A} (hs : IsUnit s)
    {c : ℕ} {t : Fin c → A}
    (ht : IsPermRegular (Localization.Away s) (awayMap s ∘ t)) :
    IsPermRegular A t := by
  have hH : Submonoid.powers s ≤ IsUnit.submonoid A := by
    rintro _ ⟨k, rfl⟩
    exact hs.pow k
  let e : Localization.Away s ≃ₐ[A] A :=
    (IsLocalization.atUnits A (Submonoid.powers s) (S := Localization.Away s) hH).symm
  have hcomp : e.toRingEquiv ∘ (awayMap s ∘ t) = t := by
    funext i
    exact e.commutes (t i)
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv ht
  rwa [hcomp] at hreg

/-- Data certifying that a `K`-algebra `R` is étale over `Poly3 K = K[y₀][y₁][y₂]`
(preserving permutable regularity on principal opens and admitting `![dy₀, dy₁, dy₂]` as a free
`Ω¹`-basis). -/
structure EtalePoly3Data (K R : Type u) [CommRing K] [CommRing R] [Algebra K R] where
  φ : Poly3 K →ₐ[K] R
  perm_reg : ∀ (s : Poly3 K) {c : ℕ} (t : Fin c → Poly3 K),
    IsPermRegular (Localization.Away s) (fun i => awayMap s (t i)) →
    IsPermRegular (Localization.Away (φ s)) (fun i => awayMap (φ s) (φ (t i)))
  omegaBasis : Module.Basis (Fin 3) R (KaehlerDifferential K R)
  omegaBasis_apply : ∀ i : Fin 3,
    omegaBasis i = KaehlerDifferential.D K R (φ (![poly3Y0 K, poly3Y1 K, poly3Y2 K] i))

/-- Non-dependent `Fin.cons`, preventing dependent-motive metavariables in `SpecSupportVanishes`. -/
abbrev finCons {α : Type*} {m : ℕ} (a : α) (f : Fin m → α) : Fin (m + 1) → α :=
  Fin.cons a f

/-- Non-dependent `Fin.snoc`, preventing dependent-motive metavariables in `SpecSupportVanishes`. -/
abbrev finSnoc {α : Type*} {m : ℕ} (f : Fin m → α) (a : α) : Fin (m + 1) → α :=
  Fin.snoc f a

/-- Permutable regularity passes from `A` to `A[X]` along `Polynomial.C`. -/
lemma IsPermRegular.map_C {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}
    (ht : IsPermRegular A t) : IsPermRegular A[X] (Polynomial.C ∘ t) := by
  intro S i hi y hy
  have hspan : Ideal.span ((Polynomial.C ∘ t) '' (S : Set (Fin c))) =
      Ideal.map Polynomial.C (Ideal.span (t '' (S : Set (Fin c)))) := by
    rw [Ideal.map_span, Set.image_comp]
  rw [hspan, mem_ideal_map_C_iff] at hy ⊢
  intro n
  have hn := hy n
  dsimp only [Function.comp_apply] at hn
  rw [Polynomial.coeff_C_mul] at hn
  exact ht S i hi (y.coeff n) hn

/-- `EtalePoly3Data` is closed under localization at any element `a : R`. -/
def EtalePoly3Data.localization_away {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) (a : R) : EtalePoly3Data K (Localization.Away a) where
  φ := (IsScalarTower.toAlgHom K R (Localization.Away a)).comp E.φ
  perm_reg s c t ht := by
    let R' := Localization.Away a
    let S₁ := Localization.Away (E.φ s)
    let S₁₂ := Localization.Away (algebraMap R S₁ a)
    let S₂₁ := Localization.Away (algebraMap R R' (E.φ s))
    have h1 : IsPermRegular S₁ (algebraMap R S₁ ∘ E.φ ∘ t) := E.perm_reg s t ht
    have h12 : IsPermRegular S₁₂ (algebraMap S₁ S₁₂ ∘ algebraMap R S₁ ∘ E.φ ∘ t) :=
      IsPermRegular.localization (Submonoid.powers (algebraMap R S₁ a)) S₁₂ h1
    have hloc12 : IsLocalization.Away (a * E.φ s) S₁₂ :=
      IsLocalization.Away.mul (S := S₁) S₁₂ (E.φ s) a
    have hloc21' : IsLocalization.Away (E.φ s * a) S₂₁ :=
      IsLocalization.Away.mul (S := R') S₂₁ a (E.φ s)
    have hloc21 : IsLocalization.Away (a * E.φ s) S₂₁ := by
      rwa [mul_comm] at hloc21'
    let e : S₁₂ ≃ₐ[R] S₂₁ := IsLocalization.algEquiv (Submonoid.powers (a * E.φ s)) S₁₂ S₂₁
    have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
    have hcomp : (⇑e.toRingEquiv ∘ algebraMap S₁ S₁₂ ∘ algebraMap R S₁ ∘ ⇑E.φ ∘ t) =
        fun i => awayMap (algebraMap R R' (E.φ s)) (algebraMap R R' (E.φ (t i))) := by
      funext i
      have h1 : algebraMap S₁ S₁₂ (algebraMap R S₁ (E.φ (t i))) = algebraMap R S₁₂ (E.φ (t i)) :=
        (IsScalarTower.algebraMap_apply R S₁ S₁₂ (E.φ (t i))).symm
      have h2 : algebraMap R' S₂₁ (algebraMap R R' (E.φ (t i))) = algebraMap R S₂₁ (E.φ (t i)) :=
        (IsScalarTower.algebraMap_apply R R' S₂₁ (E.φ (t i))).symm
      change e (algebraMap S₁ S₁₂ (algebraMap R S₁ (E.φ (t i)))) =
        algebraMap R' S₂₁ (algebraMap R R' (E.φ (t i)))
      rw [h1, h2]
      exact e.commutes (E.φ (t i))
    rwa [hcomp] at hreg
  omegaBasis := kaehlerBasisLocalizationAway E.omegaBasis a
  omegaBasis_apply i := kaehlerBasisLocalizationAway_apply E.omegaBasis a i _ (E.omegaBasis_apply i)

/-- `EtalePoly3Data` transports along any `K`-algebra equivalence. -/
def EtalePoly3Data.of_algEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (E : EtalePoly3Data K R) (e : R ≃ₐ[K] S) : EtalePoly3Data K S where
  φ := e.toAlgHom.comp E.φ
  perm_reg s c t ht := by
    have h1 := E.perm_reg s t ht
    let _ : Algebra R (Localization.Away (e (E.φ s))) :=
      ((algebraMap S (Localization.Away (e (E.φ s)))).comp e.toRingHom).toAlgebra
    have hloc : IsLocalization.Away (E.φ s) (Localization.Away (e (E.φ s))) := by
      refine IsLocalization.Away.mk _ ?_ (fun z => ?_) (fun x y hxy => ?_)
      · change IsUnit (algebraMap S _ (e (E.φ s)))
        exact IsLocalization.Away.algebraMap_isUnit (e (E.φ s))
      · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (e (E.φ s)) z
        refine ⟨n, e.symm b, ?_⟩
        change z * algebraMap S _ (e (E.φ s)) ^ n = algebraMap S _ (e (e.symm b))
        rw [e.apply_symm_apply]
        exact hb
      · change algebraMap S _ (e x) = algebraMap S _ (e y) at hxy
        obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (e (E.φ s)) hxy
        refine ⟨n, e.injective ?_⟩
        rw [map_mul, map_mul, map_pow]
        exact hn
    let eLoc : Localization.Away (E.φ s) ≃ₐ[R] Localization.Away (e (E.φ s)) :=
      IsLocalization.algEquiv (Submonoid.powers (E.φ s)) _ _
    have hreg := IsPermRegular.ringEquiv eLoc.toRingEquiv h1
    have hcomp : (⇑eLoc.toRingEquiv ∘ fun i => awayMap (E.φ s) (E.φ (t i))) =
        fun i => awayMap (e (E.φ s)) (e (E.φ (t i))) := by
      funext i
      exact eLoc.commutes (E.φ (t i))
    rwa [hcomp] at hreg
  omegaBasis :=
    let _ : Algebra R S := e.toRingHom.toAlgebra
    have _ : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
    let eR : R ≃ₐ[R] S := { toRingEquiv := e.toRingEquiv, commutes' := fun _ => rfl }
    have _ : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv eR
    (E.omegaBasis.baseChange S).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R S)
  omegaBasis_apply i := by
    let _ : Algebra R S := e.toRingHom.toAlgebra
    have _ : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
    let eR : R ≃ₐ[R] S := { toRingEquiv := e.toRingEquiv, commutes' := fun _ => rfl }
    have _ : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv eR
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, E.omegaBasis_apply i]
    have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K R S
      (E.φ (![poly3Y0 K, poly3Y1 K, poly3Y2 K] i))
    exact ((LinearEquiv.symm_apply_eq _).mp h1).symm

/-- If `E.φ s` is already a unit in `R`, `E.perm_reg` gives `IsPermRegular R (E.φ ∘ t)` directly. -/
lemma EtalePoly3Data.perm_reg_of_isUnit {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {s : Poly3 K} (hs : IsUnit (E.φ s)) {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Localization.Away s) (fun i => awayMap s (t i))) :
    IsPermRegular R (E.φ ∘ t) :=
  IsPermRegular.of_localization_away_isUnit hs (E.perm_reg s t ht)

/-- Special case `s = 1`: `IsPermRegular (Poly3 K) t → IsPermRegular R (E.φ ∘ t)`. -/
lemma EtalePoly3Data.perm_reg_one {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {c : ℕ} (t : Fin c → Poly3 K) (ht : IsPermRegular (Poly3 K) t) :
    IsPermRegular R (E.φ ∘ t) :=
  E.perm_reg_of_isUnit (s := 1) (by rw [map_one]; exact isUnit_one) t
    (IsPermRegular.localization (Submonoid.powers (1 : Poly3 K))
      (Localization.Away (1 : Poly3 K)) ht)

end EtalePoly3Base

section EtalePoly3

variable {K : Type u} [Field K]

/-! ### Permutable Regularity & Smooth-CI Bridge Lemmas for `EtalePoly3Data` -/

lemma permReg_poly3_y0_y1 {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic) :
    IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] := by
  have h1 : IsPermRegular (Poly1 K) ![a₀] := IsPermRegular.of_ne_zero ha₀
  have h2 : IsPermRegular (Poly2 K) (Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀) :=
    IsPermRegular.snoc_monic h1 hb₀
  have h2' : IsPermRegular (Poly2 K) ![Polynomial.C a₀, b₀] := by
    have heq : Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀ = ![Polynomial.C a₀, b₀] := by
      funext i; fin_cases i <;> rfl
    rwa [heq] at h2
  have h3 := IsPermRegular.map_C h2'
  have heq3 : (Polynomial.C ∘ ![Polynomial.C a₀, b₀]) =
      ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] := by
    funext i; fin_cases i <;> rfl
  rwa [heq3] at h3

lemma permReg_poly3_y0_y1_y2 {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    {H₃ : Poly3 K} (hH₃ : H₃.Monic) :
    IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃] := by
  have h1 : IsPermRegular (Poly1 K) ![a₀] := IsPermRegular.of_ne_zero ha₀
  have h2 : IsPermRegular (Poly2 K) (Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀) :=
    IsPermRegular.snoc_monic h1 hb₀
  have h2' : IsPermRegular (Poly2 K) ![Polynomial.C a₀, b₀] := by
    have heq : Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀ = ![Polynomial.C a₀, b₀] := by
      funext i; fin_cases i <;> rfl
    rwa [heq] at h2
  have h3 := IsPermRegular.snoc_monic h2' hH₃
  have heq3 : Fin.snoc (fun i => Polynomial.C (![Polynomial.C a₀, b₀] i)) H₃ =
      ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃] := by
    funext i; fin_cases i <;> rfl
  rwa [heq3] at h3

lemma permReg_poly3_poly2_poly3 {p : Poly2 K} (hp : p ≠ 0) {Q : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hQlc : Q.leadingCoeff = B) :
    IsPermRegular (Localization.Away (Polynomial.C B))
      (fun i => awayMap (Polynomial.C B) (![Polynomial.C p, Q] i)) := by
  let L := Localization.Away B
  let f : Poly2 K →+* L := algebraMap (Poly2 K) L
  have hf_inj : Function.Injective f := by
    refine IsLocalization.injective (M := Submonoid.powers B) L ?_
    rintro _ ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero hB) k
  have hpL : IsPermRegular L ![f p] := by
    have h1 := IsPermRegular.localization (Submonoid.powers B) L (IsPermRegular.of_ne_zero hp)
    have heq : (f ∘ ![p]) = ![f p] := by funext i; fin_cases i; rfl
    rwa [heq] at h1
  let uB : Lˣ := (IsLocalization.Away.algebraMap_isUnit B).unit
  have huB : (uB : L) = f B := (IsLocalization.Away.algebraMap_isUnit B).unit_spec
  let qL : L[X] := Polynomial.C (↑uB⁻¹ : L) * Q.map f
  have hqL_mon : qL.Monic := by
    have : Nontrivial L := hf_inj.nontrivial
    have hdeg_map : (Q.map f).natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hf_inj Q
    have hdeg_q : qL.natDegree = Q.natDegree := by
      dsimp only [qL]
      rw [Polynomial.natDegree_C_mul_of_mul_ne_zero]
      · exact hdeg_map
      · rw [Polynomial.leadingCoeff, hdeg_map, Polynomial.coeff_map]
        change (↑uB⁻¹ : L) * f Q.leadingCoeff ≠ 0
        rw [hQlc, ← huB, Units.inv_mul]
        exact one_ne_zero
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_q]
    dsimp only [qL]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    change (↑uB⁻¹ : L) * f Q.leadingCoeff = 1
    rw [hQlc, ← huB, Units.inv_mul]
  have hsnoc := IsPermRegular.snoc_monic hpL hqL_mon
  have hsnoc' : IsPermRegular L[X] ![Polynomial.C (f p), qL] := by
    have heq : Fin.snoc (fun i => Polynomial.C (![f p] i)) qL = ![Polynomial.C (f p), qL] := by
      funext i; fin_cases i <;> rfl
    rwa [heq] at hsnoc
  let uPoly : L[X]ˣ := (Polynomial.isUnit_C.mpr uB.isUnit).unit
  have huPoly : (uPoly : L[X]) = Polynomial.C (uB : L) := (Polynomial.isUnit_C.mpr uB.isUnit).unit_spec
  have hmul := IsPermRegular.mul_units hsnoc' ![1, uPoly]
  have hmul' : IsPermRegular L[X] ![Polynomial.C (f p), Q.map f] := by
    have heq : (fun i : Fin 2 => ((![1, uPoly] i : L[X]ˣ) : L[X]) * ![Polynomial.C (f p), qL] i) =
        ![Polynomial.C (f p), Q.map f] := by
      funext i
      fin_cases i
      · simp
      · change (uPoly : L[X]) * qL = Q.map f
        rw [huPoly]
        dsimp only [qL]
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    rwa [heq] at hmul
  let _ : Algebra (Poly3 K) L[X] := (Polynomial.mapRingHom f).toAlgebra
  have _ : IsLocalization.Away (Polynomial.C B) L[X] := isLocalization_polynomial_away (Poly2 K) B
  let e : L[X] ≃ₐ[Poly3 K] Localization.Away (Polynomial.C B) :=
    IsLocalization.algEquiv (Submonoid.powers (Polynomial.C B)) L[X]
      (Localization.Away (Polynomial.C B))
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv hmul'
  have hcomp : (⇑e.toRingEquiv ∘ ![Polynomial.C (f p), Q.map f]) =
      fun i => awayMap (Polynomial.C B) (![Polynomial.C p, Q] i) := by
    funext i
    fin_cases i
    · change e (Polynomial.C (f p)) = awayMap (Polynomial.C B) (Polynomial.C p)
      have h1 : Polynomial.C (f p) = (Polynomial.mapRingHom f) (Polynomial.C p) := by
        rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [h1]
      exact e.commutes (Polynomial.C p)
    · change e (Q.map f) = awayMap (Polynomial.C B) Q
      exact e.commutes Q
  rwa [hcomp] at hreg

variable [CharZero K]

/-- Smooth-CI bridge 1: `![C (C a₀), C b₀]` (`y₂` free). -/
theorem EtalePoly3Data.vanish_y0_y1 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb' : IsUnit (E.φ (Polynomial.C b₀.derivative))) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀)] 4 := by
  let t : Fin 2 → Poly3 K := ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀]
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_one t (permReg_poly3_y0_y1 ha₀ hb₀)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![E.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       E.φ (Polynomial.C (poly2Deriv0 b₀)), E.φ (Polynomial.C b₀.derivative), 0;
       0, 0, 1]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (E.φ (Polynomial.C b₀)),
      KaehlerDifferential.D K R (E.φ (poly3Y2 K))]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact ha'
    · exact hb'
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly1 E.φ a₀
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly2 E.φ b₀
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, zero_add, one_smul, E.omegaBasis_apply]
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 2) (n := 1)).symm
  have hb : ∀ j : Fin 2, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    fin_cases j
    · change b (Sum.inl 0) = KaehlerDifferential.D K R ((E.φ ∘ t) 0)
      rw [Module.Basis.reindex_apply]
      change b3 0 = KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀)))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 0
    · change b (Sum.inl 1) = KaehlerDifferential.D K R ((E.φ ∘ t) 1)
      rw [Module.Basis.reindex_apply]
      change b3 1 = KaehlerDifferential.D K R (E.φ (Polynomial.C b₀))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 1
  have hspec := SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀)] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

/-- Smooth-CI bridge 2: `![C (C a₀), P]` (`y₁` free). -/
theorem EtalePoly3Data.vanish_y0_y2 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {P : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hPlc : P.leadingCoeff = B)
    (hBu : IsUnit (E.φ (Polynomial.C B)))
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hP' : IsUnit (E.φ P.derivative)) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ P] 4 := by
  let t : Fin 2 → Poly3 K := ![Polynomial.C (Polynomial.C a₀), P]
  have hCa₀_ne : Polynomial.C a₀ ≠ (0 : Poly2 K) := by
    intro h0; exact ha₀ (Polynomial.C_eq_zero.mp h0)
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_of_isUnit hBu t (permReg_poly3_poly2_poly3 hCa₀_ne hB hPlc)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![E.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       0, 1, 0;
       E.φ (poly3Deriv0 P), E.φ (poly3Deriv1 P), E.φ P.derivative]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (E.φ (poly3Y1 K)),
      KaehlerDifferential.D K R (E.φ P)]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact ha'
    · exact isUnit_one
    · exact hP'
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly1 E.φ a₀
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, zero_add, add_zero, one_smul, E.omegaBasis_apply]
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        E.omegaBasis_apply]
      exact kaehlerD_poly3 E.φ P
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let eIdx : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun i => match i with | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inr 0 | ⟨2, _⟩ => Sum.inl 1
      invFun := fun s => match s with | Sum.inl ⟨0, _⟩ => 0 | Sum.inl ⟨1, _⟩ => 2 | Sum.inr ⟨0, _⟩ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) := b3.reindex eIdx
  have hb : ∀ j : Fin 2, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    fin_cases j
    · change b (Sum.inl 0) = KaehlerDifferential.D K R ((E.φ ∘ t) 0)
      rw [Module.Basis.reindex_apply]
      change b3 0 = KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀)))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 0
    · change b (Sum.inl 1) = KaehlerDifferential.D K R ((E.φ ∘ t) 1)
      rw [Module.Basis.reindex_apply]
      change b3 2 = KaehlerDifferential.D K R (E.φ P)
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 2
  have hspec := SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ P] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

/-- Smooth-CI bridge 3: `![C P₁, Q₁]` (`y₀` free). -/
theorem EtalePoly3Data.vanish_y1_y2 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {P₁ : Poly2 K} (hP₁ : P₁ ≠ 0) {Q₁ : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hQlc : Q₁.leadingCoeff = B)
    (hBu : IsUnit (E.φ (Polynomial.C B)))
    (hP₁' : IsUnit (E.φ (Polynomial.C P₁.derivative)))
    (hQ₁' : IsUnit (E.φ Q₁.derivative)) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C P₁), E.φ Q₁] 4 := by
  let t : Fin 2 → Poly3 K := ![Polynomial.C P₁, Q₁]
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_of_isUnit hBu t (permReg_poly3_poly2_poly3 hP₁ hB hQlc)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![1, 0, 0;
       E.φ (Polynomial.C (poly2Deriv0 P₁)), E.φ (Polynomial.C P₁.derivative), 0;
       E.φ (poly3Deriv0 Q₁), E.φ (poly3Deriv1 Q₁), E.φ Q₁.derivative]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (poly3Y0 K)),
      KaehlerDifferential.D K R (E.φ (Polynomial.C P₁)),
      KaehlerDifferential.D K R (E.φ Q₁)]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact isUnit_one
    · exact hP₁'
    · exact hQ₁'
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, one_smul, E.omegaBasis_apply]
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly2 E.φ P₁
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        E.omegaBasis_apply]
      exact kaehlerD_poly3 E.φ Q₁
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let eIdx : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun i => match i with | ⟨0, _⟩ => Sum.inr 0 | ⟨1, _⟩ => Sum.inl 0 | ⟨2, _⟩ => Sum.inl 1
      invFun := fun s => match s with | Sum.inl ⟨0, _⟩ => 1 | Sum.inl ⟨1, _⟩ => 2 | Sum.inr ⟨0, _⟩ => 0
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) := b3.reindex eIdx
  have hb : ∀ j : Fin 2, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    fin_cases j
    · change b (Sum.inl 0) = KaehlerDifferential.D K R ((E.φ ∘ t) 0)
      rw [Module.Basis.reindex_apply]
      change b3 1 = KaehlerDifferential.D K R (E.φ (Polynomial.C P₁))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 1
    · change b (Sum.inl 1) = KaehlerDifferential.D K R ((E.φ ∘ t) 1)
      rw [Module.Basis.reindex_apply]
      change b3 2 = KaehlerDifferential.D K R (E.φ Q₁)
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 2
  have hspec := SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C P₁), E.φ Q₁] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

/-- Smooth-CI bridge 4 (codimension 3): `![C (C a₀), C b₀, H₃]`. -/
theorem EtalePoly3Data.vanish_y0_y1_y2 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    {H₃ : Poly3 K} (hH₃ : H₃.Monic)
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb' : IsUnit (E.φ (Polynomial.C b₀.derivative)))
    (hH' : IsUnit (E.φ H₃.derivative)) :
    SpecSupportVanishes K R
      ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀), E.φ H₃] 4 := by
  let t : Fin 3 → Poly3 K := ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃]
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_one t (permReg_poly3_y0_y1_y2 ha₀ hb₀ hH₃)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![E.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       E.φ (Polynomial.C (poly2Deriv0 b₀)), E.φ (Polynomial.C b₀.derivative), 0;
       E.φ (poly3Deriv0 H₃), E.φ (poly3Deriv1 H₃), E.φ H₃.derivative]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (E.φ (Polynomial.C b₀)),
      KaehlerDifferential.D K R (E.φ H₃)]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact ha'
    · exact hb'
    · exact hH'
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly1 E.φ a₀
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly2 E.φ b₀
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        E.omegaBasis_apply]
      exact kaehlerD_poly3 E.φ H₃
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let b : Module.Basis (Fin 3 ⊕ Fin 0) R (KaehlerDifferential K R) :=
    b3.reindex (Equiv.sumEmpty (Fin 3) (Fin 0)).symm
  have hb : ∀ j : Fin 3, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    rw [Module.Basis.reindex_apply]
    change b3 j = KaehlerDifferential.D K R ((E.φ ∘ t) j)
    rw [basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv j]
    fin_cases j <;> rfl
  have hspec := (SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb).mono (by norm_num : (4 : ℤ) ≤ 6)
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀), E.φ H₃] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

/-! ### Level 0: `V(C (C a₀), C b₀, fs…)` (`a₀` monic irreducible, `b₀ mod a₀ ≠ 0`) -/

private lemma specSupportVanishes_etale3_level0_aux
    {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀) :
    have _ : (Ideal.span {a₀}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha₀_irr
    let _ : Field (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.field (Ideal.span {a₀})
    let π₁ : Poly1 K →+* (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.mk (Ideal.span {a₀})
    ∀ (d : ℕ) {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
      (b : Poly2 K) (q : Polynomial (Poly1 K ⧸ Ideal.span {a₀})),
      b.Monic → q.Monic → IsCoprime q q.derivative → b.map π₁ = q → q.natDegree = d →
      ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (Fin.cons (E.φ (Polynomial.C (Polynomial.C a₀)))
          (Fin.cons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) 4 := by
  classical
  dsimp only
  have : (Ideal.span {a₀}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha₀_irr
  let _ : Field (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.field (Ideal.span {a₀})
  let K₁ := Poly1 K ⧸ Ideal.span {a₀}
  let π₁ : Poly1 K →+* K₁ := Ideal.Quotient.mk (Ideal.span {a₀})
  have : CharZero K₁ := charZero_of_ringHom (π₁.comp Polynomial.C)
  have hcop_a₀ : IsCoprime a₀ a₀.derivative := irreducible_isCoprime_derivative ha₀_irr
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro R _ _ E b q hb_mon hq_mon hq_cop hbq hdeg m fs
    rcases monic_separable_split hq_mon hq_cop with hdeg0 | hq_irr |
      ⟨q₁, q₂, hq₁_mon, hq₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · -- Case 1: `q.natDegree = 0`, so `q = 1`, empty zero locus.
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg0
      have h1b : (1 - b).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_one, hbq, hq1, sub_self]
      have h1mem_b : 1 - b ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
        (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) (1 - b)).mpr h1b
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h1mem_b
      obtain ⟨w, hw⟩ := h1mem_b
      have h1eq : E.φ (Polynomial.C w) * E.φ (Polynomial.C (Polynomial.C a₀)) +
          E.φ (Polynomial.C b) = 1 := by
        rw [← map_mul, ← map_add, ← Polynomial.C_mul, ← Polynomial.C_add, mul_comm w, ← hw]
        simp
      refine SpecSupportVanishes.of_one_mem ?_
      rw [← h1eq]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) ?_
      · exact Ideal.subset_span ⟨0, rfl⟩
      · exact Ideal.subset_span ⟨1, rfl⟩
    · -- Case 2: `Irreducible q`, so `K₂ = K₁[X] ⧸ (q)` is a char-0 field.
      have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
      let _ : Field (K₁[X] ⧸ Ideal.span {q}) := Ideal.Quotient.field (Ideal.span {q})
      let K₂ := K₁[X] ⧸ Ideal.span {q}
      let qK₂ : K₁[X] →+* K₂ := Ideal.Quotient.mk (Ideal.span {q})
      let π₂ : Poly2 K →+* K₂ := qK₂.comp (Polynomial.mapRingHom π₁)
      have : CharZero K₂ := charZero_of_ringHom (qK₂.comp Polynomial.C)
      have hπ₂_surj : Function.Surjective π₂ :=
        Ideal.Quotient.mk_surjective.comp
          (Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective)
      have hker_π₂ : RingHom.ker π₂ = Ideal.span {b} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀}) := by
        ext p
        rw [RingHom.mem_ker, mem_span_sup_map_C_iff_dvd]
        change qK₂ (p.map π₁) = 0 ↔ b.map π₁ ∣ p.map π₁
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hbq]
      have hker_span : RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b} := by
        rw [hker_π₂, Ideal.map_span, Set.image_singleton, ← Ideal.span_union,
          Set.union_comm, Set.singleton_union]
      have hmap_zero_iff : ∀ g : Poly3 K, g.map π₂ = 0 ↔
          g ∈ Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b} := fun g => by
        have hsp : Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b} =
            Ideal.map Polynomial.C (RingHom.ker π₂) := by
          rw [hker_span, Ideal.map_span, Set.image_pair]
        rw [hsp, mem_ideal_map_C_iff]
        constructor
        · intro h0 n
          rw [RingHom.mem_ker]
          have hn : (g.map π₂).coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
          rwa [Polynomial.coeff_map] at hn
        · intro hn
          ext n
          rw [Polynomial.coeff_map, Polynomial.coeff_zero]
          exact hn n
      have hcop_b_poly2 : (1 : Poly2 K) ∈
          Ideal.span {Polynomial.C a₀, b, b.derivative} := by
        obtain ⟨u, v, huv⟩ := hq_cop
        obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective u
        obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective v
        have hsub : (1 - (U * b + V * b.derivative)).map π₁ = 0 := by
          rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_mul, hU, hV, hbq, ← Polynomial.derivative_map, hbq, huv, sub_self]
        have hmem : 1 - (U * b + V * b.derivative) ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
          (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) _).mpr hsub
        rw [Ideal.map_span, Set.image_singleton] at hmem
        have h1eq : (1 : Poly2 K) =
            (1 - (U * b + V * b.derivative)) + U * b + V * b.derivative := by ring
        rw [h1eq]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
        · exact Ideal.span_mono (by rintro x rfl; simp) hmem
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      let J : Ideal K₂[X] := Ideal.span (Set.range fun i => (fs i).map π₂)
      obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
      by_cases hg0_zero : g0 = 0
      · -- Subcase 2a: all `fs i` vanish mod `(a₀, b)` → smooth codim-2 `![C (C a₀), C b]`.
        have hfs_mem : ∀ i : Fin m,
            fs i ∈ Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b} := fun i => by
          rw [← hmap_zero_iff]
          have hmem : (fs i).map π₂ ∈ Ideal.span ({0} : Set K₂[X]) := by
            rw [← hg0_zero]
            change (fs i).map π₂ ∈ K₂[X] ∙ g0
            rw [← hg0]
            exact Ideal.subset_span ⟨i, rfl⟩
          rwa [Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
        have hzl : ∀ p : PrimeSpectrum R,
            (∀ i : Fin 2, ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)] i ∈ p.asIdeal) ↔
            (∀ j : Fin (m + 2),
              (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) j ∈ p.asIdeal) := fun p => by
          constructor
          · intro h2 j
            refine Fin.cases (h2 0) (fun j' => Fin.cases (h2 1) (fun i => ?_) j') j
            have hle : Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b}) ≤ p.asIdeal := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, (rfl | rfl), rfl⟩
              · exact h2 0
              · exact h2 1
            exact hle (Ideal.mem_map_of_mem _ (hfs_mem i))
          · intro hm i
            fin_cases i
            · exact hm 0
            · exact hm 1
        refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
        -- Invert `E.φ (C (C a₀') * C b')` via `of_cover`.
        let d_jac : Poly3 K := Polynomial.C (Polynomial.C a₀.derivative) * Polynomial.C b.derivative
        have hcov : (1 : R) ∈
            Ideal.span (Set.range ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)]) ⊔
              Ideal.span (Set.range ![E.φ d_jac]) := by
          let Ibase : Ideal R :=
            Ideal.span (Set.range ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)])
          have ha'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C (Polynomial.C a₀.derivative))} := by
            obtain ⟨u, v, huv⟩ := hcop_a₀
            have h1 : E.φ (Polynomial.C (Polynomial.C u)) * E.φ (Polynomial.C (Polynomial.C a₀)) +
                E.φ (Polynomial.C (Polynomial.C v)) * E.φ (Polynomial.C (Polynomial.C a₀.derivative)) = 1 := by
              have h0 : E.φ (Polynomial.C (Polynomial.C (u * a₀ + v * a₀.derivative))) = 1 := by
                rw [huv, map_one, map_one, map_one]
              simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
            rw [← h1]
            exact Submodule.add_mem_sup
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
          have hb'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
            have hmap1 : E.φ (Polynomial.C 1) ∈
                Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                  (Ideal.span {Polynomial.C a₀, b, b.derivative}) :=
              Ideal.mem_map_of_mem _ hcop_b_poly2
            rw [Polynomial.C_1, map_one] at hmap1
            have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                (Ideal.span {Polynomial.C a₀, b, b.derivative}) ≤
                Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨1, rfl⟩)
              · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            exact hle hmap1
          obtain ⟨x₁, hx₁, y₁, hy₁, h1⟩ := Submodule.mem_sup.mp ha'mem
          obtain ⟨x₂, hx₂, y₂, hy₂, h2⟩ := Submodule.mem_sup.mp hb'mem
          rw [Ideal.mem_span_singleton] at hy₁ hy₂
          obtain ⟨r₁, rfl⟩ := hy₁
          obtain ⟨r₂, rfl⟩ := hy₂
          have hprod1 : (x₁ + E.φ (Polynomial.C (Polynomial.C a₀.derivative)) * r₁) *
              (x₂ + E.φ (Polynomial.C b.derivative) * r₂) = 1 := by rw [h1, h2, mul_one]
          rw [← hprod1]
          have hexp : (x₁ + E.φ (Polynomial.C (Polynomial.C a₀.derivative)) * r₁) *
              (x₂ + E.φ (Polynomial.C b.derivative) * r₂) =
              (x₁ * (x₂ + E.φ (Polynomial.C b.derivative) * r₂) +
                (E.φ (Polynomial.C (Polynomial.C a₀.derivative)) * r₁) * x₂) +
              (r₁ * r₂) * E.φ d_jac := by
            dsimp only [d_jac]; rw [map_mul]; ring
          rw [hexp]
          refine Submodule.add_mem_sup
            (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        refine SpecSupportVanishes.of_cover ![E.φ d_jac] hcov fun j => ?_
        fin_cases j
        change SpecSupportVanishes K (Localization.Away (E.φ d_jac))
          (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)]) 4
        let E' := E.localization_away (E.φ d_jac)
        have hd_unit : IsUnit (E'.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E.φ d_jac)
        have hmul_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            E'.φ (Polynomial.C b.derivative)) := by rwa [← map_mul]
        have ha'_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₀.derivative))) :=
          isUnit_of_mul_isUnit_left hmul_u
        have hb'_u : IsUnit (E'.φ (Polynomial.C b.derivative)) :=
          isUnit_of_mul_isUnit_right hmul_u
        have hfun : (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)]) =
            ![E'.φ (Polynomial.C (Polynomial.C a₀)), E'.φ (Polynomial.C b)] := by
          funext i; fin_cases i <;> rfl
        rw [hfun]
        exact E'.vanish_y0_y1 ha₀_mon.ne_zero hb_mon ha'_u hb'_u
      · -- Subcase 2b: `g0 ≠ 0` → monic squarefree lift `H₃`, smooth codim-3 `![C (C a₀), C b, H₃]`.
        obtain ⟨h₃, N₃, hh₃_mon, hh₃_cop, hh₃_dvd, hg0_dvd, _⟩ := exists_sqfreePart g0 hg0_zero
        obtain ⟨H₃, hH₃_mon, hH₃_map⟩ := exists_monic_lift_of_surjective π₂ hπ₂_surj hh₃_mon
        have hfs_mem : ∀ i : Fin m,
            fs i ∈ Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃} := fun i => by
          have hiJ : (fs i).map π₂ ∈ Ideal.span {g0} := by
            change (fs i).map π₂ ∈ K₂[X] ∙ g0
            rw [← hg0]
            exact Ideal.subset_span ⟨i, rfl⟩
          rw [Ideal.mem_span_singleton] at hiJ
          obtain ⟨u0, hu0⟩ := hh₃_dvd.trans hiJ
          obtain ⟨U, hU⟩ := Polynomial.map_surjective π₂ hπ₂_surj u0
          have hsub0 : (fs i - H₃ * U).map π₂ = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_mul, hH₃_map, hU, hu0, sub_self]
          have hsub_mem := (hmap_zero_iff (fs i - H₃ * U)).mp hsub0
          have heq : fs i = (fs i - H₃ * U) + U * H₃ := by ring
          rw [heq]
          refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          exact Ideal.span_mono (by rintro x (rfl | rfl) <;> simp) hsub_mem
        have hH₃_pow : H₃ ^ N₃ ∈
            Ideal.span (insert (Polynomial.C (Polynomial.C a₀))
              (insert (Polynomial.C b) (Set.range fs))) := by
          have hpowJ : h₃ ^ N₃ ∈ J := by
            rw [hg0, Ideal.mem_span_singleton]
            exact hg0_dvd
          rw [Ideal.mem_span_range_iff_exists_fun] at hpowJ
          obtain ⟨c, hc⟩ := hpowJ
          have hU_ex : ∀ i : Fin m, ∃ U : Poly3 K, U.map π₂ = c i :=
            fun i => Polynomial.map_surjective π₂ hπ₂_surj (c i)
          choose U hU using hU_ex
          have hsub0 : (H₃ ^ N₃ - ∑ i : Fin m, U i * fs i).map π₂ = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum, hH₃_map, ← hc]
            rw [sub_eq_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Polynomial.map_mul, hU i]
          have hsub_mem := (hmap_zero_iff _).mp hsub0
          have heq : H₃ ^ N₃ = (H₃ ^ N₃ - ∑ i : Fin m, U i * fs i) + ∑ i : Fin m, U i * fs i := by
            ring
          rw [heq]
          refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun i _ =>
            Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ ⟨i, rfl⟩))))
          exact Ideal.span_mono (by
            rintro x (rfl | rfl)
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hsub_mem
        have hzl : ∀ p : PrimeSpectrum R,
            (∀ i : Fin 3, ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃] i ∈ p.asIdeal) ↔
            (∀ j : Fin (m + 2),
              (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) j ∈ p.asIdeal) := fun p => by
          constructor
          · intro h3 j
            refine Fin.cases (h3 0) (fun j' => Fin.cases (h3 1) (fun i => ?_) j') j
            have hle : Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃}) ≤ p.asIdeal := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl
              · exact h3 0
              · exact h3 1
              · exact h3 2
            exact hle (Ideal.mem_map_of_mem _ (hfs_mem i))
          · intro hm i
            fin_cases i
            · exact hm 0
            · exact hm 1
            · have hle : Ideal.map E.φ.toRingHom
                  (Ideal.span (insert (Polynomial.C (Polynomial.C a₀))
                    (insert (Polynomial.C b) (Set.range fs)))) ≤ p.asIdeal := by
                rw [Ideal.map_span, Ideal.span_le]
                rintro _ ⟨x, hx, rfl⟩
                rcases hx with rfl | rfl | ⟨k, rfl⟩
                · exact hm 0
                · exact hm 1
                · exact hm k.succ.succ
              have hpow_in : (E.φ H₃) ^ N₃ ∈ p.asIdeal := by
                rw [← map_pow]
                exact hle (Ideal.mem_map_of_mem _ hH₃_pow)
              exact p.isPrime.mem_of_pow_mem N₃ hpow_in
        refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
        -- Invert `E.φ (C (C a₀') * C b' * H₃')` via `of_cover`.
        let d_jac : Poly3 K :=
          Polynomial.C (Polynomial.C a₀.derivative) * Polynomial.C b.derivative * H₃.derivative
        have hcop_H₃ : (1 : Poly3 K) ∈
            Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃, H₃.derivative} := by
          obtain ⟨u, v, huv⟩ := hh₃_cop
          obtain ⟨U, hU⟩ := Polynomial.map_surjective π₂ hπ₂_surj u
          obtain ⟨V, hV⟩ := Polynomial.map_surjective π₂ hπ₂_surj v
          have hsub0 : (1 - (U * H₃ + V * H₃.derivative)).map π₂ = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
              Polynomial.map_mul, hU, hV, hH₃_map, ← Polynomial.derivative_map, hH₃_map, huv, sub_self]
          have hsub_mem := (hmap_zero_iff _).mp hsub0
          have heq : (1 : Poly3 K) = (1 - (U * H₃ + V * H₃.derivative)) +
              U * H₃ + V * H₃.derivative := by ring
          rw [heq]
          refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
          · exact Ideal.span_mono (by rintro x (rfl | rfl) <;> simp) hsub_mem
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        have hcov : (1 : R) ∈
            Ideal.span (Set.range
              ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃]) ⊔
            Ideal.span (Set.range ![E.φ d_jac]) := by
          let Ibase : Ideal R := Ideal.span (Set.range
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃])
          have hstep : ∀ (x y : R),
              (1 : R) ∈ Ibase ⊔ Ideal.span {x} → (1 : R) ∈ Ibase ⊔ Ideal.span {y} →
              (1 : R) ∈ Ibase ⊔ Ideal.span {x * y} := fun x y hx hy => by
            obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := Submodule.mem_sup.mp hx
            obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := Submodule.mem_sup.mp hy
            rw [Ideal.mem_span_singleton] at hb₁ hb₂
            obtain ⟨r₁, rfl⟩ := hb₁
            obtain ⟨r₂, rfl⟩ := hb₂
            have hprod1 : (a₁ + x * r₁) * (a₂ + y * r₂) = 1 := by rw [h1, h2, mul_one]
            rw [← hprod1]
            have hexp : (a₁ + x * r₁) * (a₂ + y * r₂) =
                (a₁ * (a₂ + y * r₂) + x * r₁ * a₂) + (r₁ * r₂) * (x * y) := by ring
            rw [hexp]
            exact Submodule.add_mem_sup
              (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha₁) (Ideal.mul_mem_left _ _ ha₂))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
          have ha'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C (Polynomial.C a₀.derivative))} := by
            obtain ⟨u, v, huv⟩ := hcop_a₀
            have h1 : E.φ (Polynomial.C (Polynomial.C u)) * E.φ (Polynomial.C (Polynomial.C a₀)) +
                E.φ (Polynomial.C (Polynomial.C v)) * E.φ (Polynomial.C (Polynomial.C a₀.derivative)) = 1 := by
              have h0 : E.φ (Polynomial.C (Polynomial.C (u * a₀ + v * a₀.derivative))) = 1 := by
                rw [huv, map_one, map_one, map_one]
              simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
            rw [← h1]
            exact Submodule.add_mem_sup
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
          have hb'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
            have hmap1 : E.φ (Polynomial.C 1) ∈
                Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                  (Ideal.span {Polynomial.C a₀, b, b.derivative}) :=
              Ideal.mem_map_of_mem _ hcop_b_poly2
            rw [Polynomial.C_1, map_one] at hmap1
            have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                (Ideal.span {Polynomial.C a₀, b, b.derivative}) ≤
                Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨1, rfl⟩)
              · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            exact hle hmap1
          have hH'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ H₃.derivative} := by
            have hmap1 : E.φ 1 ∈ Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃, H₃.derivative}) :=
              Ideal.mem_map_of_mem _ hcop_H₃
            rw [map_one] at hmap1
            have hle : Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃, H₃.derivative}) ≤
                Ibase ⊔ Ideal.span {E.φ H₃.derivative} := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl | rfl
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨1, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨2, rfl⟩)
              · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            exact hle hmap1
          have h123 := hstep _ _ (hstep _ _ ha'mem hb'mem) hH'mem
          have hrange : Set.range ![E.φ d_jac] =
              ({E.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
                E.φ (Polynomial.C b.derivative) * E.φ H₃.derivative} : Set R) := by
            ext x; simp [d_jac, map_mul]
          rwa [hrange]
        refine SpecSupportVanishes.of_cover ![E.φ d_jac] hcov fun j => ?_
        fin_cases j
        change SpecSupportVanishes K (Localization.Away (E.φ d_jac))
          (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃]) 4
        let E' := E.localization_away (E.φ d_jac)
        have hd_unit : IsUnit (E'.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E.φ d_jac)
        have hmul_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            E'.φ (Polynomial.C b.derivative) * E'.φ H₃.derivative) := by
          simpa [d_jac, map_mul] using hd_unit
        have hab_u := isUnit_of_mul_isUnit_left hmul_u
        have ha'_u := isUnit_of_mul_isUnit_left hab_u
        have hb'_u := isUnit_of_mul_isUnit_right hab_u
        have hH'_u := isUnit_of_mul_isUnit_right hmul_u
        have hfun : (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃]) =
            ![E'.φ (Polynomial.C (Polynomial.C a₀)), E'.φ (Polynomial.C b), E'.φ H₃] := by
          funext i; fin_cases i <;> rfl
        rw [hfun]
        exact E'.vanish_y0_y1_y2 ha₀_mon.ne_zero hb_mon hH₃_mon ha'_u hb'_u hH'_u
    · -- Case 3: `q = q₁ * q₂` coprime strictly smaller → lift and cover by `D(C b₁), D(C b₂)`.
      obtain ⟨b₁, hb₁_mon, hb₁_map⟩ :=
        exists_monic_lift_of_surjective π₁ Ideal.Quotient.mk_surjective hq₁_mon
      obtain ⟨b₂, hb₂_mon, hb₂_map⟩ :=
        exists_monic_lift_of_surjective π₁ Ideal.Quotient.mk_surjective hq₂_mon
      have hsub_prod : (b - b₁ * b₂).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hbq, hb₁_map, hb₂_map, hprod, sub_self]
      have hsub_mem : b - b₁ * b₂ ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
        (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) _).mpr hsub_prod
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hsub_mem
      obtain ⟨w, hw⟩ := hsub_mem
      have hcop_lift : (1 : Poly2 K) ∈ Ideal.span {Polynomial.C a₀, b₁, b₂} := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective u
        obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective v
        have h0 : (1 - (U * b₁ + V * b₂)).map π₁ = 0 := by
          rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_mul, hU, hV, hb₁_map, hb₂_map, huv, sub_self]
        have hm : 1 - (U * b₁ + V * b₂) ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
          (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) _).mpr h0
        rw [Ideal.map_span, Set.image_singleton] at hm
        have heq : (1 : Poly2 K) = (1 - (U * b₁ + V * b₂)) + U * b₁ + V * b₂ := by ring
        rw [heq]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
        · exact Ideal.span_mono (by rintro x rfl; simp) hm
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have hcov : (1 : R) ∈
          Ideal.span (Set.range (Fin.cons (E.φ (Polynomial.C (Polynomial.C a₀)))
            (Fin.cons (E.φ (Polynomial.C b)) (E.φ ∘ fs)))) ⊔
          Ideal.span (Set.range ![E.φ (Polynomial.C b₁), E.φ (Polynomial.C b₂)]) := by
        have hmap1 : E.φ (Polynomial.C 1) ∈
            Ideal.map (E.φ.toRingHom.comp Polynomial.C) (Ideal.span {Polynomial.C a₀, b₁, b₂}) :=
          Ideal.mem_map_of_mem _ hcop_lift
        rw [Polynomial.C_1, map_one] at hmap1
        have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
            (Ideal.span {Polynomial.C a₀, b₁, b₂}) ≤
            Ideal.span (Set.range (Fin.cons (E.φ (Polynomial.C (Polynomial.C a₀)))
              (Fin.cons (E.φ (Polynomial.C b)) (E.φ ∘ fs)))) ⊔
            Ideal.span (Set.range ![E.φ (Polynomial.C b₁), E.φ (Polynomial.C b₂)]) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨x, hx, rfl⟩
          rcases hx with rfl | rfl | rfl
          · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
          · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
          · exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩)
        exact hle hmap1
      refine SpecSupportVanishes.of_cover ![E.φ (Polynomial.C b₁), E.φ (Polynomial.C b₂)] hcov
        fun j => ?_
      fin_cases j
      · -- On `D(E.φ (C b₁))`: `b₁` is a unit, so `V(a₀, b, fs) = V(a₀, b₂, fs)`.
        let E' := E.localization_away (E.φ (Polynomial.C b₁))
        have hu1 : IsUnit (E'.φ (Polynomial.C b₁)) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C b₁))
        have hb_eq : E'.φ (Polynomial.C b) =
            E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) +
              E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
          have hb2 : b = b₁ * b₂ + Polynomial.C a₀ * w := by
            have := hw; linear_combination this
          rw [hb2, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_mul, map_add, map_mul, map_mul]
        have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C b₁))),
            (∀ k : Fin (m + 2), (finCons (E'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E'.φ (Polynomial.C b₂)) (E'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            change E'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 1))
              (p.asIdeal.mul_mem_right _ (h 0))
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            have hb_in : E'.φ (Polynomial.C b) ∈ p.asIdeal := h 1
            have ha_in : E'.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal := h 0
            have hprod_in : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have h1 : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) =
                  E'.φ (Polynomial.C b) - E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
                rw [hb_eq]; ring
              rw [h1]
              exact p.asIdeal.sub_mem hb_in (p.asIdeal.mul_mem_right _ ha_in)
            exact (p.isPrime.mem_or_mem hprod_in).resolve_left fun h1 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl
          (ih q₂.natDegree (hdeg ▸ hlt₂) E' b₂ q₂ hb₂_mon hq₂_mon hcop₂ hb₂_map rfl fs)
      · -- On `D(E.φ (C b₂))`: `b₂` is a unit, so `V(a₀, b, fs) = V(a₀, b₁, fs)`.
        let E' := E.localization_away (E.φ (Polynomial.C b₂))
        have hu2 : IsUnit (E'.φ (Polynomial.C b₂)) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C b₂))
        have hb_eq : E'.φ (Polynomial.C b) =
            E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) +
              E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
          have hb2 : b = b₁ * b₂ + Polynomial.C a₀ * w := by
            have := hw; linear_combination this
          rw [hb2, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_mul, map_add, map_mul, map_mul]
        have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C b₂))),
            (∀ k : Fin (m + 2), (finCons (E'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E'.φ (Polynomial.C b₁)) (E'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            change E'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_right _ (h 1))
              (p.asIdeal.mul_mem_right _ (h 0))
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            have hb_in : E'.φ (Polynomial.C b) ∈ p.asIdeal := h 1
            have ha_in : E'.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal := h 0
            have hprod_in : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have h1 : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) =
                  E'.φ (Polynomial.C b) - E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
                rw [hb_eq]; ring
              rw [h1]
              exact p.asIdeal.sub_mem hb_in (p.asIdeal.mul_mem_right _ ha_in)
            exact (p.isPrime.mem_or_mem hprod_in).resolve_right fun h2 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl
          (ih q₁.natDegree (hdeg ▸ hlt₁) E' b₁ q₁ hb₁_mon hq₁_mon hcop₁ hb₁_map rfl fs)

/-- **Level 0 (étale 3-variable purity):** `V(C (C a₀), C b₀, fs…)` vanishes below degree 4
whenever `a₀ : Poly1 K` is monic irreducible and `b₀ : Poly2 K` is nonzero modulo `a₀`. -/
theorem specSupportVanishes_etale3_level0 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    {b₀ : Poly2 K} (hb₀ : b₀.map (Ideal.Quotient.mk (Ideal.span {a₀})) ≠ 0)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) 4 := by
  classical
  have : (Ideal.span {a₀}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha₀_irr
  let _ : Field (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.field (Ideal.span {a₀})
  let K₁ := Poly1 K ⧸ Ideal.span {a₀}
  let π₁ : Poly1 K →+* K₁ := Ideal.Quotient.mk (Ideal.span {a₀})
  have : CharZero K₁ := charZero_of_ringHom (π₁.comp Polynomial.C)
  obtain ⟨q, N, hq_mon, hq_cop, hq_dvd, hb₀_dvd, _⟩ := exists_sqfreePart (b₀.map π₁) hb₀
  obtain ⟨b, hb_mon, hb_map⟩ := exists_monic_lift_of_surjective π₁ Ideal.Quotient.mk_surjective hq_mon
  have hb₀_in : b₀ ∈ Ideal.span {b} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
    (mem_span_sup_map_C_iff_dvd (Ideal.span {a₀}) b b₀).mpr (hb_map.symm ▸ hq_dvd)
  have hbN_in : b ^ N ∈ Ideal.span {b₀} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀}) := by
    rw [mem_span_sup_map_C_iff_dvd, Polynomial.map_pow, hb_map]
    exact hb₀_dvd
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 2), (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2), (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k
      refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
      have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
          (Ideal.span {b} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀})) ≤ p.asIdeal := by
        rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_span, sup_le_iff,
          Ideal.span_le, Ideal.span_le]
        constructor
        · rintro _ ⟨x, rfl, rfl⟩; exact h 1
        · rintro _ ⟨x, rfl, rfl⟩; exact h 0
      exact hle (Ideal.mem_map_of_mem _ hb₀_in)
    · intro h k
      refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
      have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
          (Ideal.span {b₀} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀})) ≤ p.asIdeal := by
        rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_span, sup_le_iff,
          Ideal.span_le, Ideal.span_le]
        constructor
        · rintro _ ⟨x, rfl, rfl⟩; exact h 1
        · rintro _ ⟨x, rfl, rfl⟩; exact h 0
      have hpow_in : (E.φ (Polynomial.C b)) ^ N ∈ p.asIdeal := by
        rw [← map_pow, ← Polynomial.C_pow]
        exact hle (Ideal.mem_map_of_mem _ hbN_in)
      exact p.isPrime.mem_of_pow_mem N hpow_in
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_etale3_level0_aux ha₀_mon ha₀_irr q.natDegree E b q hb_mon hq_mon
      hq_cop hb_map rfl fs)

/-! ### Level 1: `V(C (C a₀), fs…)` (`a₀ ≠ 0`, no irred factor divides all `fs`) -/

/-- Helper: `1 ∈ I ⊔ (x)` and `1 ∈ I ⊔ (y)` imply `1 ∈ I ⊔ (x * y)`. -/
lemma one_mem_sup_span_mul {R : Type u} [CommRing R] (I : Ideal R) {x y : R}
    (hx : (1 : R) ∈ I ⊔ Ideal.span {x}) (hy : (1 : R) ∈ I ⊔ Ideal.span {y}) :
    (1 : R) ∈ I ⊔ Ideal.span {x * y} := by
  obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := Submodule.mem_sup.mp hy
  rw [Ideal.mem_span_singleton] at hb₁ hb₂
  obtain ⟨r₁, rfl⟩ := hb₁
  obtain ⟨r₂, rfl⟩ := hb₂
  have hprod1 : (a₁ + x * r₁) * (a₂ + y * r₂) = 1 := by rw [h1, h2, mul_one]
  rw [← hprod1]
  have hexp : (a₁ + x * r₁) * (a₂ + y * r₂) =
      (a₁ * (a₂ + y * r₂) + x * r₁ * a₂) + (r₁ * r₂) * (x * y) := by ring
  rw [hexp]
  exact Submodule.add_mem_sup
    (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha₁) (Ideal.mul_mem_left _ _ ha₂))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

private lemma level1_strat_closed {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    {S : Type u} [CommRing S] [Algebra K S] (ES : EtalePoly3Data K S)
    {m : ℕ} (fs : Fin m → Poly3 K) (B : Poly2 K)
    (hB : B.map (Ideal.Quotient.mk (Ideal.span {a})) ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc (finCons (ES.φ (Polynomial.C (Polynomial.C a))) (ES.φ ∘ fs))
        (ES.φ (Polynomial.C B))) 4 := by
  have hzl : ∀ p : PrimeSpectrum S,
      (∀ k : Fin (m + 2),
        (finCons (ES.φ (Polynomial.C (Polynomial.C a)))
          (finCons (ES.φ (Polynomial.C B)) (ES.φ ∘ fs))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2),
        (finSnoc (finCons (ES.φ (Polynomial.C (Polynomial.C a))) (ES.φ ∘ fs))
          (ES.φ (Polynomial.C B))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [finSnoc, Fin.snoc_last]; exact h 1
      · rw [finSnoc, Fin.snoc_castSucc]
        refine Fin.cases (h 0) (fun i => h i.succ.succ) k'
    · intro h k
      refine Fin.cases ?_ (fun k' => Fin.cases ?_ (fun i => ?_) k') k
      · have h0 := h (0 : Fin (m + 1)).castSucc
        rwa [finSnoc, Fin.snoc_castSucc] at h0
      · have hl := h (Fin.last (m + 1))
        rwa [finSnoc, Fin.snoc_last] at hl
      · have hi := h i.succ.castSucc
        rwa [finSnoc, Fin.snoc_castSucc] at hi
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_etale3_level0 ES ha_mon ha_irr hB fs)

private lemma specSupportVanishes_etale3_level1_irred {K₁ : Type u} [Field K₁]
    {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
    (q : (FractionRing K₁[X])[X]) (hq_mon : q.Monic) (hq_cop : IsCoprime q q.derivative)
    {m : ℕ} (fs : Fin m → Poly3 K) (N : ℕ)
    (hq_dvd : ∀ i : Fin m, q ∣ ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i))
    (hq_pow : q ^ N ∈ Ideal.span (Set.range fun i =>
        ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i))) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hcop_a : IsCoprime a a.derivative := irreducible_isCoprime_derivative ha_irr
  obtain ⟨b₀, p, hb₀_ne, hp_lc, hp_deg, hp_map⟩ := exists_clear_denom_poly_monic hq_mon
  have hp_ne : p ≠ 0 := fun h0 => hb₀_ne (by rw [← hp_lc, h0, Polynomial.leadingCoeff_zero])
  obtain ⟨P, hP_map, hP_deg, hP_lc⟩ := exists_lift_same_natDegree_of_surjective Φ₁ hΦ₁_surj hp_ne
  let B₀ : Poly2 K := P.leadingCoeff
  have hB₀_map : B₀.map π₁ = b₀ := by
    change Φ₁ P.leadingCoeff = b₀
    rw [hP_lc, hp_lc]
  have hB₀_ne_mod : B₀.map π₁ ≠ 0 := hB₀_map.symm ▸ hb₀_ne
  have hB₀_ne : B₀ ≠ 0 := fun h0 => hB₀_ne_mod (by rw [h0, Polynomial.map_zero])
  have hΨ₁F_P : Ψ₁F P = Polynomial.C (ι₁ b₀) * q := by
    change (P.map Φ₁).map ι₁ = Polynomial.C (ι₁ b₀) * q
    rw [hP_map, hp_map]
  have hb₀F : ι₁ b₀ ≠ 0 := fun h0 =>
    hb₀_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
  have hΨ₁F_P' : Ψ₁F P.derivative = Polynomial.C (ι₁ b₀) * q.derivative := by
    change (P.derivative.map Φ₁).map ι₁ = Polynomial.C (ι₁ b₀) * q.derivative
    rw [← Polynomial.derivative_map, hP_map, ← Polynomial.derivative_map, hp_map,
      Polynomial.derivative_C_mul]
  have hfs_clear : ∀ i : Fin m, ∃ (Bi : Poly2 K) (Wi Vi : Poly3 K), Bi.map π₁ ≠ 0 ∧
      Polynomial.C Bi * fs i = Wi * Polynomial.C (Polynomial.C a) + Vi * P := fun i => by
    obtain ⟨u, hu⟩ := hq_dvd i
    have hmem : Ψ₁F (fs i) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F P) := by
      have h1 : Ψ₁F (fs i) = (Polynomial.C (ι₁ b₀)⁻¹ * u) * Ψ₁F P := by
        rw [hΨ₁F_P, hu]
        calc q * u = Polynomial.C ((ι₁ b₀)⁻¹ * ι₁ b₀) * (q * u) := by
              rw [inv_mul_cancel₀ hb₀F, map_one, one_mul]
          _ = Polynomial.C (ι₁ b₀)⁻¹ * u * (Polynomial.C (ι₁ b₀) * q) := by
              rw [map_mul]; ring
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨Bi, Wi, Ui, hBi_ne, hBi_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker (fun _ : Fin 1 => P) (fs i) hmem
    refine ⟨Bi, Wi, Ui 0, hBi_ne, ?_⟩
    simpa [Fin.sum_univ_one] using hBi_eq
  choose B₁f W₁f V₁f hB₁f_ne hB₁f_eq using hfs_clear
  let B₁ : Poly2 K := ∏ i : Fin m, B₁f i
  have hB₁_ne : B₁.map π₁ ≠ 0 := by
    rw [Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hB₁f_ne i
  have hPN_mem_F : Ψ₁F (P ^ N) ∈ Ideal.span (Set.range fun i => Ψ₁F (fs i)) := by
    rw [map_pow, hΨ₁F_P, mul_pow]
    exact Ideal.mul_mem_left _ _ hq_pow
  obtain ⟨B₂, W₂, U₂, hB₂_ne, hB₂_eq⟩ :=
    exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker fs (P ^ N) hPN_mem_F
  have h1_cop_F : Ψ₁F 1 ∈ Ideal.span (Set.range fun i : Fin 2 => Ψ₁F (![P, P.derivative] i)) := by
    obtain ⟨u, v, huv⟩ := hq_cop
    rw [map_one]
    have h1 : (1 : F₁[X]) =
        (Polynomial.C (ι₁ b₀)⁻¹ * u) * Ψ₁F (![P, P.derivative] 0) +
        (Polynomial.C (ι₁ b₀)⁻¹ * v) * Ψ₁F (![P, P.derivative] 1) := by
      change (1 : F₁[X]) =
        (Polynomial.C (ι₁ b₀)⁻¹ * u) * Ψ₁F P +
        (Polynomial.C (ι₁ b₀)⁻¹ * v) * Ψ₁F P.derivative
      rw [hΨ₁F_P, hΨ₁F_P']
      calc (1 : F₁[X]) = Polynomial.C ((ι₁ b₀)⁻¹ * ι₁ b₀) * (u * q + v * q.derivative) := by
            rw [inv_mul_cancel₀ hb₀F, map_one, one_mul, huv]
        _ = Polynomial.C (ι₁ b₀)⁻¹ * u * (Polynomial.C (ι₁ b₀) * q) +
            Polynomial.C (ι₁ b₀)⁻¹ * v * (Polynomial.C (ι₁ b₀) * q.derivative) := by
            rw [map_mul]; ring
    rw [h1]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
  obtain ⟨B₃, W₃, U₃, hB₃_ne, hB₃_eq⟩ :=
    exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker ![P, P.derivative] 1 h1_cop_F
  rw [mul_one, Fin.sum_univ_two] at hB₃_eq
  let B : Poly2 K := B₀ * B₁ * B₂ * B₃
  have hB_ne : B.map π₁ ≠ 0 := by
    simp only [B, Polynomial.map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB₀_ne_mod hB₁_ne) hB₂_ne) hB₃_ne
  refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C B))
    (level1_strat_closed ha_mon ha_irr E fs B ((map_ne_zero_iff_quotient π₁ hker B).mp hB_ne)) ?_
  let E' := E.localization_away (E.φ (Polynomial.C B))
  have hB_unit : IsUnit (E'.φ (Polynomial.C B)) :=
    IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C B))
  have hB_prod : IsUnit (E'.φ (Polynomial.C B₀) * E'.φ (Polynomial.C B₁) *
      E'.φ (Polynomial.C B₂) * E'.φ (Polynomial.C B₃)) := by
    simpa [B, Polynomial.C_mul, map_mul] using hB_unit
  have hB₀₁₂_u := isUnit_of_mul_isUnit_left hB_prod
  have hB₀₁_u := isUnit_of_mul_isUnit_left hB₀₁₂_u
  have hB₀_u := isUnit_of_mul_isUnit_left hB₀₁_u
  have hB₁_u := isUnit_of_mul_isUnit_right hB₀₁_u
  have hB₂_u := isUnit_of_mul_isUnit_right hB₀₁₂_u
  have hB₃_u := isUnit_of_mul_isUnit_right hB_prod
  have hB₁f_u : ∀ i : Fin m, IsUnit (E'.φ (Polynomial.C (B₁f i))) := fun i => by
    have hfac : E'.φ (Polynomial.C B₁) =
        E'.φ (Polynomial.C (B₁f i)) *
          E'.φ (Polynomial.C (∏ j ∈ Finset.univ.erase i, B₁f j)) := by
      rw [← map_mul, ← Polynomial.C_mul,
        Finset.mul_prod_erase Finset.univ B₁f (Finset.mem_univ i)]
    rw [hfac] at hB₁_u
    exact isUnit_of_mul_isUnit_left hB₁_u
  have hB₁f_E' : ∀ i : Fin m, E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) =
      E'.φ (W₁f i) * E'.φ (Polynomial.C (Polynomial.C a)) + E'.φ (V₁f i) * E'.φ P := fun i => by
    have h0 := congrArg E'.φ (hB₁f_eq i)
    simpa only [map_add, map_mul] using h0
  have hB₂_E' : E'.φ (Polynomial.C B₂) * (E'.φ P) ^ N =
      E'.φ W₂ * E'.φ (Polynomial.C (Polynomial.C a)) + ∑ i : Fin m, E'.φ (U₂ i) * E'.φ (fs i) := by
    have h0 := congrArg E'.φ hB₂_eq
    simpa only [map_add, map_mul, map_pow, map_sum] using h0
  have hB₃_E' : E'.φ (Polynomial.C B₃) =
      E'.φ W₃ * E'.φ (Polynomial.C (Polynomial.C a)) +
        (E'.φ (U₃ 0) * E'.φ P + E'.φ (U₃ 1) * E'.φ P.derivative) := by
    have h0 := congrArg E'.φ hB₃_eq
    simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
  have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C B))),
      (∀ j : Fin 2, ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P] j ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 1),
        (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h2 k
      refine Fin.cases (h2 0) (fun i => ?_) k
      have hmul_in : E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) ∈ p.asIdeal := by
        rw [hB₁f_E' i]
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
      exact (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
        p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu (hB₁f_u i))
    · intro hm j
      fin_cases j
      · exact hm 0
      · have hmul_in : E'.φ (Polynomial.C B₂) * (E'.φ P) ^ N ∈ p.asIdeal := by
          rw [hB₂_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hm 0))
            (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hm i.succ))
        have hpow_in : (E'.φ P) ^ N ∈ p.asIdeal :=
          (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₂_u)
        exact p.isPrime.mem_of_pow_mem N hpow_in
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  let d_jac : Poly3 K := Polynomial.C (Polynomial.C a.derivative) * P.derivative
  have hcov : (1 : Localization.Away (E.φ (Polynomial.C B))) ∈
      Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P]) ⊔
      Ideal.span (Set.range ![E'.φ d_jac]) := by
    let Ibase := Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P])
    have ha'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ (Polynomial.C (Polynomial.C a.derivative))} := by
      obtain ⟨u, v, huv⟩ := hcop_a
      have h1 : E'.φ (Polynomial.C (Polynomial.C u)) * E'.φ (Polynomial.C (Polynomial.C a)) +
          E'.φ (Polynomial.C (Polynomial.C v)) * E'.φ (Polynomial.C (Polynomial.C a.derivative)) = 1 := by
        have h0 : E'.φ (Polynomial.C (Polynomial.C (u * a + v * a.derivative))) = 1 := by
          rw [huv, map_one, map_one, map_one]
        simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
      rw [← h1]
      exact Submodule.add_mem_sup
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    have hP'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ P.derivative} := by
      have hB₃_in : E'.φ (Polynomial.C B₃) ∈ Ibase ⊔ Ideal.span {E'.φ P.derivative} := by
        rw [hB₃_E']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))))
      exact Ideal.eq_top_of_isUnit_mem _ hB₃_in hB₃_u ▸ Submodule.mem_top
    have hprod1 := one_mem_sup_span_mul Ibase ha'mem hP'mem
    have hrange : Set.range ![E'.φ d_jac] =
        ({E'.φ (Polynomial.C (Polynomial.C a.derivative)) * E'.φ P.derivative} : Set _) := by
      ext x; simp [d_jac, map_mul]
    rwa [hrange]
  refine SpecSupportVanishes.of_cover ![E'.φ d_jac] hcov fun j => ?_
  fin_cases j
  change SpecSupportVanishes K (Localization.Away (E'.φ d_jac))
    (algebraMap (Localization.Away (E.φ (Polynomial.C B))) (Localization.Away (E'.φ d_jac)) ∘
      ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P]) 4
  let E'' := E'.localization_away (E'.φ d_jac)
  have hd_u : IsUnit (E''.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E'.φ d_jac)
  have hmul_u : IsUnit (E''.φ (Polynomial.C (Polynomial.C a.derivative)) * E''.φ P.derivative) := by
    simpa [d_jac, map_mul] using hd_u
  have hB₀_u'' : IsUnit (E''.φ (Polynomial.C B₀)) := hB₀_u.map (awayMap (E'.φ d_jac))
  have hfun : (algebraMap (Localization.Away (E.φ (Polynomial.C B)))
      (Localization.Away (E'.φ d_jac)) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ P]) =
      ![E''.φ (Polynomial.C (Polynomial.C a)), E''.φ P] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  exact E''.vanish_y0_y2 ha_mon.ne_zero hB₀_ne rfl hB₀_u''
    (isUnit_of_mul_isUnit_left hmul_u) (isUnit_of_mul_isUnit_right hmul_u)

private lemma specSupportVanishes_etale3_level1_inner {K₁ : Type u} [Field K₁]
    {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    (d : ℕ) :
    ∀ {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
      (q : (FractionRing K₁[X])[X]),
      q.Monic → IsCoprime q q.derivative → q.natDegree = d →
      ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      (∀ i : Fin m, q ∣ ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i)) →
      (∃ N : ℕ, q ^ N ∈ Ideal.span (Set.range fun i =>
        ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (fs i))) →
      SpecSupportVanishes K R
        (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hΨ₁_surj : Function.Surjective Ψ₁ := Polynomial.map_surjective Φ₁ hΦ₁_surj
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro R _ _ E q hq_mon hq_cop hdeg m fs hq_dvd ⟨N, hq_pow⟩
    rcases monic_separable_split hq_mon hq_cop with hdeg0 | hq_irr |
      ⟨q₁, q₂, hq₁_mon, hq₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · -- Inner Case 1: `q.natDegree = 0` (`q = 1`), so `1 ∈ Ideal.span (Ψ₁F ∘ fs)`.
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg0
      have h1mem : Ψ₁F 1 ∈ Ideal.span (Set.range fun i => Ψ₁F (fs i)) := by
        rw [map_one]
        rw [hq1, one_pow] at hq_pow
        exact hq_pow
      obtain ⟨B, W, U, hB_ne, hB_eq⟩ := exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker fs 1 h1mem
      rw [mul_one] at hB_eq
      refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C B))
        (level1_strat_closed ha_mon ha_irr E fs B ((map_ne_zero_iff_quotient π₁ hker B).mp hB_ne)) ?_
      let E' := E.localization_away (E.φ (Polynomial.C B))
      have hBu : IsUnit (E'.φ (Polynomial.C B)) :=
        IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C B))
      refine SpecSupportVanishes.of_one_mem ?_
      have hCB_eq : E'.φ (Polynomial.C B) =
          E'.φ W * E'.φ (Polynomial.C (Polynomial.C a)) + ∑ i : Fin m, E'.φ (U i) * E'.φ (fs i) := by
        have h0 := congrArg E'.φ hB_eq
        simpa only [map_add, map_mul, map_sum] using h0
      have hCB_in : E'.φ (Polynomial.C B) ∈
          Ideal.span (Set.range (algebraMap R (Localization.Away (E.φ (Polynomial.C B))) ∘
            finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs))) := by
        rw [hCB_eq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i.succ, rfl⟩))
      exact Ideal.eq_top_of_isUnit_mem _ hCB_in hBu ▸ Submodule.mem_top
    · -- Inner Case 2: `Irreducible q` → delegated to `level1_irred`.
      exact specSupportVanishes_etale3_level1_irred ha_mon ha_irr π₁ hπ₁_surj hker E q hq_mon
        hq_cop fs N hq_dvd hq_pow
    · -- Inner Case 3: `q = q₁ * q₂` coprime strictly smaller → split and apply IH to `![P₂]` and `![P₁]`.
      obtain ⟨b₁, p₁, hb₁_ne, _, _, hp₁_map⟩ := exists_clear_denom_poly_monic hq₁_mon
      obtain ⟨b₂, p₂, hb₂_ne, _, _, hp₂_map⟩ := exists_clear_denom_poly_monic hq₂_mon
      obtain ⟨P₁, hP₁_map⟩ := hΨ₁_surj p₁
      obtain ⟨P₂, hP₂_map⟩ := hΨ₁_surj p₂
      have hΨ₁F_P₁ : Ψ₁F P₁ = Polynomial.C (ι₁ b₁) * q₁ := by
        change (Ψ₁ P₁).map ι₁ = _; rw [hP₁_map, hp₁_map]
      have hΨ₁F_P₂ : Ψ₁F P₂ = Polynomial.C (ι₁ b₂) * q₂ := by
        change (Ψ₁ P₂).map ι₁ = _; rw [hP₂_map, hp₂_map]
      have hb₁F : ι₁ b₁ ≠ 0 := fun h0 =>
        hb₁_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
      have hb₂F : ι₁ b₂ ≠ 0 := fun h0 =>
        hb₂_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
      have hΨ₁F_prod : Ψ₁F (P₁ * P₂) = Polynomial.C (ι₁ (b₁ * b₂)) * q := by
        rw [map_mul, hΨ₁F_P₁, hΨ₁F_P₂, hprod, map_mul, Polynomial.C_mul]; ring
      have hfs_clear : ∀ i : Fin m, ∃ (Bi : Poly2 K) (Wi Vi : Poly3 K), Bi.map π₁ ≠ 0 ∧
          Polynomial.C Bi * fs i = Wi * Polynomial.C (Polynomial.C a) + Vi * (P₁ * P₂) := fun i => by
        obtain ⟨u, hu⟩ := hq_dvd i
        have hmem : Ψ₁F (fs i) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F (P₁ * P₂)) := by
          have h1 : Ψ₁F (fs i) = (Polynomial.C (ι₁ (b₁ * b₂))⁻¹ * u) * Ψ₁F (P₁ * P₂) := by
            rw [hΨ₁F_prod, hu]
            have hne : ι₁ (b₁ * b₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb₁F hb₂F
            calc q * u = Polynomial.C ((ι₁ (b₁ * b₂))⁻¹ * ι₁ (b₁ * b₂)) * (q * u) := by
                  rw [inv_mul_cancel₀ hne, map_one, one_mul]
              _ = Polynomial.C (ι₁ (b₁ * b₂))⁻¹ * u * (Polynomial.C (ι₁ (b₁ * b₂)) * q) := by
                  rw [map_mul]; ring
          rw [h1]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
        obtain ⟨Bi, Wi, Ui, hBi_ne, hBi_eq⟩ :=
          exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker (fun _ : Fin 1 => P₁ * P₂) (fs i) hmem
        refine ⟨Bi, Wi, Ui 0, hBi_ne, ?_⟩
        simpa [Fin.sum_univ_one] using hBi_eq
      choose B₁f W₁f V₁f hB₁f_ne hB₁f_eq using hfs_clear
      let B₁ : Poly2 K := ∏ i : Fin m, B₁f i
      have hB₁_ne : B₁.map π₁ ≠ 0 := by
        rw [Polynomial.map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hB₁f_ne i
      have hPN_mem_F : Ψ₁F ((P₁ * P₂) ^ N) ∈ Ideal.span (Set.range fun i => Ψ₁F (fs i)) := by
        rw [map_pow, hΨ₁F_prod, mul_pow]
        exact Ideal.mul_mem_left _ _ hq_pow
      obtain ⟨B₂, W₂, U₂, hB₂_ne, hB₂_eq⟩ :=
        exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker fs ((P₁ * P₂) ^ N) hPN_mem_F
      have h1_cop_F : Ψ₁F 1 ∈ Ideal.span (Set.range fun i : Fin 2 => Ψ₁F (![P₁, P₂] i)) := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        rw [map_one]
        have h1 : (1 : F₁[X]) =
            (Polynomial.C (ι₁ b₁)⁻¹ * u) * Ψ₁F (![P₁, P₂] 0) +
            (Polynomial.C (ι₁ b₂)⁻¹ * v) * Ψ₁F (![P₁, P₂] 1) := by
          change (1 : F₁[X]) =
            (Polynomial.C (ι₁ b₁)⁻¹ * u) * Ψ₁F P₁ + (Polynomial.C (ι₁ b₂)⁻¹ * v) * Ψ₁F P₂
          rw [hΨ₁F_P₁, hΨ₁F_P₂]
          have h1' : Polynomial.C (ι₁ b₁)⁻¹ * u * (Polynomial.C (ι₁ b₁) * q₁) = u * q₁ := by
            calc _ = Polynomial.C ((ι₁ b₁)⁻¹ * ι₁ b₁) * (u * q₁) := by rw [map_mul]; ring
              _ = u * q₁ := by rw [inv_mul_cancel₀ hb₁F, map_one, one_mul]
          have h2' : Polynomial.C (ι₁ b₂)⁻¹ * v * (Polynomial.C (ι₁ b₂) * q₂) = v * q₂ := by
            calc _ = Polynomial.C ((ι₁ b₂)⁻¹ * ι₁ b₂) * (v * q₂) := by rw [map_mul]; ring
              _ = v * q₂ := by rw [inv_mul_cancel₀ hb₂F, map_one, one_mul]
          rw [h1', h2', huv]
        rw [h1]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
      obtain ⟨B₃, W₃, U₃, hB₃_ne, hB₃_eq⟩ :=
        exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker ![P₁, P₂] 1 h1_cop_F
      rw [mul_one, Fin.sum_univ_two] at hB₃_eq
      let B : Poly2 K := B₁ * B₂ * B₃
      have hB_ne : B.map π₁ ≠ 0 := by
        simp only [B, Polynomial.map_mul]
        exact mul_ne_zero (mul_ne_zero hB₁_ne hB₂_ne) hB₃_ne
      refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C B))
        (level1_strat_closed ha_mon ha_irr E fs B ((map_ne_zero_iff_quotient π₁ hker B).mp hB_ne)) ?_
      let E' := E.localization_away (E.φ (Polynomial.C B))
      have hB_unit : IsUnit (E'.φ (Polynomial.C B)) :=
        IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C B))
      have hB_prod : IsUnit (E'.φ (Polynomial.C B₁) * E'.φ (Polynomial.C B₂) *
          E'.φ (Polynomial.C B₃)) := by
        simpa [B, Polynomial.C_mul, map_mul] using hB_unit
      have hB₁₂_u := isUnit_of_mul_isUnit_left hB_prod
      have hB₁_u := isUnit_of_mul_isUnit_left hB₁₂_u
      have hB₂_u := isUnit_of_mul_isUnit_right hB₁₂_u
      have hB₃_u := isUnit_of_mul_isUnit_right hB_prod
      have hB₁f_u : ∀ i : Fin m, IsUnit (E'.φ (Polynomial.C (B₁f i))) := fun i => by
        have hfac : E'.φ (Polynomial.C B₁) =
            E'.φ (Polynomial.C (B₁f i)) *
              E'.φ (Polynomial.C (∏ j ∈ Finset.univ.erase i, B₁f j)) := by
          rw [← map_mul, ← Polynomial.C_mul,
            Finset.mul_prod_erase Finset.univ B₁f (Finset.mem_univ i)]
        rw [hfac] at hB₁_u
        exact isUnit_of_mul_isUnit_left hB₁_u
      have hB₁f_E' : ∀ i : Fin m, E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) =
          E'.φ (W₁f i) * E'.φ (Polynomial.C (Polynomial.C a)) + E'.φ (V₁f i) * E'.φ (P₁ * P₂) :=
        fun i => by
          have h0 := congrArg E'.φ (hB₁f_eq i)
          simpa only [map_add, map_mul] using h0
      have hB₂_E' : E'.φ (Polynomial.C B₂) * (E'.φ (P₁ * P₂)) ^ N =
          E'.φ W₂ * E'.φ (Polynomial.C (Polynomial.C a)) + ∑ i : Fin m, E'.φ (U₂ i) * E'.φ (fs i) := by
        have h0 := congrArg E'.φ hB₂_eq
        simpa only [map_add, map_mul, map_pow, map_sum] using h0
      have hB₃_E' : E'.φ (Polynomial.C B₃) =
          E'.φ W₃ * E'.φ (Polynomial.C (Polynomial.C a)) +
            (E'.φ (U₃ 0) * E'.φ P₁ + E'.φ (U₃ 1) * E'.φ P₂) := by
        have h0 := congrArg E'.φ hB₃_eq
        simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
      have hzl_prod : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C B))),
          (∀ j : Fin 2, ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)] j ∈ p.asIdeal) ↔
          (∀ k : Fin (m + 1),
            (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) :=
        fun p => by
        constructor
        · intro h2 k
          refine Fin.cases (h2 0) (fun i => ?_) k
          have hmul_in : E'.φ (Polynomial.C (B₁f i)) * E'.φ (fs i) ∈ p.asIdeal := by
            rw [hB₁f_E' i]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
          exact (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu (hB₁f_u i))
        · intro hm j
          fin_cases j
          · exact hm 0
          · have hmul_in : E'.φ (Polynomial.C B₂) * (E'.φ (P₁ * P₂)) ^ N ∈ p.asIdeal := by
              rw [hB₂_E']
              exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hm 0))
                (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hm i.succ))
            have hpow_in : (E'.φ (P₁ * P₂)) ^ N ∈ p.asIdeal :=
              (p.isPrime.mem_or_mem hmul_in).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₂_u)
            exact p.isPrime.mem_of_pow_mem N hpow_in
      refine SpecSupportVanishes.of_zeroLocus_eq hzl_prod ?_
      have hcov : (1 : Localization.Away (E.φ (Polynomial.C B))) ∈
          Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) ⊔
          Ideal.span (Set.range ![E'.φ P₁, E'.φ P₂]) := by
        have hB₃_in : E'.φ (Polynomial.C B₃) ∈
            Ideal.span (Set.range ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) ⊔
              Ideal.span (Set.range ![E'.φ P₁, E'.φ P₂]) := by
          rw [hB₃_E']
          exact Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.add_mem _
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
        exact Ideal.eq_top_of_isUnit_mem _ hB₃_in hB₃_u ▸ Submodule.mem_top
      refine SpecSupportVanishes.of_cover ![E'.φ P₁, E'.φ P₂] hcov fun j => ?_
      fin_cases j
      · -- On `D(E'.φ P₁)`: `V(a, P₁ * P₂) = V(a, P₂)` → IH for `q₂`.
        change SpecSupportVanishes K (Localization.Away (E'.φ P₁))
          (awayMap (E'.φ P₁) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) 4
        let E'' := E'.localization_away (E'.φ P₁)
        have hu1 : IsUnit (E''.φ P₁) := IsLocalization.Away.algebraMap_isUnit (E'.φ P₁)
        have hmul_E'' : E''.φ (P₁ * P₂) = E''.φ P₁ * E''.φ P₂ := map_mul E''.φ P₁ P₂
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ P₁)),
            (∀ k : Fin 2, (finCons (E''.φ (Polynomial.C (Polynomial.C a))) (E''.φ ∘ ![P₂])) k ∈ p.asIdeal) ↔
            (∀ k : Fin 2, (awayMap (E'.φ P₁) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k; fin_cases k
            · exact h 0
            · change E''.φ (P₁ * P₂) ∈ p.asIdeal
              rw [hmul_E'']; exact p.asIdeal.mul_mem_left _ (h 1)
          · intro h k; fin_cases k
            · exact h 0
            · have hm : E''.φ P₁ * E''.φ P₂ ∈ p.asIdeal := by
                rw [← hmul_E'']; exact h 1
              exact (p.isPrime.mem_or_mem hm).resolve_left fun h1 =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        refine SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih q₂.natDegree (hdeg ▸ hlt₂) E'' q₂ hq₂_mon hcop₂ rfl ![P₂] ?_ ?_)
        · intro i; fin_cases i
          exact ⟨Polynomial.C (ι₁ b₂), by rw [mul_comm]; exact hΨ₁F_P₂⟩
        · refine ⟨1, ?_⟩
          rw [pow_one]
          have h1 : q₂ = Polynomial.C (ι₁ b₂)⁻¹ * Ψ₁F (![P₂] 0) := by
            change q₂ = Polynomial.C (ι₁ b₂)⁻¹ * Ψ₁F P₂
            rw [hΨ₁F_P₂, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb₂F, map_one, one_mul]
          rw [h1]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      · -- On `D(E'.φ P₂)`: `V(a, P₁ * P₂) = V(a, P₁)` → IH for `q₁`.
        change SpecSupportVanishes K (Localization.Away (E'.φ P₂))
          (awayMap (E'.φ P₂) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) 4
        let E'' := E'.localization_away (E'.φ P₂)
        have hu2 : IsUnit (E''.φ P₂) := IsLocalization.Away.algebraMap_isUnit (E'.φ P₂)
        have hmul_E'' : E''.φ (P₁ * P₂) = E''.φ P₁ * E''.φ P₂ := map_mul E''.φ P₁ P₂
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ P₂)),
            (∀ k : Fin 2, (finCons (E''.φ (Polynomial.C (Polynomial.C a))) (E''.φ ∘ ![P₁])) k ∈ p.asIdeal) ↔
            (∀ k : Fin 2, (awayMap (E'.φ P₂) ∘ ![E'.φ (Polynomial.C (Polynomial.C a)), E'.φ (P₁ * P₂)]) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k; fin_cases k
            · exact h 0
            · change E''.φ (P₁ * P₂) ∈ p.asIdeal
              rw [hmul_E'']; exact p.asIdeal.mul_mem_right _ (h 1)
          · intro h k; fin_cases k
            · exact h 0
            · have hm : E''.φ P₁ * E''.φ P₂ ∈ p.asIdeal := by
                rw [← hmul_E'']; exact h 1
              exact (p.isPrime.mem_or_mem hm).resolve_right fun h2 =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        refine SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih q₁.natDegree (hdeg ▸ hlt₁) E'' q₁ hq₁_mon hcop₁ rfl ![P₁] ?_ ?_)
        · intro i; fin_cases i
          exact ⟨Polynomial.C (ι₁ b₁), by rw [mul_comm]; exact hΨ₁F_P₁⟩
        · refine ⟨1, ?_⟩
          rw [pow_one]
          have h1 : q₁ = Polynomial.C (ι₁ b₁)⁻¹ * Ψ₁F (![P₁] 0) := by
            change q₁ = Polynomial.C (ι₁ b₁)⁻¹ * Ψ₁F P₁
            rw [hΨ₁F_P₁, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb₁F, map_one, one_mul]
          rw [h1]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

private lemma specSupportVanishes_etale3_level1_irred_step {K₁ : Type u} [Field K₁] [CharZero K₁]
    {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
    {m : ℕ} (fs : Fin m → Poly3 K)
    (hndvd : ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C a) ∣ fs i)) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have : CharZero F₁ := charZero_of_ringHom (ι₁.comp Polynomial.C)
  let J : Ideal F₁[X] := Ideal.span (Set.range fun i => Ψ₁F (fs i))
  obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ := hndvd
    have hmem : Ψ₁F (fs i₀) ∈ Ideal.span ({0} : Set F₁[X]) := by
      rw [← h0]; change Ψ₁F (fs i₀) ∈ F₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i₀, rfl⟩
    rw [Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    have h1 : Ψ₁ (fs i₀) = 0 := by
      apply Polynomial.map_injective ι₁ (IsFractionRing.injective K₁[X] F₁)
      rw [Polynomial.map_zero]; exact hmem
    exact hi₀ ((dvd_CC_iff_map_eq_zero_of_ker π₁ hker (fs i₀)).mpr h1)
  obtain ⟨q, Nq, hq_mon, hq_cop, hq_dvd, hg0_dvd, _⟩ := exists_sqfreePart g0 hg0_ne
  refine specSupportVanishes_etale3_level1_inner ha_mon ha_irr π₁ hπ₁_surj hker q.natDegree
    E q hq_mon hq_cop rfl fs ?_ ⟨Nq, ?_⟩
  · intro i
    have hiJ : Ψ₁F (fs i) ∈ Ideal.span {g0} := by
      change Ψ₁F (fs i) ∈ F₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [Ideal.mem_span_singleton] at hiJ
    exact hq_dvd.trans hiJ
  · change q ^ Nq ∈ J
    rw [hg0]
    change q ^ Nq ∈ Ideal.span {g0}
    rwa [Ideal.mem_span_singleton]

/-- **Level 1 (étale 3-variable purity):** `V(C (C a₀), fs…)` vanishes below degree 4 whenever
`a₀ : Poly1 K` is nonzero and no irreducible factor of `a₀` divides every `fs i`. -/
theorem specSupportVanishes_etale3_level1 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K)
    (hndvd : ∀ r : Poly1 K, Irreducible r → r ∣ a₀ →
      ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i)) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) 4 := by
  classical
  obtain ⟨a, N, ha_mon, ha_cop, ha_dvd, ha₀_dvd, _hdeg_le⟩ := exists_sqfreePart a₀ ha₀
  have hndvd_a : ∀ r : Poly1 K, Irreducible r → r ∣ a →
      ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i) :=
    fun r hr hd => hndvd r hr (hd.trans ha_dvd)
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 1), (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 1), (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) k ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h k
      refine Fin.cases ?_ (fun i => h i.succ) k
      obtain ⟨w, hw⟩ := ha_dvd
      change E.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal
      rw [hw, Polynomial.C_mul, Polynomial.C_mul, map_mul]
      exact p.asIdeal.mul_mem_right _ (h 0)
    · intro h k
      refine Fin.cases ?_ (fun i => h i.succ) k
      obtain ⟨w, hw⟩ := ha₀_dvd
      have hpow : (E.φ (Polynomial.C (Polynomial.C a))) ^ N ∈ p.asIdeal := by
        rw [← map_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, hw,
          Polynomial.C_mul, Polynomial.C_mul, map_mul]
        exact p.asIdeal.mul_mem_right _ (h 0)
      exact p.isPrime.mem_of_pow_mem N hpow
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  clear ha₀ ha_dvd ha₀_dvd hndvd hzl _hdeg_le a₀ N
  induction hd : a.natDegree using Nat.strong_induction_on generalizing R a with
  | ind d ih =>
    rcases monic_separable_split ha_mon ha_cop with hdeg0 | ha_irr |
      ⟨a₁, a₂, ha₁_mon, ha₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha_mon hdeg0
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : E.φ (Polynomial.C (Polynomial.C a)) = 1 := by rw [ha1, map_one, map_one, map_one]
      rw [← h0]; exact Ideal.subset_span ⟨0, rfl⟩
    · have : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha_irr
      let fK₁ : Field (Poly1 K ⧸ Ideal.span {a}) := Ideal.Quotient.field (Ideal.span {a})
      have hcK₁ : @CharZero (Poly1 K ⧸ Ideal.span {a}) fK₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (Poly1 K ⧸ Ideal.span {a}) _ _ fK₁
          ((Ideal.Quotient.mk (Ideal.span {a})).comp Polynomial.C)
      exact @specSupportVanishes_etale3_level1_irred_step K _ _ (Poly1 K ⧸ Ideal.span {a})
        fK₁ hcK₁ a ha_mon ha_irr (Ideal.Quotient.mk (Ideal.span {a}))
        Ideal.Quotient.mk_surjective (Ideal.mk_ker) R _ _ E m fs (hndvd_a a ha_irr dvd_rfl)
    · have hcov : (1 : R) ∈
          Ideal.span (Set.range (finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs))) ⊔
          Ideal.span (Set.range ![E.φ (Polynomial.C (Polynomial.C a₁)),
            E.φ (Polynomial.C (Polynomial.C a₂))]) := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        have h1 : E.φ (Polynomial.C (Polynomial.C u)) * E.φ (Polynomial.C (Polynomial.C a₁)) +
            E.φ (Polynomial.C (Polynomial.C v)) * E.φ (Polynomial.C (Polynomial.C a₂)) = 1 := by
          have h0 : E.φ (Polynomial.C (Polynomial.C (u * a₁ + v * a₂))) = 1 := by
            rw [huv, map_one, map_one, map_one]
          simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        rw [← h1]
        exact Ideal.mem_sup_right (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      refine SpecSupportVanishes.of_cover
        ![E.φ (Polynomial.C (Polynomial.C a₁)), E.φ (Polynomial.C (Polynomial.C a₂))] hcov fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₁))))
          (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4
        let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C a₁)))
        have hu1 : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₁))) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C a₁)))
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₁)))),
            (∀ k : Fin (m + 1), (finCons (E'.φ (Polynomial.C (Polynomial.C a₂))) (E'.φ ∘ fs)) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 1), (algebraMap R _ ∘
              finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            change E'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod, Polynomial.C_mul, Polynomial.C_mul, map_mul]
            exact p.asIdeal.mul_mem_left _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            have hm : E'.φ (Polynomial.C (Polynomial.C a₁)) * E'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by
              rw [← map_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← hprod]
              exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_left fun h1 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih a₂.natDegree (hd ▸ hlt₂) E' a₂ ha₂_mon hcop₂
            (fun r hr hr2 => hndvd_a r hr (hr2.trans ⟨a₁, by rw [hprod, mul_comm]⟩)) rfl)
      · change SpecSupportVanishes K (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₂))))
          (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) 4
        let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C a₂)))
        have hu2 : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₂))) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C a₂)))
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C a₂)))),
            (∀ k : Fin (m + 1), (finCons (E'.φ (Polynomial.C (Polynomial.C a₁))) (E'.φ ∘ fs)) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 1), (algebraMap R _ ∘
              finCons (E.φ (Polynomial.C (Polynomial.C a))) (E.φ ∘ fs)) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            change E'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod, Polynomial.C_mul, Polynomial.C_mul, map_mul]
            exact p.asIdeal.mul_mem_right _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun i => h i.succ) k
            have hm : E'.φ (Polynomial.C (Polynomial.C a₁)) * E'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by
              rw [← map_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← hprod]
              exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_right fun h2 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih a₁.natDegree (hd ▸ hlt₁) E' a₁ ha₁_mon hcop₁
            (fun r hr hr1 => hndvd_a r hr (hr1.trans ⟨a₂, hprod⟩)) rfl)

/-! ### Level 2: `V(f, g)` for `IsRelPrime f g` in `Poly3 K` -/

omit [CharZero K] in
private lemma isRelPrime_not_dvd_CC {f g : Poly3 K} (hfg : IsRelPrime f g)
    (r : Poly1 K) (hr : Irreducible r) :
    ¬(Polynomial.C (Polynomial.C r) ∣ f ∧ Polynomial.C (Polynomial.C r) ∣ g) := by
  rintro ⟨hf, hg⟩
  have hu : IsUnit (Polynomial.C (Polynomial.C r)) := hfg hf hg
  exact hr.not_isUnit (Polynomial.isUnit_C.mp (Polynomial.isUnit_C.mp hu))

private lemma level2_strat_closed {f g : Poly3 K} (hfg : IsRelPrime f g)
    {S : Type u} [CommRing S] [Algebra K S] (ES : EtalePoly3Data K S)
    (P : Poly2 K) (c : Poly1 K) (hc : c ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc ![ES.φ (Polynomial.C P), ES.φ f, ES.φ g]
        (ES.φ (Polynomial.C (Polynomial.C c)))) 4 := by
  have hzl : ∀ p : PrimeSpectrum S,
      (∀ k : Fin 4,
        (finCons (ES.φ (Polynomial.C (Polynomial.C c))) (ES.φ ∘ ![Polynomial.C P, f, g])) k ∈ p.asIdeal) ↔
      (∀ k : Fin 4,
        (finSnoc ![ES.φ (Polynomial.C P), ES.φ f, ES.φ g]
          (ES.φ (Polynomial.C (Polynomial.C c)))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k; fin_cases k
      · exact h 1
      · exact h 2
      · exact h 3
      · exact h 0
    · intro h k; fin_cases k
      · exact h 3
      · exact h 0
      · exact h 1
      · exact h 2
  refine SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_etale3_level1 ES hc ![Polynomial.C P, f, g] fun r hr _ => ?_)
  by_cases hrf : Polynomial.C (Polynomial.C r) ∣ f
  · exact ⟨2, fun hrg => isRelPrime_not_dvd_CC hfg r hr ⟨hrf, hrg⟩⟩
  · exact ⟨1, hrf⟩

private lemma specSupportVanishes_etale3_level2_irred {E₁ : Type u} [Field E₁] [CharZero E₁]
    {f g : Poly3 K} (hfg : IsRelPrime f g)
    {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
    (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K)
    (hp_irr : Irreducible p) (hp_cop : IsCoprime p p.derivative)
    (hc₀ : c₀ ≠ 0) (hPlc : P.leadingCoeff = c₀)
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p}) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C P), E.φ f, E.φ g] 4 := by
  classical
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective Φ₀ := Polynomial.map_injective ι₀ hι₀_inj
  let π₀ : Poly2 K →+* E₁ := qP.comp Φ₀
  have hP_ne : P ≠ 0 := fun h0 => hc₀ (by rw [← hPlc, h0, Polynomial.leadingCoeff_zero])
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀ (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
  have hfg_nz : f.map π₀ ≠ 0 ∨ g.map π₀ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hf0, hg0⟩ := hboth
    let P_prim : Poly2 K := P.primPart
    have hP_prim : P_prim.IsPrimitive := Polynomial.isPrimitive_primPart P
    have hP_prim_deg : P_prim.natDegree = p.natDegree := by
      rw [Polynomial.natDegree_primPart P, ← Polynomial.natDegree_map_eq_of_injective hι₀_inj P,
        hPmap, Polynomial.natDegree_C_mul hc₀F]
    have hP_prim_notu : ¬IsUnit P_prim := by
      intro hu
      have h0 : P_prim.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpos : 0 < p.natDegree := natDegree_pos_of_irreducible hp_irr
      omega
    have hP_prim_map_dvd : P_prim.map ι₀ ∣ p := by
      have hPeq := Polynomial.eq_C_content_mul_primPart P
      refine ⟨Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ P.content), ?_⟩
      have h1 : Polynomial.C (ι₀ c₀) * p = Polynomial.C (ι₀ P.content) * P_prim.map ι₀ := by
        rw [← hPmap, ← Polynomial.map_C, ← Polynomial.map_mul, ← hPeq]
      calc p = Polynomial.C (ι₀ c₀)⁻¹ * (Polynomial.C (ι₀ c₀) * p) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc₀F, map_one, one_mul]
        _ = Polynomial.C (ι₀ c₀)⁻¹ * (Polynomial.C (ι₀ P.content) * P_prim.map ι₀) := by rw [h1]
        _ = P_prim.map ι₀ * Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ P.content) := by rw [map_mul]; ring
    have hdvd_of_map0 : ∀ h : Poly3 K, h.map π₀ = 0 → Polynomial.C P_prim ∣ h := fun h hh => by
      have hcoeff : ∀ n : ℕ, P_prim ∣ h.coeff n := fun n => by
        have hn : qP ((h.coeff n).map ι₀) = 0 := by
          have h0 : (h.map π₀).coeff n = 0 := by rw [hh, Polynomial.coeff_zero]
          rwa [Polynomial.coeff_map] at h0
        rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at hn
        exact hP_prim.dvd_of_fraction_map_dvd_fraction_map (hP_prim_map_dvd.trans hn)
      choose qf hqf using hcoeff
      refine ⟨∑ n ∈ h.support, Polynomial.monomial n (qf n), ?_⟩
      refine poly_ext fun n => ?_
      rw [Polynomial.coeff_C_mul]
      have hsum_coeff : (∑ i ∈ h.support, Polynomial.monomial i (qf i)).coeff n =
          ∑ i ∈ h.support, (Polynomial.monomial i (qf i)).coeff n :=
        map_sum (Polynomial.lcoeff (Poly2 K) n) _ _
      rw [hsum_coeff]
      simp_rw [Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq' h.support n]
      by_cases hn : n ∈ h.support
      · simp only [hn, ↓reduceIte, hqf n]
      · simp only [hn, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hn]
    have hu : IsUnit (Polynomial.C P_prim) :=
      hfg (hdvd_of_map0 f hf0) (hdvd_of_map0 g hg0)
    exact hP_prim_notu (Polynomial.isUnit_C.mp hu)
  let J : Ideal E₁[X] := Ideal.span (Set.range ![f.map π₀, g.map π₀])
  obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    have hzero : ∀ j : Fin 2, (![f.map π₀, g.map π₀] j) = 0 := fun j => by
      have hm : (![f.map π₀, g.map π₀] j) ∈ Ideal.span ({0} : Set E₁[X]) := by
        rw [← h0]; change _ ∈ E₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨j, rfl⟩
      rwa [Ideal.span_singleton_zero, Ideal.mem_bot] at hm
    rcases hfg_nz with hf | hg
    · exact hf (hzero 0)
    · exact hg (hzero 1)
  obtain ⟨q₁, N₁, hq₁_mon, hq₁_cop, hq₁_dvd, hg0_dvd, _⟩ := exists_sqfreePart g0 hg0_ne
  obtain ⟨q₁F, hq₁F_mon, hq₁F_map⟩ := exists_monic_lift_of_surjective qP hqP_surj hq₁_mon
  obtain ⟨cQ, Q₁, hcQ_ne, hQ₁_map⟩ := exists_clear_denom_poly3_poly1 q₁F
  have hcQF : ι₀ cQ ≠ 0 := fun h0 => hcQ_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
  have hQ₁_deg : Q₁.natDegree = q₁F.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hΦ₀_inj Q₁, hQ₁_map,
      Polynomial.natDegree_C_mul_of_mul_ne_zero]
    · rw [hq₁F_mon.leadingCoeff, mul_one]
      exact Polynomial.C_ne_zero.mpr hcQF
  have hQ₁_lc : Q₁.leadingCoeff = Polynomial.C cQ := by
    apply hΦ₀_inj
    change (Q₁.leadingCoeff).map ι₀ = (Polynomial.C cQ).map ι₀
    rw [Polynomial.map_C]
    have h1 : (Q₁.map Φ₀).coeff Q₁.natDegree = (Q₁.leadingCoeff).map ι₀ := Polynomial.coeff_map _ _
    rw [← h1, hQ₁_map, hQ₁_deg, Polynomial.coeff_C_mul]
    change Polynomial.C (ι₀ cQ) * q₁F.leadingCoeff = Polynomial.C (ι₀ cQ)
    rw [hq₁F_mon.leadingCoeff, mul_one]
  have hQ₁_pi0 : Q₁.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁ := by
    have hcomp : Q₁.map π₀ = (Q₁.map Φ₀).map qP := by
      change Q₁.map (qP.comp Φ₀) = (Q₁.map Φ₀).map qP
      rw [Polynomial.map_map]
    rw [hcomp, hQ₁_map, Polynomial.map_mul, Polynomial.map_C, hq₁F_map]
  have hcQ_E₁ : qP (Polynomial.C (ι₀ cQ)) ≠ 0 := by
    intro h0
    rw [← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at h0
    have hle : p.natDegree ≤ (Polynomial.C (ι₀ cQ)).natDegree :=
      Polynomial.natDegree_le_of_dvd h0 (Polynomial.C_ne_zero.mpr hcQF)
    rw [Polynomial.natDegree_C] at hle
    exact not_lt_of_ge hle (natDegree_pos_of_irreducible hp_irr)
  have hQ₁'_pi0 : Q₁.derivative.map π₀ = Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁.derivative := by
    rw [← Polynomial.derivative_map, hQ₁_pi0, Polynomial.derivative_C_mul]
  have h_f_mem : f.map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => Q₁.map π₀) := by
    have hfJ : f.map π₀ ∈ Ideal.span {g0} := by
      change f.map π₀ ∈ E₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨0, rfl⟩
    rw [Ideal.mem_span_singleton] at hfJ
    obtain ⟨u, hu⟩ := hq₁_dvd.trans hfJ
    have h1 : f.map π₀ = (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ := by
      rw [hQ₁_pi0, hu]
      calc q₁ * u = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) * (q₁ * u) := by
            rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        _ = Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) := by rw [map_mul]; ring
    rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  obtain ⟨c₁, W₁, U₁, hc₁_ne, hc₁_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => Q₁) f h_f_mem
  rw [Fin.sum_univ_one] at hc₁_eq
  have h_g_mem : g.map π₀ ∈ Ideal.span (Set.range fun _ : Fin 1 => Q₁.map π₀) := by
    have hgJ : g.map π₀ ∈ Ideal.span {g0} := by
      change g.map π₀ ∈ E₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨1, rfl⟩
    rw [Ideal.mem_span_singleton] at hgJ
    obtain ⟨u, hu⟩ := hq₁_dvd.trans hgJ
    have h1 : g.map π₀ = (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ := by
      rw [hQ₁_pi0, hu]
      calc q₁ * u = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) * (q₁ * u) := by
            rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul]
        _ = Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u *
            (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) := by rw [map_mul]; ring
    rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  obtain ⟨c₂, W₂, U₂, hc₂_ne, hc₂_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP (fun _ : Fin 1 => Q₁) g h_g_mem
  rw [Fin.sum_univ_one] at hc₂_eq
  have h_QN_mem : (Q₁ ^ N₁).map π₀ ∈ Ideal.span (Set.range fun i : Fin 2 => (![f, g] i).map π₀) := by
    rw [Polynomial.map_pow, hQ₁_pi0, mul_pow]
    have hqN_J : q₁ ^ N₁ ∈ J := by
      rw [hg0]; change q₁ ^ N₁ ∈ Ideal.span {g0}; rwa [Ideal.mem_span_singleton]
    have hJ_eq : J = Ideal.span (Set.range fun i : Fin 2 => (![f, g] i).map π₀) := by
      dsimp only [J]; congr 1; ext x; constructor <;> (rintro ⟨i, rfl⟩; exact ⟨i, by fin_cases i <;> rfl⟩)
    rw [← hJ_eq]
    exact Ideal.mul_mem_left _ _ hqN_J
  obtain ⟨c₃, W₃, U₃, hc₃_ne, hc₃_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![f, g] (Q₁ ^ N₁) h_QN_mem
  rw [Fin.sum_univ_two] at hc₃_eq
  have h_Q'_mem : (1 : Poly3 K).map π₀ ∈
      Ideal.span (Set.range fun i : Fin 2 => (![Q₁, Q₁.derivative] i).map π₀) := by
    obtain ⟨u, v, huv⟩ := hq₁_cop
    rw [Polynomial.map_one]
    have h1 : (1 : E₁[X]) =
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * (![Q₁, Q₁.derivative] 0).map π₀ +
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * (![Q₁, Q₁.derivative] 1).map π₀ := by
      change (1 : E₁[X]) =
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u) * Q₁.map π₀ +
        (Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v) * Q₁.derivative.map π₀
      rw [hQ₁_pi0, hQ₁'_pi0]
      calc (1 : E₁[X]) = Polynomial.C ((qP (Polynomial.C (ι₀ cQ)))⁻¹ * qP (Polynomial.C (ι₀ cQ))) *
            (u * q₁ + v * q₁.derivative) := by
            rw [inv_mul_cancel₀ hcQ_E₁, map_one, one_mul, huv]
        _ = Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * u * (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁) +
            Polynomial.C (qP (Polynomial.C (ι₀ cQ)))⁻¹ * v * (Polynomial.C (qP (Polynomial.C (ι₀ cQ))) * q₁.derivative) := by
            rw [map_mul]; ring
    rw [h1]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
  obtain ⟨c₄, W₄, U₄, hc₄_ne, hc₄_eq⟩ :=
    exists_clear_denom_poly3_mod hc₀ hPmap qP hqP_surj hker_qP ![Q₁, Q₁.derivative] 1 h_Q'_mem
  rw [mul_one, Fin.sum_univ_two] at hc₄_eq
  have h_P'_clear : ∃ (c₅ : Poly1 K) (U₅ V₅ : Poly2 K), c₅ ≠ 0 ∧
      Polynomial.C c₅ = U₅ * P + V₅ * P.derivative := by
    obtain ⟨u, v, huv⟩ := hp_cop
    obtain ⟨cu, U, hcu, hU⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * u)
    obtain ⟨cv, V, hcv, hV⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * v)
    refine ⟨cu * cv, Polynomial.C cv * U, Polynomial.C cu * V, mul_ne_zero hcu hcv, ?_⟩
    apply hΦ₀_inj
    change (Polynomial.C (cu * cv)).map ι₀ = (Polynomial.C cv * U * P + Polynomial.C cu * V * P.derivative).map ι₀
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      hU, hV, hPmap, ← Polynomial.derivative_map, hPmap, Polynomial.derivative_C_mul]
    symm
    calc Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ c₀)⁻¹ * u)) *
            (Polynomial.C (ι₀ c₀) * p) +
          Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ c₀)⁻¹ * v)) *
            (Polynomial.C (ι₀ c₀) * p.derivative)
        = Polynomial.C (ι₀ (cu * cv)) *
            (Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ c₀) * (u * p + v * p.derivative)) := by
          rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
      _ = Polynomial.C (ι₀ (cu * cv)) := by
          rw [inv_mul_cancel₀ hc₀F, map_one, one_mul, huv, mul_one]
  obtain ⟨c₅, U₅, V₅, hc₅_ne, hc₅_eq⟩ := h_P'_clear
  let c_all : Poly1 K := cQ * c₁ * c₂ * c₃ * c₄ * c₅
  have hc_all_ne : c_all ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcQ_ne hc₁_ne) hc₂_ne)
      hc₃_ne) hc₄_ne) hc₅_ne
  refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C (Polynomial.C c_all)))
    (level2_strat_closed hfg E P c_all hc_all_ne) ?_
  let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C c_all)))
  have hc_all_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c_all))) :=
    IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C c_all)))
  have hprod_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C cQ)) *
      E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ (Polynomial.C (Polynomial.C c₂)) *
      E'.φ (Polynomial.C (Polynomial.C c₃)) * E'.φ (Polynomial.C (Polynomial.C c₄)) *
      E'.φ (Polynomial.C (Polynomial.C c₅))) := by
    simpa [c_all, Polynomial.C_mul, map_mul] using hc_all_u
  have h01234 := isUnit_of_mul_isUnit_left hprod_u
  have h0123 := isUnit_of_mul_isUnit_left h01234
  have h012 := isUnit_of_mul_isUnit_left h0123
  have h01 := isUnit_of_mul_isUnit_left h012
  have hcQ_u := isUnit_of_mul_isUnit_left h01
  have hc₁_u := isUnit_of_mul_isUnit_right h01
  have hc₂_u := isUnit_of_mul_isUnit_right h012
  have hc₃_u := isUnit_of_mul_isUnit_right h0123
  have hc₄_u := isUnit_of_mul_isUnit_right h01234
  have hc₅_u := isUnit_of_mul_isUnit_right hprod_u
  have hc₁_E' : E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ f =
      E'.φ W₁ * E'.φ (Polynomial.C P) + E'.φ (U₁ 0) * E'.φ Q₁ := by
    have h0 := congrArg E'.φ hc₁_eq
    simpa only [map_add, map_mul] using h0
  have hc₂_E' : E'.φ (Polynomial.C (Polynomial.C c₂)) * E'.φ g =
      E'.φ W₂ * E'.φ (Polynomial.C P) + E'.φ (U₂ 0) * E'.φ Q₁ := by
    have h0 := congrArg E'.φ hc₂_eq
    simpa only [map_add, map_mul] using h0
  have hc₃_E' : E'.φ (Polynomial.C (Polynomial.C c₃)) * (E'.φ Q₁) ^ N₁ =
      E'.φ W₃ * E'.φ (Polynomial.C P) + (E'.φ (U₃ 0) * E'.φ f + E'.φ (U₃ 1) * E'.φ g) := by
    have h0 := congrArg E'.φ hc₃_eq
    simpa only [map_add, map_mul, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
  have hc₄_E' : E'.φ (Polynomial.C (Polynomial.C c₄)) =
      E'.φ W₄ * E'.φ (Polynomial.C P) + (E'.φ (U₄ 0) * E'.φ Q₁ + E'.φ (U₄ 1) * E'.φ Q₁.derivative) := by
    have h0 := congrArg E'.φ hc₄_eq
    simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
  have hc₅_E' : E'.φ (Polynomial.C (Polynomial.C c₅)) =
      E'.φ (Polynomial.C U₅) * E'.φ (Polynomial.C P) +
        E'.φ (Polynomial.C V₅) * E'.φ (Polynomial.C P.derivative) := by
    have h0 : E'.φ (Polynomial.C (Polynomial.C c₅)) =
        E'.φ (Polynomial.C (U₅ * P + V₅ * P.derivative)) := by rw [hc₅_eq]
    simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
  have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))),
      (∀ j : Fin 2, ![E'.φ (Polynomial.C P), E'.φ Q₁] j ∈ p.asIdeal) ↔
      (∀ j : Fin 3, (algebraMap R _ ∘ ![E.φ (Polynomial.C P), E.φ f, E.φ g]) j ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h2 j
      fin_cases j
      · exact h2 0
      · have hm : E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ f ∈ p.asIdeal := by
          rw [hc₁_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
        exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁_u)
      · have hm : E'.φ (Polynomial.C (Polynomial.C c₂)) * E'.φ g ∈ p.asIdeal := by
          rw [hc₂_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0)) (p.asIdeal.mul_mem_left _ (h2 1))
        exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₂_u)
    · intro h3 j
      fin_cases j
      · exact h3 0
      · have hm : E'.φ (Polynomial.C (Polynomial.C c₃)) * (E'.φ Q₁) ^ N₁ ∈ p.asIdeal := by
          rw [hc₃_E']
          exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 0))
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h3 1)) (p.asIdeal.mul_mem_left _ (h3 2)))
        have hpow : (E'.φ Q₁) ^ N₁ ∈ p.asIdeal :=
          (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₃_u)
        exact p.isPrime.mem_of_pow_mem N₁ hpow
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  let d_jac : Poly3 K := Polynomial.C P.derivative * Q₁.derivative
  have hcov : (1 : Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))) ∈
      Ideal.span (Set.range ![E'.φ (Polynomial.C P), E'.φ Q₁]) ⊔
      Ideal.span (Set.range ![E'.φ d_jac]) := by
    let Ibase := Ideal.span (Set.range ![E'.φ (Polynomial.C P), E'.φ Q₁])
    have hP'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ (Polynomial.C P.derivative)} := by
      have hc₅_in : E'.φ (Polynomial.C (Polynomial.C c₅)) ∈
          Ibase ⊔ Ideal.span {E'.φ (Polynomial.C P.derivative)} := by
        rw [hc₅_E']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
      exact Ideal.eq_top_of_isUnit_mem _ hc₅_in hc₅_u ▸ Submodule.mem_top
    have hQ'mem : (1 : _) ∈ Ibase ⊔ Ideal.span {E'.φ Q₁.derivative} := by
      have hc₄_in : E'.φ (Polynomial.C (Polynomial.C c₄)) ∈
          Ibase ⊔ Ideal.span {E'.φ Q₁.derivative} := by
        rw [hc₄_E']
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
          (Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))))
      exact Ideal.eq_top_of_isUnit_mem _ hc₄_in hc₄_u ▸ Submodule.mem_top
    have hprod1 := one_mem_sup_span_mul Ibase hP'mem hQ'mem
    have hrange : Set.range ![E'.φ d_jac] =
        ({E'.φ (Polynomial.C P.derivative) * E'.φ Q₁.derivative} : Set _) := by
      ext x; simp [d_jac, map_mul]
    rwa [hrange]
  refine SpecSupportVanishes.of_cover ![E'.φ d_jac] hcov fun j => ?_
  fin_cases j
  change SpecSupportVanishes K (Localization.Away (E'.φ d_jac))
    (algebraMap (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all))))
      (Localization.Away (E'.φ d_jac)) ∘ ![E'.φ (Polynomial.C P), E'.φ Q₁]) 4
  let E'' := E'.localization_away (E'.φ d_jac)
  have hd_u : IsUnit (E''.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E'.φ d_jac)
  have hmul_u : IsUnit (E''.φ (Polynomial.C P.derivative) * E''.φ Q₁.derivative) := by
    simpa [d_jac, map_mul] using hd_u
  have hcQ_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C cQ))) := hcQ_u.map (awayMap (E'.φ d_jac))
  have hfun : (algebraMap (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all))))
      (Localization.Away (E'.φ d_jac)) ∘ ![E'.φ (Polynomial.C P), E'.φ Q₁]) =
      ![E''.φ (Polynomial.C P), E''.φ Q₁] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  exact E''.vanish_y1_y2 hP_ne (Polynomial.C_ne_zero.mpr hcQ_ne) hQ₁_lc hcQ_u''
    (isUnit_of_mul_isUnit_left hmul_u) (isUnit_of_mul_isUnit_right hmul_u)

private lemma specSupportVanishes_etale3_level2_aux {f g : Poly3 K} (hfg : IsRelPrime f g) :
    let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
    ∀ (d : ℕ) {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
      (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K),
      p.Monic → IsCoprime p p.derivative → p.natDegree = d →
      c₀ ≠ 0 → P.leadingCoeff = c₀ → P.map ι₀ = Polynomial.C (ι₀ c₀) * p →
      IsUnit (E.φ (Polynomial.C (Polynomial.C c₀))) →
      SpecSupportVanishes K R ![E.φ (Polynomial.C P), E.φ f, E.φ g] 4 := by
  classical
  dsimp only
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective Φ₀ := Polynomial.map_injective ι₀ hι₀_inj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro R _ _ E p P c₀ hp_mon hp_cop hdeg hc₀ hPlc hPmap hc₀_u
    rcases monic_separable_split hp_mon hp_cop with hdeg0 | hp_irr |
      ⟨p₁, p₂, hp₁_mon, hp₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · -- Case 1: `p.natDegree = 0` (`p = 1`) → `P = C c₀` is a unit → empty locus!
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hdeg0
      have hPeq : P = Polynomial.C c₀ := by
        apply hΦ₀_inj
        change P.map ι₀ = (Polynomial.C c₀).map ι₀
        rw [hPmap, hp1, mul_one, Polynomial.map_C]
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : E.φ (Polynomial.C (Polynomial.C c₀)) ∈
          Ideal.span (Set.range ![E.φ (Polynomial.C P), E.φ f, E.φ g]) := by
        rw [← hPeq]; exact Ideal.subset_span ⟨0, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ h0 hc₀_u ▸ Submodule.mem_top
    · -- Case 2: `Irreducible p` → delegated to `level2_irred` with opaque `Field E₁`.
      have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irr
      let fE₁ : Field (F₀[X] ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
      have hcE₁ : @CharZero (F₀[X] ⧸ Ideal.span {p}) fE₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (F₀[X] ⧸ Ideal.span {p}) _ _ fE₁
          ((Ideal.Quotient.mk (Ideal.span {p})).comp (Polynomial.C.comp (ι₀.comp Polynomial.C)))
      exact @specSupportVanishes_etale3_level2_irred K _ _ (F₀[X] ⧸ Ideal.span {p}) fE₁ hcE₁
        f g hfg R _ _ E p P c₀ hp_irr hp_cop hc₀ hPlc hPmap
        (Ideal.Quotient.mk (Ideal.span {p})) Ideal.Quotient.mk_surjective (Ideal.mk_ker)
    · -- Case 3: `p = p₁ * p₂` coprime strictly smaller → split and apply IH to `p₂` and `p₁`.
      obtain ⟨c₁, P₁, hc₁_ne, hP₁_lc, _, hP₁_map⟩ := exists_clear_denom_poly_monic hp₁_mon
      obtain ⟨c₂, P₂, hc₂_ne, hP₂_lc, _, hP₂_map⟩ := exists_clear_denom_poly_monic hp₂_mon
      have hc₁F : ι₀ c₁ ≠ 0 := fun h0 => hc₁_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hc₂F : ι₀ c₂ ≠ 0 := fun h0 => hc₂_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hP_rel : Polynomial.C c₀ * (P₁ * P₂) = Polynomial.C (c₁ * c₂) * P := by
        apply hΦ₀_inj
        change (Polynomial.C c₀ * (P₁ * P₂)).map ι₀ = (Polynomial.C (c₁ * c₂) * P).map ι₀
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_C, hP₁_map, hP₂_map, hPmap, hprod, map_mul, Polynomial.C_mul]
        ring
      have hcop_clear : ∃ c₃ : Poly1 K, c₃ ≠ 0 ∧ Polynomial.C c₃ ∈ Ideal.span {P₁, P₂} := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        obtain ⟨cu, U, hcu, hU⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₁)⁻¹ * u)
        obtain ⟨cv, V, hcv, hV⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₂)⁻¹ * v)
        refine ⟨cu * cv, mul_ne_zero hcu hcv, ?_⟩
        have hEq : Polynomial.C cv * U * P₁ + Polynomial.C cu * V * P₂ = Polynomial.C (cu * cv) := by
          apply hΦ₀_inj
          change (Polynomial.C cv * U * P₁ + Polynomial.C cu * V * P₂).map ι₀ =
            (Polynomial.C (cu * cv)).map ι₀
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
            hU, hV, hP₁_map, hP₂_map]
          have h1 : Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ c₁)⁻¹ * u)) *
              (Polynomial.C (ι₀ c₁) * p₁) = Polynomial.C (ι₀ (cu * cv)) * (u * p₁) := by
            calc _ = Polynomial.C (ι₀ (cu * cv)) * (Polynomial.C ((ι₀ c₁)⁻¹ * ι₀ c₁) * (u * p₁)) := by
                  rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
              _ = Polynomial.C (ι₀ (cu * cv)) * (u * p₁) := by
                  rw [inv_mul_cancel₀ hc₁F, map_one, one_mul]
          have h2 : Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ c₂)⁻¹ * v)) *
              (Polynomial.C (ι₀ c₂) * p₂) = Polynomial.C (ι₀ (cu * cv)) * (v * p₂) := by
            calc _ = Polynomial.C (ι₀ (cu * cv)) * (Polynomial.C ((ι₀ c₂)⁻¹ * ι₀ c₂) * (v * p₂)) := by
                  rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
              _ = Polynomial.C (ι₀ (cu * cv)) * (v * p₂) := by
                  rw [inv_mul_cancel₀ hc₂F, map_one, one_mul]
          rw [h1, h2, ← mul_add, huv, mul_one]
        rw [← hEq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      obtain ⟨c₃, hc₃_ne, hc₃_mem⟩ := hcop_clear
      let c_all : Poly1 K := c₁ * c₂ * c₃
      have hc_all_ne : c_all ≠ 0 := mul_ne_zero (mul_ne_zero hc₁_ne hc₂_ne) hc₃_ne
      refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C (Polynomial.C c_all)))
        (level2_strat_closed hfg E P c_all hc_all_ne) ?_
      let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C c_all)))
      have hc_all_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c_all))) :=
        IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C c_all)))
      have hprod_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c₁)) *
          E'.φ (Polynomial.C (Polynomial.C c₂)) * E'.φ (Polynomial.C (Polynomial.C c₃))) := by
        simpa [c_all, Polynomial.C_mul, map_mul] using hc_all_u
      have hc₁₂_u := isUnit_of_mul_isUnit_left hprod_u
      have hc₁_u := isUnit_of_mul_isUnit_left hc₁₂_u
      have hc₂_u := isUnit_of_mul_isUnit_right hc₁₂_u
      have hc₃_u := isUnit_of_mul_isUnit_right hprod_u
      have hc₀_u' : IsUnit (E'.φ (Polynomial.C (Polynomial.C c₀))) :=
        hc₀_u.map (algebraMap R (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))))
      have hcov : (1 : Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))) ∈
          Ideal.span (Set.range (algebraMap R _ ∘ ![E.φ (Polynomial.C P), E.φ f, E.φ g])) ⊔
          Ideal.span (Set.range ![E'.φ (Polynomial.C P₁), E'.φ (Polynomial.C P₂)]) := by
        have hle : Ideal.map (E'.φ.toRingHom.comp Polynomial.C) (Ideal.span {P₁, P₂}) ≤
            Ideal.span (Set.range ![E'.φ (Polynomial.C P₁), E'.φ (Polynomial.C P₂)]) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨x, (rfl | rfl), rfl⟩
          · exact Ideal.subset_span ⟨0, rfl⟩
          · exact Ideal.subset_span ⟨1, rfl⟩
        have hc₃_in := hle (Ideal.mem_map_of_mem _ hc₃_mem)
        exact Ideal.mem_sup_right (Ideal.eq_top_of_isUnit_mem _ hc₃_in hc₃_u ▸ Submodule.mem_top)
      refine SpecSupportVanishes.of_cover ![E'.φ (Polynomial.C P₁), E'.φ (Polynomial.C P₂)] hcov
        fun j => ?_
      fin_cases j
      · -- On `D(E'.φ (C P₁))`: `V(C P, f, g) = V(C P₂, f, g)` → IH for `p₂`.
        change SpecSupportVanishes K (Localization.Away (E'.φ (Polynomial.C P₁)))
          (awayMap (E'.φ (Polynomial.C P₁)) ∘ awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![E.φ (Polynomial.C P), E.φ f, E.φ g]) 4
        let E'' := E'.localization_away (E'.φ (Polynomial.C P₁))
        have hP₁_u : IsUnit (E''.φ (Polynomial.C P₁)) :=
          IsLocalization.Away.algebraMap_isUnit (E'.φ (Polynomial.C P₁))
        have hc₀_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (E'.φ (Polynomial.C P₁)))
        have hc₁₂_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              E''.φ (Polynomial.C (Polynomial.C c₁)) * E''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (E''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (E'.φ (Polynomial.C P₁)))).mul
            (hc₂_u.map (awayMap (E'.φ (Polynomial.C P₁))))
        have hrel_E'' : E''.φ (Polynomial.C (Polynomial.C c₀)) *
            (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) =
            E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) := by
          have h0 := congrArg (fun q => E''.φ (Polynomial.C q)) hP_rel
          simpa only [Polynomial.C_mul, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ (Polynomial.C P₁))),
            (∀ k : Fin 3, ![E''.φ (Polynomial.C P₂), E''.φ f, E''.φ g] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (E'.φ (Polynomial.C P₁)) ∘
              awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![E.φ (Polynomial.C P), E.φ f, E.φ g]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_E'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_left _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_E'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₁_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih p₂.natDegree (hdeg ▸ hlt₂) E'' p₂ P₂ c₂ hp₂_mon hcop₂ rfl hc₂_ne hP₂_lc hP₂_map
            (hc₂_u.map (awayMap (E'.φ (Polynomial.C P₁)))))
      · -- On `D(E'.φ (C P₂))`: `V(C P, f, g) = V(C P₁, f, g)` → IH for `p₁`.
        change SpecSupportVanishes K (Localization.Away (E'.φ (Polynomial.C P₂)))
          (awayMap (E'.φ (Polynomial.C P₂)) ∘ awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![E.φ (Polynomial.C P), E.φ f, E.φ g]) 4
        let E'' := E'.localization_away (E'.φ (Polynomial.C P₂))
        have hP₂_u : IsUnit (E''.φ (Polynomial.C P₂)) :=
          IsLocalization.Away.algebraMap_isUnit (E'.φ (Polynomial.C P₂))
        have hc₀_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (E'.φ (Polynomial.C P₂)))
        have hc₁₂_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              E''.φ (Polynomial.C (Polynomial.C c₁)) * E''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (E''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (E'.φ (Polynomial.C P₂)))).mul
            (hc₂_u.map (awayMap (E'.φ (Polynomial.C P₂))))
        have hrel_E'' : E''.φ (Polynomial.C (Polynomial.C c₀)) *
            (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) =
            E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) := by
          have h0 := congrArg (fun q => E''.φ (Polynomial.C q)) hP_rel
          simpa only [Polynomial.C_mul, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ (Polynomial.C P₂))),
            (∀ k : Fin 3, ![E''.φ (Polynomial.C P₁), E''.φ f, E''.φ g] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (E'.φ (Polynomial.C P₂)) ∘
              awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![E.φ (Polynomial.C P), E.φ f, E.φ g]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_E'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_E'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_right fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₂_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih p₁.natDegree (hdeg ▸ hlt₁) E'' p₁ P₁ c₁ hp₁_mon hcop₁ rfl hc₁_ne hP₁_lc hP₁_map
            (hc₁_u.map (awayMap (E'.φ (Polynomial.C P₂)))))

/-- **Part 1 (3-variable étale codimension-2 purity on `Poly3 K`):**
for any étale `Poly3 K`-algebra `R` (`EtalePoly3Data K R`) and any relatively prime
`f g : Poly3 K`, the supported algebraic de Rham cohomology along `V(φ f, φ g)` vanishes
locally below degree 4. -/
theorem specSupportVanishes_etale3 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {f g : Poly3 K} (hfg : IsRelPrime f g) :
    SpecSupportVanishes K R ![E.φ f, E.φ g] 4 := by
  classical
  obtain ⟨u, v, r₃, hr₃_ne, huv⟩ := bezout_elim_ufd hfg
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  have : CharZero F₀ := charZero_of_ringHom (ι₀.comp Polynomial.C)
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective (Polynomial.mapRingHom ι₀) :=
    Polynomial.map_injective ι₀ hι₀_inj
  have hr₃F_ne : r₃.map ι₀ ≠ 0 := fun h0 => hr₃_ne (hΦ₀_inj (by simpa using h0))
  obtain ⟨p, N, hp_mon, hp_cop, hp_dvd, hr₃_dvd, _⟩ := exists_sqfreePart (r₃.map ι₀) hr₃F_ne
  obtain ⟨c₀, P, hc₀_ne, hPlc, _, hPmap⟩ := exists_clear_denom_poly_monic hp_mon
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀_ne (hι₀_inj (by simpa using h0))
  obtain ⟨q₁, hq₁⟩ := hp_dvd
  obtain ⟨c₁, Q₁, hc₁_ne, hQ₁⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * q₁)
  have hr₃_in_P : Polynomial.C c₁ * r₃ = Q₁ * P := by
    apply hΦ₀_inj
    change (Polynomial.C c₁ * r₃).map ι₀ = (Q₁ * P).map ι₀
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hQ₁, hPmap, hq₁]
    calc Polynomial.C (ι₀ c₁) * (p * q₁)
        = Polynomial.C (ι₀ c₁) * (Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ c₀) * (p * q₁)) := by
          rw [inv_mul_cancel₀ hc₀F, map_one, one_mul]
      _ = Polynomial.C (ι₀ c₁) * (Polynomial.C (ι₀ c₀)⁻¹ * q₁) * (Polynomial.C (ι₀ c₀) * p) := by
          rw [map_mul]; ring
  obtain ⟨q₂, hq₂⟩ := hr₃_dvd
  obtain ⟨c₂, Q₂, hc₂_ne, hQ₂⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀) ^ N * q₂)
  have hPN_in_r₃ : Polynomial.C c₂ * P ^ N = Q₂ * r₃ := by
    apply hΦ₀_inj
    change (Polynomial.C c₂ * P ^ N).map ι₀ = (Q₂ * r₃).map ι₀
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hQ₂, hPmap,
      mul_pow, hq₂]
    ring
  let c_all : Poly1 K := c₀ * c₁ * c₂
  have hc_all_ne : c_all ≠ 0 := mul_ne_zero (mul_ne_zero hc₀_ne hc₁_ne) hc₂_ne
  refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C (Polynomial.C c_all))) ?_ ?_
  · -- Closed stratum `V(f, g, C (C c_all))` → Level 1!
    have hzl : ∀ p : PrimeSpectrum R,
        (∀ k : Fin 3, (finCons (E.φ (Polynomial.C (Polynomial.C c_all))) (E.φ ∘ ![f, g])) k ∈ p.asIdeal) ↔
        (∀ k : Fin 3, (finSnoc ![E.φ f, E.φ g] (E.φ (Polynomial.C (Polynomial.C c_all)))) k ∈ p.asIdeal) :=
      fun p => by
      constructor
      · intro h k; fin_cases k
        · exact h 1
        · exact h 2
        · exact h 0
      · intro h k; fin_cases k
        · exact h 2
        · exact h 0
        · exact h 1
    refine SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_etale3_level1 E hc_all_ne ![f, g] fun r hr _ => ?_)
    by_cases hrf : Polynomial.C (Polynomial.C r) ∣ f
    · exact ⟨1, fun hrg => isRelPrime_not_dvd_CC hfg r hr ⟨hrf, hrg⟩⟩
    · exact ⟨0, hrf⟩
  · -- Open stratum `D(E.φ (C (C c_all)))` → `V(f, g) = V(C P, f, g)` → `level2_aux`!
    let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C c_all)))
    have hc_all_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c_all))) :=
      IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C c_all)))
    have hprod_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c₀)) *
        E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ (Polynomial.C (Polynomial.C c₂))) := by
      simpa [c_all, Polynomial.C_mul, map_mul] using hc_all_u
    have hc₀₁_u := isUnit_of_mul_isUnit_left hprod_u
    have hc₀_u := isUnit_of_mul_isUnit_left hc₀₁_u
    have hc₂_u := isUnit_of_mul_isUnit_right hprod_u
    have hr₃_eq : E'.φ (Polynomial.C r₃) = E'.φ u * E'.φ f + E'.φ v * E'.φ g := by
      have h0 := congrArg E'.φ huv.symm
      simpa only [map_add, map_mul] using h0
    have hPN_eq : E'.φ (Polynomial.C (Polynomial.C c₂)) * (E'.φ (Polynomial.C P)) ^ N =
        E'.φ (Polynomial.C Q₂) * E'.φ (Polynomial.C r₃) := by
      have h0 := congrArg (fun q => E'.φ (Polynomial.C q)) hPN_in_r₃
      simpa only [Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow] using h0
    have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))),
        (∀ k : Fin 3, ![E'.φ (Polynomial.C P), E'.φ f, E'.φ g] k ∈ p.asIdeal) ↔
        (∀ k : Fin 2, (algebraMap R _ ∘ ![E.φ f, E.φ g]) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h3 k; fin_cases k
        · exact h3 1
        · exact h3 2
      · intro h2 k; fin_cases k
        · have hr₃_in : E'.φ (Polynomial.C r₃) ∈ p.asIdeal := by
            rw [hr₃_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0))
              (p.asIdeal.mul_mem_left _ (h2 1))
          have hm : E'.φ (Polynomial.C (Polynomial.C c₂)) * (E'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal := by
            rw [hPN_eq]
            exact p.asIdeal.mul_mem_left _ hr₃_in
          have hpow : (E'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₂_u)
          exact p.isPrime.mem_of_pow_mem N hpow
        · exact h2 0
        · exact h2 1
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_etale3_level2_aux hfg p.natDegree E' p P c₀ hp_mon hp_cop rfl
        hc₀_ne hPlc hPmap hc₀_u)

/-- Transport of Part 1 (`specSupportVanishes_etale3`) to `MvPolynomial (Fin 3) K` via
`mvPoly3Equiv K`. -/
theorem specSupportVanishes_etale3_mv {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) :
    SpecSupportVanishes K R ![E.φ (mvPoly3Equiv K f), E.φ (mvPoly3Equiv K g)] 4 := by
  have hfg' : IsRelPrime (mvPoly3Equiv K f) (mvPoly3Equiv K g) := by
    intro d hdf hdg
    have hdf' : (mvPoly3Equiv K).symm d ∣ f := by
      obtain ⟨q, hq⟩ := hdf
      exact ⟨(mvPoly3Equiv K).symm q, by
        rw [← map_mul, ← hq, (mvPoly3Equiv K).symm_apply_apply]⟩
    have hdg' : (mvPoly3Equiv K).symm d ∣ g := by
      obtain ⟨q, hq⟩ := hdg
      exact ⟨(mvPoly3Equiv K).symm q, by
        rw [← map_mul, ← hq, (mvPoly3Equiv K).symm_apply_apply]⟩
    have hu := hfg hdf' hdg'
    have hu' : IsUnit (mvPoly3Equiv K ((mvPoly3Equiv K).symm d)) :=
      hu.map (mvPoly3Equiv K).toRingHom
    rwa [(mvPoly3Equiv K).apply_symm_apply] at hu'
  exact specSupportVanishes_etale3 E hfg'

end EtalePoly3

end FptCech
