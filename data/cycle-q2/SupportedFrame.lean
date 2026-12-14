import Mathlib.LinearAlgebra.Dual.Lemmas
import HodgeComputer.Constructions.CechDeRham.KunnethPushforward

/-!
# A supported correspondence gives a nonzero frame kernel

Use the cup trace to detect the (1,3) Künneth component on the product of
the parameter curve and the threefold. Restrict to the complement of the
correspondence and extract a nonzero vector in the weighted residue frame.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2AffinePatchComparison

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- The shared exterior derivative sends a db ∧ dc to da ∧ db ∧ dc. -/
theorem diff_exact_pair (a b c : A) :
    deRhamDiff K A 2 (a • exteriorPower.ιMulti A 2 (KaehlerDifferential.D K A ∘ ![b,c])) =
      exteriorPower.ιMulti A 3 (KaehlerDifferential.D K A ∘ ![a,b,c]) := by
  apply Subtype.ext
  change deRhamTotalDiff K A (a • ExteriorAlgebra.ιMulti A 2 _) = ExteriorAlgebra.ιMulti A 3 _
  simp [ExteriorAlgebra.ιMulti_apply, Algebra.smul_def,
    deRhamTotalDiff_mul, Function.comp_def, Matrix.vecTail]

private abbrev specBase (K A : Type) [Field K] [CommRing A] [Algebra K A] :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

/-- Global sections on Spec A evaluated in A over the specified base field. -/
private def specSections : Sec (specBase K A) ⊤ →ₐ[K] A where
  toRingHom := (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
  commutes' x := by
    let f := CommRingCat.ofHom (algebraMap K A)
    have h : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Spec.map f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom = f := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x

/-- Send a de Rham cocycle to its class modulo derivatives of two-forms. -/
private def quotientTop :
    (deRhamComplex K A).H 3 →ₗ[K] deRhamModule K A 3 ⧸ LinearMap.range (deRhamDiff K A 2) :=
  ((deRhamComplex K A).boundariesInCycles 3).liftQ
    ((LinearMap.range (deRhamDiff K A 2)).mkQ.comp ((deRhamComplex K A).cycles 3).subtype) (by
      intro v hv
      obtain ⟨w, hw⟩ := (KComplex.mem_boundaries_iff _ 3 _).mp hv
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, hw⟩)

private def quotientTopEquiv (B : Module.Basis (Fin 3) A Ω[A⁄K]) :
    (deRhamComplex K A).H 3 ≃ₗ[K] deRhamModule K A 3 ⧸ LinearMap.range (deRhamDiff K A 2) := by
  letI : Subsingleton (deRhamModule K A 4) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt B B.span_eq 4 (by simp)
  letI : Subsingleton ((deRhamComplex K A).obj (3 + 1)) :=
    inferInstanceAs (Subsingleton (deRhamModule K A 4))
  apply LinearEquiv.ofBijective quotientTop
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | H v =>
    change (LinearMap.range (deRhamDiff K A 2)).mkQ v.val = 0 at hx
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (KComplex.mem_boundaries_iff _ 3 _).mpr ⟨w, hw⟩
  · intro x
    induction x using Submodule.Quotient.induction_on with | H ω =>
    exact ⟨(deRhamComplex K A).mkH 3 ω (Subsingleton.elim _ _), rfl⟩

private def algEquivH {R : Type} [CommRing R] [Algebra K R] (e : R ≃ₐ[K] A) :
    (deRhamComplex K R).H 3 ≃ₗ[K] (deRhamComplex K A).H 3 := by
  have hinv {P Q : Type} [CommRing P] [CommRing Q] [Algebra K P] [Algebra K Q]
      (f : P ≃ₐ[K] Q) :
      ((deRhamComplexMap f.symm.toAlgHom).mapH 3).comp ((deRhamComplexMap f.toAlgHom).mapH 3) =
        LinearMap.id := by
    rw [← KChainMap.mapH_comp, ← deRhamComplexMap_comp, AlgEquiv.symm_comp,
      deRhamComplexMap_id, KChainMap.mapH_id]
  exact LinearEquiv.ofLinearMap _ _ (hinv e.symm) (hinv e)

private def isoPullback {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {sx : X ⟶ Spec (CommRingCat.of K)} {sy : Y ⟶ Spec (CommRingCat.of K)}
    (e : X ≅ Y) (h : e.hom ≫ sy = sx)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) :
    H_dR sy hY 3 ≃ₗ[K] H_dR sx hX 3 := by
  have h' : e.inv ≫ sx = sy := by rw [← h, Iso.inv_hom_id_assoc]
  have hid {Z : Scheme} [Z.IsSeparated] (p : Z ⟶ Spec (CommRingCat.of K))
      (cov : Nonempty (FinAffineCover Z)) {f : Z ⟶ Z} (hf : f ≫ p = p) (he : f = 𝟙 Z) :
      H_dR_pullback hf cov cov 3 = LinearMap.id := by
    subst f
    exact H_dR_pullback_id p cov 3
  refine LinearEquiv.ofLinearMap (H_dR_pullback h hX hY 3) (H_dR_pullback h' hY hX 3) ?_ ?_
  · rw [← H_dR_pullback_comp]
    exact hid _ _ _ e.hom_inv_id
  · rw [← H_dR_pullback_comp]
    exact hid _ _ _ e.inv_hom_id

/-- On a rank-three affine chart, degree-three Čech de Rham cohomology
is the quotient of ordinary top forms by derivatives of two-forms. -/
def compareOpen {T : Scheme} (s : T ⟶ Spec (CommRingCat.of K))
    (i : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion i] (hi : i ≫ s = specBase K A)
    (hU : Nonempty (FinAffineCover i.opensRange.toScheme)) [i.opensRange.toScheme.IsSeparated]
    (B : Module.Basis (Fin 3) A Ω[A⁄K]) :
    H_dR (i.opensRange.ι ≫ s) hU 3 ≃ₗ[K]
      deRhamModule K A 3 ⧸ LinearMap.range (deRhamDiff K A 2) := by
  let V := FinAffineCover.ofAffine (Spec (CommRingCat.of A))
  have hv : Nonempty (FinAffineCover (Spec (CommRingCat.of A))) := ⟨V⟩
  have hpb : i.isoOpensRange.hom ≫ i.opensRange.ι ≫ s = specBase K A := by
    rw [Scheme.Hom.isoOpensRange_hom_ι_assoc, hi]
  let aug := LinearEquiv.ofBijective ((cechDeRhamAug (specBase K A) V).mapH 3)
    (cechDeRhamAug_isQuasiIso (specBase K A) V 3)
  let e := AlgEquiv.ofBijective (specSections (K := K) (A := A))
    (show Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom from
      (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.bijective)
  let chart := isoPullback i.isoOpensRange hpb hv hU
  let affine := (H_dR_equiv (specBase K A) hv V 3).symm.trans aug.symm
  exact ((chart.trans affine).trans (algEquivH e)).trans (quotientTopEquiv B)

/-- Coefficient change on three-forms modulo differentials of two-forms. -/
def mapTopQuotient {B : Type} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) :
    (deRhamModule K A 3 ⧸ LinearMap.range (deRhamDiff K A 2)) →ₗ[K]
      deRhamModule K B 3 ⧸ LinearMap.range (deRhamDiff K B 2) :=
  (LinearMap.range (deRhamDiff K A 2)).mapQ _ (deRhamMap φ 3) (by
    rintro x ⟨v, rfl⟩
    exact ⟨deRhamMap φ 2 v, (deRhamMap_diff φ 2 v).symm⟩)

theorem mapTopQuotient_mk {B : Type} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (x : deRhamModule K A 3) :
    mapTopQuotient φ ((LinearMap.range (deRhamDiff K A 2)).mkQ x) =
      (LinearMap.range (deRhamDiff K B 2)).mkQ (deRhamMap φ 3 x) := rfl

private theorem quotientTop_natural {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (x : (deRhamComplex K A).H 3) :
    quotientTop ((deRhamComplexMap φ).mapH 3 x) = mapTopQuotient φ (quotientTop x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => rfl

variable {B : Type} [CommRing B] [Algebra K B]

private abbrev specOfAlg (φ : A →ₐ[K] B) := Spec.map (CommRingCat.ofHom φ.toRingHom)

private theorem specOfAlg_over (φ : A →ₐ[K] B) :
    specOfAlg φ ≫ specBase K A = specBase K B := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))

private def specSectionsEquiv :
    Sec (specBase K A) ⊤ ≃ₐ[K] A := AlgEquiv.ofBijective specSections
      (show Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom from
        (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.bijective)

private theorem specSections_natural (φ : A →ₐ[K] B) :
    (specSections (K := K) (A := B)).comp
      (secPullback (specOfAlg_over φ) (le_preimage_top (specOfAlg φ) ⊤)) =
      φ.comp (specSections (K := K) (A := A)) := by
  apply AlgHom.ext
  intro x
  let f := CommRingCat.ofHom φ.toRingHom
  have h : (Spec.map f).appLE ⊤ ⊤ (le_preimage_top _ ⊤) = (Spec.map f).appTop :=
    Scheme.Hom.appLE_eq_app _
  have h' := Scheme.ΓSpecIso_naturality f
  rw [← h] at h'
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') x

private abbrev oneCover (A : Type) [CommRing A] := FinAffineCover.ofAffine (Spec (CommRingCat.of A))
private abbrev cov (A : Type) [CommRing A] : Nonempty (FinAffineCover (Spec (CommRingCat.of A))) := ⟨oneCover A⟩

private def affineSections :
    H_dR (specBase K A) (cov A) 3 ≃ₗ[K] (deRhamComplex K (Sec (specBase K A) ⊤)).H 3 :=
  (H_dR_equiv (specBase K A) (cov A) (oneCover A) 3).symm.trans
    (LinearEquiv.ofBijective ((cechDeRhamAug (specBase K A) (oneCover A)).mapH 3)
      (cechDeRhamAug_isQuasiIso (specBase K A) (oneCover A) 3)).symm

private theorem affineSections_natural (φ : A →ₐ[K] B)
    (x : H_dR (specBase K A) (cov A) 3) :
    affineSections (H_dR_pullback (specOfAlg_over φ) (cov B) (cov A) 3 x) =
      (deRhamComplexMap (secPullback (specOfAlg_over φ) (le_preimage_top (specOfAlg φ) ⊤))).mapH 3
        (affineSections x) := by
  let Va := oneCover A
  let Vb := oneCover B
  let ρ : Fin Vb.m → Fin Va.m := fun _ => ⟨0, Nat.zero_lt_one⟩
  have hρ (i : Fin Vb.m) : Vb.open_ i ≤ (specOfAlg φ) ⁻¹ᵁ Va.open_ (ρ i) := le_preimage_top _ _
  have h := congrArg (fun f => KChainMap.mapH f 3)
    (cechDeRhamAug_pullback (specOfAlg_over φ) Vb Va ρ hρ)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
  let ea := LinearEquiv.ofBijective ((cechDeRhamAug (specBase K A) Va).mapH 3)
    (cechDeRhamAug_isQuasiIso (specBase K A) Va 3)
  let eb := LinearEquiv.ofBijective ((cechDeRhamAug (specBase K B) Vb).mapH 3)
    (cechDeRhamAug_isQuasiIso (specBase K B) Vb 3)
  let a := (H_dR_equiv (specBase K A) (cov A) Va 3).symm x
  let f := (deRhamComplexMap (secPullback (specOfAlg_over φ) (le_preimage_top (specOfAlg φ) ⊤))).mapH 3
  rw [H_dR_pullback_eq_pullbackChainMap (specOfAlg_over φ) _ _ Vb Va ρ hρ]
  let pb := (pullbackChainMap (specOfAlg_over φ) Vb Va ρ hρ).mapH 3
  let ebH := H_dR_equiv (specBase K B) (cov B) Vb 3
  change eb.symm (ebH.symm (ebH (pb a))) = f (ea.symm a)
  rw [LinearEquiv.symm_apply_apply]
  apply eb.injective
  rw [LinearEquiv.apply_symm_apply]
  have hn := DFunLike.congr_fun h (ea.symm a)
  change pb (ea (ea.symm a)) = eb (f (ea.symm a)) at hn
  rwa [LinearEquiv.apply_symm_apply] at hn

private def affineCoordinates :
    H_dR (specBase K A) (cov A) 3 ≃ₗ[K] (deRhamComplex K A).H 3 :=
  affineSections.trans (algEquivH specSectionsEquiv)

private theorem affineCoordinates_natural (φ : A →ₐ[K] B)
    (x : H_dR (specBase K A) (cov A) 3) :
    affineCoordinates (H_dR_pullback (specOfAlg_over φ) (cov B) (cov A) 3 x) =
      (deRhamComplexMap φ).mapH 3 (affineCoordinates x) := by
  change (deRhamComplexMap (specSections (K := K) (A := B))).mapH 3 (affineSections _) =
    (deRhamComplexMap φ).mapH 3 ((deRhamComplexMap (specSections (K := K) (A := A))).mapH 3 (affineSections x))
  rw [affineSections_natural]
  have h := congrArg (fun a => (deRhamComplexMap a).mapH 3) (specSections_natural φ)
  simp only [deRhamComplexMap_comp, KChainMap.mapH_comp] at h
  exact DFunLike.congr_fun h (affineSections x)

/-- The affine Čech class of a closed three-form in the coordinate algebra. -/
def formClass (ω : deRhamModule K A 3) (hω : deRhamDiff K A 3 ω = 0) :
    H_dR (specBase K A) (cov A) 3 :=
  affineCoordinates.symm ((deRhamComplex K A).mkH 3 ω hω)

/-- Vanishing of the affine restriction gives an ordinary primitive in the
target algebra. This also applies to a localization of the chart ring. -/
theorem exact_of_formClass_pullback_zero (φ : A →ₐ[K] B) (ω : deRhamModule K A 3)
    (hω : deRhamDiff K A 3 ω = 0)
    (hz : H_dR_pullback (specOfAlg_over φ) (cov B) (cov A) 3 (formClass ω hω) = 0) :
    ∃ η, deRhamDiff K B 2 η = deRhamMap φ 3 ω := by
  have he := affineCoordinates_natural φ (formClass ω hω)
  rw [hz, map_zero, formClass, LinearEquiv.apply_symm_apply] at he
  have hc : deRhamDiff K B 3 (deRhamMap φ 3 ω) = 0 := by
    rw [← deRhamMap_diff, hω, map_zero]
  have hclass : (deRhamComplex K B).mkH 3 (deRhamMap φ 3 ω) hc = 0 := he.symm
  exact ((deRhamComplex K B).mem_boundaries_iff 3 _).mp
    (((deRhamComplex K B).mkH_eq_zero_iff 3 _ hc).mp hclass)

private theorem to_chart_over {T : Scheme} (s : T ⟶ Spec (CommRingCat.of K))
    (i : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion i] (hi : i ≫ s = specBase K A) :
    i.isoOpensRange.hom ≫ i.opensRange.ι ≫ s = specBase K A := by
  rw [Scheme.Hom.isoOpensRange_hom_ι_assoc, hi]

/-- An affine degree-three representative computes the chart quotient of the restriction
to its open image. The global section map is the inverse of the scheme's Γ–Spec isomorphism. -/
theorem compareOpen_of_affine_class {T : Scheme} [T.IsSeparated]
    (s : T ⟶ Spec (CommRingCat.of K)) (i : Spec (CommRingCat.of A) ⟶ T)
    [IsOpenImmersion i] (hi : i ≫ s = specBase K A)
    (hT : Nonempty (FinAffineCover T))
    (hU : Nonempty (FinAffineCover i.opensRange.toScheme)) [i.opensRange.toScheme.IsSeparated]
    (B : Module.Basis (Fin 3) A Ω[A⁄K]) (z : H_dR s hT 3)
    (ω : deRhamModule K A 3) (hω : deRhamDiff K A 3 ω = 0)
    (j : A →ₐ[K] Sec (specBase K A) ⊤)
    (hj : ∀ a, j a = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)
    (hz : H_dR_pullback hi (cov A) hT 3 z =
      H_dR_equiv (specBase K A) (cov A) (oneCover A) 3
        ((cechDeRhamAug (specBase K A) (oneCover A)).mapH 3
          ((deRhamComplexMap j).mapH 3 ((deRhamComplex K A).mkH 3 ω hω)))) :
    compareOpen s i hi hU B
      (H_dR_pullback (f := i.opensRange.ι) rfl hU hT 3 z) =
        (LinearMap.range (deRhamDiff K A 2)).mkQ ω := by
  let hchart := to_chart_over s i hi
  let pull := H_dR_pullback hchart (cov A) hU 3
  let inc := H_dR_pullback (f := i.opensRange.ι) (sY := s) rfl hU hT 3
  have hcomp : pull (inc z) = H_dR_pullback hi (cov A) hT 3 z := by
    have h := H_dR_pullback_comp hchart
      (show i.opensRange.ι ≫ s = i.opensRange.ι ≫ s from rfl) (cov A) hU hT 3
    rw [← LinearMap.comp_apply, ← h]
    have eqPull {g : Spec (CommRingCat.of A) ⟶ T} (hg : g ≫ s = specBase K A) (he : g = i) :
        H_dR_pullback hg (cov A) hT 3 z = H_dR_pullback hi (cov A) hT 3 z := by
      subst g
      rfl
    exact eqPull _ (Scheme.Hom.isoOpensRange_hom_ι i)
  let e := H_dR_equiv (specBase K A) (cov A) (oneCover A) 3
  let aug := LinearEquiv.ofBijective ((cechDeRhamAug (specBase K A) (oneCover A)).mapH 3)
    (cechDeRhamAug_isQuasiIso (specBase K A) (oneCover A) 3)
  let read := specSections (K := K) (A := A)
  let a := (deRhamComplex K A).mkH 3 ω hω
  have hz' : pull (inc z) = e (aug ((deRhamComplexMap j).mapH 3 a)) := hcomp.trans hz
  change quotientTop ((deRhamComplexMap read).mapH 3 (aug.symm (e.symm (pull (inc z))))) = _
  rw [hz', LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hinv : read.comp j = AlgHom.id K A := by
    apply AlgHom.ext
    intro b
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (j b) = b
    rw [hj]
    exact congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of A => f.hom b)
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  have hid : ((deRhamComplexMap read).mapH 3).comp ((deRhamComplexMap j).mapH 3) = LinearMap.id := by
    rw [← KChainMap.mapH_comp, ← deRhamComplexMap_comp, hinv, deRhamComplexMap_id, KChainMap.mapH_id]
  exact congrArg quotientTop (DFunLike.congr_fun hid a)

private theorem chart_zero (φ : A →ₐ[K] B) {T : Scheme} (s : T ⟶ Spec (CommRingCat.of K))
    (i : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion i] (hi : i ≫ s = specBase K A)
    (hU : Nonempty (FinAffineCover i.opensRange.toScheme)) [i.opensRange.toScheme.IsSeparated]
    (z : H_dR (i.opensRange.ι ≫ s) hU 3)
    (hz : H_dR_pullback (f := specOfAlg φ ≫ i.isoOpensRange.hom)
      (sY := i.opensRange.ι ≫ s) (sX := specBase K B)
      (by rw [Category.assoc, to_chart_over s i hi, specOfAlg_over]) (cov B) hU 3 z = 0) :
    (deRhamComplexMap φ).mapH 3
       (affineCoordinates (H_dR_pullback (to_chart_over s i hi) (cov A) hU 3 z)) = 0 := by
  rw [H_dR_pullback_comp (specOfAlg_over φ) (to_chart_over s i hi) (cov B) (cov A) hU 3] at hz
  rw [← affineCoordinates_natural, ← map_zero (affineCoordinates (K := K) (A := B))]
  exact congrArg _ hz

/-- A class represented on the affine normal chart by a top form becomes an exact
form after any coefficient map whose geometric pullback kills the class. -/
theorem exact_of_chart_pullback_zero (φ : A →ₐ[K] B) {T : Scheme}
    (s : T ⟶ Spec (CommRingCat.of K))
    (i : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion i] (hi : i ≫ s = specBase K A)
    (hU : Nonempty (FinAffineCover i.opensRange.toScheme)) [i.opensRange.toScheme.IsSeparated]
    (BA : Module.Basis (Fin 3) A Ω[A⁄K]) (z : H_dR (i.opensRange.ι ≫ s) hU 3)
    (ω : deRhamModule K A 3)
    (hω : compareOpen s i hi hU BA z = (LinearMap.range (deRhamDiff K A 2)).mkQ ω)
    (hz : H_dR_pullback (f := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i.isoOpensRange.hom)
      (sY := i.opensRange.ι ≫ s) (sX := Spec.map (CommRingCat.ofHom (algebraMap K B)))
      (by rw [Category.assoc, to_chart_over s i hi]; exact specOfAlg_over φ) (cov B) hU 3 z = 0) :
    deRhamMap φ 3 ω ∈ LinearMap.range (deRhamDiff K B 2) := by
  let x := affineCoordinates (H_dR_pullback (to_chart_over s i hi) (cov A) hU 3 z)
  have hcmp : quotientTop x = (LinearMap.range (deRhamDiff K A 2)).mkQ ω := hω
  have hfield := chart_zero φ s i hi hU z hz
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (LinearMap.range (deRhamDiff K B 2)).mkQ (deRhamMap φ 3 ω) = 0
  rw [← mapTopQuotient_mk, ← hcmp, ← quotientTop_natural, hfield, map_zero]

/-- Vanishing at a point follows by functoriality when that point factors through
an open on which the class vanishes. -/
private theorem pullback_zero_of_factor {X U T : Scheme} [X.IsSeparated] [U.IsSeparated]
    [T.IsSeparated] (s : T ⟶ Spec (CommRingCat.of K))
    (u : U ⟶ T) (a : X ⟶ U) (f : X ⟶ T) (h : a ≫ u = f)
    (p : X ⟶ Spec (CommRingCat.of K)) (hp : f ≫ s = p)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hT : Nonempty (FinAffineCover T)) (z : H_dR s hT 3)
    (hz : H_dR_pullback (f := u) rfl hU hT 3 z = 0) :
    H_dR_pullback hp hX hT 3 z = 0 := by
  subst f
  have ha : a ≫ u ≫ s = p := by rw [← Category.assoc, hp]
  rw [H_dR_pullback_comp ha (show u ≫ s = u ≫ s from rfl) hX hU hT 3,
    LinearMap.comp_apply, hz, map_zero]

/-- A zero restriction to the principal open yields a primitive in its
localization, through the affine comparison on the chart. -/
theorem exact_of_formClass_zero_on_principal (a : A) (ω : deRhamModule K A 3)
    (hω : deRhamDiff K A 3 ω = 0) (V : (Spec (CommRingCat.of A)).Opens)
    (hv : V = PrimeSpectrum.basicOpen a) (hV : Nonempty (FinAffineCover V.toScheme))
    (hz : H_dR_pullback (f := V.ι) (sY := specBase K A) rfl hV (cov A) 3 (formClass ω hω) = 0) :
    ∃ η, deRhamDiff K (Localization.Away a) 2 η =
      deRhamMap (IsScalarTower.toAlgHom K A (Localization.Away a)) 3 ω := by
  let φ := IsScalarTower.toAlgHom K A (Localization.Away a)
  let j := specOfAlg φ
  have hr : Set.range j ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, hv]
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).le
  apply exact_of_formClass_pullback_zero φ ω hω
  exact pullback_zero_of_factor _ V.ι (IsOpenImmersion.lift V.ι j hr) j
    (IsOpenImmersion.lift_fac _ _ _) _ _ _ hV _ _ hz

/-- A global class vanishing on a support complement, with a top-form representative
on one affine chart, gives a boundary after any algebra map whose point lies in the
complement. The chart need not be contained in that complement. -/
theorem exact_of_supported_chart_class (φ : A →ₐ[K] B) {T U : Scheme} [T.IsSeparated] [U.IsSeparated]
    (s : T ⟶ Spec (CommRingCat.of K)) (u : U ⟶ T) (p : Spec (CommRingCat.of B) ⟶ U)
    (i : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion i] (hi : i ≫ s = specBase K A)
    (hp : p ≫ u = specOfAlg φ ≫ i)
    (hT : Nonempty (FinAffineCover T)) (hU : Nonempty (FinAffineCover U))
    (hI : Nonempty (FinAffineCover i.opensRange.toScheme))
    (BA : Module.Basis (Fin 3) A Ω[A⁄K]) (z : H_dR s hT 3)
    (ω : deRhamModule K A 3)
    (hω : compareOpen s i hi hI BA (H_dR_pullback (f := i.opensRange.ι) rfl hI hT 3 z) =
      (LinearMap.range (deRhamDiff K A 2)).mkQ ω)
    (hz : H_dR_pullback (f := u) rfl hU hT 3 z = 0) :
    deRhamMap φ 3 ω ∈ LinearMap.range (deRhamDiff K B 2) := by
  apply exact_of_chart_pullback_zero φ s i hi hI BA _ ω hω
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  apply pullback_zero_of_factor s u p _ _ _ _ _ _ _ z hz
  rw [hp, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]

/-- Evaluation of the PR's normal-patch form on any triple of exact coordinates. -/
theorem deRhamMap_exact_triple {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (a : Fin 3 → A) :
    deRhamMap φ 3 (exteriorPower.ιMulti A 3 (KaehlerDifferential.D K A ∘ a)) =
      exteriorPower.ιMulti B 3 (KaehlerDifferential.D K B ∘ (φ ∘ a)) := by
  apply Subtype.ext
  change deRhamAlgMap φ (ExteriorAlgebra.ιMulti A 3 (KaehlerDifferential.D K A ∘ a)) =
    ExteriorAlgebra.ιMulti B 3 (KaehlerDifferential.D K B ∘ (φ ∘ a))
  simp [ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail, kaehlerMap_D]

/-- A semilinear evaluation agreeing on exact triples is the ordinary algebraic
de Rham pullback on all three-forms. -/
theorem deRhamMap_eq_of_exact_triples {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B)
    (e : deRhamModule K A 3 →ₛₗ[φ.toRingHom] deRhamModule K B 3)
    (he : ∀ a : Fin 3 → A, e (exteriorPower.ιMulti A 3 (KaehlerDifferential.D K A ∘ a)) =
      exteriorPower.ιMulti B 3 (KaehlerDifferential.D K B ∘ (φ ∘ a)))
    (ω : deRhamModule K A 3) : deRhamMap φ 3 ω = e ω := by
  let S := exteriorPower.ιMulti A 3 '' {v : Fin 3 → Ω[A⁄K] |
    Set.range v ⊆ Set.range (KaehlerDifferential.D K A)}
  have hS : Submodule.span A S = ⊤ :=
    exteriorPower.ιMulti_span_of_span A 3 Ω[A⁄K] (KaehlerDifferential.span_range_derivation K A)
  have hω : ω ∈ Submodule.span A S := hS.symm ▸ Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have ha (i : Fin 3) := hv (Set.mem_range_self i)
    choose a h using ha
    have h' : v = KaehlerDifferential.D K A ∘ a := funext (fun i => (h i).symm)
    rw [h', he, deRhamMap_exact_triple]
  | zero => exact (deRhamMap φ 3).map_zero.trans e.map_zero.symm
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [deRhamMap_smul, map_smulₛₗ, hx]; rfl

end CycleQ2AffinePatchComparison

namespace CycleQ2SupportedFrame

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open scoped TensorProduct

/-- Use the same finite affine cover interface on the proper parameter curve and
the proper generic threefold. -/
theorem hasFiniteAffineCover (X : Scheme) [CompactSpace X] : Nonempty (FinAffineCover X) := by
  classical
  let U := X.affineCover.finiteSubcover
  let e := (Fintype.equivFin U.I₀).symm
  refine ⟨⟨_, fun i => (U.f (e i)).opensRange, fun i => ?_, ?_⟩⟩
  · have : IsAffine (U.X (e i)) := by
      change IsAffine (X.affineCover.X _)
      infer_instance
    exact isAffineOpen_opensRange _
  · exact e.iSup_comp.trans U.iSup_opensRange

variable {K : Type} [Field K] {C T : Scheme} [C.IsSeparated] [T.IsSeparated]
    (c : C ⟶ Spec (CommRingCat.of K)) (s : T ⟶ Spec (CommRingCat.of K))
    (U : T.Opens) (hC : Nonempty (FinAffineCover C)) (hT : Nonempty (FinAffineCover T))
    (hU : IsAffineOpen U)

local notation "D" => KProdData.ofPullback c s
local notation "j" => KProdHom.ofRestrictRight D U
local notation "sP" => pullback.fst c s ≫ c
local notation "covU" => Nonempty.intro (FinAffineCover.ofIsAffineOpen hU)
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice hC) (Classical.choice hT))
local notation "covPU" => Nonempty.intro (KProdData.cover (KProdData.restrictRight D U)
    (Classical.choice hC) (FinAffineCover.ofIsAffineOpen hU))
local notation "res" => H_dR_pullback (KProdHom.hY j) covU hT 3

/-- Geometric input on the fixed product. A global class supported away
from the open is detected by a cup trace. Only its (1,3) component needs
to lift to the weighted frame. -/
structure DetectedClass (E : Type) [AddCommGroup E] [Module K E] where
  globalClass : H_dR sP covP 4
  vanishes : H_dR_pullback (j).hP covPU covP 4 globalClass = 0
  test : H_dR s hT 3
  trace : H_dR s hT 6 →ₗ[K] K
  detected : kunnethPushforward D hC hT covP 1 6 trace
    (H_dR_cup sP covP 4 3 globalClass
      (H_dR_pullback (D).h₂ covP hT 3 test)) ≠ 0
  frame : E →ₗ[K] H_dR s hT 3
  component_mem : HdRTensor.proj c hC s hT 1 3 rfl
    ((H_dR_kunnethEquiv D hC hT covP 4).symm globalClass) ∈
    LinearMap.range (TensorProduct.map (LinearMap.id : H_dR c hC 1 →ₗ[K] _) frame)

variable {c s U hC hT hU} {E : Type} [AddCommGroup E] [Module K E]

/-- The mixed component of a global product class vanishes wherever that class
vanishes, independently of the choice of a weighted residue frame. -/
theorem mixed_restrict_zero (z : H_dR sP covP 4)
    (hz : H_dR_pullback (j).hP covPU covP 4 z = 0) :
    TensorProduct.map LinearMap.id res (HdRTensor.proj c hC s hT 1 3 rfl
      ((H_dR_kunnethEquiv D hC hT covP 4).symm z)) = 0 := by
  let t := (H_dR_kunnethEquiv D hC hT covP 4).symm z
  have hz' : H_dR_kunnethMap D hC hT covP 4 t = z :=
    (H_dR_kunnethEquiv D hC hT covP 4).apply_symm_apply z
  have hnat := H_dR_kunnethMap_natural_apply j hC covU covPU hC hT covP 4 t
  rw [hz'] at hnat
  let restricted : HdRTensor c hC (U.ι ≫ s) covU 4 := fun p q h =>
    TensorProduct.map (H_dR_pullback (j).hX hC hC (Int.ofNat p))
      (H_dR_pullback (j).hY covU hT (Int.ofNat q)) (t p q h)
  have hzero : restricted = 0 := by
    apply (H_dR_kunnethMap_bijective ((D).restrictRight U) hC covU covPU 4).1
    rw [map_zero]
    exact hnat.symm.trans hz
  have h13 := congrArg (HdRTensor.proj c hC (U.ι ≫ s) covU 1 3 rfl) hzero
  change TensorProduct.map (H_dR_pullback (Category.id_comp c) hC hC 1) res
    (HdRTensor.proj c hC s hT 1 3 rfl t) = 0 at h13
  rwa [H_dR_pullback_id] at h13

/-- A nonzero curve-valued cup trace detects a threefold class in the kernel
of restriction to the chosen open, with nonzero pairing against the same test. -/
theorem exists_supported_pairing (z : H_dR sP covP 4)
    (hz : H_dR_pullback (j).hP covPU covP 4 z = 0)
    (test : H_dR s hT 3) (trace : H_dR s hT 6 →ₗ[K] K)
    (hdet : kunnethPushforward D hC hT covP 1 6 trace
      (H_dR_cup sP covP 4 3 z (H_dR_pullback (D).h₂ covP hT 3 test)) ≠ 0) :
    ∃ x : H_dR s hT 3, res x = 0 ∧ trace (H_dR_cup s hT 3 3 x test) ≠ 0 := by
  let t := HdRTensor.proj c hC s hT 1 3 rfl
    ((H_dR_kunnethEquiv D hC hT covP 4).symm z)
  let pair := trace ∘ₗ LinearMap.flip (H_dR_cup s hT 3 3) test
  have hpair : (TensorProduct.rid K _) (pair.lTensor _ t) ≠ 0 := by
    intro h
    apply hdet
    have eq := kunnethPushforward_cup_pullback_eq D hC hT covP 1 3 3 6 rfl trace z test
    simp only [H_dR_cast_refl, LinearEquiv.refl_apply, LinearEquiv.refl_toLinearMap,
      LinearMap.id_comp] at eq
    exact eq.trans h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hpair
  let x := (TensorProduct.lid K _) (l.rTensor _ t)
  refine ⟨x, ?_, ?_⟩
  · have hres (u : H_dR c hC 1 ⊗[K] H_dR s hT 3) :
        res ((TensorProduct.lid K _) (l.rTensor _ u)) =
        (TensorProduct.lid K _) (l.rTensor _ (TensorProduct.map LinearMap.id res u)) := by
      induction u using TensorProduct.inductionOn with
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    refine (hres t).trans ?_
    have ht : TensorProduct.map LinearMap.id res t = 0 :=
      mixed_restrict_zero (hC := hC) (hT := hT) (hU := hU) z hz
    rw [ht, map_zero, map_zero]
  · have hp (u : H_dR c hC 1 ⊗[K] H_dR s hT 3) :
        pair ((TensorProduct.lid K _) (l.rTensor _ u)) =
        l ((TensorProduct.rid K _) (pair.lTensor _ u)) := by
      induction u using TensorProduct.inductionOn with
      | tmul a b => simp [mul_comm]
      | add a b ha hb => simp only [map_add, ha, hb]
    exact (hp t).symm ▸ hl

/-- Restriction of the global frame to the open where the supported class vanishes. -/
def DetectedClass.restrictedFrame (G : DetectedClass c s U hC hT hU E) :
    E →ₗ[K] H_dR (U.ι ≫ s) covU 3 := res ∘ₗ G.frame

/-- The trace detects a nonzero frame tensor. Product naturality and support
give its zero restriction on the (1,3) summand, also when even cohomology
of the threefold has invariants. -/
theorem DetectedClass.ker_ne_bot (G : DetectedClass c s U hC hT hU E) :
    LinearMap.ker G.restrictedFrame ≠ ⊥ := by
  let z := G.globalClass
  let t := (H_dR_kunnethEquiv D hC hT covP 4).symm z
  have hne := HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero
    D hC hT covP 1 3 3 6 rfl G.trace z G.test G.detected
  obtain ⟨v, hv⟩ := G.component_mem
  have hv_ne : v ≠ 0 := by
    rintro rfl
    exact hne (hv.symm.trans (map_zero _))
  have h13 := mixed_restrict_zero (hC := hC) (hT := hT) (hU := hU) z G.vanishes
  change TensorProduct.map LinearMap.id G.frame v = HdRTensor.proj c hC s hT 1 3 rfl t at hv
  rw [← hv, TensorProduct.map_map, LinearMap.id_comp] at h13
  obtain ⟨w, hn, hw⟩ := exists_ker_ne_zero_of_tensor_vanish (res ∘ₗ G.frame) v hv_ne h13
  exact (Submodule.ne_bot_iff _).mpr ⟨w, hw, hn⟩

#print axioms CycleQ2AffinePatchComparison.compareOpen_of_affine_class
#print axioms CycleQ2AffinePatchComparison.exact_of_supported_chart_class
#print axioms CycleQ2AffinePatchComparison.deRhamMap_eq_of_exact_triples
#print axioms CycleQ2AffinePatchComparison.compareOpen
#print axioms exists_supported_pairing
#print axioms DetectedClass.ker_ne_bot

end CycleQ2SupportedFrame

end
