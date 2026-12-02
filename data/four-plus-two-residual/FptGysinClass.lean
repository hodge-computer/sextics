import Proposal.FptNormContactMap
import Proposal.FptGysinAlg
import HodgeComputer.Constructions.CechDeRham.KunnethPullback
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# FptGysinClass: Explicit 5-Open Supported Gysin Class `[M']` on `U₁ ×_K T_K`

Constructs the explicit 20-open weight-0 Čech–de Rham 4-cocycle on `U₁ ×_K T_K` (as the open
subscheme `π₁ ⁻¹ᵁ curveU1` of `C ×_K T_K`), instantiating `FptCech.FiveOpenGysinData` with
`(f₀, f₁, f₂, f₃, f₄, f₅) = (Q₂, h, u + Q₁, u² - u Q₁ + Q₁², g₂, A - B)` dehomogenized on each
of the 4 standard affine rectangles `U₁ × D_+(x_k)`:

1. `C_x_TK := pullback sC sTK`, `prodDataCxTK := KProdData.ofPullback sC sTK`, and
   `U1_x_TK := (π₁ ⁻¹ᵁ curveU1).toScheme` with `prodDataU1xTK := prodDataCxTK.restrictLeft curveU1`.
2. Explicit `K`-algebra homomorphisms `fromR1 k : R₁ →ₐ[K] Sec sU1xTK (rectOpen k)` and
   `fromTK k : HomogeneousLocalization.Away TKGrad (ofBase x_k) →ₐ[K] Sec sU1xTK (rectOpen k)`,
   yielding the dehomogenization ring hom `dehom k : MvPolynomial (Fin 4) R₁ →+* Sec sU1xTK (rectOpen k)`.
3. Exact weighted-homogeneous transition `dehom ℓ P = L^d * dehom k P` on `rectOpen k ⊓ rectOpen ℓ`
   with `L = x_k / x_ℓ`, and exact relation `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0` from
   `psiPoly_zVarsR1_eq_genericH` + `u³ + H = 0`.
4. 20-open affine cover `cov20` (`O_{r,k} = basicOpen (fRect k r)`) covering all of `U₁ ×_K T_K`
   in 10 lines via `deg37_Art_of_unit` + `3 Q₁² = g₁ - (u + Q₁)(u - 2 Q₁)`.
5. Supported complement open `WM' := ⨆ (r : Fin 3) (k : Fin 4), O_{r, k}` (with its 12-open affine
   cover `covWM'`) and the canonical supported Gysin class
   `gysinClassM' : H_dR_support sWM'_eq ⟨cov20⟩ ⟨covWM'⟩ 4`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed

namespace FptGysinClass

/-! ## Part 1: Product Schemes `C ×_K T_K`, `U₁ ×_K T_K`, and Standard Covers -/

/-- The smooth proper product 4-fold `C ×_K T_K`. -/
abbrev C_x_TK : Scheme.{0} := pullback sC sTK

/-- Structure morphism `C ×_K T_K ⟶ Spec K`. -/
def sCxTK : C_x_TK ⟶ SpecK := pullback.fst sC sTK ≫ sC

/-- Künneth product data on `C ×_K T_K`. -/
def prodDataCxTK : KProdData sC sTK sCxTK := KProdData.ofPullback sC sTK

instance : C_x_TK.IsSeparated := inferInstance

/-- The open subset `U₁ ×_K T_K = π₁⁻¹(U₁)` inside `C ×_K T_K`. -/
def U1_x_TK_open : C_x_TK.Opens := prodDataCxTK.π₁ ⁻¹ᵁ curveU1

/-- The open subscheme `U₁ ×_K T_K` (strictly equal to `(π₁ ⁻¹ᵁ curveU1).toScheme`). -/
abbrev U1_x_TK : Scheme.{0} := U1_x_TK_open.toScheme

/-- Structure morphism `U₁ ×_K T_K ⟶ Spec K`. -/
def sU1xTK : U1_x_TK ⟶ SpecK := U1_x_TK_open.ι ≫ sCxTK

/-- Restricted Künneth product data on `U₁ ×_K T_K ≈ curveU1 ×_K T_K`. -/
def prodDataU1xTK : KProdData (curveU1.ι ≫ sC) sTK sU1xTK :=
  prodDataCxTK.restrictLeft curveU1

instance : U1_x_TK.IsSeparated := inferInstance

/-- Standard 2-open affine cover `{V₀, V_∞}` of `curveC`. -/
def curveCover2 : FinAffineCover curveC where
  m := 2
  open_ i := if i.1 = 0 then curveOpen false else curveOpen true
  isAffine i := by
    split_ifs <;> exact isAffineOpen_curveOpen _
  covers := by
    rw [eq_top_iff, ← iSup_curveOpen_eq_top]
    refine iSup_le fun b => ?_
    cases b
    · exact le_iSup_of_le ⟨0, by omega⟩ (le_refl _)
    · exact le_iSup_of_le ⟨1, by omega⟩ (le_refl _)

/-- Standard 1-open affine cover `{⊤}` of `curveU1.toScheme`. -/
abbrev curveU1Cover1 : FinAffineCover curveU1.toScheme where
  m := 1
  open_ _ := ⊤
  isAffine _ := by
    rw [← curveU1.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_top_eq_opensRange,
      Scheme.Opens.opensRange_ι]
    exact isAffineOpen_curveU1
  covers := by simp

/-- Standard 4-open affine cover `{D_+(x_k)}` of `T_K`. -/
abbrev tkCover4 : FinAffineCover T_K where
  m := 4
  open_ := tkOpen4
  isAffine := isAffineOpen_tkOpen4
  covers := iSup_tkOpen4_eq_top

/-- The 4 affine rectangles `R_k = U₁ × D_+(x_k)` covering `U₁ ×_K T_K`. -/
def rectOpen (k : Fin 4) : U1_x_TK.Opens :=
  prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)

lemma isAffineOpen_rectOpen (k : Fin 4) : IsAffineOpen (rectOpen k) := by
  have htop : IsAffineOpen (⊤ : curveU1.toScheme.Opens) := curveU1Cover1.isAffine 0
  exact prodDataU1xTK.rect_affine htop (isAffineOpen_tkOpen4 k)

lemma iSup_rectOpen_eq_top : ⨆ k : Fin 4, rectOpen k = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hx : prodDataU1xTK.π₂ x ∈ ⨆ k : Fin 4, tkOpen4 k := by rw [iSup_tkOpen4_eq_top]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
  exact ⟨k, ⟨trivial, hk⟩⟩

lemma rectOpen_eq_preimage (k : Fin 4) :
    rectOpen k = prodDataU1xTK.π₂ ⁻¹ᵁ tkOpen4 k := by
  apply Opens.ext; ext x
  change (prodDataU1xTK.π₁ x ∈ (⊤ : curveU1.toScheme.Opens) ∧ prodDataU1xTK.π₂ x ∈ tkOpen4 k) ↔ _
  simp

/-! ## Part 2: `K`-Algebra Coordinate Maps from `R₁` and `T_K` Charts into `Sec sU1xTK (rectOpen k)` -/

/-- Homogeneous localization ring of `T_K` on the chart `tkOpen4 k = D_+(ofBase x_k)`. -/
abbrev TKChartRing (k : Fin 4) : Type :=
  HomogeneousLocalization.Away TKGrad
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))

/-- Canonical `K`-algebra structure on `TKChartRing k` via `tkZeroEquiv : K ≃+* TKGrad 0`. -/
def kToTKChartRing (k : Fin 4) : K →+* TKChartRing k :=
  (algebraMap (TKGrad 0) (TKChartRing k)).comp tkZeroEquiv.toRingHom

instance (k : Fin 4) : Algebra K (TKChartRing k) := (kToTKChartRing k).toAlgebra

private lemma secRes_secPullback {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V W : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ V) (a : Sec sY U) :
    secRes sX hWV (secPullback hf hVU a) = secPullback hf (hWV.trans hVU) a := by
  change (f.appLE U V hVU ≫ X.presheaf.map (homOfLE hWV).op).hom a =
    (f.appLE U W (hWV.trans hVU)).hom a
  rw [Scheme.Hom.appLE_map]

private lemma secPullback_secRes {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : Y.Opens} {W : X.Opens} (hU : U' ≤ U) (hWU' : W ≤ f ⁻¹ᵁ U') (a : Sec sY U) :
    secPullback hf hWU' (secRes sY hU a) = secPullback hf (hWU'.trans (f.preimage_mono hU)) a := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' W hWU').hom a =
    (f.appLE U W (hWU'.trans (f.preimage_mono hU))).hom a
  rw [Scheme.Hom.map_appLE]

private lemma curveU1Hom_comp_sC :
    curveU1Hom ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K R1)) := by
  have h0 : curveGlueData.ι false ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
    curveOpenCover.ι_glueMorphisms _ _ false
  rw [curveU1Hom, Category.assoc, h0, ← Spec.map_comp]
  rfl

/-- `K`-algebra isomorphism `R₁ ≃ₐ[K] Sec (curveU1.ι ≫ sC) ⊤`. -/
def r1SecEquiv : R1 ≃ₐ[K] Sec (curveU1.ι ≫ sC) ⊤ := by
  have hrange : curveU1Hom ''ᵁ ⊤ = curveU1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]; rfl
  have hle : ⊤ ≤ curveU1Hom ⁻¹ᵁ curveU1 := by
    rw [← hrange]; exact (curveU1Hom.preimage_image_eq ⊤).ge
  let φ : Sec sC curveU1 →+* R1 :=
    (curveU1Hom.appLE curveU1 ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom
  have hφ_bij : Function.Bijective φ :=
    (Scheme.ΓSpecIso (CommRingCat.of R1)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq curveU1Hom hrange hle)
  have hφ_K : ∀ c : K, φ (algebraMap K (Sec sC curveU1) c) = algebraMap K R1 c := by
    intro c
    have h1 := KunnethPullbackAux.appLE_appLE_apply curveU1Hom sC ⊤ curveU1 ⊤
      (le_preimage_top sC curveU1) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq curveU1Hom_comp_sC ⊤ ⊤
      (hle.trans (curveU1Hom.preimage_mono (le_preimage_top sC curveU1)))
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap K R1))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap K R1))).appTop :=
      Scheme.Hom.appLE_eq_app _
    change (Scheme.ΓSpecIso (CommRingCat.of R1)).hom.hom
      ((curveU1Hom.appLE curveU1 ⊤ hle).hom ((sC.appLE ⊤ curveU1 (le_preimage_top sC curveU1)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K R1 c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', h3]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K R1))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of R1)).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K R1) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K R1))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    exact h4.trans (congrArg (algebraMap K R1) hinv)
  let e1 : Sec sC curveU1 ≃ₐ[K] R1 :=
    AlgEquiv.ofBijective { __ := φ, commutes' := hφ_K } hφ_bij
  have him : curveU1.ι ''ᵁ ⊤ = curveU1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  let e2a : Sec sC curveU1 ≃ₐ[K] Sec sC (curveU1.ι ''ᵁ ⊤) :=
    AlgEquiv.ofAlgHom (secRes sC (le_of_eq him)) (secRes sC (le_of_eq him.symm))
      (by
        ext x
        exact (AlgHom.congr_fun (secRes_comp sC (le_of_eq him) (le_of_eq him.symm)) x).trans
          (AlgHom.congr_fun (secRes_id sC _) x))
      (by
        ext x
        exact (AlgHom.congr_fun (secRes_comp sC (le_of_eq him.symm) (le_of_eq him)) x).trans
          (AlgHom.congr_fun (secRes_id sC _) x))
  exact e1.symm.trans (e2a.trans (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤))

/-- The `K`-algebra map `R₁ →ₐ[K] Sec sU1xTK (rectOpen k)` via the first projection. -/
def fromR1 (k : Fin 4) : R1 →ₐ[K] Sec sU1xTK (rectOpen k) :=
  (secPullback prodDataU1xTK.h₁ (prodRect_le_fst prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).comp
    r1SecEquiv.toAlgHom

lemma secRes_fromR1 {k : Fin 4} {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (a : R1) :
    secRes sU1xTK hW (fromR1 k a) =
      secPullback prodDataU1xTK.h₁ (hW.trans (prodRect_le_fst _ _ ⊤ (tkOpen4 k))) (r1SecEquiv a) :=
  secRes_secPullback prodDataU1xTK.h₁ _ hW (r1SecEquiv a)

lemma fromR1_eq_on_overlap (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (a : R1) :
    secRes sU1xTK hk (fromR1 k a) = secRes sU1xTK hℓ (fromR1 ℓ a) := by
  rw [secRes_fromR1, secRes_fromR1]

private lemma awayι_comp_sTK (k : Fin 4) :
    Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
        (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ sTK =
      Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k))) := by
  rw [sTK, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private lemma awayι_preimage_tkOpen4 (k : Fin 4) :
    ⊤ ≤ (Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one) ⁻¹ᵁ tkOpen4 k := by
  let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrange : ιk.opensRange = tkOpen4 k :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  rw [← hrange]
  exact ιk.preimage_opensRange.ge

/-- Inverse `K`-algebra map `Sec sTK (tkOpen4 k) →ₐ[K] TKChartRing k`. -/
def tkChartSecInv (k : Fin 4) : Sec sTK (tkOpen4 k) →ₐ[K] TKChartRing k where
  toRingHom :=
    ((Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one).appLE (tkOpen4 k) ⊤ (awayι_preimage_tkOpen4 k) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom).hom
  commutes' c := by
    let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hle := awayι_preimage_tkOpen4 k
    have h1 := KunnethPullbackAux.appLE_appLE_apply ιk sTK ⊤ (tkOpen4 k) ⊤
      (le_preimage_top sTK (tkOpen4 k)) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_sTK k) ⊤ ⊤
      (hle.trans (ιk.preimage_mono (le_preimage_top sTK (tkOpen4 k))))
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k)))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k)))).appTop :=
      Scheme.Hom.appLE_eq_app _
    change (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
      ((ιk.appLE (tkOpen4 k) ⊤ hle).hom ((sTK.appLE ⊤ (tkOpen4 k) (le_preimage_top sTK (tkOpen4 k))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K (TKChartRing k) c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', h3]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K (TKChartRing k)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K (TKChartRing k)) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (TKChartRing k)))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    exact h4.trans (congrArg (algebraMap K (TKChartRing k)) hinv)

private lemma tkChartSecInv_bijective (k : Fin 4) : Function.Bijective (tkChartSecInv k) := by
  let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrange : ιk ''ᵁ ⊤ = tkOpen4 k := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  exact (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).commRingCatIsoToRingEquiv.bijective.comp
    (KunnethPullbackAux.bijective_appLE_of_eq ιk hrange (awayι_preimage_tkOpen4 k))

/-- `K`-algebra isomorphism `TKChartRing k ≃ₐ[K] Sec sTK (tkOpen4 k)`. -/
def tkChartSecEquiv (k : Fin 4) : TKChartRing k ≃ₐ[K] Sec sTK (tkOpen4 k) :=
  (AlgEquiv.ofBijective (tkChartSecInv k) (tkChartSecInv_bijective k)).symm

private lemma tkChartSecEquiv_symm_apply (k : Fin 4) (a : TKChartRing k)
    (hle : ⊤ ≤ (Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one) ⁻¹ᵁ tkOpen4 k) :
    (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
      (((Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
        (ofBase_X_mem_TKGrad k) Nat.zero_lt_one).appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k a)) = a := by
  change tkChartSecInv k (tkChartSecEquiv k a) = a
  exact (AlgEquiv.ofBijective (tkChartSecInv k) (tkChartSecInv_bijective k)).apply_symm_apply a

/-- The `K`-algebra map `TKChartRing k →ₐ[K] Sec sU1xTK (rectOpen k)` via the second projection. -/
def fromTK (k : Fin 4) : TKChartRing k →ₐ[K] Sec sU1xTK (rectOpen k) :=
  (secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).comp
    (tkChartSecEquiv k).toAlgHom

/-- Homogeneous ratio `ofBase(X_j) / ofBase(X_k)` in `TKChartRing k`. -/
def tkCoordAlg (k j : Fin 4) : TKChartRing k :=
  HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) 1
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j))
    (by simpa using ofBase_X_mem_TKGrad j)

lemma uTK_mem_TKGrad : uTK ∈ TKGrad (2 • 1) := by
  refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · simp [uTK, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_one]
  · simp [uTK, CyclicGradRing.uGen]

/-- Homogeneous ratio `u / ofBase(X_k)²` in `TKChartRing k`. -/
def tkUAlg (k : Fin 4) : TKChartRing k :=
  HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) 2 uTK uTK_mem_TKGrad

lemma tkCoordAlg_self (k : Fin 4) : tkCoordAlg k k = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [tkCoordAlg, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]

lemma tkUAlg_cube_add_H (k : Fin 4) :
    (tkUAlg k) ^ 3 + MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
        FptSymbols.genericH = 0 := by
  have hval : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d),
      MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
          (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) := by
    intro d P hP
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
          Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (P.coeff m))) 1 := by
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
  rw [hval FptSymbols.genericH genericH_isHomogeneous]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_pow]
  have hu_val : (tkUAlg k).val =
      Localization.mk uTK
        (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 2,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) 2⟩ :
          Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
    HomogeneousLocalization.val_mk _
  have hH_val : (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) 6
      (CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH)
      (by simpa [ofBaseGraded] using ofBaseGraded.map_mem genericH_isHomogeneous)).val =
      Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH)
        (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 6,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) 6⟩ :
          Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
    HomogeneousLocalization.val_mk _
  rw [hu_val, hH_val, Localization.mk_pow]
  have hpow : (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 2,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) 2⟩ :
        Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) ^ 3 =
      ⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ 6,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) 6⟩ := by
    apply Subtype.ext; simp [← pow_mul]
  rw [hpow, Localization.add_mk_self, uTK, CyclicGradRing.uGen_cube, neg_add_cancel,
    Localization.mk_zero]
  exact HomogeneousLocalization.val_zero.symm

private lemma specMap_comp_appLE_apply {R S : CommRingCat.{0}} (f : R ⟶ S)
    {X : Scheme.{0}} (ι : Spec R ⟶ X) (ι' : Spec S ⟶ X) (hmap : ι' = Spec.map f ≫ ι)
    {U V : X.Opens} (hVU : V ≤ U)
    (hle : ⊤ ≤ ι ⁻¹ᵁ U) (hle' : ⊤ ≤ ι' ⁻¹ᵁ V)
    (s : Γ(X, U)) (a : R)
    (hinv : (Scheme.ΓSpecIso R).hom.hom ((ι.appLE U ⊤ hle).hom s) = a) :
    (Scheme.ΓSpecIso S).hom.hom
      ((ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s)) = f.hom a := by
  have hcomp := KunnethPullbackAux.appLE_appLE_apply (Spec.map f) ι U ⊤ ⊤ hle le_top s
  have hres_eq : (ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s) =
      (ι'.appLE U ⊤ (hle'.trans (ι'.preimage_mono hVU))).hom s := by
    change (X.presheaf.map (homOfLE hVU).op ≫ ι'.appLE V ⊤ hle').hom s = _
    rw [Scheme.Hom.map_appLE]
  have heq2 := KunnethPullbackAux.appLE_eq_of_eq hmap U ⊤ (hle'.trans (ι'.preimage_mono hVU))
  have h3 : (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [hres_eq, congrArg (fun m => m.hom s) heq2, ← hcomp, h3]
  have hnat : (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom =
      (Scheme.ΓSpecIso R).hom ≫ f := Scheme.ΓSpecIso_naturality f
  have h4 := congrArg (fun m => m.hom ((ι.appLE U ⊤ hle).hom s)) hnat
  exact h4.trans (congrArg f.hom hinv)

/-- Chart transition compatibility on `tkOpen4 k ⊓ tkOpen4 ℓ` in `T_K`:
`tkCoordAlg ℓ j` restricts to `tkCoordAlg ℓ k * tkCoordAlg k j`, and
`tkUAlg ℓ` restricts to `(tkCoordAlg ℓ k)^2 * tkUAlg k`, with `tkCoordAlg ℓ k * tkCoordAlg k ℓ = 1`. -/
lemma tkChart_overlap (k ℓ : Fin 4) :
    let W := tkOpen4 k ⊓ tkOpen4 ℓ
    let hk : W ≤ tkOpen4 k := inf_le_left
    let hℓ : W ≤ tkOpen4 ℓ := inf_le_right
    let resk := secRes sTK hk
    let resℓ := secRes sTK hℓ
    let L := resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ k))
    let Linv := resk (tkChartSecEquiv k (tkCoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ j)) =
      L * resk (tkChartSecEquiv k (tkCoordAlg k j))) ∧
    resℓ (tkChartSecEquiv ℓ (tkUAlg ℓ)) =
      L ^ 2 * resk (tkChartSecEquiv k (tkUAlg k)) := by
  intro W hk hℓ resk resℓ L Linv
  let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
  let xℓ := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X ℓ)
  let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  let ιℓ := Proj.awayι TKGrad xℓ (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
  let iso := Proj.pullbackAwayιIso TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one rfl
  let Akl := HomogeneousLocalization.Away TKGrad (xk * xℓ)
  let ιkl : Spec (CommRingCat.of Akl) ⟶ T_K := iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk
  have hrk : ιk.opensRange = tkOpen4 k :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrℓ : ιℓ.opensRange = tkOpen4 ℓ :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
  have hιkl_eq : ιkl = iso.inv ≫ pullback.snd ιk ιℓ ≫ ιℓ := by
    dsimp only [ιkl]; rw [pullback.condition]
  have hιkl_range : ιkl.opensRange = W := by
    apply Opens.ext
    change ((iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk).opensRange : Set T_K) = (W : Set T_K)
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.coe_opensRange,
      Scheme.Pullback.range_fst_comp, ← Scheme.Hom.coe_opensRange ιk,
      ← Scheme.Hom.coe_opensRange ιℓ, hrk, hrℓ]
    rfl
  have hle_kl : ⊤ ≤ ιkl ⁻¹ᵁ W := by
    rw [← hιkl_range]; exact (ιkl.preimage_opensRange).ge
  have hle_k : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
  have hle_ℓ : ⊤ ≤ ιℓ ⁻¹ᵁ tkOpen4 ℓ := by rw [← hrℓ]; exact ιℓ.preimage_opensRange.ge
  let ψ : Sec sTK W →+* Akl :=
    (ιkl.appLE W ⊤ hle_kl ≫ (Scheme.ΓSpecIso (CommRingCat.of Akl)).hom).hom
  have hψ_inj : Function.Injective ψ :=
    ((Scheme.ΓSpecIso (CommRingCat.of Akl)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq ιkl (by rw [Scheme.Hom.image_top_eq_opensRange, hιkl_range]) hle_kl)).1
  let fk : CommRingCat.of (TKChartRing k) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad ℓ) rfl)
  let fℓ : CommRingCat.of (TKChartRing ℓ) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad k) (mul_comm xk xℓ))
  have hmap_k : ιkl = Spec.map fk ≫ ιk := by
    dsimp only [ιkl, fk]; rw [← Category.assoc, Proj.pullbackAwayιIso_inv_fst]
  have hmap_ℓ : ιkl = Spec.map fℓ ≫ ιℓ := by
    dsimp only [fℓ]; rw [hιkl_eq, ← Category.assoc, Proj.pullbackAwayιIso_inv_snd]
  have hψk : ∀ a : TKChartRing k, ψ (resk (tkChartSecEquiv k a)) = fk.hom a := fun a =>
    specMap_comp_appLE_apply fk ιk ιkl hmap_k hk hle_k hle_kl (tkChartSecEquiv k a) a
      (tkChartSecEquiv_symm_apply k a hle_k)
  have hψℓ : ∀ b : TKChartRing ℓ, ψ (resℓ (tkChartSecEquiv ℓ b)) = fℓ.hom b := fun b =>
    specMap_comp_appLE_apply fℓ ιℓ ιkl hmap_ℓ hℓ hle_ℓ hle_kl (tkChartSecEquiv ℓ b) b
      (tkChartSecEquiv_symm_apply ℓ b hle_ℓ)
  have hval_k : ∀ (d : ℕ) (a : CyclicGradRing K FptSymbols.genericH) (ha : a ∈ TKGrad (d • 1)),
      (fk.hom (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d a ha)).val =
      (Localization.mk (a * xℓ ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := by
    intro d a ha
    exact HomogeneousLocalization.val_awayMap_mk TKGrad (ofBase_X_mem_TKGrad ℓ) rfl (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (ofBase_X_mem_TKGrad k))
  have hval_ℓ : ∀ (d : ℕ) (a : CyclicGradRing K FptSymbols.genericH) (ha : a ∈ TKGrad (d • 1)),
      (fℓ.hom (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad ℓ) d a ha)).val =
      (Localization.mk (a * xk ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := by
    intro d a ha
    exact HomogeneousLocalization.val_awayMap_mk TKGrad (ofBase_X_mem_TKGrad k) (mul_comm xk xℓ) (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (ofBase_X_mem_TKGrad ℓ))
  refine ⟨?_, ?_, ?_⟩
  · apply hψ_inj
    rw [map_mul, map_one, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, tkCoordAlg, tkCoordAlg, hval_ℓ, hval_k,
      Localization.mk_mul, HomogeneousLocalization.val_one, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
    ring
  · intro j
    apply hψ_inj
    rw [map_mul, hψℓ, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, tkCoordAlg, tkCoordAlg, tkCoordAlg, hval_ℓ, hval_ℓ, hval_k,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
    ring
  · apply hψ_inj
    rw [map_mul, map_pow, hψℓ, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      tkUAlg, tkCoordAlg, tkUAlg, hval_ℓ 2 uTK uTK_mem_TKGrad, hval_ℓ, hval_k 2 uTK uTK_mem_TKGrad,
      Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul, SubmonoidClass.coe_pow]
    dsimp only [xk]
    ring

/-! ## Part 3: Dehomogenization, the 6 Local Sections `fRect`, and the 20-Open Cover `cov20` -/

/-- The 4 affine coordinates `x_j / x_k` on `rectOpen k`. -/
def coordRect (k j : Fin 4) : Sec sU1xTK (rectOpen k) :=
  fromTK k (tkCoordAlg k j)

/-- The dehomogenized cubic coordinate `u / x_k²` on `rectOpen k`. -/
def uRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  fromTK k (tkUAlg k)

/-- Dehomogenization ring hom `MvPolynomial (Fin 4) R₁ →+* Sec sU1xTK (rectOpen k)`. -/
def dehom (k : Fin 4) : MvPolynomial (Fin 4) R1 →+* Sec sU1xTK (rectOpen k) :=
  MvPolynomial.eval₂Hom (fromR1 k).toRingHom (coordRect k)

lemma dehom_X (k j : Fin 4) : dehom k (MvPolynomial.X j) = coordRect k j :=
  MvPolynomial.eval₂Hom_X' _ _ j

lemma dehom_X_self (k : Fin 4) : dehom k (MvPolynomial.X k) = 1 := by
  rw [dehom_X, coordRect, tkCoordAlg_self, map_one]

lemma dehom_C (k : Fin 4) (a : R1) : dehom k (MvPolynomial.C a) = fromR1 k a :=
  MvPolynomial.eval₂Hom_C _ _ a

lemma dehom_map_K (k : Fin 4) (P : MvPolynomial (Fin 4) K) :
    dehom k (MvPolynomial.map (algebraMap K R1) P) =
      fromTK k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P) := by
  rw [dehom, MvPolynomial.eval₂Hom_map_hom]
  change MvPolynomial.eval₂ ((fromR1 k).toRingHom.comp (algebraMap K R1)) (coordRect k) P =
    (fromTK k).toRingHom (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (fromR1 k).toRingHom.comp (algebraMap K R1) =
      (fromTK k).toRingHom.comp (algebraMap K (TKChartRing k)) := by
    apply RingHom.ext; intro c
    change fromR1 k (algebraMap K R1 c) = fromTK k (algebraMap K (TKChartRing k) c)
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [hcomp]
  rfl

lemma uRect_cube_add_psiPoly (k : Fin 4) :
    (uRect k) ^ 3 + dehom k (psiPoly zVarsR1) = 0 := by
  rw [psiPoly_zVarsR1_eq_genericH, dehom_map_K, uRect, ← map_pow, ← map_add,
    tkUAlg_cube_add_H k, map_zero]

/-- The 6 weight-`(2, 3, 2, 4, 4, 3)` local sections on `rectOpen k`:
`(Q₂, h, u + Q₁, u² - u Q₁ + Q₁², g₂, A - B)`. -/
def fRect (k : Fin 4) : Fin 6 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩ => dehom k Q2_R1
  | ⟨1, _⟩ => dehom k h_R1
  | ⟨2, _⟩ => uRect k + dehom k Q1_R1
  | ⟨3, _⟩ => (uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2
  | ⟨4, _⟩ => dehom k g2_R1
  | ⟨5, _⟩ => dehom k (A_R1 - B_R1)

/-- The fundamental weighted-homogeneous relation `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0` on `rectOpen k`! -/
lemma fRect_rel (k : Fin 4) :
    fRect k 2 * fRect k 3 + fRect k 0 * fRect k 4 + fRect k 1 * fRect k 5 = 0 := by
  change (uRect k + dehom k Q1_R1) *
      ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2) +
      dehom k Q2_R1 * dehom k g2_R1 + dehom k h_R1 * dehom k (A_R1 - B_R1) = 0
  have hpsi : dehom k (psiPoly zVarsR1) =
      (dehom k Q1_R1) ^ 3 + dehom k Q2_R1 * dehom k g2_R1 +
        dehom k h_R1 * dehom k (A_R1 - B_R1) := by
    have hpol : psiPoly zVarsR1 =
        Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1) := by
      dsimp only [psiPoly, Q1_R1, Q2_R1, g2_R1, h_R1, A_R1, B_R1, polyCurveH]
      ring
    rw [hpol, map_add, map_add, map_pow, map_mul, map_mul]
  have h0 := uRect_cube_add_psiPoly k
  rw [hpsi] at h0
  linear_combination h0

/-- Weighted transition `fRect ℓ i = L^{w_i} * fRect k i` on any open `W ≤ rectOpen k ⊓ rectOpen ℓ`. -/
lemma fRect_trans (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) :
    ∃ L : (Sec sU1xTK W)ˣ, ∀ i : Fin 6,
      secRes sU1xTK hℓ (fRect ℓ i) = L.1 ^ gysinWt i * secRes sU1xTK hk (fRect k i) := by
  have hov := tkChart_overlap k ℓ
  have hW_tk : W ≤ prodDataU1xTK.π₂ ⁻¹ᵁ (tkOpen4 k ⊓ tkOpen4 ℓ) := by
    rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage k, ← rectOpen_eq_preimage ℓ]
    exact le_inf hk hℓ
  let pb := secPullback prodDataU1xTK.h₂ hW_tk
  let L0 : Sec sU1xTK W := pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ (tkCoordAlg ℓ k)))
  let Linv0 : Sec sU1xTK W := pb (secRes sTK inf_le_left (tkChartSecEquiv k (tkCoordAlg k ℓ)))
  have hmul1 : L0 * Linv0 = 1 := by
    dsimp only [L0, Linv0]; rw [← map_mul, hov.1, map_one]
  let L : (Sec sU1xTK W)ˣ := ⟨L0, Linv0, hmul1, mul_comm L0 Linv0 ▸ hmul1⟩
  have hpb_k : ∀ a : TKChartRing k,
      secRes sU1xTK hk (fromTK k a) = pb (secRes sTK inf_le_left (tkChartSecEquiv k a)) := fun a => by
    have h1 := secRes_secPullback prodDataU1xTK.h₂
      (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)) hk (tkChartSecEquiv k a)
    have h2 := secPullback_secRes prodDataU1xTK.h₂
      (inf_le_left : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 k) hW_tk (tkChartSecEquiv k a)
    exact h1.trans h2.symm
  have hpb_ℓ : ∀ b : TKChartRing ℓ,
      secRes sU1xTK hℓ (fromTK ℓ b) = pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ b)) := fun b => by
    have h1 := secRes_secPullback prodDataU1xTK.h₂
      (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 ℓ)) hℓ (tkChartSecEquiv ℓ b)
    have h2 := secPullback_secRes prodDataU1xTK.h₂
      (inf_le_right : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 ℓ) hW_tk (tkChartSecEquiv ℓ b)
    exact h1.trans h2.symm
  have hcoord : ∀ j : Fin 4,
      secRes sU1xTK hℓ (coordRect ℓ j) = L.1 * secRes sU1xTK hk (coordRect k j) := fun j => by
    dsimp only [coordRect]
    rw [hpb_ℓ, hpb_k, hov.2.1 j, map_mul]
  have hu : secRes sU1xTK hℓ (uRect ℓ) = L.1 ^ 2 * secRes sU1xTK hk (uRect k) := by
    dsimp only [uRect]
    rw [hpb_ℓ, hpb_k, hov.2.2, map_mul, map_pow]
  have hdehom : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
      secRes sU1xTK hℓ (dehom ℓ P) = L.1 ^ d * secRes sU1xTK hk (dehom k P) := by
    intro d P hP
    rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j ∈ m.support, m j = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
    rw [dehom, dehom, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
      map_mul, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [fromR1_eq_on_overlap k ℓ hk hℓ (P.coeff m)]
    have hprod : secRes sU1xTK hℓ (m.prod fun j e => coordRect ℓ j ^ e) =
        L.1 ^ d * secRes sU1xTK hk (m.prod fun j e => coordRect k j ^ e) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
      have hterm : ∀ j ∈ m.support,
          secRes sU1xTK hℓ (coordRect ℓ j ^ m j) =
            L.1 ^ m j * secRes sU1xTK hk (coordRect k j ^ m j) := fun j _ => by
        rw [map_pow, map_pow, hcoord j, mul_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]; ring
  refine ⟨L, fun i => ?_⟩
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  fin_cases i
  · exact hdehom Q2_R1 hQ2
  · exact hdehom h_R1 hh
  · change secRes sU1xTK hℓ (uRect ℓ + dehom ℓ Q1_R1) =
      L.1 ^ 2 * secRes sU1xTK hk (uRect k + dehom k Q1_R1)
    rw [map_add, map_add, hu, hdehom Q1_R1 hQ1]; ring
  · change secRes sU1xTK hℓ ((uRect ℓ) ^ 2 - uRect ℓ * dehom ℓ Q1_R1 + (dehom ℓ Q1_R1) ^ 2) =
      L.1 ^ 4 * secRes sU1xTK hk ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2)
    simp only [map_add, map_sub, map_mul, map_pow, hu, hdehom Q1_R1 hQ1]; ring
  · exact hdehom g2_R1 hg2
  · exact hdehom (A_R1 - B_R1) hAB

/-- On each rectangle `rectOpen k`, the 5 sections `fRect k 0 .. fRect k 4` generate the unit ideal! -/
lemma one_mem_span_fRect (k : Fin 4) :
    (1 : Sec sU1xTK (rectOpen k)) ∈
      Ideal.span (Set.range fun r : Fin 5 => fRect k r.castSucc) := by
  set I := Ideal.span (Set.range fun r : Fin 5 => fRect k r.castSucc)
  have hf0 : dehom k Q2_R1 ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hf1 : dehom k h_R1 ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hf2 : uRect k + dehom k Q1_R1 ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have hf3 : (uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2 ∈ I :=
    Ideal.subset_span ⟨3, rfl⟩
  have hf4 : dehom k g2_R1 ∈ I := Ideal.subset_span ⟨4, rfl⟩
  have h3Q1 : (3 : Sec sU1xTK (rectOpen k)) * (dehom k Q1_R1) ^ 2 ∈ I := by
    have hid : (3 : Sec sU1xTK (rectOpen k)) * (dehom k Q1_R1) ^ 2 =
        ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2) -
        (uRect k - 2 * dehom k Q1_R1) * (uRect k + dehom k Q1_R1) := by ring
    rw [hid]
    exact Ideal.sub_mem I hf3 (Ideal.mul_mem_left I _ hf2)
  have hgen : ∀ j : Fin 4, dehom k (MvPolynomial.map zPolyToR1 (gensArtZPoly j)) ∈ I := by
    intro j
    have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
      funext i; simp [zVars, zPolyToR1]
    fin_cases j
    · change dehom k (MvPolynomial.map zPolyToR1 (polyQ2 zVars)) ∈ I
      rw [map_polyQ2, hz]; exact hf0
    · change dehom k (MvPolynomial.map zPolyToR1 (polyCurveH zVars)) ∈ I
      rw [map_polyCurveH, hz]; exact hf1
    · have hmap3 : MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2) =
          MvPolynomial.C (3 : R1) * Q1_R1 ^ 2 := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz]
        rfl
      change dehom k (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)) ∈ I
      rw [hmap3, map_mul, map_pow, dehom_C, map_ofNat]
      exact h3Q1
    · change dehom k (MvPolynomial.map zPolyToR1 (polyG2 zVars)) ∈ I
      rw [map_polyG2, hz]; exact hf4
  -- Apply `deg37_Art_of_unit` to the monomial `X k ^ 37`!
  let e : FptMonomials.Exp := Finsupp.single k 37
  have he : e 0 + e 1 + e 2 + e 3 = 37 := by
    fin_cases k <;> simp [e]
  obtain ⟨q, _, hq⟩ := deg37_Art_of_unit zPolyToR1 isUnit_zPolyToR1_deltaArt e he
  have h1 : dehom k (MvPolynomial.monomial e (1 : R1)) = 1 := by
    rw [MvPolynomial.monomial_eq, map_mul, dehom_C, map_one, one_mul, Finsupp.prod_single_index (by simp),
      map_pow, dehom_X_self, one_pow]
  rw [← h1, hq, map_sum]
  exact Ideal.sum_mem I fun j _ => by
    rw [map_mul]
    exact Ideal.mul_mem_left I _ (hgen j)

/-- Helper: if `1 ∈ Ideal.span (Set.range s)` in `Γ(X, U)` for an affine open `U`, then
`⨆ r, X.basicOpen (s r) = U`. -/
lemma iSup_basicOpen_eq_of_one_mem {X : Scheme.{0}} {sX : X ⟶ SpecK} {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ}
    (s : Fin n → Sec sX U) (h1 : (1 : Sec sX U) ∈ Ideal.span (Set.range s)) :
    ⨆ r : Fin n, X.basicOpen (secToΓ sX U (s r)) = U := by
  have htop : Ideal.span (Set.range (fun r : Fin n => secToΓ sX U (s r))) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hsup := hU.iSup_basicOpen_eq_self_iff.mpr htop
  refine le_antisymm (iSup_le fun r => X.basicOpen_le _) ?_
  refine hsup.symm.le.trans (iSup_le fun ⟨f, hf⟩ => ?_)
  rcases hf with ⟨r, rfl⟩
  exact le_iSup_of_le r (le_refl _)

/-- Fixed index equivalences `Fin 5 × Fin 4 ≃ Fin 20` and `Fin 3 × Fin 4 ≃ Fin 12`. -/
abbrev e20 : Fin 5 × Fin 4 ≃ Fin 20 := finProdFinEquiv
abbrev e12 : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv

/-- The 20 basic affine opens `O_{r, k} = basicOpen (fRect k r) ⊆ rectOpen k` on `U₁ ×_K T_K`. -/
def open20 (rk : Fin 5 × Fin 4) : U1_x_TK.Opens :=
  U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen rk.2) (fRect rk.2 rk.1.castSucc))

lemma open20_le_rectOpen (rk : Fin 5 × Fin 4) : open20 rk ≤ rectOpen rk.2 :=
  U1_x_TK.basicOpen_le _

lemma isAffineOpen_open20 (rk : Fin 5 × Fin 4) : IsAffineOpen (open20 rk) :=
  (isAffineOpen_rectOpen rk.2).basicOpen _

lemma isUnit_fRect_on_open20 (rk : Fin 5 × Fin 4) :
    IsUnit (secRes sU1xTK (open20_le_rectOpen rk) (fRect rk.2 rk.1.castSucc)) := by
  let hloc := (isAffineOpen_rectOpen rk.2).isLocalization_basicOpen
    (secToΓ sU1xTK (rectOpen rk.2) (fRect rk.2 rk.1.castSucc))
  let _ : Algebra (Sec sU1xTK (rectOpen rk.2)) (Sec sU1xTK (open20 rk)) :=
    (secRes sU1xTK (open20_le_rectOpen rk)).toRingHom.toAlgebra
  have _ : IsLocalization.Away (fRect rk.2 rk.1.castSucc) (Sec sU1xTK (open20 rk)) := hloc
  exact IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK (open20 rk)) (fRect rk.2 rk.1.castSucc)

/-- The 20-open affine cover `cov20` of `U₁ ×_K T_K` indexed by `Fin 20 ≃ Fin 5 × Fin 4`. -/
abbrev cov20 : FinAffineCover U1_x_TK where
  m := 20
  open_ a := open20 (e20.symm a)
  isAffine a := isAffineOpen_open20 (e20.symm a)
  covers := by
    rw [eq_top_iff, ← iSup_rectOpen_eq_top]
    refine iSup_le fun k => ?_
    rw [← iSup_basicOpen_eq_of_one_mem (isAffineOpen_rectOpen k)
      (fun r : Fin 5 => fRect k r.castSucc) (one_mem_span_fRect k)]
    refine iSup_le fun r => ?_
    refine le_iSup_of_le (e20 (r, k)) ?_
    rw [Equiv.symm_apply_apply]
    exact le_refl _

/-! ## Part 4: Instantiating `FiveOpenGysinData` and the Supported Class `[M']` -/

/-- The concrete `FiveOpenGysinData` instance on `U₁ ×_K T_K` with cover `cov20`! -/
def gysinDataU1xTK : FiveOpenGysinData sU1xTK cov20 where
  tag a := (e20.symm a).1
  f a i := secRes sU1xTK (open20_le_rectOpen (e20.symm a))
    (fRect (e20.symm a).2 i)
  rel a := by
    simp only [← map_mul, ← map_add, fRect_rel, map_zero]
  unit_tag a := isUnit_fRect_on_open20 (e20.symm a)
  trans a b W ha hb := by
    let ra := e20.symm a
    let rb := e20.symm b
    obtain ⟨L, hL⟩ := fRect_trans ra.2 rb.2
      (ha.trans (open20_le_rectOpen ra)) (hb.trans (open20_le_rectOpen rb))
    refine ⟨L, fun i => ?_⟩
    have h1 := AlgHom.congr_fun (secRes_comp sU1xTK hb (open20_le_rectOpen rb)) (fRect rb.2 i)
    have h2 := AlgHom.congr_fun (secRes_comp sU1xTK ha (open20_le_rectOpen ra)) (fRect ra.2 i)
    exact h1.trans ((hL i).trans (congrArg (L.1 ^ gysinWt i * ·) h2.symm))

/-- The open complement `W_{M'} = ⋃_{r < 3, k < 4} O_{r, k} = D_+(Q₂) ∪ D_+(h) ∪ D_+(u + Q₁)`
of the norm-contact family `M'` inside `U₁ ×_K T_K`. -/
def WM'_open : U1_x_TK.Opens :=
  ⨆ rk : Fin 3 × Fin 4, open20 (rk.1.castLE (by omega), rk.2)

/-- The open subscheme `W_{M'}` of `U₁ ×_K T_K`. -/
abbrev WM' : Scheme.{0} := WM'_open.toScheme

/-- Structure morphism `W_{M'} ⟶ Spec K`. -/
def sWM' : WM' ⟶ SpecK := WM'_open.ι ≫ sU1xTK

instance : WM'.IsSeparated := inferInstance

/-- The 12-open affine cover of `W_{M'}` induced by `{O_{r, k} : r < 3, k < 4}`. -/
abbrev covWM' : FinAffineCover WM' where
  m := 12
  open_ a :=
    let rk : Fin 3 × Fin 4 := e12.symm a
    WM'_open.ι ⁻¹ᵁ open20 (rk.1.castLE (by omega), rk.2)
  isAffine a := by
    let rk : Fin 3 × Fin 4 := e12.symm a
    have hle : open20 (rk.1.castLE (by omega), rk.2) ≤ WM'_open :=
      le_iSup_of_le rk (le_refl _)
    rw [← WM'_open.ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι WM'_open,
      inf_eq_right.mpr hle]
    exact isAffineOpen_open20 _
  covers := by
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    have hx : WM'_open.ι x ∈ WM'_open := x.2
    obtain ⟨rk, hrk⟩ := Opens.mem_iSup.mp hx
    refine ⟨e12 rk, ?_⟩
    change WM'_open.ι x ∈ open20 ((e12.symm (e12 rk)).1.castLE _, (e12.symm (e12 rk)).2)
    rw [Equiv.symm_apply_apply]
    exact hrk

/-- Refinement map `ρWM' : Fin 12 → Fin 20` embedding `covWM'` into `cov20` on tags `< 3`. -/
def ρWM' (a : Fin 12) : Fin 20 :=
  let rk : Fin 3 × Fin 4 := e12.symm a
  e20 (rk.1.castLE (by decide : 3 ≤ 5), rk.2)

lemma hρWM' (a : Fin 12) : covWM'.open_ a ≤ WM'_open.ι ⁻¹ᵁ cov20.open_ (ρWM' a) := by
  dsimp only [covWM', cov20, ρWM']
  rw [Equiv.symm_apply_apply]

lemma htagWM' (a : Fin 12) : (gysinDataU1xTK.tag (ρWM' a)).1 < 3 := by
  dsimp only [gysinDataU1xTK, ρWM']
  rw [Equiv.symm_apply_apply]
  exact (e12.symm a).1.2

/-- **The Canonical Supported Gysin Class `[M'] ∈ H⁴_{M'}(U₁ ×_K T_K / K)`!** -/
def gysinClassM' : H_dR_support (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov20⟩ ⟨covWM'⟩ 4 :=
  gysinDataU1xTK.supportClass rfl ⟨cov20⟩ ⟨covWM'⟩ covWM' ρWM' hρWM' htagWM'

/-- The image of `[M']` in ordinary `H⁴_{dR}(U₁ ×_K T_K / K)` is represented by the explicit
20-open cocycle `gysinDataU1xTK.cocycle`! -/
lemma gysinClassM'_to_H_dR :
    H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov20⟩ ⟨covWM'⟩ 4 gysinClassM' =
      H_dR_equiv sU1xTK ⟨cov20⟩ cov20 4
        ((cechDeRhamComplex sU1xTK cov20).mkH 4 gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed) :=
  gysinDataU1xTK.supportClass_to_H_dR rfl ⟨cov20⟩ ⟨covWM'⟩ covWM' ρWM' hρWM' htagWM'

/-- Handy membership criterion for `W_{M'}`: for any polynomial `P ∈ R₁[x₀,x₁,x₂,x₃]`
lying in `Ideal.span {Q2_R1, h_R1}`, its basic open `D_+(dehom k P) ⊆ rectOpen k` is contained in `WM'_open`! -/
lemma basicOpen_dehom_le_WM'_of_mem_ideal (k : Fin 4) (P : MvPolynomial (Fin 4) R1)
    (hP : P ∈ Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1))) :
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (dehom k P)) ≤ WM'_open := by
  rw [Ideal.mem_span_pair] at hP
  obtain ⟨A, B, hAB⟩ := hP
  set D := U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (dehom k P))
  have hD_le : D ≤ rectOpen k := U1_x_TK.basicOpen_le _
  have hD_aff : IsAffineOpen D := (isAffineOpen_rectOpen k).basicOpen _
  have huP : IsUnit (secRes sU1xTK hD_le (dehom k P)) := by
    let hloc := (isAffineOpen_rectOpen k).isLocalization_basicOpen
      (secToΓ sU1xTK (rectOpen k) (dehom k P))
    let _ : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK D) :=
      (secRes sU1xTK hD_le).toRingHom.toAlgebra
    have _ : IsLocalization.Away (dehom k P) (Sec sU1xTK D) := hloc
    exact IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK D) (dehom k P)
  let s : Fin 2 → Sec sU1xTK D :=
    ![secRes sU1xTK hD_le (dehom k Q2_R1), secRes sU1xTK hD_le (dehom k h_R1)]
  have h1 : (1 : Sec sU1xTK D) ∈ Ideal.span (Set.range s) := by
    have hP_mem : secRes sU1xTK hD_le (dehom k P) ∈ Ideal.span (Set.range s) := by
      have hAB' : secRes sU1xTK hD_le (dehom k P) =
          secRes sU1xTK hD_le (dehom k A) * s 0 + secRes sU1xTK hD_le (dehom k B) * s 1 := by
        simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← map_mul, ← map_add, ← hAB]
      rw [hAB']
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    have htop := Ideal.eq_top_of_isUnit_mem _ hP_mem huP
    rw [htop]; trivial
  have hcov := iSup_basicOpen_eq_of_one_mem hD_aff s h1
  rw [← hcov]
  refine iSup_le fun r => ?_
  have hres : U1_x_TK.basicOpen (secToΓ sU1xTK D (s r)) =
      D ⊓ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (if r = 0 then dehom k Q2_R1 else dehom k h_R1)) := by
    fin_cases r
    · exact Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) (dehom k Q2_R1)) (homOfLE hD_le).op
    · exact Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) (dehom k h_R1)) (homOfLE hD_le).op
  rw [hres]
  fin_cases r
  · exact inf_le_right.trans (le_iSup_of_le ((0 : Fin 3), k) (le_refl _))
  · exact inf_le_right.trans (le_iSup_of_le ((1 : Fin 3), k) (le_refl _))

end FptGysinClass
