import Proposal.FptGysinBindChart
import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `Proposal.FptGysinBindP3`: `ω_T`-Average of `bridge6Cocycle` & `U₁ × ℙ³` Matrix Pushforward

Establishes the complete geometric bridge from the 6-open Artinian bridge 7-cocycle
`FptGysinBindChart.bridge6Cocycle` on `U₁ ×_K T_K` down to `H¹_{dR}(U₁ / K)` via `U₁ ×_K ℙ³_K`:

1. **Part 1:** Geometry of `U₁ ×_K ℙ³_K`, chart sections `coordP3`, `dehomP3`, and the
   exact pullback formulas along `idPiU1 = id × π : U₁ ×_K T_K ⟶ U₁ ×_K ℙ³_K` and
   `idOmegaU1 = id × ω_T : U₁ ×_K T_K ⟶ U₁ ×_K T_K` (including `idOmegaU1^* Ω_{T_K} = ζ₃ • Ω_{T_K}`).
2. **Part 2:** Chart Euler 3-forms `omegaP3_P3` on `ℙ³_K` and `omegaP3Rect` on `U₁ ×_K ℙ³_K`,
   chart-change scaling (`L⁴`), `idPiU1^* omegaP3Rect k = -(3 u²) • omegaTK3Rect k`, and
   vanishing of vertical `d_dR` on `dtMulOmegaP3`.
3. **Part 3:** 32-open matrix Euler cocycle `matCocycle32` on `U₁ ×_K ℙ³_K`, connecting the
   16-open Artinian cocycle `artCocycle16P3` (whose `idPiU1`-pullback equals
   `-(1 + idOmegaU1^* + (idOmegaU1²)^*) bridge6Cocycle|_{covArt16}`) to the 4-open standard
   product cover cocycle `stdCocycle4P3`.
4. **Part 4:** Exact expansion of `stdCocycle4P3` as a finite sum of pure cup products
   `∑_e (c_e • dt) ⊠ stdEulerCocycle N e`, right-naturality of `kunnethPushforward`, and
   the master pushforward theorem `kunnethPushforward_bridge6_eq_r1OneForm`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

/-! ## Part 1: `U₁ ×_K ℙ³_K`, `id × π`, and `id × ω_T` -/

section U1xP3Geometry

private lemma secRes_secPullback_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V W : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ V) (a : Sec sY U) :
    secRes sX hWV (secPullback hf hVU a) = secPullback hf (hWV.trans hVU) a := by
  change (f.appLE U V hVU ≫ X.presheaf.map (homOfLE hWV).op).hom a = _
  rw [Scheme.Hom.appLE_map]; rfl

private lemma secPullback_secRes_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : Y.Opens} {W : X.Opens} (hU : U' ≤ U) (hWU' : W ≤ f ⁻¹ᵁ U') (a : Sec sY U) :
    secPullback hf hWU' (secRes sY hU a) = secPullback hf (hWU'.trans (f.preimage_mono hU)) a := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' W hWU').hom a = _
  rw [Scheme.Hom.map_appLE]; rfl

private lemma secPullback_comp_apply {X Y Z : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {sZ : Z ⟶ SpecK}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (hVW : W ≤ f ⁻¹ᵁ V) (hWU : V ≤ g ⁻¹ᵁ U) (a : Sec sZ U) :
    secPullback hf hVW (secPullback hg hWU a) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hVW.trans (f.preimage_mono hWU)) a :=
  KunnethPullbackAux.appLE_appLE_apply f g U V W hWU hVW a

private lemma specMap_appLE_top {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
  Scheme.Hom.appLE_eq_app (Spec.map f)

/-- Standard 4-open affine cover `{D_+(x_k)}` of `ℙ³_K`. -/
abbrev p3StdCover : FinAffineCover P3_K where
  m := 4
  open_ := p3Open
  isAffine := isAffineOpen_p3Open
  covers := iSup_p3Open_eq_top

/-- Product scheme `U₁ ×_K ℙ³_K` over `Spec K`. -/
abbrev U1_x_P3 : Scheme.{0} := pullback (curveU1.ι ≫ sC) sP3

/-- Structure morphism `U₁ ×_K ℙ³_K ⟶ Spec K`. -/
def sU1xP3 : U1_x_P3 ⟶ SpecK := pullback.fst (curveU1.ι ≫ sC) sP3 ≫ (curveU1.ι ≫ sC)

/-- Product data `U₁ ×_K ℙ³_K` over `Spec K`. -/
def prodDataU1xP3 : KProdData (curveU1.ι ≫ sC) sP3 sU1xP3 :=
  KProdData.ofPullback (curveU1.ι ≫ sC) sP3

instance : U1_x_P3.IsSeparated := inferInstance

/-- Chart rectangle `U₁ × D_+(x_k)` in `U₁ ×_K ℙ³_K`. -/
abbrev rectP3 (k : Fin 4) : U1_x_P3.Opens :=
  prodRect prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)

lemma isAffineOpen_rectP3 (k : Fin 4) : IsAffineOpen (rectP3 k) :=
  prodDataU1xP3.rect_affine (curveU1Cover1.isAffine 0) (isAffineOpen_p3Open k)

lemma rectP3_eq_preimage (k : Fin 4) : rectP3 k = prodDataU1xP3.π₂ ⁻¹ᵁ p3Open k := by
  apply Opens.ext; ext x
  change (prodDataU1xP3.π₁ x ∈ (⊤ : curveU1.toScheme.Opens) ∧ prodDataU1xP3.π₂ x ∈ p3Open k) ↔ _
  simp

lemma iSup_rectP3_eq_top : ⨆ k : Fin 4, rectP3 k = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hx : prodDataU1xP3.π₂ x ∈ ⨆ k : Fin 4, p3Open k := by rw [iSup_p3Open_eq_top]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
  exact ⟨k, ⟨trivial, hk⟩⟩

/-- 4-open chart affine cover `{U₁ × D_+(x_k)}` of `U₁ ×_K ℙ³_K`. -/
abbrev rectP3Cover : FinAffineCover U1_x_P3 where
  m := 4
  open_ := rectP3
  isAffine := isAffineOpen_rectP3
  covers := iSup_rectP3_eq_top

/-- Chart coordinate ring `HomogeneousLocalization.Away P3Grad (X_k)` of `D_+(x_k) ⊂ ℙ³_K`. -/
abbrev P3ChartRing (k : Fin 4) : Type :=
  HomogeneousLocalization.Away P3Grad (MvPolynomial.X k : MvPolynomial (Fin 4) K)

lemma x_mem_P3Grad' (k : Fin 4) : (MvPolynomial.X k : MvPolynomial (Fin 4) K) ∈ P3Grad 1 :=
  MvPolynomial.isHomogeneous_X K k

/-- `K`-algebra structure on `P3ChartRing k`. -/
def kToP3ChartRing (k : Fin 4) : K →+* P3ChartRing k :=
  (HomogeneousLocalization.fromZeroRingHom P3Grad _).comp p3ZeroEquiv.toRingHom

instance instAlgebraKP3ChartRing (k : Fin 4) : Algebra K (P3ChartRing k) :=
  (kToP3ChartRing k).toAlgebra

private lemma awayι_comp_sP3 (k : Fin 4) :
    Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one ≫ sP3 =
      Spec.map (CommRingCat.ofHom (algebraMap K (P3ChartRing k))) := by
  rw [sP3, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private lemma awayι_preimage_p3Open (k : Fin 4) :
    ⊤ ≤ (Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one) ⁻¹ᵁ p3Open k := by
  let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrange : ιk.opensRange = p3Open k :=
    Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  rw [← hrange]
  exact ιk.preimage_opensRange.ge

/-- Inverse `K`-algebra map `Sec sP3 (p3Open k) →ₐ[K] P3ChartRing k`. -/
def p3ChartSecInv (k : Fin 4) : Sec sP3 (p3Open k) →ₐ[K] P3ChartRing k where
  toRingHom :=
    ((Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one).appLE
        (p3Open k) ⊤ (awayι_preimage_p3Open k) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom).hom
  commutes' c := by
    let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
    have hle := awayι_preimage_p3Open k
    have h1 := KunnethPullbackAux.appLE_appLE_apply ιk sP3 ⊤ (p3Open k) ⊤
      (le_preimage_top sP3 (p3Open k)) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_sP3 k) ⊤ ⊤
      (hle.trans (ιk.preimage_mono (le_preimage_top sP3 (p3Open k))))
    change (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom.hom
      ((ιk.appLE (p3Open k) ⊤ hle).hom ((sP3.appLE ⊤ (p3Open k) (le_preimage_top sP3 (p3Open k))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K (P3ChartRing k) c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', specMap_appLE_top]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K (P3ChartRing k)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K (P3ChartRing k)) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (P3ChartRing k)))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    change ((Spec.map (CommRingCat.ofHom (algebraMap K (P3ChartRing k)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = algebraMap K (P3ChartRing k) c
    rw [h4]
    exact congrArg (kToP3ChartRing k) hinv

private lemma p3ChartSecInv_bijective (k : Fin 4) : Function.Bijective (p3ChartSecInv k) := by
  let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrange : ιk ''ᵁ ⊤ = p3Open k := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  exact (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).commRingCatIsoToRingEquiv.bijective.comp
    (KunnethPullbackAux.bijective_appLE_of_eq ιk hrange (awayι_preimage_p3Open k))

/-- `K`-algebra isomorphism `P3ChartRing k ≃ₐ[K] Sec sP3 (p3Open k)`. -/
def p3ChartSecEquiv (k : Fin 4) : P3ChartRing k ≃ₐ[K] Sec sP3 (p3Open k) :=
  (AlgEquiv.ofBijective (p3ChartSecInv k) (p3ChartSecInv_bijective k)).symm

/-- Homogeneous ratio `X_j / X_k` in `P3ChartRing k`. -/
def p3CoordAlg (k j : Fin 4) : P3ChartRing k :=
  HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) 1
    (MvPolynomial.X j) (by simpa using x_mem_P3Grad' j)

lemma p3CoordAlg_self (k : Fin 4) : p3CoordAlg k k = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [p3CoordAlg, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]

private lemma spec_appLE_comp_eq {X : Scheme.{0}} {R S : CommRingCat.{0}}
    {U V : X.Opens} (hVU : V ≤ U)
    (ι : Spec R ⟶ X) (ι' : Spec S ⟶ X) (f : R ⟶ S) (hmap : ι' = Spec.map f ≫ ι)
    (hle : ⊤ ≤ ι ⁻¹ᵁ U) (hle' : ⊤ ≤ ι' ⁻¹ᵁ V) (s : Γ(X, U)) :
    (Scheme.ΓSpecIso S).hom.hom ((ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s)) =
      f.hom ((Scheme.ΓSpecIso R).hom.hom ((ι.appLE U ⊤ hle).hom s)) := by
  have hres_eq : (X.presheaf.map (homOfLE hVU).op ≫ ι'.appLE V ⊤ hle').hom s =
      (ι'.appLE U ⊤ (hle'.trans (ι'.preimage_mono hVU))).hom s := by
    rw [Scheme.Hom.map_appLE]
  have heq2 := KunnethPullbackAux.appLE_eq_of_eq hmap U ⊤ (hle'.trans (ι'.preimage_mono hVU))
  have hsplit := (KunnethPullbackAux.appLE_appLE_apply (Spec.map f) ι U ⊤ ⊤ hle
    le_top s).symm
  change (Scheme.ΓSpecIso S).hom.hom ((X.presheaf.map (homOfLE hVU).op ≫ ι'.appLE V ⊤ hle').hom s) = _
  rw [hres_eq, congrArg (fun m => m.hom s) heq2, hsplit]
  have hcomp : (Spec.map f).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso S).hom =
      (Scheme.ΓSpecIso R).hom ≫ f := by
    rw [specMap_appLE_top]
    exact Scheme.ΓSpecIso_naturality f
  exact congrArg (fun m => m.hom ((ι.appLE U ⊤ hle).hom s)) hcomp

/-- Chart transition compatibility on `p3Open k ⊓ p3Open ℓ` in `ℙ³_K`:
`L = x_k / x_ℓ` satisfies `L * (x_ℓ / x_k) = 1` and `x_j / x_ℓ = L * (x_j / x_k)`. -/
lemma p3Chart_overlap (k ℓ : Fin 4) :
    let W := p3Open k ⊓ p3Open ℓ
    let hk : W ≤ p3Open k := inf_le_left
    let hℓ : W ≤ p3Open ℓ := inf_le_right
    let resk := secRes sP3 hk
    let resℓ := secRes sP3 hℓ
    let L := resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
    let Linv := resk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * resk (p3ChartSecEquiv k (p3CoordAlg k j))) := by
  intro W hk hℓ resk resℓ L Linv
  let xk : MvPolynomial (Fin 4) K := MvPolynomial.X k
  let xℓ : MvPolynomial (Fin 4) K := MvPolynomial.X ℓ
  let ιk := Proj.awayι P3Grad xk (x_mem_P3Grad' k) Nat.zero_lt_one
  let ιℓ := Proj.awayι P3Grad xℓ (x_mem_P3Grad' ℓ) Nat.zero_lt_one
  let iso := Proj.pullbackAwayιIso P3Grad (x_mem_P3Grad' k) Nat.zero_lt_one
    (x_mem_P3Grad' ℓ) Nat.zero_lt_one rfl
  let Akl := HomogeneousLocalization.Away P3Grad (xk * xℓ)
  let ιkl : Spec (CommRingCat.of Akl) ⟶ P3_K := iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk
  have hrk : ιk.opensRange = p3Open k := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrℓ : ιℓ.opensRange = p3Open ℓ := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' ℓ) Nat.zero_lt_one
  have hιkl_eq : ιkl = iso.inv ≫ pullback.snd ιk ιℓ ≫ ιℓ := by
    dsimp only [ιkl]; rw [pullback.condition]
  have hιkl_range : ιkl.opensRange = W := by
    apply Opens.ext
    change ((iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk).opensRange : Set P3_K) = (W : Set P3_K)
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.coe_opensRange,
      Scheme.Pullback.range_fst_comp, ← Scheme.Hom.coe_opensRange ιk,
      ← Scheme.Hom.coe_opensRange ιℓ, hrk, hrℓ]
    rfl
  have hle_kl : ⊤ ≤ ιkl ⁻¹ᵁ W := by rw [← hιkl_range]; exact ιkl.preimage_opensRange.ge
  have hle_k : ⊤ ≤ ιk ⁻¹ᵁ p3Open k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
  have hle_ℓ : ⊤ ≤ ιℓ ⁻¹ᵁ p3Open ℓ := by rw [← hrℓ]; exact ιℓ.preimage_opensRange.ge
  let ψ : Sec sP3 W →+* Akl :=
    (ιkl.appLE W ⊤ hle_kl ≫ (Scheme.ΓSpecIso (CommRingCat.of Akl)).hom).hom
  have hψ_inj : Function.Injective ψ :=
    ((Scheme.ΓSpecIso (CommRingCat.of Akl)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq ιkl (by rw [Scheme.Hom.image_top_eq_opensRange, hιkl_range]) hle_kl)).1
  let fk : CommRingCat.of (P3ChartRing k) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad' ℓ) rfl)
  let fℓ : CommRingCat.of (P3ChartRing ℓ) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad' k) (mul_comm xk xℓ))
  have hmap_k : ιkl = Spec.map fk ≫ ιk := by
    dsimp only [ιkl, fk]; rw [← Category.assoc, Proj.pullbackAwayιIso_inv_fst]
  have hmap_ℓ : ιkl = Spec.map fℓ ≫ ιℓ := by
    dsimp only [fℓ]; rw [hιkl_eq, ← Category.assoc, Proj.pullbackAwayιIso_inv_snd]
  have hψk : ∀ a : P3ChartRing k, ψ (resk (p3ChartSecEquiv k a)) = fk.hom a := fun a => by
    have h1 := spec_appLE_comp_eq hk ιk ιkl fk hmap_k hle_k hle_kl (p3ChartSecEquiv k a)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom.hom
        ((ιk.appLE (p3Open k) ⊤ hle_k).hom (p3ChartSecEquiv k a)) = a :=
      (p3ChartSecEquiv k).symm_apply_apply a
    exact h1.trans (congrArg fk.hom h2)
  have hψℓ : ∀ a : P3ChartRing ℓ, ψ (resℓ (p3ChartSecEquiv ℓ a)) = fℓ.hom a := fun a => by
    have h1 := spec_appLE_comp_eq hℓ ιℓ ιkl fℓ hmap_ℓ hle_ℓ hle_kl (p3ChartSecEquiv ℓ a)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing ℓ))).hom.hom
        ((ιℓ.appLE (p3Open ℓ) ⊤ hle_ℓ).hom (p3ChartSecEquiv ℓ a)) = a :=
      (p3ChartSecEquiv ℓ).symm_apply_apply a
    exact h1.trans (congrArg fℓ.hom h2)
  have hval_k : ∀ (d : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad (d • 1)),
      (fk.hom (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) d a ha)).val =
      (Localization.mk (a * xℓ ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := fun d a ha =>
    HomogeneousLocalization.val_awayMap_mk P3Grad (x_mem_P3Grad' ℓ) rfl (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (x_mem_P3Grad' k))
  have hval_ℓ : ∀ (d : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad (d • 1)),
      (fℓ.hom (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' ℓ) d a ha)).val =
      (Localization.mk (a * xk ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := fun d a ha =>
    HomogeneousLocalization.val_awayMap_mk P3Grad (x_mem_P3Grad' k) (mul_comm xk xℓ) (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (x_mem_P3Grad' ℓ))
  refine ⟨?_, fun j => ?_⟩
  · apply hψ_inj
    rw [map_mul, map_one, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, p3CoordAlg, p3CoordAlg, hval_ℓ, hval_k,
      Localization.mk_mul, HomogeneousLocalization.val_one, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
    ring
  · apply hψ_inj
    rw [map_mul, hψℓ, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, p3CoordAlg, p3CoordAlg, p3CoordAlg, hval_ℓ, hval_ℓ, hval_k,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
    ring

/-- Pullback of `R1` sections onto `rectP3 k ⊂ U₁ ×_K ℙ³_K`. -/
def fromR1P3 (k : Fin 4) : R1 →ₐ[K] Sec sU1xP3 (rectP3 k) :=
  (secPullback prodDataU1xP3.h₁ (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))).comp
    r1SecEquiv.toAlgHom

lemma fromR1P3_eq_on_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : R1) :
    secRes sU1xP3 hℓ (fromR1P3 ℓ a) = secRes sU1xP3 hk (fromR1P3 k a) := by
  change secRes sU1xP3 hℓ (secPullback prodDataU1xP3.h₁
      (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open ℓ)) (r1SecEquiv a)) =
    secRes sU1xP3 hk (secPullback prodDataU1xP3.h₁
      (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)) (r1SecEquiv a))
  rw [secRes_secPullback_apply, secRes_secPullback_apply]

/-- Pullback of `P3ChartRing k` onto `rectP3 k ⊂ U₁ ×_K ℙ³_K`. -/
def fromP3 (k : Fin 4) : P3ChartRing k →ₐ[K] Sec sU1xP3 (rectP3 k) :=
  (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))).comp
    (p3ChartSecEquiv k).toAlgHom

/-- Chart coordinate `x_j / x_k` on `rectP3 k`. -/
def coordP3 (k j : Fin 4) : Sec sU1xP3 (rectP3 k) := fromP3 k (p3CoordAlg k j)

lemma coordP3_self (k : Fin 4) : coordP3 k k = 1 := by
  rw [coordP3, p3CoordAlg_self, map_one]

/-- Curve parameter `t` pulled back to `rectP3 k`. -/
def tP3 (k : Fin 4) : Sec sU1xP3 (rectP3 k) := fromR1P3 k tParamR1

/-- Dehomogenization ring hom `R₁[x₀,x₁,x₂,x₃] →+* Sec sU1xP3 (rectP3 k)`. -/
def dehomP3 (k : Fin 4) : MvPolynomial (Fin 4) R1 →+* Sec sU1xP3 (rectP3 k) :=
  MvPolynomial.eval₂Hom (fromR1P3 k).toRingHom (coordP3 k)

lemma dehomP3_X (k j : Fin 4) : dehomP3 k (MvPolynomial.X j) = coordP3 k j :=
  MvPolynomial.eval₂Hom_X' _ _ j

lemma dehomP3_X_self (k : Fin 4) : dehomP3 k (MvPolynomial.X k) = 1 := by
  rw [dehomP3_X, coordP3_self]

lemma dehomP3_C (k : Fin 4) (a : R1) : dehomP3 k (MvPolynomial.C a) = fromR1P3 k a :=
  MvPolynomial.eval₂Hom_C _ _ a

/-- Overlap transition for `coordP3` on any `W ≤ rectP3 k ⊓ rectP3 ℓ`. -/
lemma coordP3_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
    let Linv := secRes sU1xP3 hk (coordP3 k ℓ)
    L * Linv = 1 ∧
    (∀ j : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ j) = L * secRes sU1xP3 hk (coordP3 k j)) := by
  intro L Linv
  have hW_p3 : W ≤ prodDataU1xP3.π₂ ⁻¹ᵁ (p3Open k ⊓ p3Open ℓ) := by
    intro x hx
    have h1 : x ∈ prodDataU1xP3.π₂ ⁻¹ᵁ p3Open k := by rw [← rectP3_eq_preimage]; exact hk hx
    have h2 : x ∈ prodDataU1xP3.π₂ ⁻¹ᵁ p3Open ℓ := by rw [← rectP3_eq_preimage]; exact hℓ hx
    exact ⟨h1, h2⟩
  obtain ⟨hmul, hcoord⟩ := p3Chart_overlap k ℓ
  have hpull_k : ∀ a : P3ChartRing k,
      secRes sU1xP3 hk (fromP3 k a) =
        secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_left (p3ChartSecEquiv k a)) := fun a => by
    change secRes sU1xP3 hk (secPullback prodDataU1xP3.h₂
        (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)) (p3ChartSecEquiv k a)) =
      secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_left (p3ChartSecEquiv k a))
    rw [secRes_secPullback_apply, secPullback_secRes_apply]
  have hpull_ℓ : ∀ a : P3ChartRing ℓ,
      secRes sU1xP3 hℓ (fromP3 ℓ a) =
        secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_right (p3ChartSecEquiv ℓ a)) := fun a => by
    change secRes sU1xP3 hℓ (secPullback prodDataU1xP3.h₂
        (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open ℓ)) (p3ChartSecEquiv ℓ a)) =
      secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_right (p3ChartSecEquiv ℓ a))
    rw [secRes_secPullback_apply, secPullback_secRes_apply]
  refine ⟨?_, fun j => ?_⟩
  · dsimp only [L, Linv, coordP3]
    rw [hpull_ℓ, hpull_k, ← map_mul, hmul, map_one]
  · dsimp only [L, coordP3]
    rw [hpull_ℓ, hpull_ℓ, hpull_k, ← map_mul, hcoord j]

/-- Homogeneous polynomial chart transition on `U₁ ×_K ℙ³_K`:
`dehomP3 ℓ P = L ^ d * dehomP3 k P` where `L = secRes hℓ (coordP3 ℓ k)`. -/
lemma dehomP3_homog_trans (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ)
    {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    secRes sU1xP3 hℓ (dehomP3 ℓ P) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k)) ^ d * secRes sU1xP3 hk (dehomP3 k P) := by
  let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
  obtain ⟨_, hcoord⟩ := coordP3_overlap k ℓ hk hℓ
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin 4, m i = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  simp only [dehomP3, MvPolynomial.eval₂Hom_monomial, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, map_pow]
  have hcoeff : secRes sU1xP3 hℓ ((fromR1P3 ℓ).toRingHom (P.coeff m)) =
      secRes sU1xP3 hk ((fromR1P3 k).toRingHom (P.coeff m)) :=
    fromR1P3_eq_on_overlap k ℓ hk hℓ (P.coeff m)
  have hprod : (∏ i : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ i) ^ m i) =
      L ^ d * ∏ i : Fin 4, secRes sU1xP3 hk (coordP3 k i) ^ m i := by
    have hstep : (∏ i : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ i) ^ m i) =
        ∏ i : Fin 4, L ^ m i * secRes sU1xP3 hk (coordP3 k i) ^ m i :=
      Finset.prod_congr rfl fun i _ => by rw [hcoord i, mul_pow]
    rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hcoeff, hprod]; ring

/-! ### Projection `idPiU1 = id × π : U₁ ×_K T_K ⟶ U₁ ×_K ℙ³_K` -/

/-- `id × π : U₁ ×_K T_K ⟶ U₁ ×_K ℙ³_K`. -/
def idPiU1 : U1_x_TK ⟶ U1_x_P3 :=
  pullback.lift prodDataU1xTK.π₁ (prodDataU1xTK.π₂ ≫ piTK)
    (by rw [Category.assoc, piTK_comp_sP3, prodDataU1xTK.h₁, prodDataU1xTK.h₂])

lemma idPiU1_comp_π₁ : idPiU1 ≫ prodDataU1xP3.π₁ = prodDataU1xTK.π₁ :=
  pullback.lift_fst _ _ _

lemma idPiU1_comp_π₂ : idPiU1 ≫ prodDataU1xP3.π₂ = prodDataU1xTK.π₂ ≫ piTK :=
  pullback.lift_snd _ _ _

lemma idPiU1_comp_sU1xP3 : idPiU1 ≫ sU1xP3 = sU1xTK := by
  change idPiU1 ≫ (prodDataU1xP3.π₁ ≫ (curveU1.ι ≫ sC)) = sU1xTK
  rw [← Category.assoc, idPiU1_comp_π₁, prodDataU1xTK.h₁]

/-- `KProdHom` packaging `id × π : U₁ ×_K T_K ⟶ U₁ ×_K ℙ³_K`. -/
abbrev idPiU1ProdHom : KProdHom prodDataU1xTK prodDataU1xP3 where
  fX := 𝟙 curveU1.toScheme
  fY := piTK
  fP := idPiU1
  hX := Category.id_comp _
  hY := piTK_comp_sP3
  hP := idPiU1_comp_sU1xP3
  h₁ := by rw [idPiU1_comp_π₁, Category.comp_id]
  h₂ := idPiU1_comp_π₂

/-- Exact chart pullback ring map `P3ChartRing k →+* TKChartRing k`. -/
def ofBaseAwayP3 (k : Fin 4) : P3ChartRing k →+* TKChartRing k :=
  HomogeneousLocalization.map ofBaseGraded (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp only [map_pow]; rfl⟩)

lemma awayι_comp_piTK_P3 (k : Fin 4) :
    Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ piTK =
      Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k)) ≫
        Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one :=
  awayι_comp_piTK k

lemma piTK_preimage_p3Open (k : Fin 4) : piTK ⁻¹ᵁ p3Open k = tkOpen4 k := by
  apply Opens.ext; ext x
  change piTK x ∈ p3Open k ↔ x ∈ tkOpen4 k
  have hcov : x ∈ ⨆ j : Fin 4, tkOpen4 j := by rw [iSup_tkOpen4_eq_top]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hcov
  let ιj := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j))
    (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  have hrj : ιj.opensRange = tkOpen4 j :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  obtain ⟨y, rfl⟩ : ∃ y, ιj y = x := by
    have : x ∈ Set.range ιj := by rwa [← Scheme.Hom.coe_opensRange, hrj]
    exact this
  have hpi : piTK (ιj y) =
      Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad' j) Nat.zero_lt_one
        (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 j)) y) := by
    change (ιj ≫ piTK) y = _
    rw [awayι_comp_piTK_P3 j]; rfl
  rw [hpi]
  have hL : Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad' j) Nat.zero_lt_one
        (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 j)) y) ∈ p3Open k ↔
      Spec.map (CommRingCat.ofHom (ofBaseAwayP3 j)) y ∈
        Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad' j) Nat.zero_lt_one ⁻¹ᵁ p3Open k := Iff.rfl
  have hR : ιj y ∈ tkOpen4 k ↔ y ∈ ιj ⁻¹ᵁ tkOpen4 k := Iff.rfl
  rw [hL, hR]
  dsimp only [p3Open, tkOpen4, ιj]
  rw [Proj.awayι_preimage_basicOpen P3Grad (x_mem_P3Grad' j) Nat.zero_lt_one (x_mem_P3Grad' k) Nat.zero_lt_one,
    Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad j) Nat.zero_lt_one (ofBase_X_mem_TKGrad k) Nat.zero_lt_one]
  have helemP : HomogeneousLocalization.Away.isLocalizationElem (x_mem_P3Grad' j) (x_mem_P3Grad' k) =
      p3CoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, p3CoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  have helemT : HomogeneousLocalization.Away.isLocalizationElem
      (ofBase_X_mem_TKGrad j) (ofBase_X_mem_TKGrad k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  rw [helemP, helemT]
  have heq : ofBaseAwayP3 j (p3CoordAlg j k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [ofBaseAwayP3, p3CoordAlg, tkCoordAlg, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    congr 1
    exact Subtype.ext (by simp only [pow_one]; rfl)
  change p3CoordAlg j k ∉ (PrimeSpectrum.comap (ofBaseAwayP3 j) y).asIdeal ↔
    tkCoordAlg j k ∉ y.asIdeal
  change ofBaseAwayP3 j (p3CoordAlg j k) ∉ y.asIdeal ↔ tkCoordAlg j k ∉ y.asIdeal
  rw [heq]

lemma idPiU1_preimage_rectP3 (k : Fin 4) : idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k := by
  rw [rectP3_eq_preimage, rectOpen_eq_preimage, ← Scheme.Hom.comp_preimage, idPiU1_comp_π₂,
    Scheme.Hom.comp_preimage, piTK_preimage_p3Open]

lemma secPullback_piTK_p3Chart (k : Fin 4) (a : P3ChartRing k) :
    secPullback piTK_comp_sP3 (le_of_eq (piTK_preimage_p3Open k).symm) (p3ChartSecEquiv k a) =
      tkChartSecEquiv k (ofBaseAwayP3 k a) := by
  apply (tkChartSecEquiv k).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  let ιkT := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  let ιkP := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrT : ιkT.opensRange = tkOpen4 k := Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrP : ιkP.opensRange = p3Open k := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  have hleT : ⊤ ≤ ιkT ⁻¹ᵁ tkOpen4 k := by rw [← hrT]; exact ιkT.preimage_opensRange.ge
  have hleP : ⊤ ≤ ιkP ⁻¹ᵁ p3Open k := by rw [← hrP]; exact ιkP.preimage_opensRange.ge
  have hleComp : ⊤ ≤ (ιkT ≫ piTK) ⁻¹ᵁ p3Open k :=
    hleT.trans (ιkT.preimage_mono (le_of_eq (piTK_preimage_p3Open k).symm))
  change (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
    ((ιkT.appLE (tkOpen4 k) ⊤ hleT).hom
      ((piTK.appLE (p3Open k) (tkOpen4 k) (le_of_eq (piTK_preimage_p3Open k).symm)).hom
        (p3ChartSecEquiv k a))) = ofBaseAwayP3 k a
  rw [KunnethPullbackAux.appLE_appLE_apply ιkT piTK (p3Open k) (tkOpen4 k) ⊤
    (le_of_eq (piTK_preimage_p3Open k).symm) hleT (p3ChartSecEquiv k a)]
  have heq := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_piTK_P3 k) (p3Open k) ⊤ hleComp
  rw [congrArg (fun m => m.hom (p3ChartSecEquiv k a)) heq]
  have hsplit := (KunnethPullbackAux.appLE_appLE_apply
    (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k))) ιkP (p3Open k) ⊤ ⊤ hleP
    le_top (p3ChartSecEquiv k a)).symm
  rw [hsplit]
  have hcomp : (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k))).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom ≫
        CommRingCat.ofHom (ofBaseAwayP3 k) := by
    rw [specMap_appLE_top]
    exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (ofBaseAwayP3 k))
  have hstep := congrArg (fun m => m.hom ((ιkP.appLE (p3Open k) ⊤ hleP).hom (p3ChartSecEquiv k a))) hcomp
  have hinv : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom.hom
      ((ιkP.appLE (p3Open k) ⊤ hleP).hom (p3ChartSecEquiv k a)) = a :=
    (p3ChartSecEquiv k).symm_apply_apply a
  change ((Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k))).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom).hom _ = _
  rw [hstep]
  exact congrArg (ofBaseAwayP3 k) hinv

lemma secPullback_idPiU1_fromR1P3 (k : Fin 4) (a : R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (fromR1P3 k a) =
      fromR1 k a := by
  change secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)
      (secPullback prodDataU1xP3.h₁ (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
        (r1SecEquiv a)) =
    secPullback prodDataU1xTK.h₁ (prodRect_le_fst prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
      (r1SecEquiv a)
  rw [secPullback_comp_apply]
  exact congrArg (fun m => m.hom (r1SecEquiv a))
    (KunnethPullbackAux.appLE_eq_of_eq idPiU1_comp_π₁ ⊤ (rectOpen k) (fun _ _ => trivial))

lemma secPullback_idPiU1_coordP3 (k j : Fin 4) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (coordP3 k j) =
      coordRect k j := by
  change secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)
      (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
        (p3ChartSecEquiv k (p3CoordAlg k j))) =
    secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
      (tkChartSecEquiv k (tkCoordAlg k j))
  rw [secPullback_comp_apply]
  have hle : rectOpen k ≤ (idPiU1 ≫ prodDataU1xP3.π₂) ⁻¹ᵁ p3Open k :=
    (le_of_eq (idPiU1_preimage_rectP3 k).symm).trans
      (idPiU1.preimage_mono (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)))
  have h1 := congrArg (fun m => m.hom (p3ChartSecEquiv k (p3CoordAlg k j)))
    (KunnethPullbackAux.appLE_eq_of_eq idPiU1_comp_π₂ (p3Open k) (rectOpen k) hle)
  have h2 := secPullback_comp_apply (f := prodDataU1xTK.π₂) (g := piTK)
    prodDataU1xTK.h₂ piTK_comp_sP3
    (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
    (le_of_eq (piTK_preimage_p3Open k).symm) (p3ChartSecEquiv k (p3CoordAlg k j))
  change ((idPiU1 ≫ prodDataU1xP3.π₂).appLE (p3Open k) (rectOpen k) hle).hom
    (p3ChartSecEquiv k (p3CoordAlg k j)) = _
  rw [h1]
  have h3 : ((prodDataU1xTK.π₂ ≫ piTK).appLE (p3Open k) (rectOpen k) _).hom
        (p3ChartSecEquiv k (p3CoordAlg k j)) =
      secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
        (secPullback piTK_comp_sP3 (le_of_eq (piTK_preimage_p3Open k).symm)
          (p3ChartSecEquiv k (p3CoordAlg k j))) := h2.symm
  rw [h3, secPullback_piTK_p3Chart]
  congr 2
  apply HomogeneousLocalization.val_injective
  simp only [ofBaseAwayP3, p3CoordAlg, tkCoordAlg, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  congr 1
  exact Subtype.ext (by simp only [pow_one]; rfl)

lemma secPullback_idPiU1_dehomP3 (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (dehomP3 k P) =
      dehom k P := by
  have hhom : (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)).toRingHom.comp
      (dehomP3 k) = dehom k := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, dehomP3_C, dehom_C]; exact secPullback_idPiU1_fromR1P3 k a
    · intro j; simp only [RingHom.comp_apply, dehomP3_X, dehom_X]; exact secPullback_idPiU1_coordP3 k j
  exact RingHom.congr_fun hhom P

/-! ### Automorphism `idOmegaU1 = id × ω_T : U₁ ×_K T_K ⟶ U₁ ×_K T_K` -/

private lemma omegaGraded_ofBase (p : MvPolynomial (Fin 4) K) :
    omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) p) =
      CyclicGradRing.ofBase (H := FptSymbols.genericH) p := by
  apply CyclicGradRing.ext <;> simp [omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.ofBase]

/-- Chart automorphism `TKChartRing k →+* TKChartRing k` induced by `omegaGraded`. -/
def omegaAwayMap (k : Fin 4) : TKChartRing k →+* TKChartRing k :=
  HomogeneousLocalization.map omegaGraded (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by rw [map_pow, omegaGraded_ofBase]⟩)

private lemma omegaGraded_irrelevant_le :
    HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map omegaGraded := by
  classical
  intro y hy
  obtain ⟨x, rfl⟩ := omegaGraded_bijective.2 y
  refine Ideal.mem_map_of_mem omegaGraded.toRingHom ?_
  have hy0 : GradedRing.proj TKGrad 0 (omegaGraded x) = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff TKGrad (omegaGraded x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant TKGrad
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose TKGrad (omegaGraded x) 0 =
      ⟨omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH),
        omegaGraded.map_mem (DirectSum.decompose TKGrad x 0).2⟩ := by
    have hsum : omegaGraded x = ∑ d ∈ (DirectSum.decompose TKGrad x).support,
        omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose TKGrad x]
      exact map_sum omegaGraded _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => TKGrad i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose TKGrad (omegaGraded x) 0 =
        ∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad
            (omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv TKGrad) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]; rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose TKGrad x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same TKGrad
          (omegaGraded.map_mem (DirectSum.decompose TKGrad x 0).2))
      · intro d _ hd0
        exact Subtype.ext (DirectSum.decompose_of_mem_ne TKGrad
          (omegaGraded.map_mem (DirectSum.decompose TKGrad x d).2) hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0' : DirectSum.decompose TKGrad x 0 = 0 := DFinsupp.notMem_support_iff.mp h0
      have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 :=
        congrArg Subtype.val hx0'
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad
            (omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 :
          TKGrad 0).1 = omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad
            (omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 :
          TKGrad 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => Subtype.ext ?_
        exact DirectSum.decompose_of_mem_ne TKGrad
          (omegaGraded.map_mem (DirectSum.decompose TKGrad x d).2) (fun h => h0 (h ▸ hd))
      rw [hsum0]; rfl
  have h0eq : omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
    have hval : (DirectSum.decompose TKGrad (omegaGraded x) 0 : CyclicGradRing K FptSymbols.genericH) =
        omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) :=
      congrArg Subtype.val hdec
    rw [← hval]
    simpa [GradedRing.proj_apply] using hy0
  have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 :=
    omegaGraded_bijective.1 (h0eq.trans (map_zero omegaGraded).symm)
  simpa [GradedRing.proj_apply] using hx0

/-- `Proj.awayι ≫ omegaTK` formula on each standard chart `k : Fin 4`. -/
lemma awayι_comp_omegaTK (k : Fin 4) :
    Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ omegaTK =
      Spec.map (CommRingCat.ofHom (omegaAwayMap k)) ≫
        Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
          (ofBase_X_mem_TKGrad k) Nat.zero_lt_one := by
  have h1 := Proj.awayι_comp_map omegaGraded omegaGraded_irrelevant_le
    Nat.zero_lt_one (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k)
  have hfix : omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) =
      CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) := omegaGraded_ofBase _
  have hgen : ∀ (y : CyclicGradRing K FptSymbols.genericH) (hy : y ∈ TKGrad 1)
      (heq : omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) = y)
      (hsub : Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ≤
        (Submonoid.powers y).comap omegaGraded.toRingHom),
      Proj.awayι TKGrad y hy Nat.zero_lt_one ≫ Proj.map omegaGraded omegaGraded_irrelevant_le =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map omegaGraded hsub)) ≫
          Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
            (ofBase_X_mem_TKGrad k) Nat.zero_lt_one := by
    intro y hy heq hsub; subst heq; exact h1
  exact hgen _ (ofBase_X_mem_TKGrad k) hfix _

lemma omegaTK_comp_sTK_P3 : omegaTK ≫ sTK = sTK := by
  apply tkOpen4Cover.hom_ext
  intro (k : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ (omegaTK ≫ sTK) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ sTK
  rw [← Category.assoc, awayι_comp_omegaTK k, Category.assoc, sTK,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  have h0 : HomogeneousLocalization.fromZeroRingHom TKGrad
      (Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) (tkZeroEquiv c) =
      HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
  change (omegaAwayMap k (HomogeneousLocalization.fromZeroRingHom TKGrad _ (tkZeroEquiv c))).val =
    (HomogeneousLocalization.fromZeroRingHom TKGrad _ (tkZeroEquiv c)).val
  rw [h0, omegaAwayMap, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk]
  congr 1
  · exact omegaGraded_ofBase (MvPolynomial.C c)
  · exact Subtype.ext (map_one omegaGraded)

lemma omegaTK_preimage_tkOpen4 (k : Fin 4) : omegaTK ⁻¹ᵁ tkOpen4 k = tkOpen4 k := by
  apply Opens.ext; ext x
  change omegaTK x ∈ tkOpen4 k ↔ x ∈ tkOpen4 k
  have hcov : x ∈ ⨆ j : Fin 4, tkOpen4 j := by rw [iSup_tkOpen4_eq_top]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hcov
  let ιj := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j))
    (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  have hrj : ιj.opensRange = tkOpen4 j :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  obtain ⟨y, rfl⟩ : ∃ y, ιj y = x := by
    have : x ∈ Set.range ιj := by rwa [← Scheme.Hom.coe_opensRange, hrj]
    exact this
  have hom : omegaTK (ιj y) = ιj (Spec.map (CommRingCat.ofHom (omegaAwayMap j)) y) := by
    change (ιj ≫ omegaTK) y = _
    rw [awayι_comp_omegaTK j]; rfl
  rw [hom]
  have hL : ιj (Spec.map (CommRingCat.ofHom (omegaAwayMap j)) y) ∈ tkOpen4 k ↔
      Spec.map (CommRingCat.ofHom (omegaAwayMap j)) y ∈ ιj ⁻¹ᵁ tkOpen4 k := Iff.rfl
  have hR : ιj y ∈ tkOpen4 k ↔ y ∈ ιj ⁻¹ᵁ tkOpen4 k := Iff.rfl
  rw [hL, hR]
  dsimp only [tkOpen4, ιj]
  rw [Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one]
  have helemT : HomogeneousLocalization.Away.isLocalizationElem
      (ofBase_X_mem_TKGrad j) (ofBase_X_mem_TKGrad k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  rw [helemT]
  have hfix : omegaAwayMap j (tkCoordAlg j k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [omegaAwayMap, tkCoordAlg, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact omegaGraded_ofBase _
    · exact Subtype.ext (by
        change omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j) ^ 1) = _
        rw [map_pow, omegaGraded_ofBase])
  change tkCoordAlg j k ∉ (PrimeSpectrum.comap (omegaAwayMap j) y).asIdeal ↔
    tkCoordAlg j k ∉ y.asIdeal
  change omegaAwayMap j (tkCoordAlg j k) ∉ y.asIdeal ↔ tkCoordAlg j k ∉ y.asIdeal
  rw [hfix]

lemma secPullback_omegaTK_tkChart (k : Fin 4) (a : TKChartRing k) :
    secPullback omegaTK_comp_sTK_P3 (le_of_eq (omegaTK_preimage_tkOpen4 k).symm) (tkChartSecEquiv k a) =
      tkChartSecEquiv k (omegaAwayMap k a) := by
  apply (tkChartSecEquiv k).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrT : ιk.opensRange = tkOpen4 k := Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hleT : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrT]; exact ιk.preimage_opensRange.ge
  have hleComp : ⊤ ≤ (ιk ≫ omegaTK) ⁻¹ᵁ tkOpen4 k :=
    hleT.trans (ιk.preimage_mono (le_of_eq (omegaTK_preimage_tkOpen4 k).symm))
  let f := CommRingCat.ofHom (omegaAwayMap k)
  change (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
    ((ιk.appLE (tkOpen4 k) ⊤ hleT).hom
      ((omegaTK.appLE (tkOpen4 k) (tkOpen4 k) (le_of_eq (omegaTK_preimage_tkOpen4 k).symm)).hom
        (tkChartSecEquiv k a))) = f.hom a
  rw [KunnethPullbackAux.appLE_appLE_apply ιk omegaTK (tkOpen4 k) (tkOpen4 k) ⊤
    (le_of_eq (omegaTK_preimage_tkOpen4 k).symm) hleT (tkChartSecEquiv k a)]
  have heq := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_omegaTK k) (tkOpen4 k) ⊤ hleComp
  rw [congrArg (fun m => m.hom (tkChartSecEquiv k a)) heq]
  have hsplit := (KunnethPullbackAux.appLE_appLE_apply (Spec.map f) ιk (tkOpen4 k) ⊤ ⊤
    hleT le_top (tkChartSecEquiv k a)).symm
  rw [hsplit]
  have hcomp : (Spec.map f).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom ≫ f := by
    rw [specMap_appLE_top]
    exact Scheme.ΓSpecIso_naturality f
  have hstep := congrArg (fun m => m.hom ((ιk.appLE (tkOpen4 k) ⊤ hleT).hom (tkChartSecEquiv k a))) hcomp
  have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
      ((ιk.appLE (tkOpen4 k) ⊤ hleT).hom (tkChartSecEquiv k a)) = a :=
    (tkChartSecEquiv k).symm_apply_apply a
  change ((Spec.map f).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom).hom _ = _
  rw [hstep]
  exact congrArg f.hom hinv

/-- `id × ω_T : C ×_K T_K ⟶ C ×_K T_K`. -/
def prodIdOmegaCxTK : C_x_TK ⟶ C_x_TK :=
  pullback.lift (pullback.fst sC sTK) (pullback.snd sC sTK ≫ omegaTK)
    (by rw [Category.assoc, omegaTK_comp_sTK_P3, pullback.condition])

/-- `id × ω_T : U₁ ×_K T_K ⟶ U₁ ×_K T_K` restricted from `C ×_K T_K`. -/
def idOmegaU1 : U1_x_TK ⟶ U1_x_TK :=
  IsOpenImmersion.lift U1_x_TK_open.ι (U1_x_TK_open.ι ≫ prodIdOmegaCxTK) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change prodDataCxTK.π₁ (prodIdOmegaCxTK (U1_x_TK_open.ι x)) ∈ curveU1
    have h1 : prodDataCxTK.π₁ (prodIdOmegaCxTK (U1_x_TK_open.ι x)) =
        prodDataCxTK.π₁ (U1_x_TK_open.ι x) := by
      change (prodIdOmegaCxTK ≫ pullback.fst sC sTK) (U1_x_TK_open.ι x) = _
      rw [prodIdOmegaCxTK, pullback.lift_fst]; rfl
    rw [h1]
    have hx : U1_x_TK_open.ι x ∈ (U1_x_TK_open : Set C_x_TK) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
    exact hx)

lemma idOmegaU1_comp_ι : idOmegaU1 ≫ U1_x_TK_open.ι = U1_x_TK_open.ι ≫ prodIdOmegaCxTK :=
  IsOpenImmersion.lift_fac _ _ _

lemma idOmegaU1_comp_π₁ : idOmegaU1 ≫ prodDataU1xTK.π₁ = prodDataU1xTK.π₁ := by
  have hres : prodDataU1xTK.π₁ ≫ curveU1.ι = U1_x_TK_open.ι ≫ prodDataCxTK.π₁ :=
    KProdData.restrictLeft_π₁_ι prodDataCxTK curveU1
  have h1 : (idOmegaU1 ≫ prodDataU1xTK.π₁) ≫ curveU1.ι = prodDataU1xTK.π₁ ≫ curveU1.ι := by
    rw [Category.assoc, hres, ← Category.assoc, idOmegaU1_comp_ι, Category.assoc]
    change U1_x_TK_open.ι ≫ prodIdOmegaCxTK ≫ pullback.fst sC sTK = U1_x_TK_open.ι ≫ pullback.fst sC sTK
    rw [prodIdOmegaCxTK, pullback.lift_fst]
  exact (cancel_mono curveU1.ι).mp h1

lemma idOmegaU1_comp_π₂ : idOmegaU1 ≫ prodDataU1xTK.π₂ = prodDataU1xTK.π₂ ≫ omegaTK := by
  change idOmegaU1 ≫ U1_x_TK_open.ι ≫ pullback.snd sC sTK = _
  rw [← Category.assoc, idOmegaU1_comp_ι, Category.assoc, prodIdOmegaCxTK, pullback.lift_snd]
  rfl

lemma idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK := by
  rw [← prodDataU1xTK.h₁, ← Category.assoc, idOmegaU1_comp_π₁]

/-- `KProdHom` packaging `id × ω_T : U₁ ×_K T_K ⟶ U₁ ×_K T_K`. -/
abbrev idOmegaU1ProdHom : KProdHom prodDataU1xTK prodDataU1xTK where
  fX := 𝟙 curveU1.toScheme
  fY := omegaTK
  fP := idOmegaU1
  hX := Category.id_comp _
  hY := omegaTK_comp_sTK_P3
  hP := idOmegaU1_comp_sU1xTK
  h₁ := by rw [idOmegaU1_comp_π₁, Category.comp_id]
  h₂ := idOmegaU1_comp_π₂

lemma idOmegaU1_preimage_rectOpen (k : Fin 4) : idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k := by
  rw [rectOpen_eq_preimage, ← Scheme.Hom.comp_preimage, idOmegaU1_comp_π₂,
    Scheme.Hom.comp_preimage, omegaTK_preimage_tkOpen4]

lemma secPullback_idOmegaU1_fromR1 (k : Fin 4) (a : R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromR1 k a) =
      fromR1 k a := by
  have h1 := secPullback_comp_apply idOmegaU1_comp_sU1xTK prodDataU1xTK.h₁
    (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)
    (prodRect_le_fst prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)) (r1SecEquiv a)
  exact h1.trans (congrArg (fun m => m.hom (r1SecEquiv a))
    (KunnethPullbackAux.appLE_eq_of_eq idOmegaU1_comp_π₁ ⊤ (rectOpen k) (fun _ _ => trivial)))

lemma secPullback_idOmegaU1_fromTK (k : Fin 4) (a : TKChartRing k) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromTK k a) =
      fromTK k (omegaAwayMap k a) := by
  have hcomp := secPullback_comp_apply idOmegaU1_comp_sU1xTK prodDataU1xTK.h₂
    (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)
    (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)) (tkChartSecEquiv k a)
  have hle : rectOpen k ≤ (idOmegaU1 ≫ prodDataU1xTK.π₂) ⁻¹ᵁ tkOpen4 k :=
    (le_of_eq (idOmegaU1_preimage_rectOpen k).symm).trans
      (idOmegaU1.preimage_mono (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)))
  have h1 := congrArg (fun m => m.hom (tkChartSecEquiv k a))
    (KunnethPullbackAux.appLE_eq_of_eq idOmegaU1_comp_π₂ (tkOpen4 k) (rectOpen k) hle)
  have h2 := secPullback_comp_apply (f := prodDataU1xTK.π₂) (g := omegaTK)
    prodDataU1xTK.h₂ omegaTK_comp_sTK_P3
    (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
    (le_of_eq (omegaTK_preimage_tkOpen4 k).symm) (tkChartSecEquiv k a)
  refine hcomp.trans ?_
  change ((idOmegaU1 ≫ prodDataU1xTK.π₂).appLE (tkOpen4 k) (rectOpen k) hle).hom
    (tkChartSecEquiv k a) = _
  rw [h1]
  have h3 : ((prodDataU1xTK.π₂ ≫ omegaTK).appLE (tkOpen4 k) (rectOpen k) _).hom (tkChartSecEquiv k a) =
      secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
        (secPullback omegaTK_comp_sTK_P3 (le_of_eq (omegaTK_preimage_tkOpen4 k).symm)
          (tkChartSecEquiv k a)) := h2.symm
  exact h3.trans (by rw [secPullback_omegaTK_tkChart]; rfl)

lemma secPullback_idOmegaU1_coordRect (k j : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (coordRect k j) =
      coordRect k j := by
  dsimp only [coordRect]
  rw [secPullback_idOmegaU1_fromTK]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [tkCoordAlg, omegaAwayMap, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  congr 1
  · exact omegaGraded_ofBase _
  · exact Subtype.ext (by
      change omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) ^ 1) = _
      rw [map_pow, omegaGraded_ofBase])

lemma secPullback_idOmegaU1_uRect (k : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (uRect k) =
      zeta3K • uRect k := by
  dsimp only [uRect]
  rw [secPullback_idOmegaU1_fromTK]
  have hmul : omegaAwayMap k (tkUAlg k) = algebraMap K (TKChartRing k) zeta3K * tkUAlg k := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    have h0 : algebraMap K (TKChartRing k) zeta3K =
        HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv zeta3K, den := 1, den_mem := one_mem _ } := rfl
    rw [h0]
    simp only [tkUAlg, omegaAwayMap, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
    congr 1
    · apply CyclicGradRing.ext
      · simp [uTK, tkZeroEquiv, omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.uGen,
          CyclicGradRing.ofBase, CyclicGradRing.mul_p0]
      · simp [uTK, tkZeroEquiv, omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.uGen,
          CyclicGradRing.ofBase, CyclicGradRing.mul_p1, MvPolynomial.smul_eq_C_mul]
      · simp [uTK, tkZeroEquiv, omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.uGen,
          CyclicGradRing.ofBase, CyclicGradRing.mul_p2]
    · exact Subtype.ext (by
        change omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) ^ 2) =
          1 * (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) ^ 2)
        rw [one_mul, map_pow, omegaGraded_ofBase])
  rw [hmul, map_mul, AlgHom.commutes, ← Algebra.smul_def]

lemma secPullback_idOmegaU1_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (dehom k P) =
      dehom k P := by
  have hhom : (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)).toRingHom.comp
      (dehom k) = dehom k := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, dehom_C]; exact secPullback_idOmegaU1_fromR1 k a
    · intro j; simp only [RingHom.comp_apply, dehom_X]; exact secPullback_idOmegaU1_coordRect k j
  exact RingHom.congr_fun hhom P

lemma secPullback_idOmegaU1_z5Rect (k : Fin 4) (s : Fin 5) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (z5Rect k s) =
      (if s = 4 then zeta3K else 1) • z5Rect k s := by
  refine Fin.lastCases ?_ (fun j => ?_) s
  · have hl : z5Rect k (Fin.last 4) = uRect k := rfl
    rw [hl]
    simp only [show Fin.last 4 = (4 : Fin 5) from rfl, ↓reduceIte]
    exact secPullback_idOmegaU1_uRect k
  · have hc : z5Rect k j.castSucc = coordRect k j := z5Rect_castSucc k j
    rw [hc]
    have hne : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
    simp only [hne, ↓reduceIte, one_smul]
    exact secPullback_idOmegaU1_coordRect k j

lemma secPullback_idOmegaU1_v5Rect (k : Fin 4) (s : Fin 5) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (v5Rect k s) =
      (if s = 4 then zeta3K else 1) • v5Rect k s := by
  dsimp only [v5Rect]
  rw [map_mul, map_natCast, secPullback_idOmegaU1_z5Rect, mul_smul_comm]

/-- **`ω_T`-Eigenvalue of the Volume 3-Form `Ω_{T_K}`:**
`(id × ω_T)^* (omegaTK3Rect k) = ζ₃ • omegaTK3Rect k`! -/
theorem deRhamPullback_idOmegaU1_omegaTK3Rect (k : Fin 4) :
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) 3
        (omegaTK3Rect k) =
      zeta3K • omegaTK3Rect k := by
  let φ := secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)
  apply Subtype.ext
  change deRhamAlgMap φ (omegaTK3Rect k).1 = zeta3K • (omegaTK3Rect k).1
  rw [omegaTK3Rect_val, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deRhamAlgMap_smul, deRhamAlgMap_phiFormVal]
  have hc : φ (cRect k j) = cRect k j := secPullback_idOmegaU1_dehom k _
  rw [hc, ← smul_comm]
  congr 1
  have hv : ∀ s : Fin 5, φ (v5Rect k s) = (if s = 4 then zeta3K else 1) • v5Rect k s :=
    secPullback_idOmegaU1_v5Rect k
  have hD : ∀ s : Fin 5, kaehlerMap φ (KaehlerDifferential.D K _ (z5Rect k s)) =
      (if s = 4 then zeta3K else 1) • KaehlerDifferential.D K _ (z5Rect k s) := fun s => by
    rw [kaehlerMap_D, secPullback_idOmegaU1_z5Rect]
    exact LinearMap.map_smul (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k))).toLinearMap _ _
  have hι_smul : ∀ (c : K) (v : KaehlerDifferential K (Sec sU1xTK (rectOpen k))),
      ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) (c • v) =
        c • ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) v := fun c v =>
    LinearMap.map_smul_of_tower (ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k))) c v
  dsimp only [phiFormVal, sumTriplesVal]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hpqr
  · simp only [Function.comp_apply, hv, hD, hι_smul]
    rw [Finset.sum_smul, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases heps : eps5 ![m, j.castSucc, p, q, r] = 0
    · simp [heps]
    · have hne : Function.Injective ![m, j.castSucc, p, q, r] := by
        intro a b hab
        by_contra hne_ab
        exact heps (eps5_eq_zero_of_eq hne_ab hab)
      have hsurj : Function.Surjective ![m, j.castSucc, p, q, r] :=
        Finite.injective_iff_surjective.mp hne
      obtain ⟨idx, hidx⟩ := hsurj 4
      have h4_mem : m = 4 ∨ p = 4 ∨ q = 4 ∨ r = 4 := by
        fin_cases idx
        · exact Or.inl hidx
        · exact absurd hidx (Fin.castSucc_ne_last j)
        · exact Or.inr (Or.inl hidx)
        · exact Or.inr (Or.inr (Or.inl hidx))
        · exact Or.inr (Or.inr (Or.inr hidx))
      have hmp : m ≠ p := fun h => by
        have := hne (show (![m, j.castSucc, p, q, r] 0) = (![m, j.castSucc, p, q, r] 2) from h)
        exact absurd this (by decide)
      have hmq : m ≠ q := fun h => by
        have := hne (show (![m, j.castSucc, p, q, r] 0) = (![m, j.castSucc, p, q, r] 3) from h)
        exact absurd this (by decide)
      have hmr : m ≠ r := fun h => by
        have := hne (show (![m, j.castSucc, p, q, r] 0) = (![m, j.castSucc, p, q, r] 4) from h)
        exact absurd this (by decide)
      have hpq : p ≠ q := ne_of_lt hpqr.1
      have hpr : p ≠ r := ne_of_lt (hpqr.1.trans hpqr.2)
      have hqr : q ≠ r := ne_of_lt hpqr.2
      rcases h4_mem with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte, hmp.symm, hmq.symm, hmr.symm, one_smul, smul_mul_assoc, smul_assoc]
      · simp only [↓reduceIte, hmp, hpq.symm, hpr.symm, one_smul, smul_mul_assoc]
        rw [smul_comm]
      · simp only [↓reduceIte, hmq, hpq, hqr.symm, one_smul, mul_smul_comm, smul_mul_assoc]
        rw [smul_comm]
      · simp only [↓reduceIte, hmr, hpr, hqr, one_smul, mul_smul_comm]
        rw [smul_comm]
  · simp

end U1xP3Geometry

/-! ## Part 2: Euler 3-Forms on `ℙ³_K` and `U₁ ×_K ℙ³_K`, and Pullback Along `id × π` -/

section EulerFormsAndOmegaAverage

/-- Chart Euler 3-form `(-1)^k • d(x_{k₀}/x_k) ∧ d(x_{k₁}/x_k) ∧ d(x_{k₂}/x_k)` on `p3Open k ⊂ ℙ³_K`. -/
def omegaP3_P3 (k : Fin 4) : deRhamSec sP3 (p3Open k) 3 :=
  ((-1 : K) ^ k.1) •
    ⟨ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 0)))) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1)))) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2)))), by
      have h0 : ExteriorAlgebra.ι (Sec sP3 (p3Open k))
          (KaehlerDifferential.D K (Sec sP3 (p3Open k)) (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 0)))) ∈
          ⋀[Sec sP3 (p3Open k)]^1 (KaehlerDifferential K (Sec sP3 (p3Open k))) := by simp
      have h1 : ExteriorAlgebra.ι (Sec sP3 (p3Open k))
          (KaehlerDifferential.D K (Sec sP3 (p3Open k)) (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1)))) ∈
          ⋀[Sec sP3 (p3Open k)]^1 (KaehlerDifferential K (Sec sP3 (p3Open k))) := by simp
      have h2 : ExteriorAlgebra.ι (Sec sP3 (p3Open k))
          (KaehlerDifferential.D K (Sec sP3 (p3Open k)) (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2)))) ∈
          ⋀[Sec sP3 (p3Open k)]^1 (KaehlerDifferential K (Sec sP3 (p3Open k))) := by simp
      exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem h0 h1) h2⟩

/-- Pullback of `omegaP3_P3 k` to `rectP3 k ⊂ U₁ ×_K ℙ³_K`:
`(-1)^k • d(coordP3 k (k.succAbove 0)) ∧ d(coordP3 k (k.succAbove 1)) ∧ d(coordP3 k (k.succAbove 2))`. -/
def omegaP3Rect (k : Fin 4) : deRhamSec sU1xP3 (rectP3 k) 3 :=
  deRhamMap (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)))
    3 (omegaP3_P3 k)

lemma omegaP3Rect_val (k : Fin 4) :
    (omegaP3Rect k).1 =
      ((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 0))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 1))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 2)))) := by
  change deRhamAlgMap (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)))
      (((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 0)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2)))))) = _
  rw [map_smul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
    kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
  rfl

/-- Universal homogeneous 4-variable Euler 3-form `∑_i (-1)^i x_i dx_{i₀} ∧ dx_{i₁} ∧ dx_{i₂}`. -/
private def euler3Form {A : Type*} [CommRing A] [Algebra K A] (x : Fin 4 → A) :
    ExteriorAlgebra A (KaehlerDifferential K A) :=
  ∑ i : Fin 4, ((-1 : ℤ) ^ i.1) • (x i •
    (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 0))) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 1))) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 2)))))

private lemma euler3Form_of_eq_one {A : Type*} [CommRing A] [Algebra K A]
    (x : Fin 4 → A) (k : Fin 4) (hxk : x k = 1) :
    euler3Form x =
      ((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 2)))) := by
  dsimp only [euler3Form]
  rw [Finset.sum_eq_single k]
  · rw [hxk, one_smul]
    fin_cases k
    · simp
    · simp
    · norm_num
    · norm_num
  · intro i _ hik
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hik.symm
    fin_cases r
    · have hdk : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 0))) = 0 := by
        rw [show i.succAbove 0 = k from hr, hxk, Derivation.map_one_eq_zero, map_zero]
      simp [hdk]
    · have hdk : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 1))) = 0 := by
        rw [show i.succAbove 1 = k from hr, hxk, Derivation.map_one_eq_zero, map_zero]
      simp [hdk]
    · have hdk : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 2))) = 0 := by
        rw [show i.succAbove 2 = k from hr, hxk, Derivation.map_one_eq_zero, map_zero]
      simp [hdk]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma euler3Form_scale {A : Type*} [CommRing A] [Algebra K A]
    (x : Fin 4 → A) (L : A) :
    euler3Form (fun j => L * x j) = L ^ 4 • euler3Form x := by
  let e : Fin 4 → ExteriorAlgebra A (KaehlerDifferential K A) :=
    fun j => ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x j))
  let dL : ExteriorAlgebra A (KaehlerDifferential K A) :=
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A L)
  have hdL_sq : dL * dL = 0 := ExteriorAlgebra.ι_sq_zero _
  have hanti : ∀ (u v : KaehlerDifferential K A),
      ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v = -(ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A u) :=
    fun u v => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
  have hdy : ∀ j : Fin 4,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x j)) = L • e j + x j • dL := fun j => by
    rw [Derivation.leibniz, map_add, map_smul, map_smul]
  have hexp : ∀ a b c : Fin 4,
      (L • e a + x a • dL) * (L • e b + x b • dL) * (L • e c + x c • dL) =
        L ^ 3 • (e a * e b * e c) +
          L ^ 2 • (dL * (x a • (e b * e c) - x b • (e a * e c) + x c • (e a * e b))) := by
    intro a b c
    have hd_ba : e a * dL = -(dL * e a) := hanti _ _
    have hd_bb : e b * dL = -(dL * e b) := hanti _ _
    have hkill1 : dL * (e b * dL) = 0 := by rw [hd_bb, mul_neg, ← mul_assoc, hdL_sq, zero_mul, neg_zero]
    have h2 : e a * (dL * e c) = -(dL * (e a * e c)) := by rw [← mul_assoc, hd_ba, neg_mul, mul_assoc]
    have h3 : e a * (e b * dL) = dL * (e a * e b) := by
      rw [hd_bb, mul_neg, ← mul_assoc, hd_ba, neg_mul, neg_neg, mul_assoc]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hdL_sq, hkill1,
      mul_zero, smul_zero, add_zero]
    rw [h2, h3]
    simp only [sub_eq_add_neg, mul_add, smul_add, mul_neg, smul_neg, mul_smul_comm, smul_smul]
    have hL3 : L * (L * L) = L ^ 3 := by ring
    have hL2a : L * (L * x a) = L ^ 2 * x a := by ring
    have hL2b : L * (x b * L) = L ^ 2 * x b := by ring
    have hL2c : x c * (L * L) = L ^ 2 * x c := by ring
    rw [hL3, hL2a, hL2b, hL2c]
    abel
  dsimp only [euler3Form]
  have hstep : ∀ i : Fin 4,
      (-1 : ℤ) ^ i.1 • (L * x i) •
          (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x (i.succAbove 0))) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x (i.succAbove 1))) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x (i.succAbove 2)))) =
        (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 3 •
            (e (i.succAbove 0) * e (i.succAbove 1) * e (i.succAbove 2)) +
          (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 2 •
            (dL * (x (i.succAbove 0) • (e (i.succAbove 1) * e (i.succAbove 2)) -
              x (i.succAbove 1) • (e (i.succAbove 0) * e (i.succAbove 2)) +
              x (i.succAbove 2) • (e (i.succAbove 0) * e (i.succAbove 1)))) := fun i => by
    rw [hdy, hdy, hdy, hexp, smul_add, zsmul_add]
  rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib]
  have hmain : (∑ i : Fin 4, (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 3 •
        (e (i.succAbove 0) * e (i.succAbove 1) * e (i.succAbove 2))) =
      L ^ 4 • ∑ i : Fin 4, (-1 : ℤ) ^ i.1 • x i •
        (e (i.succAbove 0) * e (i.succAbove 1) * e (i.succAbove 2)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← smul_comm ((-1 : ℤ) ^ i.1) (L ^ 4), smul_smul]
    congr 2; ring
  have hrem : (∑ i : Fin 4, (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 2 •
        (dL * (x (i.succAbove 0) • (e (i.succAbove 1) * e (i.succAbove 2)) -
          x (i.succAbove 1) • (e (i.succAbove 0) * e (i.succAbove 2)) +
          x (i.succAbove 2) • (e (i.succAbove 0) * e (i.succAbove 1))))) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
      pow_zero, pow_one, show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      one_zsmul, neg_one_zsmul,
      show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
      show (0 : Fin 4).succAbove 2 = 3 by decide, show (1 : Fin 4).succAbove 0 = 0 by decide,
      show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide,
      show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide,
      show (2 : Fin 4).succAbove 2 = 3 by decide, show (3 : Fin 4).succAbove 0 = 0 by decide,
      show (3 : Fin 4).succAbove 1 = 1 by decide, show (3 : Fin 4).succAbove 2 = 2 by decide]
    simp only [mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_add, neg_sub]
    have hcomm : ∀ (a b : A), L * a * (L ^ 2 * b) = L * b * (L ^ 2 * a) := fun a b => by ring
    rw [hcomm (x 1) (x 0), hcomm (x 2) (x 0), hcomm (x 3) (x 0),
      hcomm (x 2) (x 1), hcomm (x 3) (x 1), hcomm (x 3) (x 2)]
    abel
  rw [hmain, hrem, add_zero]

/-- Pure-algebraic Euler 3-form chart change:
if `y_j = L * x_j` with `x_k = 1`, `y_ℓ = 1`, then
`(-1)^ℓ • dy_{ℓ₀} ∧ dy_{ℓ₁} ∧ dy_{ℓ₂} = L ^ 4 • ((-1)^k • dx_{k₀} ∧ dx_{k₁} ∧ dx_{k₂})`! -/
lemma euler3_chart_change {A : Type*} [CommRing A] [Algebra K A]
    (k ℓ : Fin 4) (x y : Fin 4 → A) (L : A)
    (hxk : x k = 1) (hyℓ : y ℓ = 1) (hxy : ∀ j : Fin 4, y j = L * x j) :
    ((-1 : K) ^ ℓ.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 2)))) =
      (L ^ 4) • (((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 2))))) := by
  have hy_eq : y = fun j => L * x j := funext hxy
  rw [← euler3Form_of_eq_one y ℓ hyℓ, ← euler3Form_of_eq_one x k hxk, hy_eq, euler3Form_scale]

lemma omegaP3_P3_chart_change (k ℓ : Fin 4) {W : P3_K.Opens}
    (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) :
    deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) •
        deRhamSecRes sP3 hk 3 (omegaP3_P3 k) := by
  obtain ⟨_, hcoord⟩ := p3Chart_overlap k ℓ
  have hW : W ≤ p3Open k ⊓ p3Open ℓ := le_inf hk hℓ
  have hres_k : ∀ a, secRes sP3 hk a = secRes sP3 hW (secRes sP3 inf_le_left a) := fun a =>
    (AlgHom.congr_fun (secRes_comp sP3 hW inf_le_left) a).symm
  have hres_ℓ : ∀ a, secRes sP3 hℓ a = secRes sP3 hW (secRes sP3 inf_le_right a) := fun a =>
    (AlgHom.congr_fun (secRes_comp sP3 hW inf_le_right) a).symm
  apply Subtype.ext
  change deRhamAlgMap (secRes sP3 hℓ) (omegaP3_P3 ℓ).1 =
    (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) • deRhamAlgMap (secRes sP3 hk) (omegaP3_P3 k).1
  have hv : ∀ i : Fin 4, (omegaP3_P3 i).1 =
      ((-1 : K) ^ i.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv i (p3CoordAlg i (i.succAbove 0)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv i (p3CoordAlg i (i.succAbove 1)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv i (p3CoordAlg i (i.succAbove 2))))) :=
    fun _ => rfl
  rw [hv ℓ, hv k]
  simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
  exact euler3_chart_change k ℓ
    (fun j => secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)))
    (fun j => secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)))
    (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)))
    (by rw [p3CoordAlg_self, map_one, map_one])
    (by rw [p3CoordAlg_self, map_one, map_one])
    (fun j => by rw [hres_ℓ, hres_ℓ, hres_k, ← map_mul, hcoord j])

lemma omegaP3Rect_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k) := by
  obtain ⟨_, hcoord⟩ := coordP3_overlap k ℓ hk hℓ
  apply Subtype.ext
  change deRhamAlgMap (secRes sU1xP3 hℓ) (omegaP3Rect ℓ).1 =
    (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamAlgMap (secRes sU1xP3 hk) (omegaP3Rect k).1
  rw [omegaP3Rect_val ℓ, omegaP3Rect_val k]
  simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
  exact euler3_chart_change k ℓ
    (fun j => secRes sU1xP3 hk (coordP3 k j))
    (fun j => secRes sU1xP3 hℓ (coordP3 ℓ j))
    (secRes sU1xP3 hℓ (coordP3 ℓ k))
    (by rw [coordP3_self, map_one])
    (by rw [coordP3_self, map_one])
    hcoord

/-- **Exact Pullback of `omegaP3Rect k` Along `id × π`:**
`idPiU1^* (omegaP3Rect k) = -((3 * (uRect k) ^ 2) • omegaTK3Rect k)`! -/
theorem deRhamPullback_idPiU1_omegaP3Rect (k : Fin 4) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) 3 (omegaP3Rect k) =
      -((3 * (uRect k) ^ 2) • omegaTK3Rect k) := by
  apply Subtype.ext
  change deRhamAlgMap (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm))
      (omegaP3Rect k).1 = -((3 * (uRect k) ^ 2) • (omegaTK3Rect k).1)
  rw [omegaP3Rect_val k, three_u_sq_smul_omegaTK3Rect k]
  simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D, secPullback_idPiU1_coordP3]
  have hz_cast : ∀ j : Fin 4, z5Rect k j.castSucc = coordRect k j := fun j =>
    z5Rect_castSucc k j
  have hck : coordRect k k = 1 := by dsimp only [coordRect]; rw [tkCoordAlg_self, map_one]
  have hDk : KaehlerDifferential.D K _ (z5Rect k k.castSucc) = 0 := by
    rw [hz_cast, hck, Derivation.map_one_eq_zero]
  have hvk : v5Rect k k.castSucc = 1 := by
    dsimp only [v5Rect]
    rw [hz_cast, hck, mul_one]
    have hw : wt5 k.castSucc = 1 := by fin_cases k <;> rfl
    rw [hw]; simp
  let e : Fin 5 → ExteriorAlgebra (Sec sU1xTK (rectOpen k)) (KaehlerDifferential K (Sec sU1xTK (rectOpen k))) :=
    fun s => ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (z5Rect k s))
  have hek : e k.castSucc = 0 := by dsimp only [e]; rw [hDk, map_zero]
  have hphi : phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) 4 =
      (-((-1 : K) ^ k.1)) •
        (e (k.succAbove 0).castSucc * e (k.succAbove 1).castSucc * e (k.succAbove 2).castSucc) := by
    dsimp only [phiFormVal, sumTriplesVal]
    have hterm : ∀ p q r : Fin 5,
        (if p < q ∧ q < r then
          (∑ m : Fin 5, v5Rect k m * (eps5 ![m, 4, p, q, r] : Sec sU1xTK (rectOpen k))) • (e p * e q * e r)
        else 0) =
        if p = (k.succAbove 0).castSucc ∧ q = (k.succAbove 1).castSucc ∧ r = (k.succAbove 2).castSucc then
          (-((-1 : K) ^ k.1)) • (e (k.succAbove 0).castSucc * e (k.succAbove 1).castSucc * e (k.succAbove 2).castSucc)
        else 0 := by
      intro p q r
      by_cases hmatch : p = (k.succAbove 0).castSucc ∧ q = (k.succAbove 1).castSucc ∧ r = (k.succAbove 2).castSucc
      · rcases hmatch with ⟨rfl, rfl, rfl⟩
        have hlt : (k.succAbove 0).castSucc < (k.succAbove 1).castSucc ∧
            (k.succAbove 1).castSucc < (k.succAbove 2).castSucc := by
          fin_cases k <;> decide
        simp only [hlt, and_self, ↓reduceIte]
        have hsum : (∑ m : Fin 5, v5Rect k m *
            (eps5 ![m, 4, (k.succAbove 0).castSucc, (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] :
              Sec sU1xTK (rectOpen k))) =
            algebraMap K _ (-((-1 : K) ^ k.1)) := by
          rw [Finset.sum_eq_single k.castSucc]
          · rw [hvk, one_mul]
            have heps : eps5 ![k.castSucc, 4, (k.succAbove 0).castSucc,
                (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] = -((-1 : ℤ) ^ k.1) := by
              fin_cases k <;> decide
            rw [heps]; fin_cases k <;> norm_num
          · intro m _ hm
            have heps0 : eps5 ![m, 4, (k.succAbove 0).castSucc,
                (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] = 0 := by
              fin_cases k <;> fin_cases m <;> first | exact absurd rfl hm | decide
            rw [heps0, Int.cast_zero, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [hsum, algebraMap_smul]
      · simp only [hmatch, ↓reduceIte]
        split_ifs with hlt
        · by_cases h4 : p = 4 ∨ q = 4 ∨ r = 4
          · suffices h0 : ∑ m : Fin 5, v5Rect k m * (eps5 ![m, 4, p, q, r] : Sec sU1xTK (rectOpen k)) = 0 by
              rw [h0, zero_smul]
            refine Finset.sum_eq_zero fun m _ => ?_
            have heps0 : eps5 ![m, 4, p, q, r] = 0 := by
              rcases h4 with rfl | rfl | rfl
              · exact eps5_eq_zero_of_eq (show (1 : Fin 5) ≠ 2 by decide) rfl
              · exact eps5_eq_zero_of_eq (show (1 : Fin 5) ≠ 3 by decide) rfl
              · exact eps5_eq_zero_of_eq (show (1 : Fin 5) ≠ 4 by decide) rfl
            rw [heps0, Int.cast_zero, mul_zero]
          · push Not at h4
            have hk_in : p = k.castSucc ∨ q = k.castSucc ∨ r = k.castSucc := by
              rcases h4 with ⟨hp4, hq4, hr4⟩
              fin_cases k <;> fin_cases p <;> fin_cases q <;> fin_cases r <;>
                first | exact absurd (by decide) hmatch | decide | simp_all
            rcases hk_in with rfl | rfl | rfl <;> simp [hek]
        · rfl
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => hterm p q r]
    rw [Finset.sum_eq_single (k.succAbove 0).castSucc]
    · rw [Finset.sum_eq_single (k.succAbove 1).castSucc]
      · rw [Finset.sum_eq_single (k.succAbove 2).castSucc]
        · simp only [and_self, ↓reduceIte]
        · intro r _ hr; simp [hr]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro q _ hq
        refine Finset.sum_eq_zero fun r _ => by simp [hq]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by simp [hp]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hphi, neg_smul, neg_neg]
  simp only [e, hz_cast]

/-- Top 4-form `dt ∧ c • Ω_{ℙ³}` on any open `W ≤ rectP3 k` in `U₁ ×_K ℙ³_K`. -/
def dtMulOmegaP3 (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c : Sec sU1xP3 W) :
    deRhamSec sU1xP3 W 4 :=
  ⟨ExteriorAlgebra.ι (Sec sU1xP3 W) (KaehlerDifferential.D K (Sec sU1xP3 W) (secRes sU1xP3 hW (tP3 k))) *
      (c • (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1), by
    have h1 : ExteriorAlgebra.ι (Sec sU1xP3 W)
        (KaehlerDifferential.D K (Sec sU1xP3 W) (secRes sU1xP3 hW (tP3 k))) ∈
        ⋀[Sec sU1xP3 W]^1 (KaehlerDifferential K (Sec sU1xP3 W)) := by simp
    have h3 : c • (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1 ∈
        ⋀[Sec sU1xP3 W]^3 (KaehlerDifferential K (Sec sU1xP3 W)) :=
      Submodule.smul_mem _ c (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).2
    exact SetLike.GradedMul.mul_mem h1 h3⟩

lemma dtMulOmegaP3_res (k : Fin 4) {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W)
    (c : Sec sU1xP3 W) :
    deRhamSecRes sU1xP3 hVW 4 (dtMulOmegaP3 k hW c) =
      dtMulOmegaP3 k (hVW.trans hW) (secRes sU1xP3 hVW c) := by
  apply Subtype.ext
  change deRhamAlgMap (secRes sU1xP3 hVW) (ExteriorAlgebra.ι _ _ * (c • _)) = _
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have h1 : secRes sU1xP3 hVW (secRes sU1xP3 hW (tP3 k)) = secRes sU1xP3 (hVW.trans hW) (tP3 k) :=
    AlgHom.congr_fun (secRes_comp sU1xP3 hVW hW) (tP3 k)
  have h2 : deRhamAlgMap (secRes sU1xP3 hVW) (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1 =
      (deRhamSecRes sU1xP3 (hVW.trans hW) 3 (omegaP3Rect k)).1 :=
    congrArg Subtype.val (LinearMap.congr_fun (deRhamSecRes_comp sU1xP3 hVW hW 3) (omegaP3Rect k))
  rw [h1, h2]; rfl

lemma dtMulOmegaP3_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 ℓ hℓ c =
      dtMulOmegaP3 k hk (c * secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xP3 hℓ (tP3 ℓ))) *
      (c • (deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ)).1) = _
  have ht : secRes sU1xP3 hℓ (tP3 ℓ) = secRes sU1xP3 hk (tP3 k) :=
    fromR1P3_eq_on_overlap k ℓ hk hℓ tParamR1
  have hom : (deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ)).1 =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • (deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k)).1 :=
    congrArg Subtype.val (omegaP3Rect_chart_change k ℓ hk hℓ)
  rw [ht, hom, smul_smul]; rfl

lemma dtMulOmegaP3_zero (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) :
    dtMulOmegaP3 k hW 0 = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((0 : Sec sU1xP3 W) • _) = 0
  rw [zero_smul, mul_zero]

lemma dtMulOmegaP3_add (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (c₁ c₂ : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (c₁ + c₂) = dtMulOmegaP3 k hW c₁ + dtMulOmegaP3 k hW c₂ := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((c₁ + c₂) • _) =
    ExteriorAlgebra.ι _ _ * (c₁ • _) + ExteriorAlgebra.ι _ _ * (c₂ • _)
  rw [add_smul, mul_add]

lemma dtMulOmegaP3_zsmul (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (n : ℤ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (n • c) = n • dtMulOmegaP3 k hW c := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((n • c) • _) = n • (ExteriorAlgebra.ι _ _ * (c • _))
  rw [smul_assoc, mul_smul_comm]

lemma dtMulOmegaP3_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_P3.Opens}
    (hW : W ≤ rectP3 k) (c : ι → Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaP3 k hW (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dtMulOmegaP3_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dtMulOmegaP3_add, ih]

/-- Every element of `P3ChartRing k` lies in the `K`-subalgebra generated by `{p3CoordAlg k j}`! -/
private lemma p3ChartRing_mem_adjoin (k : Fin 4) (x : P3ChartRing k) :
    x ∈ Algebra.adjoin K (Set.range (p3CoordAlg k)) := by
  obtain ⟨n, p, hp, rfl⟩ := x.mk_surjective P3Grad (x_mem_P3Grad' k)
  have hp_deg : p.IsHomogeneous n := by simpa [P3Grad] using hp
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : K) (hm : ∑ j : Fin 4, m j = n),
      HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n (MvPolynomial.monomial m c)
        (by
          have h1 : (MvPolynomial.monomial m c).IsHomogeneous n :=
            MvPolynomial.isHomogeneous_monomial _ (by
              change ∑ i ∈ m.support, m i = n
              rw [Finset.sum_subset (Finset.subset_univ m.support)
                (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
              exact hm)
          simpa [P3Grad, smul_eq_mul, mul_one] using h1) =
        kToP3ChartRing k c * ∏ j : Fin 4, (p3CoordAlg k j) ^ m j := by
    intro m c hm
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    have hval_prod : ∀ (s : Finset (Fin 4)),
        (∏ j ∈ s, (p3CoordAlg k j) ^ m j).val =
          Localization.mk (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin 4) K) ^ m j)
            (⟨(MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ (∑ j ∈ s, m j), ⟨∑ j ∈ s, m j, rfl⟩⟩ :
              Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin 4) K)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, pow_zero, HomogeneousLocalization.val_one]
        exact (Localization.mk_one).symm
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
          HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, ih]
        simp only [p3CoordAlg, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
          Localization.mk_pow, Localization.mk_mul]
        congr 1; apply Subtype.ext; simp [pow_one, pow_add]
    have h0 : kToP3ChartRing k c =
        HomogeneousLocalization.mk { deg := 0, num := p3ZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
    rw [h0, hval_prod Finset.univ]
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
    congr 1
    · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    · apply Subtype.ext; simp [hm, one_mul]
  have hval_sum : ∀ (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → P3ChartRing k),
      (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [HomogeneousLocalization.val_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
  have hp_eq : HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n p hp =
      ∑ m ∈ p.support, kToP3ChartRing k (p.coeff m) * ∏ j : Fin 4, (p3CoordAlg k j) ^ m j := by
    apply HomogeneousLocalization.val_injective
    rw [hval_sum]
    have hL : (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n p hp).val =
        ∑ m ∈ p.support,
          (Localization.mk (MvPolynomial.monomial m (p.coeff m))
            ⟨(MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n, ⟨n, rfl⟩⟩ :
            Localization (Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin 4) K))) := by
      let denom : Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin 4) K) :=
        ⟨(MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n, ⟨n, rfl⟩⟩
      have hmk : (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n p hp).val =
          Localization.mk p denom := rfl
      rw [hmk]
      conv_lhs => rw [p.as_sum]
      have hsum_mk : ∀ (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 4) K),
          Localization.mk (∑ m ∈ s, f m) denom = ∑ m ∈ s, Localization.mk (f m) denom := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [Localization.mk_zero]
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
      exact hsum_mk p.support _
    rw [hL]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_deg : ∑ j : Fin 4, m j = n := by
      have h1 := hp_deg (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
    exact congrArg HomogeneousLocalization.val (hmon m (p.coeff m) hm_deg)
  rw [hp_eq]
  refine Subalgebra.sum_mem _ fun m _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  exact Subalgebra.prod_mem _ fun j _ =>
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (show p3CoordAlg k j ∈ Set.range (p3CoordAlg k) from ⟨j, rfl⟩)) _

/-- `Ω¹(Sec sU1xP3 (rectP3 k))` is generated over `Sec sU1xP3 (rectP3 k)` by `dt` and `d(coordP3 k j)`. -/
private lemma kaehler_span_rectP3 (k : Fin 4) (a : Sec sU1xP3 (rectP3 k)) :
    KaehlerDifferential.D K (Sec sU1xP3 (rectP3 k)) a ∈
      Submodule.span (Sec sU1xP3 (rectP3 k))
        ({KaehlerDifferential.D K _ (tP3 k)} ∪
          Set.range (fun j : Fin 4 => KaehlerDifferential.D K _ (coordP3 k j))) := by
  let A := Sec sU1xP3 (rectP3 k)
  let M := Submodule.span A
      ({KaehlerDifferential.D K A (tP3 k)} ∪
        Set.range (fun j : Fin 4 => KaehlerDifferential.D K A (coordP3 k j)))
  let subA : Subalgebra K A :=
    { carrier := {x : A | KaehlerDifferential.D K A x ∈ M}
      mul_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x * y) ∈ M
        rw [Derivation.leibniz]
        exact M.add_mem (M.smul_mem x hy) (M.smul_mem y hx)
      one_mem' := by change KaehlerDifferential.D K A 1 ∈ M; rw [Derivation.map_one_eq_zero]; exact M.zero_mem
      add_mem' := fun {x y} hx hy => by change KaehlerDifferential.D K A (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change KaehlerDifferential.D K A 0 ∈ M; rw [map_zero]; exact M.zero_mem
      algebraMap_mem' := fun c => by
        change KaehlerDifferential.D K A (algebraMap K A c) ∈ M
        rw [Derivation.map_algebraMap]; exact M.zero_mem }
  change a ∈ subA
  have hR1 : ∀ r : R1, fromR1P3 k r ∈ subA := fun r => by
    change KaehlerDifferential.D K A (fromR1P3 k r) ∈ M
    rw [← kaehlerMap_D, kaehler_D_R1, kaehlerMap_smul, kaehlerMap_D]
    exact M.smul_mem _ (Submodule.subset_span (Or.inl rfl))
  have hP3 : ∀ b : P3ChartRing k, fromP3 k b ∈ subA := by
    intro b
    have hb := p3ChartRing_mem_adjoin k b
    refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact subA.algebraMap_mem c)
      (fun x y _ _ hx hy => by rw [map_add]; exact subA.add_mem hx hy)
      (fun x y _ _ hx hy => by rw [map_mul]; exact subA.mul_mem hx hy) hb
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hbij := prodDataU1xP3.rect_bij (curveU1Cover1.isAffine 0) (isAffineOpen_p3Open k)
  obtain ⟨t, ht⟩ := hbij.2 a
  rw [← ht]; clear ht
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    have htmul : Algebra.TensorProduct.lift
        (secPullback prodDataU1xP3.h₁ (prodRect_le_fst _ _ ⊤ (p3Open k)))
        (secPullback prodDataU1xP3.h₂ (prodRect_le_snd _ _ ⊤ (p3Open k)))
        (fun _ _ => Commute.all _ _) (u ⊗ₜ[K] v) =
        fromR1P3 k (r1SecEquiv.symm u) * fromP3 k ((p3ChartSecEquiv k).symm v) := by
      rw [Algebra.TensorProduct.lift_tmul]
      change secPullback prodDataU1xP3.h₁ (prodRect_le_fst _ _ ⊤ (p3Open k)) u *
          secPullback prodDataU1xP3.h₂ (prodRect_le_snd _ _ ⊤ (p3Open k)) v =
        secPullback prodDataU1xP3.h₁ (prodRect_le_fst _ _ ⊤ (p3Open k)) (r1SecEquiv (r1SecEquiv.symm u)) *
          secPullback prodDataU1xP3.h₂ (prodRect_le_snd _ _ ⊤ (p3Open k)) (p3ChartSecEquiv k ((p3ChartSecEquiv k).symm v))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [htmul]
    exact subA.mul_mem (hR1 _) (hP3 _)
  | add t₁ t₂ h1 h2 =>
    rw [map_add]; exact subA.add_mem h1 h2

/-- Vertical exterior derivative of `dt ∧ c • Ω_{ℙ³}` vanishes on ANY basic localization
`W ≤ rectP3 k` (`Ω⁵(U₁ × D_+(x_k)) = 0` on 4 coordinates `t, y₀, y₁, y₂`!)! -/
theorem totDiff_dtMulOmegaP3_of_isLocalization (k : Fin 4) {W : U1_x_P3.Opens}
    (hW : W ≤ rectP3 k) (g : Sec sU1xP3 (rectP3 k))
    (hloc : letI : Algebra (Sec sU1xP3 (rectP3 k)) (Sec sU1xP3 W) :=
      (secRes sU1xP3 hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 W))
    (c : Sec sU1xP3 W) :
    deRhamTotalDiff K (Sec sU1xP3 W) (dtMulOmegaP3 k hW c).1 = 0 := by
  let A := Sec sU1xP3 W
  let res := secRes sU1xP3 hW
  let dt : ExteriorAlgebra A (KaehlerDifferential K A) :=
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (res (tP3 k)))
  let dy : Fin 4 → ExteriorAlgebra A (KaehlerDifferential K A) :=
    fun j => ExteriorAlgebra.ι A (KaehlerDifferential.D K A (res (coordP3 k j)))
  have hdy_k : dy k = 0 := by
    dsimp only [dy]; rw [coordP3_self, map_one, Derivation.map_one_eq_zero, map_zero]
  have hω_eq : (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1 =
      ((-1 : K) ^ k.1) • (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) := by
    change deRhamAlgMap res (omegaP3Rect k).1 = _
    rw [omegaP3Rect_val k]
    simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
    rfl
  have hdt_sq : dt * dt = 0 := ExteriorAlgebra.ι_sq_zero _
  have hdy_sq : ∀ j : Fin 4, dy j * dy j = 0 := fun j => ExteriorAlgebra.ι_sq_zero _
  have hanti : ∀ x y : KaehlerDifferential K A,
      ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
    fun x y => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  have hkill_dt : dt * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    rw [← mul_assoc, hdt_sq, zero_mul]
  have hkill_dy : ∀ j : Fin 4,
      dy j * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk; rw [hdy_k, zero_mul]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk
      subst hr
      fin_cases r
      · change dy (k.succAbove 0) * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
        rw [← mul_assoc, hanti _ _, neg_mul, mul_assoc, ← mul_assoc (dy _), ← mul_assoc (dy _),
          hdy_sq, zero_mul, zero_mul, mul_zero, neg_zero]
      · change dy (k.succAbove 1) * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
        rw [← mul_assoc, hanti _ _, neg_mul, mul_assoc, ← mul_assoc (dy _), ← mul_assoc (dy _),
          hanti (KaehlerDifferential.D K A (res (coordP3 k (k.succAbove 1)))) _, neg_mul,
          mul_assoc (dy (k.succAbove 0)), hdy_sq, mul_zero, neg_zero, zero_mul, mul_zero, neg_zero]
      · change dy (k.succAbove 2) * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
        rw [← mul_assoc, hanti _ _, neg_mul, mul_assoc, ← mul_assoc (dy _), ← mul_assoc (dy _),
          hanti (KaehlerDifferential.D K A (res (coordP3 k (k.succAbove 2)))) _, neg_mul,
          mul_assoc (dy (k.succAbove 0)), hanti (KaehlerDifferential.D K A (res (coordP3 k (k.succAbove 2)))) _,
          mul_neg, neg_neg, mul_assoc (dy (k.succAbove 0)), mul_assoc (dy (k.succAbove 1)),
          hdy_sq, mul_zero, mul_zero, mul_zero, neg_zero]
  have hD_kill : ∀ a : A,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) *
        (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    let Z : Submodule A (KaehlerDifferential K A) :=
      { carrier := {ω | ExteriorAlgebra.ι A ω *
          (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          change ExteriorAlgebra.ι A (x + y) * _ = 0
          rw [map_add, add_mul, hx, hy, add_zero]
        smul_mem' := fun r {x} hx => by
          change ExteriorAlgebra.ι A (r • x) * _ = 0
          rw [map_smul, smul_mul_assoc, hx, smul_zero] }
    have hres_mem : ∀ x : Sec sU1xP3 (rectP3 k), KaehlerDifferential.D K A (res x) ∈ Z := by
      intro x
      have hx := kaehler_span_rectP3 k x
      have hmap : KaehlerDifferential.D K A (res x) = kaehlerMap res (KaehlerDifferential.D K _ x) :=
        (kaehlerMap_D res x).symm
      rw [hmap]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ (rfl | ⟨j, rfl⟩)
        · rw [kaehlerMap_D]; exact hkill_dt
        · rw [kaehlerMap_D]; exact hkill_dy j
      · rw [map_zero]; exact Z.zero_mem
      · intro u v _ _ hu hv; rw [map_add]; exact Z.add_mem hu hv
      · intro r u _ hu; rw [kaehlerMap_smul]; exact Z.smul_mem (res r) hu
    intro a
    let _ : Algebra (Sec sU1xP3 (rectP3 k)) A := res.toRingHom.toAlgebra
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (M := Submonoid.powers g) (S := A) a
    have ha_eq : res s.1 * a = res x := by
      have h1 : a * res s.1 = res x := hxs
      rw [mul_comm, h1]
    have hDa := congrArg (KaehlerDifferential.D K A) ha_eq
    rw [Derivation.leibniz] at hDa
    have hs_unit : IsUnit (res s.1) := IsLocalization.map_units (S := A) s
    have hD_prod : res s.1 • KaehlerDifferential.D K A a ∈ Z := by
      have hsub : res s.1 • KaehlerDifferential.D K A a =
          KaehlerDifferential.D K A (res x) - a • KaehlerDifferential.D K A (res s.1) := by
        rw [← hDa]; abel
      rw [hsub]
      exact Z.sub_mem (hres_mem x) (Z.smul_mem a (hres_mem s.1))
    have hfinal := Z.smul_mem hs_unit.unit⁻¹.1 hD_prod
    rwa [smul_smul, hs_unit.val_inv_mul, one_smul] at hfinal
  have hrew : dt * (c • (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) =
      c • (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) :=
    mul_smul_comm c dt _
  have hd_dt : deRhamTotalDiff K A dt = 0 := deRhamTotalDiff_ι_D K A (res (tP3 k))
  have hd_dy : ∀ j : Fin 4, deRhamTotalDiff K A (dy j) = 0 := fun j =>
    deRhamTotalDiff_ι_D K A (res (coordP3 k j))
  have hd_prod : deRhamTotalDiff K A (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    rw [deRhamTotalDiff_mul, hd_dt, zero_mul, zero_add, deRhamTotalDiff_mul, deRhamTotalDiff_mul,
      hd_dy, hd_dy, hd_dy]
    simp
  suffices hinner : deRhamTotalDiff K A
      (c • (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)))) = 0 by
    change deRhamTotalDiff K A (dt * (c • (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1)) = 0
    rw [hω_eq, smul_comm c ((-1 : K) ^ k.1), mul_smul_comm, map_smul, hrew, hinner, smul_zero]
  rw [deRhamTotalDiff_smul, hd_prod, smul_zero, add_zero]
  exact hD_kill c

end EulerFormsAndOmegaAverage

/-! ## Part 3: 32-Open Matrix Euler Cocycle on `U₁ ×_K ℙ³_K` and `ω_T`-Average Binding -/

section MatrixEulerCocycleU1xP3

/-- Permutation indicator determinant `det (δ_{α(r), c})` over any commutative ring `R`. -/
def permDetR (R : Type*) [CommRing R] (α : Fin 4 → Fin 4) : R :=
  Matrix.det (Matrix.of fun r c : Fin 4 => if α r = c then (1 : R) else 0)

lemma permDetR_id (R : Type*) [CommRing R] : permDetR R id = 1 := by
  rw [permDetR]
  have h1 : Matrix.of (fun r c : Fin 4 => if (id : Fin 4 → Fin 4) r = c then (1 : R) else 0) =
      (1 : Matrix (Fin 4) (Fin 4) R) := by
    ext r c; simp [Matrix.one_apply]
  rw [h1, Matrix.det_one]

lemma permDetR_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α := by
  rw [permDetR, permDetR, RingHom.map_det]
  congr 1; ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma permDetR_map_algHom {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α :=
  permDetR_map φ.toRingHom α

lemma permDetR_eq_zero_of_not_injective {R : Type*} [CommRing R] {α : Fin 4 → Fin 4}
    (hα : ¬ Function.Injective α) : permDetR R α = 0 := by
  unfold Function.Injective at hα
  push Not at hα
  obtain ⟨r₁, r₂, heq, hne⟩ := hα
  exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [heq])

lemma permDetR_of_perm {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4)) :
    permDetR R σ = (Equiv.Perm.sign σ : R) := by
  rw [permDetR, ← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    have hex : ∃ r : Fin 4, σ r ≠ τ r := by
      by_contra hall; push Not at hall; exact hτ (Equiv.ext fun r => (hall r).symm)
    obtain ⟨r, hr⟩ := hex
    have hprod : ∏ i : Fin 4, (if σ i = τ i then (1 : R) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    change (Equiv.Perm.sign τ : R) * (∏ i : Fin 4, (if σ i = τ i then (1 : R) else 0)) = 0
    rw [hprod, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ σ)).elim

lemma det_submatrix_row_eq_permDetR_mul_det {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (α : Fin 4 → Fin 4) :
    Matrix.det (Matrix.of fun r c : Fin 4 => M (α r) c) = permDetR R α * M.det := by
  let P : Matrix (Fin 4) (Fin 4) R := Matrix.of fun r k => if α r = k then (1 : R) else 0
  have hmul : Matrix.of (fun r c : Fin 4 => M (α r) c) = P * M := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, P, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmul, Matrix.det_mul]; rfl

private lemma alt4_perm_P3 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) (τ : Equiv.Perm (Fin 4)) :
    let v := ![i, j, k, l] ∘ τ
    alt4 F (v 0) (v 1) (v 2) (v 3) = (Equiv.Perm.sign τ : ℤ) • alt4 F i j k l := by
  intro v
  unfold alt4
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have hv : ![v 0, v 1, v 2, v 3] ∘ σ = ![i, j, k, l] ∘ (τ * σ) := by
    funext a
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    generalize σ a = b
    fin_cases b <;> rfl
  change (if (![v 0, v 1, v 2, v 3] ∘ σ) 0 < (![v 0, v 1, v 2, v 3] ∘ σ) 1 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 1 < (![v 0, v 1, v 2, v 3] ∘ σ) 2 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 2 < (![v 0, v 1, v 2, v 3] ∘ σ) 3 then
      (Equiv.Perm.sign σ : ℤ) • F ((![v 0, v 1, v 2, v 3] ∘ σ) 0) ((![v 0, v 1, v 2, v 3] ∘ σ) 1)
        ((![v 0, v 1, v 2, v 3] ∘ σ) 2) ((![v 0, v 1, v 2, v 3] ∘ σ) 3)
      else 0) =
    (Equiv.Perm.sign τ : ℤ) •
      (if (![i, j, k, l] ∘ (τ * σ)) 0 < (![i, j, k, l] ∘ (τ * σ)) 1 ∧
        (![i, j, k, l] ∘ (τ * σ)) 1 < (![i, j, k, l] ∘ (τ * σ)) 2 ∧
        (![i, j, k, l] ∘ (τ * σ)) 2 < (![i, j, k, l] ∘ (τ * σ)) 3 then
      (Equiv.Perm.sign (τ * σ) : ℤ) • F ((![i, j, k, l] ∘ (τ * σ)) 0) ((![i, j, k, l] ∘ (τ * σ)) 1)
        ((![i, j, k, l] ∘ (τ * σ)) 2) ((![i, j, k, l] ∘ (τ * σ)) 3)
      else 0)
  rw [hv]
  split_ifs
  · rw [map_mul, Units.val_mul, ← mul_zsmul]
    have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [← mul_assoc, hsq, one_mul]
  · rw [smul_zero]

lemma bridge6_art_eq_zero_of_not_injective {A : Type*} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : ¬ Function.Injective j) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0 := by
  unfold Function.Injective at hj
  push Not at hj
  obtain ⟨r₁, r₂, heq, hne⟩ := hj
  apply alt4_eq_zero_of_eq
  have h1 : artIdx (j r₁) = artIdx (j r₂) := congrArg artIdx heq
  fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl hne | simp_all

lemma bridge6_art_of_injective {A : Type*} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : Function.Injective j)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR A j * (f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
  have hσ_eq : ∀ r : Fin 4, σ r = j r := fun _ => rfl
  have hperm := alt4_perm_P3 (bridge6Ord f q5 wu) (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) σ
  have hv : ∀ r : Fin 4, (![artIdx 0, artIdx 1, artIdx 2, artIdx 3] ∘ σ) r = artIdx (j r) := fun r => by
    change ![artIdx 0, artIdx 1, artIdx 2, artIdx 3] (j r) = artIdx (j r)
    generalize j r = b; fin_cases b <;> rfl
  simp only [hv] at hperm
  change alt4 (bridge6Ord f q5 wu) (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = _
  rw [hperm]
  have h0123 : alt4 (bridge6Ord f q5 wu) (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) =
      f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1 :=
    bridge6_0154 f q5 wu u0 u1 u4 u5
  rw [h0123]
  have hpdet : permDetR A j = (Equiv.Perm.sign σ : A) := by
    have hjeq : j = (σ : Fin 4 → Fin 4) := funext fun r => (hσ_eq r).symm
    rw [hjeq, permDetR_of_perm]
  rw [hpdet, zsmul_eq_mul]

/-- 5×5 Laplace-expansion vanishing identity: if column 0 is a linear combination of columns `1..4`,
then `∑_{m : Fin 5} (-1)^m * g m * det (Q ∘ m.succAbove) = 0`! -/
lemma laplace_col0_comb_eq_zero {R : Type*} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R)
    (hcomb : ∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) :
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0 := by
  let M : Matrix (Fin 5) (Fin 5) R :=
    Matrix.of fun r j => Fin.cases (g r) (fun k => Q r k) j
  have hlap : M.det = ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) := by
    rw [Matrix.det_succ_column_zero M]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsub : M.submatrix m.succAbove Fin.succ = Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k := by
      ext r k; rfl
    rw [hsub]
    simp only [M, Matrix.of_apply, Fin.cases_zero, mul_assoc]
  rw [← hlap]
  let col : Fin 4 → Fin 5 → R := fun k r => M r k.succ
  have hcol0 : M = M.updateCol 0 (∑ k : Fin 4, c k • col k) := by
    ext r j
    refine Fin.cases ?_ ?_ j
    · simp only [Matrix.updateCol_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, M,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hcomb r]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    · intro k; simp
  rw [hcol0]
  have hdet_sum : ∀ s : Finset (Fin 4),
      (M.updateCol 0 (∑ k ∈ s, c k • col k)).det =
        ∑ k ∈ s, c k * (M.updateCol 0 (col k)).det := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_column_eq_zero 0 (fun r => by simp)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateCol_add,
        Matrix.det_updateCol_smul, ih]
  rw [hdet_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hzero : (M.updateCol 0 (col k)).det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero k).symm (fun r => by simp [col])
  rw [hzero, mul_zero]

private lemma cechDiff_eq_zero_of_apply_eq_zero_P3 {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {m : ℕ} {V : Fin m → X.Opens} {p q : ℕ} {c : cechObj sX V p q}
    (hc : ∀ α, c α = 0) (α : Fin (q + 2) → Fin m) :
    cechDiff sX V p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
    deRhamSecRes sX (opensInter_le_face V α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc, map_zero, smul_zero]

lemma p3Open_inf_eq_basicOpen (k ℓ : Fin 4) :
    p3Open ℓ ⊓ p3Open k =
      P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) := by
  let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrk : ιk.opensRange = p3Open k := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  have hle : ⊤ ≤ ιk ⁻¹ᵁ p3Open k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
  have helem : HomogeneousLocalization.Away.isLocalizationElem
      (x_mem_P3Grad' k) (x_mem_P3Grad' ℓ) = p3CoordAlg k ℓ := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, p3CoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  have hpre_LHS : ιk ⁻¹ᵁ (p3Open ℓ ⊓ p3Open k) = PrimeSpectrum.basicOpen (p3CoordAlg k ℓ) := by
    rw [Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
    exact Proj.awayι_preimage_basicOpen P3Grad (x_mem_P3Grad' k) Nat.zero_lt_one
      (x_mem_P3Grad' ℓ) Nat.zero_lt_one
  have hpre_RHS : ιk ⁻¹ᵁ P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) =
      PrimeSpectrum.basicOpen (p3CoordAlg k ℓ) := by
    rw [Scheme.preimage_basicOpen]
    have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (P3ChartRing k)))
      ((ιk.app (p3Open k)).hom (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))))
      (homOfLE hle).op
    rw [top_inf_eq] at hres_top
    rw [← hres_top]
    change (Spec (CommRingCat.of (P3ChartRing k))).basicOpen
      ((ιk.appLE (p3Open k) ⊤ hle).hom (p3ChartSecEquiv k (p3CoordAlg k ℓ))) = _
    rw [basicOpen_eq_of_affine']
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom
        ((ιk.appLE (p3Open k) ⊤ hle).hom (p3ChartSecEquiv k (p3CoordAlg k ℓ))) =
        p3CoordAlg k ℓ :=
      (p3ChartSecEquiv k).symm_apply_apply (p3CoordAlg k ℓ)
    rw [hinv]
  have hpre_eq : ιk ⁻¹ᵁ (p3Open ℓ ⊓ p3Open k) =
      ιk ⁻¹ᵁ P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) :=
    hpre_LHS.trans hpre_RHS.symm
  apply Opens.ext; ext p; constructor
  · intro hp
    obtain ⟨q, hqp⟩ := hrk.symm ▸ hp.2
    have hq : q ∈ ιk ⁻¹ᵁ (p3Open ℓ ⊓ p3Open k) := by
      rw [Scheme.Hom.mem_preimage, hqp]; exact hp
    rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
    exact hq
  · intro hp
    obtain ⟨q, hqp⟩ := hrk.symm ▸ P3_K.basicOpen_le _ hp
    have hq : q ∈ ιk ⁻¹ᵁ P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) := by
      rw [Scheme.Hom.mem_preimage, hqp]; exact hp
    rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
    exact hq

/-- Homogeneous Artinian system of parameters over `R₁` with explicit transformation matrix `A`
satisfying `X_i ^ N = ∑_j A_{ij} f_j`. -/
structure ArtSysR1 where
  f : Fin 4 → MvPolynomial (Fin 4) R1
  d : Fin 4 → ℕ
  hf : ∀ j, (f j).IsHomogeneous (d j)
  N : ℕ
  hN : 1 ≤ N
  hdN : ∀ j, d j ≤ N
  A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R1)
  hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j)
  hA : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) R1) ^ N = ∑ j : Fin 4, A i j * f j
  hsum_ge : 4 ≤ ∑ j : Fin 4, d j

namespace ArtSysR1

/-- Combined 8-tuple `g8 = (X₀^N, …, X₃^N, f₀, …, f₃)`. -/
def g8 (S : ArtSysR1) (a : Fin 8) : MvPolynomial (Fin 4) R1 :=
  if h : a.1 < 4 then (MvPolynomial.X ⟨a.1, h⟩) ^ S.N
  else S.f ⟨a.1 - 4, by omega⟩

/-- Degrees of `g8`: `N` for `a < 4`, `d (a - 4)` for `a ≥ 4`. -/
def d8 (S : ArtSysR1) (a : Fin 8) : ℕ :=
  if h : a.1 < 4 then S.N else S.d ⟨a.1 - 4, by omega⟩

/-- 8×4 transformation matrix `Q8`: rows `0..3` are `A`, rows `4..7` are `I₄`. -/
def Q8 (S : ArtSysR1) (a : Fin 8) (j : Fin 4) : MvPolynomial (Fin 4) R1 :=
  if h : a.1 < 4 then S.A ⟨a.1, h⟩ j
  else if (⟨a.1 - 4, by omega⟩ : Fin 4) = j then 1 else 0

lemma g8_castAdd (S : ArtSysR1) (i : Fin 4) : S.g8 (i.castAdd 4) = (MvPolynomial.X i) ^ S.N := by
  unfold g8; simp [i.2]

lemma g8_natAdd (S : ArtSysR1) (j : Fin 4) : S.g8 (j.natAdd 4) = S.f j := by
  unfold g8
  have hnot : ¬ (j.natAdd 4).1 < 4 := by simp
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; simp

lemma d8_castAdd (S : ArtSysR1) (i : Fin 4) : S.d8 (i.castAdd 4) = S.N := by
  unfold d8; simp [i.2]

lemma d8_natAdd (S : ArtSysR1) (j : Fin 4) : S.d8 (j.natAdd 4) = S.d j := by
  unfold d8
  have hnot : ¬ (j.natAdd 4).1 < 4 := by simp
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; simp

lemma Q8_castAdd (S : ArtSysR1) (i j : Fin 4) : S.Q8 (i.castAdd 4) j = S.A i j := by
  unfold Q8; simp [i.2]

lemma Q8_natAdd (S : ArtSysR1) (i j : Fin 4) :
    S.Q8 (i.natAdd 4) j = if i = j then 1 else 0 := by
  unfold Q8
  have hnot : ¬ (i.natAdd 4).1 < 4 := by simp
  simp only [hnot, ↓reduceDIte]
  have heq : (⟨(i.natAdd 4).1 - 4, by omega⟩ : Fin 4) = i := by ext; simp
  rw [heq]

lemma g8_homog (S : ArtSysR1) (a : Fin 8) : (S.g8 a).IsHomogeneous (S.d8 a) := by
  unfold g8 d8
  split_ifs with h
  · have h1 := (MvPolynomial.isHomogeneous_X R1 (⟨a.1, h⟩ : Fin 4)).pow S.N
    rwa [one_mul] at h1
  · exact S.hf ⟨a.1 - 4, by omega⟩

lemma g8_eq_sum (S : ArtSysR1) (a : Fin 8) : S.g8 a = ∑ j : Fin 4, S.Q8 a j * S.f j := by
  unfold g8 Q8
  split_ifs with h
  · exact S.hA ⟨a.1, h⟩
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- 4×4 minor `det (Q8 (a r) c)` for any 4-tuple `a : Fin 4 → Fin 8`. -/
def detQ8 (S : ArtSysR1) (a : Fin 4 → Fin 8) : MvPolynomial (Fin 4) R1 :=
  Matrix.det (Matrix.of fun r c : Fin 4 => S.Q8 (a r) c)

lemma detQ8_natAdd (S : ArtSysR1) (j : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (j r).natAdd 4) = permDetR (MvPolynomial (Fin 4) R1) j := by
  unfold detQ8 permDetR
  congr 1; apply Matrix.ext; intro r c
  exact S.Q8_natAdd (j r) c

lemma detQ8_castAdd (S : ArtSysR1) (i : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (i r).castAdd 4) = permDetR (MvPolynomial (Fin 4) R1) i * S.A.det := by
  unfold detQ8
  have hm : Matrix.of (fun r c : Fin 4 => S.Q8 ((i r).castAdd 4) c) =
      Matrix.of (fun r c : Fin 4 => S.A (i r) c) := by
    apply Matrix.ext; intro r c; exact S.Q8_castAdd (i r) c
  rw [hm, det_submatrix_row_eq_permDetR_mul_det]

/-- Exact homogeneity and degree non-underflow of `P * S.detQ8 a`! -/
lemma P_mul_detQ8_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (a : Fin 4 → Fin 8) :
    (P * S.detQ8 a).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
      (P * S.detQ8 a = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r)) := by
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (P * ∏ r : Fin 4, S.Q8 (a r) (σ r)).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
        (P * ∏ r : Fin 4, S.Q8 (a r) (σ r) = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r)) := by
    intro σ
    by_cases hok : ∀ r : Fin 4, (a r).1 < 4 ∨ (⟨(a r).1 - 4, by omega⟩ : Fin 4) = σ r
    · have hle : ∀ r : Fin 4, S.d (σ r) ≤ S.d8 (a r) := fun r => by
        unfold d8
        rcases hok r with hlt | heq
        · simp only [hlt, ↓reduceDIte]; exact S.hdN (σ r)
        · split_ifs with hlt
          · exact S.hdN (σ r)
          · rw [heq]
      have hQh : ∀ r : Fin 4, (S.Q8 (a r) (σ r)).IsHomogeneous (S.d8 (a r) - S.d (σ r)) := fun r => by
        unfold Q8 d8
        rcases hok r with hlt | heq
        · simp only [hlt, ↓reduceDIte]; exact S.hA_homog ⟨(a r).1, hlt⟩ (σ r)
        · split_ifs with hlt
          · exact S.hA_homog ⟨(a r).1, hlt⟩ (σ r)
          · simp only [heq, Nat.sub_self]
            exact MvPolynomial.isHomogeneous_one (Fin 4) R1
      have hprod_hom : (∏ r : Fin 4, S.Q8 (a r) (σ r)).IsHomogeneous
          (∑ r : Fin 4, (S.d8 (a r) - S.d (σ r))) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun r _ => hQh r
      have hsum_d : ∑ r : Fin 4, S.d (σ r) = ∑ j : Fin 4, S.d j := Equiv.sum_comp σ S.d
      have hsum_le : ∑ r : Fin 4, S.d (σ r) ≤ ∑ r : Fin 4, S.d8 (a r) :=
        Finset.sum_le_sum fun r _ => hle r
      have hsum_sub : ∑ r : Fin 4, (S.d8 (a r) - S.d (σ r)) =
          (∑ r : Fin 4, S.d8 (a r)) - ∑ r : Fin 4, S.d (σ r) := by
        have hadd : (∑ r : Fin 4, (S.d8 (a r) - S.d (σ r))) + ∑ r : Fin 4, S.d (σ r) =
            ∑ r : Fin 4, S.d8 (a r) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hle r)
        omega
      have hge4 : 4 ≤ ∑ r : Fin 4, S.d8 (a r) := le_trans S.hsum_ge (hsum_d ▸ hsum_le)
      have hdeg_eq : ((∑ j : Fin 4, S.d j) - 4) + ∑ r : Fin 4, (S.d8 (a r) - S.d (σ r)) =
          (∑ r : Fin 4, S.d8 (a r)) - 4 := by
        have := S.hsum_ge; omega
      refine ⟨?_, Or.inr hge4⟩
      rw [← hdeg_eq]
      exact hP.mul hprod_hom
    · push Not at hok
      obtain ⟨r, hge, hne⟩ := hok
      have h0 : S.Q8 (a r) (σ r) = 0 := by
        unfold Q8
        have hnot : ¬ (a r).1 < 4 := by omega
        simp only [hnot, ↓reduceDIte, hne, ↓reduceIte]
      have hprod0 : P * ∏ r' : Fin 4, S.Q8 (a r') (σ r') = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
      rw [hprod0]
      exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, Or.inl rfl⟩
  have hexp : P * S.detQ8 a =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) • (P * ∏ r : Fin 4, S.Q8 (a r) (σ r)) := by
    rw [detQ8, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change P * ((Equiv.Perm.sign σ : MvPolynomial (Fin 4) R1) * ∏ r : Fin 4, S.Q8 (a r) (σ r)) =
      (Equiv.Perm.sign σ : ℤ) • (P * ∏ r : Fin 4, S.Q8 (a r) (σ r))
    rw [zsmul_eq_mul]; ring
  rw [hexp]
  refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_, ?_⟩
  · have hhom := (hterm σ).1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs]; simpa using hhom
    · rw [hs]; simpa using hhom.neg
  · by_cases h4 : 4 ≤ ∑ r : Fin 4, S.d8 (a r)
    · exact Or.inr h4
    · left
      refine Finset.sum_eq_zero fun σ _ => ?_
      have h0 := (hterm σ).2.resolve_right h4
      rw [h0, smul_zero]

/-- Fixed index equivalence `Fin 8 × Fin 4 ≃ Fin 32`. -/
abbrev e32 : Fin 8 × Fin 4 ≃ Fin 32 := finProdFinEquiv

/-- The 32 basic affine opens `open32 (a, k) = basicOpen (dehomP3 k (g8 a)) ⊆ rectP3 k`. -/
def open32 (S : ArtSysR1) (ak : Fin 8 × Fin 4) : U1_x_P3.Opens :=
  U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 ak.2) (dehomP3 ak.2 (S.g8 ak.1)))

lemma open32_le_rectP3 (S : ArtSysR1) (ak : Fin 8 × Fin 4) : S.open32 ak ≤ rectP3 ak.2 :=
  U1_x_P3.basicOpen_le _

lemma isAffineOpen_open32 (S : ArtSysR1) (ak : Fin 8 × Fin 4) : IsAffineOpen (S.open32 ak) :=
  (isAffineOpen_rectP3 ak.2).basicOpen _

lemma open32_std_eq_rectP3 (S : ArtSysR1) (k : Fin 4) :
    S.open32 (k.castAdd 4, k) = rectP3 k := by
  dsimp only [open32]
  rw [S.g8_castAdd k, map_pow, dehomP3_X, coordP3_self, one_pow]
  exact Scheme.basicOpen_of_isUnit U1_x_P3 (show IsUnit (secToΓ sU1xP3 (rectP3 k) 1) from by
    rw [map_one]; exact isUnit_one)

lemma isUnit_g8_on_open32 (S : ArtSysR1) (ak : Fin 8 × Fin 4) :
    IsUnit (secRes sU1xP3 (S.open32_le_rectP3 ak) (dehomP3 ak.2 (S.g8 ak.1))) := by
  have hu := RingedSpace.isUnit_res_basicOpen U1_x_P3.toRingedSpace
    (secToΓ sU1xP3 (rectP3 ak.2) (dehomP3 ak.2 (S.g8 ak.1)))
  exact hu

lemma isUnit_g8_on_inter (S : ArtSysR1) {k0 : Fin 4} {ak : Fin 8 × Fin 4} {W : U1_x_P3.Opens}
    (hk0 : W ≤ rectP3 k0) (hak : W ≤ S.open32 ak) :
    IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ak.1))) := by
  have hWℓ : W ≤ rectP3 ak.2 := hak.trans (S.open32_le_rectP3 ak)
  have huℓ : IsUnit (secRes sU1xP3 hWℓ (dehomP3 ak.2 (S.g8 ak.1))) := by
    have h1 := AlgHom.congr_fun (secRes_comp sU1xP3 hak (S.open32_le_rectP3 ak))
      (dehomP3 ak.2 (S.g8 ak.1))
    rw [← h1]
    exact (S.isUnit_g8_on_open32 ak).map (secRes sU1xP3 hak).toRingHom
  rw [dehomP3_homog_trans k0 ak.2 hk0 hWℓ (S.g8_homog ak.1)] at huℓ
  exact (IsUnit.mul_iff.mp huℓ).2

lemma open32_inf_rectP3_eq_basicOpen (S : ArtSysR1) (a : Fin 8) (ℓ k : Fin 4) :
    ∃ g : Sec sU1xP3 (rectP3 k),
      S.open32 (a, ℓ) ⊓ rectP3 k = U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g) := by
  let g1 : Sec sU1xP3 (rectP3 k) := coordP3 k ℓ
  let g2 : Sec sU1xP3 (rectP3 k) := dehomP3 k (S.g8 a)
  refine ⟨g1 * g2, ?_⟩
  rw [map_mul, Scheme.basicOpen_mul]
  have hrect : rectP3 ℓ ⊓ rectP3 k = U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g1) := by
    have hpre := congrArg (prodDataU1xP3.π₂ ⁻¹ᵁ ·) (p3Open_inf_eq_basicOpen k ℓ)
    rw [Scheme.Hom.preimage_inf, ← rectP3_eq_preimage ℓ, ← rectP3_eq_preimage k,
      Scheme.preimage_basicOpen] at hpre
    have hres_g1 := Scheme.basicOpen_res U1_x_P3
      ((prodDataU1xP3.π₂.app (p3Open k)).hom (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))))
      (homOfLE (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))).op
    have hle_bo : U1_x_P3.basicOpen
        ((prodDataU1xP3.π₂.app (p3Open k)).hom (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ)))) ≤
        prodRect prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k) := by
      change _ ≤ rectP3 k
      rw [rectP3_eq_preimage k]
      exact U1_x_P3.basicOpen_le _
    rw [inf_eq_right.mpr hle_bo] at hres_g1
    exact hpre.trans hres_g1.symm
  let W := rectP3 ℓ ⊓ rectP3 k
  have hWk : W ≤ rectP3 k := inf_le_right
  have hWℓ : W ≤ rectP3 ℓ := inf_le_left
  have hres_ℓ : S.open32 (a, ℓ) ⊓ rectP3 k =
      U1_x_P3.basicOpen (secToΓ sU1xP3 W (secRes sU1xP3 hWℓ (dehomP3 ℓ (S.g8 a)))) := by
    have h1 := (Scheme.basicOpen_res U1_x_P3 (secToΓ sU1xP3 (rectP3 ℓ) (dehomP3 ℓ (S.g8 a)))
      (homOfLE hWℓ).op).symm
    change U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 ℓ) (dehomP3 ℓ (S.g8 a))) ⊓ rectP3 k =
      U1_x_P3.basicOpen ((U1_x_P3.presheaf.map (homOfLE hWℓ).op).hom
        (secToΓ sU1xP3 (rectP3 ℓ) (dehomP3 ℓ (S.g8 a))))
    rw [← h1]
    apply Opens.ext; ext x; constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨S.open32_le_rectP3 (a, ℓ) hx1, hx2⟩, hx1⟩
    · rintro ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩
  have hres_k : U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g1) ⊓
      U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g2) =
      U1_x_P3.basicOpen (secToΓ sU1xP3 W (secRes sU1xP3 hWk g2)) := by
    rw [← hrect]
    exact (Scheme.basicOpen_res U1_x_P3 (secToΓ sU1xP3 (rectP3 k) g2) (homOfLE hWk).op).symm
  rw [hres_ℓ, hres_k, dehomP3_homog_trans k ℓ hWk hWℓ (S.g8_homog a)]
  obtain ⟨hL_inv, _⟩ := coordP3_overlap k ℓ hWk hWℓ
  have hL_unit : IsUnit (secRes sU1xP3 hWℓ (coordP3 ℓ k)) :=
    ⟨⟨secRes sU1xP3 hWℓ (coordP3 ℓ k), secRes sU1xP3 hWk (coordP3 k ℓ), hL_inv, by rwa [mul_comm]⟩, rfl⟩
  have hLpow_unit : IsUnit (secToΓ sU1xP3 W (secRes sU1xP3 hWℓ (coordP3 ℓ k) ^ S.d8 a)) :=
    hL_unit.pow (S.d8 a)
  change U1_x_P3.basicOpen
      (secToΓ sU1xP3 W (secRes sU1xP3 hWℓ (coordP3 ℓ k) ^ S.d8 a) *
        secToΓ sU1xP3 W (secRes sU1xP3 hWk g2)) = _
  rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit U1_x_P3 hLpow_unit,
    inf_eq_right.mpr (U1_x_P3.basicOpen_le _)]

/-- The 32-open affine cover `cov32` of `U₁ ×_K ℙ³_K`. -/
abbrev cov32 (S : ArtSysR1) : FinAffineCover U1_x_P3 where
  m := 32
  open_ a := S.open32 (e32.symm a)
  isAffine a := S.isAffineOpen_open32 (e32.symm a)
  covers := by
    rw [eq_top_iff, ← iSup_rectP3_eq_top]
    refine iSup_le fun k => ?_
    refine le_iSup_of_le (e32 (k.castAdd 4, k)) ?_
    change rectP3 k ≤ S.open32 (e32.symm (e32 (k.castAdd 4, k)))
    rw [Equiv.symm_apply_apply, S.open32_std_eq_rectP3 k]

lemma cov32_opensInter_isLocalization (S : ArtSysR1) {q : ℕ} (α : Fin (q + 1) → Fin 32) :
    let k0 := (e32.symm (α 0)).2
    ∃ g : Sec sU1xP3 (rectP3 k0),
      letI : Algebra (Sec sU1xP3 (rectP3 k0)) (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
        (secRes sU1xP3 ((opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectP3 (e32.symm (α 0)).2)
    (fun i => S.cov32.open_ (α i))
    (fun i => S.open32_inf_rectP3_eq_basicOpen (e32.symm (α i)).1 (e32.symm (α i)).2 (e32.symm (α 0)).2)
    (S.open32_le_rectP3 (e32.symm (α 0)))

/-- The 16-open Artinian affine cover `covArt16P3` of `U₁ ×_K ℙ³_K` (`{f_j} × {x_k}`). -/
abbrev covArt16P3 (S : ArtSysR1) : FinAffineCover U1_x_P3 where
  m := 16
  open_ a := S.open32 ((e16.symm a).1.natAdd 4, (e16.symm a).2)
  isAffine a := S.isAffineOpen_open32 _
  covers := by
    rw [eq_top_iff, ← iSup_rectP3_eq_top]
    refine iSup_le fun k => ?_
    have hone : (1 : Sec sU1xP3 (rectP3 k)) ∈
        Ideal.span (Set.range fun j : Fin 4 => dehomP3 k (S.f j)) := by
      have h1 : (1 : Sec sU1xP3 (rectP3 k)) = dehomP3 k ((MvPolynomial.X k : MvPolynomial (Fin 4) R1) ^ S.N) := by
        rw [map_pow, dehomP3_X, coordP3_self, one_pow]
      rw [h1, S.hA k, map_sum]
      exact Ideal.sum_mem _ fun j _ => by
        rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [← iSup_basicOpen_eq_of_one_mem (isAffineOpen_rectP3 k) (fun j => dehomP3 k (S.f j)) hone]
    refine iSup_le fun j => ?_
    refine le_iSup_of_le (e16 (j, k)) ?_
    change U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) (dehomP3 k (S.f j))) ≤
      S.open32 ((e16.symm (e16 (j, k))).1.natAdd 4, (e16.symm (e16 (j, k))).2)
    rw [Equiv.symm_apply_apply]
    dsimp only [open32]
    rw [S.g8_natAdd j]

/-- Refinement `ρArt : covArt16P3 → cov32` (`(j, k) ↦ (j + 4, k)`). -/
def ρArt (a : Fin 16) : Fin 32 :=
  e32 ((e16.symm a).1.natAdd 4, (e16.symm a).2)

lemma hρArt (S : ArtSysR1) (a : Fin 16) : S.covArt16P3.open_ a ≤ S.cov32.open_ (ρArt a) := by
  dsimp only [covArt16P3, cov32, ρArt]
  rw [Equiv.symm_apply_apply]

/-- Refinement `ρStd : rectP3Cover → cov32` (`k ↦ (k, k)`). -/
def ρStd (k : Fin 4) : Fin 32 :=
  e32 (k.castAdd 4, k)

lemma hρStd (S : ArtSysR1) (k : Fin 4) : rectP3Cover.open_ k ≤ S.cov32.open_ (ρStd k) := by
  dsimp only [rectP3Cover, cov32, ρStd]
  rw [Equiv.symm_apply_apply, S.open32_std_eq_rectP3 k]

/-- Matrix Euler scalar `P * det (Q8 ∘ a) / ∏ r, g8 (a r)` on `W ≤ rectP3 k`. -/
def matScalar (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4) {W : U1_x_P3.Opens}
    (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8) : Sec sU1xP3 W :=
  open Classical in
  if hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r)))) then
    secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1
  else 0

private lemma isUnit_inv_unique {R : Type*} [CommRing R] {x : R} (u₁ u₂ : IsUnit x) :
    u₁.unit⁻¹.1 = u₂.unit⁻¹.1 := by
  have h1 : u₁.unit = u₂.unit := Units.ext (u₁.unit_spec.trans u₂.unit_spec.symm)
  rw [h1]

lemma matScalar_eq_of_isUnit (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    S.matScalar P k hW a =
      secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1 := by
  unfold matScalar
  exact dite_eq_left hu

lemma matScalar_res (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    secRes sU1xP3 hVW (S.matScalar P k hW a) = S.matScalar P k (hVW.trans hW) a := by
  have hcomp : ∀ x, secRes sU1xP3 hVW (secRes sU1xP3 hW x) = secRes sU1xP3 (hVW.trans hW) x :=
    fun x => AlgHom.congr_fun (secRes_comp sU1xP3 hVW hW) x
  have huV : ∀ r : Fin 4, IsUnit (secRes sU1xP3 (hVW.trans hW) (dehomP3 k (S.g8 (a r)))) := fun r => by
    rw [← hcomp]; exact (hu r).map (secRes sU1xP3 hVW).toRingHom
  rw [S.matScalar_eq_of_isUnit P k hW a hu, S.matScalar_eq_of_isUnit P k (hVW.trans hW) a huV,
    map_mul, map_prod, hcomp]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have hmul : secRes sU1xP3 hVW (hu r).unit⁻¹.1 * secRes sU1xP3 (hVW.trans hW) (dehomP3 k (S.g8 (a r))) = 1 := by
    rw [← hcomp, ← map_mul, (hu r).val_inv_mul, map_one]
  exact ((huV r).mul_right_cancel (hmul.trans (huV r).val_inv_mul.symm))

lemma dtMulOmegaP3_matScalar_chart_change (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (k ℓ : Fin 4)
    {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : Fin 4 → Fin 8) :
    dtMulOmegaP3 ℓ hℓ (S.matScalar P ℓ hℓ a) = dtMulOmegaP3 k hk (S.matScalar P k hk a) := by
  rw [dtMulOmegaP3_chart_change k ℓ hk hℓ]
  congr 1
  obtain ⟨hL_inv, _⟩ := coordP3_overlap k ℓ hk hℓ
  set L := secRes sU1xP3 hℓ (coordP3 ℓ k)
  set Linv := secRes sU1xP3 hk (coordP3 k ℓ)
  have hL_unit : IsUnit L := ⟨⟨L, Linv, hL_inv, by rwa [mul_comm]⟩, rfl⟩
  have hLinv_L : Linv * L = 1 := by rwa [mul_comm]
  have hg_tr : ∀ r : Fin 4, secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r))) =
      L ^ S.d8 (a r) * secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))) := fun r =>
    dehomP3_homog_trans k ℓ hk hℓ (S.g8_homog (a r))
  have hu_iff : (∀ r : Fin 4, IsUnit (secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r))))) ↔
      (∀ r : Fin 4, IsUnit (secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))))) := by
    constructor
    · intro h r; have hr := h r; rw [hg_tr r] at hr; exact (IsUnit.mul_iff.mp hr).2
    · intro h r; rw [hg_tr r]; exact (hL_unit.pow _).mul (h r)
  by_cases huk : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))))
  · have huℓ : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r)))) := hu_iff.mpr huk
    rw [S.matScalar_eq_of_isUnit P ℓ hℓ a huℓ, S.matScalar_eq_of_isUnit P k hk a huk]
    obtain ⟨hhom, hzero_or⟩ := S.P_mul_detQ8_homog P hP a
    rcases hzero_or with h0 | h4
    · simp [h0]
    · rw [dehomP3_homog_trans k ℓ hk hℓ hhom]
      have hinv_eq : ∀ r : Fin 4, (huℓ r).unit⁻¹.1 = Linv ^ S.d8 (a r) * (huk r).unit⁻¹.1 := fun r => by
        apply (huℓ r).mul_right_cancel
        rw [(huℓ r).val_inv_mul, hg_tr r]
        symm
        calc Linv ^ S.d8 (a r) * (huk r).unit⁻¹.1 *
              (L ^ S.d8 (a r) * secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))))
            = (Linv * L) ^ S.d8 (a r) *
                ((huk r).unit⁻¹.1 * secRes sU1xP3 hk (dehomP3 k (S.g8 (a r)))) := by
              rw [mul_pow]; ring
          _ = 1 := by rw [hLinv_L, one_pow, (huk r).val_inv_mul, mul_one]
      simp_rw [hinv_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hLcancel : L ^ ((∑ r : Fin 4, S.d8 (a r)) - 4) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) * L ^ 4 = 1 := by
        calc L ^ ((∑ r : Fin 4, S.d8 (a r)) - 4) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) * L ^ 4
            = (L ^ ((∑ r : Fin 4, S.d8 (a r)) - 4) * L ^ 4) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) := by ring
          _ = L ^ (∑ r : Fin 4, S.d8 (a r)) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) := by
              rw [← pow_add, Nat.sub_add_cancel h4]
          _ = (L * Linv) ^ (∑ r : Fin 4, S.d8 (a r)) := (mul_pow _ _ _).symm
          _ = 1 := by rw [hL_inv, one_pow]
      linear_combination
        (secRes sU1xP3 hk (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (huk r).unit⁻¹.1) * hLcancel
  · have huℓ : ¬ ∀ r : Fin 4, IsUnit (secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r)))) :=
      fun h => huk (hu_iff.mp h)
    unfold matScalar
    simp only [huℓ, huk, ↓reduceDIte, zero_mul]

/-- **The Closed 32-Open Matrix Euler 7-Cocycle on `U₁ ×_K ℙ³_K`** (`p = 4, q = 3`). -/
def matCocycle32 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) :
    (cechDeRhamBicomplex sU1xP3 S.cov32).totObj 7 :=
  fun p q _ =>
    if h : p = 4 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e32.symm (α 0)).2
      have hk0 : opensInter S.cov32.open_ α ≤ rectP3 k0 :=
        (opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _)
      exact dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (e32.symm (α r)).1)
    else 0

lemma matCocycle32_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (S.matCocycle32 P p q hpq : cechObj sU1xP3 S.cov32.open_ p q) = 0 := by
  unfold matCocycle32
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma matCocycle32_apply_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3))
    (α : Fin (q + 1) → Fin S.cov32.m) :
    S.matCocycle32 P p q hpq α = 0 :=
  congrFun (S.matCocycle32_eq_zero_of_ne P hpq hne) α

/-- **`matCocycle32` is a Closed Total 7-Cocycle (`totD 7 = 0`)!** -/
theorem matCocycle32_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.cov32).totD 7 (S.matCocycle32 P) = 0 := by
  funext p q hpq
  have hpq' : p + q = 8 := hpq.down
  by_cases h53 : p = 5 ∧ q = 3
  · rcases h53 with ⟨rfl, rfl⟩
    funext α
    have h0c : cechDiff sU1xP3 S.cov32.open_ 5 2 (S.matCocycle32 P 5 2 ⟨rfl⟩) α = 0 :=
      cechDiff_eq_zero_of_apply_eq_zero_P3 (S.matCocycle32_apply_eq_zero_of_ne P ⟨rfl⟩ (by decide)) α
    change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) 4 (S.matCocycle32 P 4 3 ⟨rfl⟩ α) +
      (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xP3 S.cov32.open_ 5 2 (S.matCocycle32 P 5 2 ⟨rfl⟩) α = 0
    rw [h0c, smul_zero, add_zero]
    apply Subtype.ext
    change deRhamTotalDiff K _ _ = 0
    unfold matCocycle32
    simp only [and_self, ↓reduceDIte]
    obtain ⟨g, hloc⟩ := S.cov32_opensInter_isLocalization α
    exact totDiff_dtMulOmegaP3_of_isLocalization (e32.symm (α 0)).2 _ g hloc _
  · by_cases h44 : p = 4 ∧ q = 4
    · rcases h44 with ⟨rfl, rfl⟩
      funext α
      have h0 : S.matCocycle32 P 3 4 ⟨rfl⟩ α = 0 :=
        S.matCocycle32_apply_eq_zero_of_ne P ⟨rfl⟩ (by decide) α
      change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) 3 (S.matCocycle32 P 3 4 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xP3 S.cov32.open_ 4 3 (S.matCocycle32 P 4 3 ⟨rfl⟩) α = 0
      rw [h0, map_zero, zero_add, show (-1 : ℤ) ^ (4 : ℕ) = 1 by decide, one_zsmul]
      let k0 := (e32.symm (α 0)).2
      let W := opensInter S.cov32.open_ α
      have hk0 : W ≤ rectP3 k0 := (opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _)
      let res := secRes sU1xP3 hk0
      let a : Fin 5 → Fin 8 := fun m => (e32.symm (α m)).1
      have hu5 : ∀ m : Fin 5, IsUnit (res (dehomP3 k0 (S.g8 (a m)))) := fun m =>
        S.isUnit_g8_on_inter hk0 (opensInter_le S.cov32.open_ α m)
      have hface : ∀ i : Fin 5,
          deRhamSecRes sU1xP3 (opensInter_le_face S.cov32.open_ α i) 4
            (S.matCocycle32 P 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) =
          dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 (a ∘ i.succAbove)) := by
        intro i
        unfold matCocycle32
        simp only [and_self, ↓reduceDIte]
        rw [dtMulOmegaP3_res]
        dsimp only [Function.comp_apply]
        let ki := (e32.symm (α (i.succAbove 0))).2
        let Wi := opensInter S.cov32.open_ (α ∘ i.succAbove)
        have hWi : Wi ≤ rectP3 ki :=
          (opensInter_le S.cov32.open_ (α ∘ i.succAbove) 0).trans (S.open32_le_rectP3 _)
        have hki : W ≤ rectP3 ki := (opensInter_le_face S.cov32.open_ α i).trans hWi
        have hui : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hWi (dehomP3 ki (S.g8 (a (i.succAbove r))))) :=
          fun r => S.isUnit_g8_on_inter hWi (opensInter_le S.cov32.open_ (α ∘ i.succAbove) r)
        rw [S.matScalar_res P ki hWi (opensInter_le_face S.cov32.open_ α i) _ hui,
          S.dtMulOmegaP3_matScalar_chart_change P hP k0 ki hk0 hki]
        rfl
      change ∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
          deRhamSecRes sU1xP3 (opensInter_le_face S.cov32.open_ α i) 4
            (S.matCocycle32 P 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) = 0
      simp_rw [hface, ← dtMulOmegaP3_zsmul]
      rw [← dtMulOmegaP3_sum, ← dtMulOmegaP3_zero k0 hk0]
      congr 1
      -- Clear the common denominator `∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))`!
      have hprod_unit : IsUnit (∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))) :=
        Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
          (fun m _ => hu5 m)
      apply hprod_unit.mul_left_cancel
      rw [mul_zero, Finset.mul_sum]
      have hterm : ∀ i : Fin 5,
          (∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))) *
              ((-1 : ℤ) ^ i.1 • S.matScalar P k0 hk0 (a ∘ i.succAbove)) =
            res (dehomP3 k0 P) *
              ((-1 : Sec sU1xP3 W) ^ i.1 * res (dehomP3 k0 (S.g8 (a i))) *
                Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c)))) := by
        intro i
        rw [S.matScalar_eq_of_isUnit P k0 hk0 (a ∘ i.succAbove) (fun r => hu5 (i.succAbove r))]
        have hsplit : (∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))) =
            res (dehomP3 k0 (S.g8 (a i))) * ∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r)))) :=
          Fin.prod_univ_succAbove (fun m => res (dehomP3 k0 (S.g8 (a m)))) i
        have hcancel : (∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r))))) *
            (∏ r : Fin 4, (hu5 (i.succAbove r)).unit⁻¹.1) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun r _ => (hu5 (i.succAbove r)).mul_val_inv
        have hdet : res (dehomP3 k0 (S.detQ8 (a ∘ i.succAbove))) =
            Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c))) := by
          unfold detQ8
          change (res.toRingHom.comp (dehomP3 k0))
            (Matrix.det (Matrix.of fun r c : Fin 4 => S.Q8 ((a ∘ i.succAbove) r) c)) = _
          rw [RingHom.map_det]
          congr 1
        have hsign : ∀ x : Sec sU1xP3 W, (-1 : ℤ) ^ i.1 • x = (-1 : Sec sU1xP3 W) ^ i.1 * x := fun x => by
          rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [hsign, map_mul, map_mul, hdet, hsplit]
        calc res (dehomP3 k0 (S.g8 (a i))) * (∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r))))) *
              ((-1 : Sec sU1xP3 W) ^ i.1 *
                (res (dehomP3 k0 P) *
                  Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c))) *
                  ∏ r : Fin 4, (hu5 (i.succAbove r)).unit⁻¹.1))
            = res (dehomP3 k0 P) *
                ((-1 : Sec sU1xP3 W) ^ i.1 * res (dehomP3 k0 (S.g8 (a i))) *
                  Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c)))) *
                ((∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r))))) *
                  ∏ r : Fin 4, (hu5 (i.succAbove r)).unit⁻¹.1) := by ring
          _ = _ := by rw [hcancel, mul_one]
      simp_rw [hterm, ← Finset.mul_sum]
      have hlap := laplace_col0_comb_eq_zero
        (fun m : Fin 5 => res (dehomP3 k0 (S.g8 (a m))))
        (fun m c => res (dehomP3 k0 (S.Q8 (a m) c)))
        (fun c => res (dehomP3 k0 (S.f c)))
        (fun m => by
          have h := congrArg (fun x => res (dehomP3 k0 x)) (S.g8_eq_sum (a m))
          simpa only [map_sum, map_mul] using h)
      rw [hlap, mul_zero]
    · cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff sU1xP3 S.cov32.open_ 0 q' (S.matCocycle32 P 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec sU1xP3 (opensInter S.cov32.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xP3 S.cov32.open_ 0 q' (S.matCocycle32 P 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have h0 : S.matCocycle32 P p' 0 ⟨by omega⟩ α = 0 :=
            S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ (by omega) α
          change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) p' (S.matCocycle32 P p' 0 ⟨by omega⟩ α) + 0 = 0
          rw [h0, map_zero, add_zero]
        | succ q' =>
          funext α
          have h1 : ¬ (p' = 4 ∧ q' + 1 = 3) := fun h => h53 ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 4 ∧ q' = 3) := fun h => h44 ⟨h.1, by omega⟩
          have hb1 : S.matCocycle32 P p' (q' + 1) ⟨by omega⟩ α = 0 :=
            S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ h1 α
          have hb2c : cechDiff sU1xP3 S.cov32.open_ (p' + 1) q' (S.matCocycle32 P (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ h2) α
          change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) p' (S.matCocycle32 P p' (q' + 1) ⟨by omega⟩ α) +
            (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xP3 S.cov32.open_ (p' + 1) q' (S.matCocycle32 P (p' + 1) q' ⟨by omega⟩) α = 0
          rw [hb1, hb2c, map_zero, smul_zero, add_zero]

/-- Artinian 16-open restriction of `matCocycle32` onto `S.covArt16P3`. -/
def artCocycle16P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) :
    (cechDeRhamBicomplex sU1xP3 S.covArt16P3).totObj 7 :=
  (refinementMap sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt).f (Int.ofNat 7) (S.matCocycle32 P)

lemma artCocycle16P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.covArt16P3).totD 7 (S.artCocycle16P3 P) = 0 := by
  let x : (cechDeRhamComplex sU1xP3 S.cov32).obj (Int.ofNat 7) := S.matCocycle32 P
  have hcomm := LinearMap.congr_fun
    ((refinementMap sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt).comm (Int.ofNat 7)) x
  have hzero : (cechDeRhamComplex sU1xP3 S.cov32).d (Int.ofNat 7) x = 0 :=
    S.matCocycle32_closed P hP
  change ((cechDeRhamComplex sU1xP3 S.covArt16P3).d (Int.ofNat 7) ∘ₗ
    (refinementMap sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt).f (Int.ofNat 7)) x = 0
  rw [hcomm, LinearMap.comp_apply, hzero, map_zero]

/-- Standard 4-open restriction of `matCocycle32` onto `rectP3Cover`. -/
def stdCocycle4P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) :
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 7 :=
  (refinementMap sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd).f (Int.ofNat 7) (S.matCocycle32 P)

lemma stdCocycle4P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 7 (S.stdCocycle4P3 P) = 0 := by
  let x : (cechDeRhamComplex sU1xP3 S.cov32).obj (Int.ofNat 7) := S.matCocycle32 P
  have hcomm := LinearMap.congr_fun
    ((refinementMap sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd).comm (Int.ofNat 7)) x
  have hzero : (cechDeRhamComplex sU1xP3 S.cov32).d (Int.ofNat 7) x = 0 :=
    S.matCocycle32_closed P hP
  change ((cechDeRhamComplex sU1xP3 rectP3Cover).d (Int.ofNat 7) ∘ₗ
    (refinementMap sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd).f (Int.ofNat 7)) x = 0
  rw [hcomm, LinearMap.comp_apply, hzero, map_zero]

/-- Canonical cohomology class of `S.matCocycle32 P` in `H^7_{dR}(U₁ ×_K ℙ³_K / K)`. -/
def artClassU1xP3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    H_dR sU1xP3 ⟨rectP3Cover⟩ 7 :=
  H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ S.cov32 7
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))

lemma artClassU1xP3_eq_artCocycle16P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ S.covArt16P3 7
        ((cechDeRhamComplex sU1xP3 S.covArt16P3).mkH 7 (S.artCocycle16P3 P)
          (S.artCocycle16P3_closed P hP)) := by
  have h1 := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso sU1xP3 ⟨rectP3Cover⟩ S.cov32 S.covArt16P3 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))
  refine h1.symm.trans ?_
  simp only [LinearEquiv.trans_apply]
  congr 1
  exact (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))).symm

lemma artClassU1xP3_eq_stdCocycle4P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover 7
        ((cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (S.stdCocycle4P3 P)
          (S.stdCocycle4P3_closed P hP)) := by
  have h1 := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso sU1xP3 ⟨rectP3Cover⟩ S.cov32 rectP3Cover 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))
  refine h1.symm.trans ?_
  simp only [LinearEquiv.trans_apply]
  congr 1
  exact (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))).symm

/-- Explicit evaluation of `artCocycle16P3` at `(4, 3)` on any `α : Fin 4 → Fin 16`. -/
lemma artCocycle16P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 16) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter S.covArt16P3.open_ α
    let hk0 : W ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    S.artCocycle16P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0
        (S.matScalar P k0 hk0 fun r => (e16.symm (α r)).1.natAdd 4) := by
  intro k0 W hk0
  have href := refinementMap_apply sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt 7 4 3 ⟨rfl⟩
    (S.matCocycle32 P) α
  let W' := opensInter S.cov32.open_ (ρArt ∘ α)
  let k' := (e32.symm ((ρArt ∘ α) 0)).2
  have hk' : W' ≤ rectP3 k' := (opensInter_le S.cov32.open_ (ρArt ∘ α) 0).trans (S.open32_le_rectP3 _)
  have hW_le' : W ≤ W' := le_iInf fun m => (opensInter_le S.covArt16P3.open_ α m).trans (S.hρArt (α m))
  have hm43 : S.matCocycle32 P 4 3 ⟨rfl⟩ (ρArt ∘ α) =
      dtMulOmegaP3 k' hk' (S.matScalar P k' hk' fun r => (e32.symm ((ρArt ∘ α) r)).1) := by
    unfold matCocycle32; simp only [and_self, ↓reduceDIte]; rfl
  refine href.trans ?_
  change deRhamSecRes sU1xP3 hW_le' 4 (S.matCocycle32 P 4 3 ⟨rfl⟩ (ρArt ∘ α)) = _
  rw [hm43, dtMulOmegaP3_res]
  have hui : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk' (dehomP3 k' (S.g8 (e32.symm ((ρArt ∘ α) r)).1))) :=
    fun r => S.isUnit_g8_on_inter hk' (opensInter_le S.cov32.open_ (ρArt ∘ α) r)
  rw [S.matScalar_res P k' hk' hW_le' _ hui,
    S.dtMulOmegaP3_matScalar_chart_change P hP k0 k' hk0 (hW_le'.trans hk')]
  have he : ∀ r : Fin 4, (e32.symm ((ρArt ∘ α) r)).1 = (e16.symm (α r)).1.natAdd 4 := fun r => by
    simp only [Function.comp_apply, ρArt, Equiv.symm_apply_apply]
  simp only [he]

/-- Explicit evaluation of `stdCocycle4P3` at `(4, 3)` on any `α : Fin 4 → Fin 4`. -/
lemma stdCocycle4P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 4) :
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    S.stdCocycle4P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (α r).castAdd 4) := by
  intro k0 W hk0
  have href := refinementMap_apply sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd 7 4 3 ⟨rfl⟩
    (S.matCocycle32 P) α
  let W' := opensInter S.cov32.open_ (ρStd ∘ α)
  let k' := (e32.symm ((ρStd ∘ α) 0)).2
  have hk' : W' ≤ rectP3 k' := (opensInter_le S.cov32.open_ (ρStd ∘ α) 0).trans (S.open32_le_rectP3 _)
  have hW_le' : W ≤ W' := le_iInf fun m => (opensInter_le rectP3Cover.open_ α m).trans (S.hρStd (α m))
  have hm43 : S.matCocycle32 P 4 3 ⟨rfl⟩ (ρStd ∘ α) =
      dtMulOmegaP3 k' hk' (S.matScalar P k' hk' fun r => (e32.symm ((ρStd ∘ α) r)).1) := by
    unfold matCocycle32; simp only [and_self, ↓reduceDIte]; rfl
  refine href.trans ?_
  change deRhamSecRes sU1xP3 hW_le' 4 (S.matCocycle32 P 4 3 ⟨rfl⟩ (ρStd ∘ α)) = _
  rw [hm43, dtMulOmegaP3_res]
  have hui : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk' (dehomP3 k' (S.g8 (e32.symm ((ρStd ∘ α) r)).1))) :=
    fun r => S.isUnit_g8_on_inter hk' (opensInter_le S.cov32.open_ (ρStd ∘ α) r)
  rw [S.matScalar_res P k' hk' hW_le' _ hui,
    S.dtMulOmegaP3_matScalar_chart_change P hP k0 k' hk0 (hW_le'.trans hk')]
  have he : ∀ r : Fin 4, (e32.symm ((ρStd ∘ α) r)).1 = (α r).castAdd 4 := fun r => by
    simp only [Function.comp_apply, ρStd, Equiv.symm_apply_apply]
  simp only [he]

end ArtSysR1

/-! ### Exact `ω_T`-Average of `bridge6Cocycle` = `- idPiU1^* (artCocycle16P3)` -/

/-- The 4 Artinian generators `(Q₂, h, 3 Q₁², g₂)` over `R₁`. -/
def gensArtR1 : Fin 4 → MvPolynomial (Fin 4) R1 :=
  fun j => MvPolynomial.map zPolyToR1 (gensArtZPoly j)

/-- Degrees `![2, 3, 4, 4]` of `gensArtR1`. -/
def degsArt4 : Fin 4 → ℕ := ![2, 3, 4, 4]

lemma gensArtR1_homog (j : Fin 4) : (gensArtR1 j).IsHomogeneous (degsArt4 j) := by
  have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
    funext i; simp [zVars, zPolyToR1]
  fin_cases j
  · change (MvPolynomial.map zPolyToR1 (polyQ2 zVars)).IsHomogeneous 2
    rw [map_polyQ2, hz]; exact polyQ2_isHomogeneous zVarsR1
  · change (MvPolynomial.map zPolyToR1 (polyCurveH zVars)).IsHomogeneous 3
    rw [map_polyCurveH, hz]; exact polyCurveH_isHomogeneous zVarsR1
  · change (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)).IsHomogeneous 4
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz]
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 4) (3 : R1)).mul ((polyQ1_isHomogeneous zVarsR1).pow 2)
    rwa [zero_add] at h1
  · change (MvPolynomial.map zPolyToR1 (polyG2 zVars)).IsHomogeneous 4
    rw [map_polyG2, hz]; exact polyG2_isHomogeneous zVarsR1

lemma dehom_gensArtR1 (k j : Fin 4) :
    dehom k (gensArtR1 j) = cov6Gen (fRect k) (q5Rect k) (artIdx j) := by
  have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
    funext i; simp [zVars, zPolyToR1]
  fin_cases j
  · change dehom k (MvPolynomial.map zPolyToR1 (polyQ2 zVars)) = dehom k Q2_R1
    rw [map_polyQ2, hz]; rfl
  · change dehom k (MvPolynomial.map zPolyToR1 (polyCurveH zVars)) = dehom k h_R1
    rw [map_polyCurveH, hz]; rfl
  · change dehom k (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)) = q5Rect k
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz,
      map_mul, dehom_C, map_ofNat, map_pow]; rfl
  · change dehom k (MvPolynomial.map zPolyToR1 (polyG2 zVars)) = dehom k g2_R1
    rw [map_polyG2, hz]; rfl

/-- Explicit test numerator `(-Q₁) * (x₀³ x₂) * (∂_t h)` over `R₁` (defeq `FptGlobalOneForm.testNumR1`). -/
def testNumR1P3 : MvPolynomial (Fin 4) R1 :=
  (-Q1_R1) * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) *
    polyCurveH (fun j => derR1 (zVarsR1 j))

lemma testNumR1P3_isHomogeneous :
    testNumR1P3.IsHomogeneous ((∑ j : Fin 4, degsArt4 j) - 4) := by
  have hsum : (∑ j : Fin 4, degsArt4 j) - 4 = 9 := by decide
  rw [hsum]
  have hQ1 : (-Q1_R1).IsHomogeneous 2 := (polyQ1_isHomogeneous zVarsR1).neg
  have hX0 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R1) ^ 3).IsHomogeneous 3 := by
    have h1 := (MvPolynomial.isHomogeneous_X R1 (0 : Fin 4)).pow 3
    rwa [one_mul] at h1
  have hP4 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R1) ^ 3 * MvPolynomial.X 2).IsHomogeneous 4 :=
    hX0.mul (MvPolynomial.isHomogeneous_X R1 2)
  have hH3 : (polyCurveH (fun j => derR1 (zVarsR1 j))).IsHomogeneous 3 :=
    polyCurveH_isHomogeneous _
  exact (hQ1.mul hP4).mul hH3

lemma dehom_testNumR1P3 (k : Fin 4) :
    dehom k testNumR1P3 =
      -(dehom k Q1_R1) * dehom k (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * ftRect k 1 := by
  dsimp only [testNumR1P3]
  rw [map_mul, map_mul, map_neg, ← ftRect_one_eq k]

/-- `idOmegaU1` fixes every open of `covArt16`. -/
lemma idOmegaU1_preimage_covArt16 (a : Fin 16) :
    idOmegaU1 ⁻¹ᵁ covArt16.open_ a = covArt16.open_ a := by
  let j := (e16.symm a).1
  let k := (e16.symm a).2
  let g := cov6Gen (fRect k) (q5Rect k) (artIdx j)
  change idOmegaU1 ⁻¹ᵁ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g) =
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g)
  rw [Scheme.preimage_basicOpen]
  have hpre : idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k := idOmegaU1_preimage_rectOpen k
  have hfix : secPullback idOmegaU1_comp_sU1xTK (le_of_eq hpre.symm) g = g := by
    dsimp only [g]; rw [← dehom_gensArtR1 k j, secPullback_idOmegaU1_dehom]
  have hres := Scheme.basicOpen_res U1_x_TK
    ((idOmegaU1.app (rectOpen k)).hom (secToΓ sU1xTK (rectOpen k) g))
    (homOfLE (le_of_eq hpre.symm)).op
  have hle : U1_x_TK.basicOpen ((idOmegaU1.app (rectOpen k)).hom (secToΓ sU1xTK (rectOpen k) g)) ≤
      rectOpen k :=
    (U1_x_TK.basicOpen_le _).trans (le_of_eq hpre)
  rw [inf_eq_right.mpr hle] at hres
  rw [← hres]
  change U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (secPullback idOmegaU1_comp_sU1xTK (le_of_eq hpre.symm) g)) = _
  rw [hfix]

/-- `idPiU1` pulls back every Artinian open of `S.covArt16P3` (when `S.f = gensArtR1`) to `covArt16`! -/
lemma idPiU1_preimage_covArt16P3 (S : ArtSysR1) (hf : S.f = gensArtR1) (a : Fin 16) :
    idPiU1 ⁻¹ᵁ S.covArt16P3.open_ a = covArt16.open_ a := by
  let j := (e16.symm a).1
  let k := (e16.symm a).2
  let g := dehomP3 k (gensArtR1 j)
  change idPiU1 ⁻¹ᵁ U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) (dehomP3 k (S.g8 (j.natAdd 4)))) =
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (cov6Gen (fRect k) (q5Rect k) (artIdx j)))
  rw [S.g8_natAdd j, hf, Scheme.preimage_basicOpen]
  have hpre : idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k := idPiU1_preimage_rectP3 k
  have hpull : secPullback idPiU1_comp_sU1xP3 (le_of_eq hpre.symm) g =
      cov6Gen (fRect k) (q5Rect k) (artIdx j) := by
    dsimp only [g]; rw [secPullback_idPiU1_dehomP3, dehom_gensArtR1]
  have hres := Scheme.basicOpen_res U1_x_TK
    ((idPiU1.app (rectP3 k)).hom (secToΓ sU1xP3 (rectP3 k) g))
    (homOfLE (le_of_eq hpre.symm)).op
  have hle : U1_x_TK.basicOpen ((idPiU1.app (rectP3 k)).hom (secToΓ sU1xP3 (rectP3 k) g)) ≤
      rectOpen k := by
    rw [← hpre]; exact U1_x_TK.basicOpen_le _
  rw [inf_eq_right.mpr hle] at hres
  change U1_x_TK.basicOpen ((idPiU1.app (rectP3 k)).hom (secToΓ sU1xP3 (rectP3 k) g)) = _
  rw [← hres]
  change U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (secPullback idPiU1_comp_sU1xP3 (le_of_eq hpre.symm) g)) = _
  rw [hpull]

/-- Pullback of `dtMulOmegaTK4 k hW c` along `idOmegaU1`: picks up factor `ζ₃` from `Ω_{T_K}`! -/
lemma deRhamPullback_idOmegaU1_dtMulOmegaTK4 (k : Fin 4) {V W : U1_x_TK.Opens}
    (hV : V ≤ rectOpen k) (hW : W ≤ rectOpen k) (hWV : W ≤ idOmegaU1 ⁻¹ᵁ V) (c : Sec sU1xTK V) :
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWV) 4 (dtMulOmegaTK4 k hV c) =
      dtMulOmegaTK4 k hW (zeta3K • secPullback idOmegaU1_comp_sU1xTK hWV c) := by
  apply Subtype.ext
  change deRhamAlgMap (secPullback idOmegaU1_comp_sU1xTK hWV)
      (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hV (tRect k))) *
        (c • (deRhamMap (secRes sU1xTK hV) 3 (omegaTK3Rect k)).1)) =
    ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hW (tRect k))) *
      ((zeta3K • secPullback idOmegaU1_comp_sU1xTK hWV c) •
        (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have hcomm : (secPullback idOmegaU1_comp_sU1xTK hWV).comp (secRes sU1xTK hV) =
      (secRes sU1xTK hW).comp (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) := by
    ext x
    change secPullback idOmegaU1_comp_sU1xTK hWV (secRes sU1xTK hV x) =
      secRes sU1xTK hW (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) x)
    rw [secPullback_secRes_apply, secRes_secPullback_apply]
  have ht : secPullback idOmegaU1_comp_sU1xTK hWV (secRes sU1xTK hV (tRect k)) = secRes sU1xTK hW (tRect k) := by
    have := AlgHom.congr_fun hcomm (tRect k)
    simpa only [AlgHom.comp_apply, tRect, secPullback_idOmegaU1_fromR1] using this
  have hOm : deRhamAlgMap (secPullback idOmegaU1_comp_sU1xTK hWV)
        (deRhamMap (secRes sU1xTK hV) 3 (omegaTK3Rect k)).1 =
      zeta3K • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1 := by
    have h1 := LinearMap.congr_fun
      (deRhamMap_comp (secPullback idOmegaU1_comp_sU1xTK hWV) (secRes sU1xTK hV) 3) (omegaTK3Rect k)
    have h2 := LinearMap.congr_fun
      (deRhamMap_comp (secRes sU1xTK hW)
        (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) 3) (omegaTK3Rect k)
    change (deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWV) 3
      (deRhamMap (secRes sU1xTK hV) 3 (omegaTK3Rect k))).1 = _
    rw [← LinearMap.comp_apply, ← h1, hcomm, h2, LinearMap.comp_apply,
      deRhamPullback_idOmegaU1_omegaTK3Rect k, map_smul]; rfl
  rw [ht, hOm, smul_comm (secPullback idOmegaU1_comp_sU1xTK hWV c) zeta3K, smul_assoc]

/-- Pullback of `dtMulOmegaP3 k hV c` along `idPiU1`: picks up factor `-(3 u²)` from `Ω_{ℙ³}`! -/
lemma deRhamPullback_idPiU1_dtMulOmegaP3 (k : Fin 4) {V : U1_x_P3.Opens} {W : U1_x_TK.Opens}
    (hV : V ≤ rectP3 k) (hW : W ≤ rectOpen k) (hWV : W ≤ idPiU1 ⁻¹ᵁ V) (c : Sec sU1xP3 V) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 hWV) 4 (dtMulOmegaP3 k hV c) =
      dtMulOmegaTK4 k hW (-(3 * secRes sU1xTK hW (uRect k) ^ 2 * secPullback idPiU1_comp_sU1xP3 hWV c)) := by
  apply Subtype.ext
  change deRhamAlgMap (secPullback idPiU1_comp_sU1xP3 hWV)
      (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xP3 hV (tP3 k))) *
        (c • (deRhamSecRes sU1xP3 hV 3 (omegaP3Rect k)).1)) =
    ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hW (tRect k))) *
      ((-(3 * secRes sU1xTK hW (uRect k) ^ 2 * secPullback idPiU1_comp_sU1xP3 hWV c)) •
        (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have hcomm : (secPullback idPiU1_comp_sU1xP3 hWV).comp (secRes sU1xP3 hV) =
      (secRes sU1xTK hW).comp (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) := by
    ext x
    change secPullback idPiU1_comp_sU1xP3 hWV (secRes sU1xP3 hV x) =
      secRes sU1xTK hW (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) x)
    rw [secPullback_secRes_apply, secRes_secPullback_apply]
  have ht : secPullback idPiU1_comp_sU1xP3 hWV (secRes sU1xP3 hV (tP3 k)) = secRes sU1xTK hW (tRect k) := by
    have := AlgHom.congr_fun hcomm (tP3 k)
    simpa only [AlgHom.comp_apply, tP3, tRect, secPullback_idPiU1_fromR1P3] using this
  have hOm : deRhamAlgMap (secPullback idPiU1_comp_sU1xP3 hWV)
        (deRhamSecRes sU1xP3 hV 3 (omegaP3Rect k)).1 =
      -((3 * secRes sU1xTK hW (uRect k) ^ 2) • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1) := by
    have h1 := LinearMap.congr_fun
      (deRhamMap_comp (secPullback idPiU1_comp_sU1xP3 hWV) (secRes sU1xP3 hV) 3) (omegaP3Rect k)
    have h2 := LinearMap.congr_fun
      (deRhamMap_comp (secRes sU1xTK hW)
        (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) 3) (omegaP3Rect k)
    change (deRhamMap (secPullback idPiU1_comp_sU1xP3 hWV) 3
      (deRhamMap (secRes sU1xP3 hV) 3 (omegaP3Rect k))).1 = _
    rw [← LinearMap.comp_apply, ← h1, hcomm, h2, LinearMap.comp_apply,
      deRhamPullback_idPiU1_omegaP3Rect k, map_neg]
    apply congrArg Neg.neg
    rw [deRhamMap_smul, map_mul, map_ofNat, map_pow]; rfl
  rw [ht, hOm, smul_neg, smul_smul, neg_smul, mul_comm (secPullback idPiU1_comp_sU1xP3 hWV c)]

/-- Canonical cohomology class of `bridge6Cocycle` in `H^7_{dR}(U₁ ×_K T_K / K)`. -/
def bridge6Class : H_dR sU1xTK ⟨cov24⟩ 7 :=
  H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
    ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed)

private lemma omega_avg_cubic_poly_alg {L A : Type*} [CommRing L] [CommRing A] [Algebra L A]
    (ζ : L) (hζ0 : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1)
    (φ : A →ₐ[L] A) (C U Q1 P4 : A)
    (hC : φ C = C) (hU : φ U = ζ • U) (hQ1 : φ Q1 = Q1) (hP4 : φ P4 = P4) :
    C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) +
      ζ • φ (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) +
      ζ • φ (ζ • φ (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4))) =
    3 * U ^ 2 * (-(Q1 * P4 * C)) := by
  have hω_poly : φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) =
      ((ζ ^ 3) • U ^ 3 - (ζ ^ 2) • (U ^ 2 * Q1) + ζ • (U * Q1 ^ 2)) * P4 := by
    simp only [map_mul, map_add, map_sub, map_pow, hU, hQ1, hP4, smul_pow, smul_mul_assoc]
  have hω2_poly : φ (φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) =
      ((ζ ^ 6) • U ^ 3 - (ζ ^ 4) • (U ^ 2 * Q1) + (ζ ^ 2) • (U * Q1 ^ 2)) * P4 := by
    rw [hω_poly]
    simp only [map_mul, map_add, map_sub, map_smul, map_pow, hU, hQ1, hP4,
      smul_pow, smul_mul_assoc, smul_smul]
    congr 2; congr 1
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
  have h1 : φ (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) =
      C * φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) := by rw [map_mul, hC]
  have h2 : φ (C * φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) =
      C * φ (φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) := by rw [map_mul, hC]
  rw [map_smul, h1, h2, hω2_poly, hω_poly]
  have hsmul : ∀ (r : L) (x : A), r • x = algebraMap L A r * x := fun r x => Algebra.smul_def r x
  simp only [hsmul]
  have ha0 : algebraMap L A ζ ^ 2 + algebraMap L A ζ + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (algebraMap L A), ← map_add, hζ0, map_zero]
  have ha3 : algebraMap L A ζ ^ 3 = 1 := by rw [← map_pow, hζ3, map_one]
  have ha4 : algebraMap L A (ζ ^ 4) = algebraMap L A ζ := by
    rw [show ζ ^ 4 = ζ ^ 3 * ζ by ring, hζ3, one_mul]
  have ha6 : algebraMap L A (ζ ^ 6) = 1 := by
    rw [show ζ ^ 6 = (ζ ^ 3) ^ 2 by ring, hζ3, one_pow, map_one]
  have ha2 : algebraMap L A (ζ ^ 2) = algebraMap L A ζ ^ 2 := map_pow _ _ _
  have ha3' : algebraMap L A (ζ ^ 3) = 1 := by rw [hζ3, map_one]
  rw [ha6, ha4, ha3', ha2]
  linear_combination
    C * P4 * ((U ^ 3 + U * Q1 ^ 2) * ha0 + (U * Q1 ^ 2 * algebraMap L A ζ - 2 * U ^ 2 * Q1) * ha3)

private lemma bridge6Art_omega_sum_apply_43_inj (S : ArtSysR1)
    (hf : S.f = gensArtR1) (α : Fin 4 → Fin 16)
    (hj : Function.Injective (fun r : Fin 4 => (e16.symm (α r)).1)) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter covArt16.open_ α
    let hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
    let W_P3 := opensInter S.covArt16P3.open_ α
    let hk0_P3 : W_P3 ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    let hWW_ω : W ≤ idOmegaU1 ⁻¹ᵁ W := fun _ hx =>
      (mem_opensInter _ _ _).mpr fun m =>
        (le_of_eq (idOmegaU1_preimage_covArt16 (α m)).symm) (opensInter_le covArt16.open_ α m hx)
    let hWW_π : W ≤ idPiU1 ⁻¹ᵁ W_P3 := fun _ hx =>
      (mem_opensInter _ _ _).mpr fun m =>
        (le_of_eq (idPiU1_preimage_covArt16P3 S hf (α m)).symm) (opensInter_le covArt16.open_ α m hx)
    let j : Fin 4 → Fin 4 := fun r => (e16.symm (α r)).1
    let huP3 : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0_P3 (dehomP3 k0 (S.g8 ((j r).natAdd 4)))) :=
      fun r => S.isUnit_g8_on_inter (ak := ((j r).natAdd 4, (e16.symm (α r)).2)) hk0_P3
        (opensInter_le S.covArt16P3.open_ α r)
    dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))) +
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        (dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
          (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)))) +
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        (deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
          (dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
            (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))))) =
      -(deRhamMap (secPullback idPiU1_comp_sU1xP3 hWW_π) 4
        (dtMulOmegaP3 k0 hk0_P3
          (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
            ∏ r : Fin 4, (huP3 r).unit⁻¹.1))) := by
  intro k0 W hk0 W_P3 hk0_P3 hWW_ω hWW_π j huP3
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
  have hσ_eq : ∀ r : Fin 4, σ r = j r := fun _ => rfl
  have hres_art_unit : ∀ c : Fin 4, IsUnit (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx c))) := by
    intro c
    have h1 := isUnit_cov6Gen_on_inter hk0 (opensInter_le covArt16.open_ α (σ.symm c))
    have hidx : (e16.symm (α (σ.symm c))).1 = c := by
      change j (σ.symm c) = c; rw [← hσ_eq]; exact σ.apply_symm_apply c
    simpa only [hidx] using h1
  have hu0 : IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) 0) := hres_art_unit 0
  have hu1 : IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) 1) := hres_art_unit 1
  have hu4 : IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) 4) := hres_art_unit 3
  have hu5 : IsUnit (secRes sU1xTK hk0 (q5Rect k0)) := hres_art_unit 2
  have hbr_eval : bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR (Sec sU1xTK W) j *
        (secRes sU1xTK hk0 (ftRect k0 1) *
          (secRes sU1xTK hk0 (fRect k0 3) * secRes sU1xTK hk0 (RRect k0)) *
          (hu0.unit⁻¹.1 * hu1.unit⁻¹.1 * hu4.unit⁻¹.1 * hu5.unit⁻¹.1)) := by
    dsimp only [bridge6Scalar]
    rw [bridge6_art_of_injective (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 (q5Rect k0))
      (secRes sU1xTK hk0 (wuRect k0)) hj hu0 hu1 hu4 hu5]
    simp only [Function.comp_apply]; ring
  rw [deRhamPullback_idOmegaU1_dtMulOmegaTK4 k0 hk0 hk0 hWW_ω,
    deRhamPullback_idOmegaU1_dtMulOmegaTK4 k0 hk0 hk0 hWW_ω,
    deRhamPullback_idPiU1_dtMulOmegaP3 k0 hk0_P3 hk0 hWW_π]
  have hneg : ∀ x : Sec sU1xTK W, -(dtMulOmegaTK4 k0 hk0 (-x)) = dtMulOmegaTK4 k0 hk0 x := fun x => by
    rw [show -(dtMulOmegaTK4 k0 hk0 (-x)) = (-1 : ℤ) • dtMulOmegaTK4 k0 hk0 (-x) by rw [neg_one_zsmul],
      ← dtMulOmegaTK4_zsmul]; congr 1; simp
  rw [hneg, ← dtMulOmegaTK4_add, ← dtMulOmegaTK4_add]
  congr 1
  let φω := secPullback idOmegaU1_comp_sU1xTK hWW_ω
  let φπ := secPullback idPiU1_comp_sU1xP3 hWW_π
  have hω_res : ∀ x : Sec sU1xTK (rectOpen k0),
      φω (secRes sU1xTK hk0 x) =
        secRes sU1xTK hk0 (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k0).symm) x) :=
    fun x => (secPullback_secRes_apply idOmegaU1_comp_sU1xTK hk0 hWW_ω x).trans
      (secRes_secPullback_apply idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k0).symm) hk0 x).symm
  have hπ_res : ∀ x : Sec sU1xP3 (rectP3 k0),
      φπ (secRes sU1xP3 hk0_P3 x) =
        secRes sU1xTK hk0 (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k0).symm) x) :=
    fun x => (secPullback_secRes_apply idPiU1_comp_sU1xP3 hk0_P3 hWW_π x).trans
      (secRes_secPullback_apply idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k0).symm) hk0 x).symm
  have hω_dehom : ∀ Q : MvPolynomial (Fin 4) R1, φω (secRes sU1xTK hk0 (dehom k0 Q)) = secRes sU1xTK hk0 (dehom k0 Q) :=
    fun Q => by rw [hω_res, secPullback_idOmegaU1_dehom]
  have hω_u : φω (secRes sU1xTK hk0 (uRect k0)) = zeta3K • secRes sU1xTK hk0 (uRect k0) := by
    rw [hω_res, secPullback_idOmegaU1_uRect, map_smul]
  have hω_ft1 : φω (secRes sU1xTK hk0 (ftRect k0 1)) = secRes sU1xTK hk0 (ftRect k0 1) := by
    rw [ftRect_one_eq]; exact hω_dehom _
  have hω_art : ∀ c : Fin 4, φω (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx c))) =
      secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx c)) := fun c => by
    rw [← dehom_gensArtR1]; exact hω_dehom _
  have hω_inv : ∀ c : Fin 4, φω (hres_art_unit c).unit⁻¹.1 = (hres_art_unit c).unit⁻¹.1 := fun c => by
    have h := congrArg φω (hres_art_unit c).val_inv_mul
    rw [map_mul, map_one, hω_art c] at h
    exact (hres_art_unit c).mul_right_cancel (h.trans (hres_art_unit c).val_inv_mul.symm)
  have hπ_dehom : ∀ Q : MvPolynomial (Fin 4) R1,
      φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 Q)) = secRes sU1xTK hk0 (dehom k0 Q) :=
    fun Q => by rw [hπ_res, secPullback_idPiU1_dehomP3]
  have hπ_inv : ∀ r : Fin 4, φπ (huP3 r).unit⁻¹.1 = (hres_art_unit (j r)).unit⁻¹.1 := fun r => by
    apply (hres_art_unit (j r)).mul_right_cancel
    rw [(hres_art_unit (j r)).val_inv_mul]
    have hgr : φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 (S.g8 ((j r).natAdd 4)))) =
        secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx (j r))) := by
      rw [S.g8_natAdd, hf, hπ_dehom, dehom_gensArtR1]
    rw [← hgr, ← map_mul, (huP3 r).val_inv_mul, map_one]
  have hprod_inv : φπ (∏ r : Fin 4, (huP3 r).unit⁻¹.1) =
      hu0.unit⁻¹.1 * hu1.unit⁻¹.1 * hu4.unit⁻¹.1 * hu5.unit⁻¹.1 := by
    rw [map_prod]
    simp_rw [hπ_inv]
    have hreind : ∏ r : Fin 4, (hres_art_unit (j r)).unit⁻¹.1 =
        ∏ c : Fin 4, (hres_art_unit c).unit⁻¹.1 :=
      Equiv.prod_comp σ (fun c => (hres_art_unit c).unit⁻¹.1)
    rw [hreind, Fin.prod_univ_four]
    have h0 : (hres_art_unit 0).unit⁻¹.1 = hu0.unit⁻¹.1 := rfl
    have h1 : (hres_art_unit 1).unit⁻¹.1 = hu1.unit⁻¹.1 := rfl
    have h2 : (hres_art_unit 2).unit⁻¹.1 = hu5.unit⁻¹.1 := rfl
    have h3 : (hres_art_unit 3).unit⁻¹.1 = hu4.unit⁻¹.1 := rfl
    rw [h0, h1, h2, h3]; ring
  set U := secRes sU1xTK hk0 (uRect k0)
  set Q1 := secRes sU1xTK hk0 (dehom k0 Q1_R1)
  set P4 := secRes sU1xTK hk0 (dehom k0 (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2))
  set FT := secRes sU1xTK hk0 (ftRect k0 1)
  set C := permDetR (Sec sU1xTK W) j * (FT * (hu0.unit⁻¹.1 * hu1.unit⁻¹.1 * hu4.unit⁻¹.1 * hu5.unit⁻¹.1))
  have hω_C : φω C = C := by
    dsimp only [C]
    rw [map_mul, permDetR_map_algHom, map_mul, hω_ft1, map_mul, map_mul, map_mul]
    have h0 : φω hu0.unit⁻¹.1 = hu0.unit⁻¹.1 := hω_inv 0
    have h1 : φω hu1.unit⁻¹.1 = hu1.unit⁻¹.1 := hω_inv 1
    have h4 : φω hu4.unit⁻¹.1 = hu4.unit⁻¹.1 := hω_inv 3
    have h5 : φω hu5.unit⁻¹.1 = hu5.unit⁻¹.1 := hω_inv 2
    rw [h0, h1, h4, h5]
  have hf3R : secRes sU1xTK hk0 (fRect k0 3) * secRes sU1xTK hk0 (RRect k0) =
      (U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4 := by
    dsimp only [fRect, RRect, U, Q1, P4]
    simp only [map_add, map_sub, map_mul, map_pow]; ring
  have hbr_C : bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) := by
    rw [hbr_eval, hf3R]; dsimp only [C]; ring
  have hω_Q1 : φω Q1 = Q1 := hω_dehom Q1_R1
  have hω_P4 : φω P4 = P4 := hω_dehom _
  rw [hbr_C]
  change C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) +
      zeta3K • φω (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) +
      zeta3K • φω (zeta3K • φω (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4))) =
    3 * U ^ 2 * φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
      ∏ r : Fin 4, (huP3 r).unit⁻¹.1)
  have hRHS_eq : φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
        ∏ r : Fin 4, (huP3 r).unit⁻¹.1) =
      -(Q1 * P4 * C) := by
    rw [map_mul (φπ), hprod_inv, hπ_dehom, map_mul, dehom_testNumR1P3,
      show dehom k0 (permDetR (MvPolynomial (Fin 4) R1) j) = permDetR (Sec sU1xTK (rectOpen k0)) j from
        permDetR_map (dehom k0) j,
      map_mul, map_mul, map_mul, map_neg, permDetR_map_algHom (secRes sU1xTK hk0) j]
    dsimp only [Q1, P4, FT, C]
    ring
  rw [hRHS_eq]
  exact omega_avg_cubic_poly_alg zeta3K zeta3K_sq_add_add_one zeta3K_cube φω C U Q1 P4
    hω_C hω_u hω_Q1 hω_P4

private lemma bridge6Art_omega_sum_apply_43 (S : ArtSysR1)
    (hf : S.f = gensArtR1)
    (hP : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4))
    (α : Fin 4 → Fin 16) :
    let bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7 :=
      (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle
    let Pω := pullbackChainMap idOmegaU1_comp_sU1xTK covArt16 covArt16 id
      (fun a => le_of_eq (idOmegaU1_preimage_covArt16 a).symm)
    let Pπ := pullbackChainMap idPiU1_comp_sU1xP3 covArt16 S.covArt16P3 id
      (fun a => le_of_eq (idPiU1_preimage_covArt16P3 S hf a).symm)
    bridge6Art 4 3 ⟨rfl⟩ α +
      (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α +
      (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      -((Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α) := by
  intro bridge6Art Pω Pπ
  let k0 := (e16.symm (α 0)).2
  let W := opensInter covArt16.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
  let W_P3 := opensInter S.covArt16P3.open_ α
  have hk0_P3 : W_P3 ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
  have hWW_ω : W ≤ idOmegaU1 ⁻¹ᵁ W := by
    intro x hx
    change idOmegaU1 x ∈ opensInter covArt16.open_ α
    rw [mem_opensInter]
    intro m
    exact (le_of_eq (idOmegaU1_preimage_covArt16 (α m)).symm) (opensInter_le covArt16.open_ α m hx)
  have hWW_π : W ≤ idPiU1 ⁻¹ᵁ W_P3 := by
    intro x hx
    change idPiU1 x ∈ opensInter S.covArt16P3.open_ α
    rw [mem_opensInter]
    intro m
    exact (le_of_eq (idPiU1_preimage_covArt16P3 S hf (α m)).symm) (opensInter_le covArt16.open_ α m hx)
  have hb0 : bridge6Art 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (e16.symm (α 0)).1) (artIdx (e16.symm (α 1)).1)
        (artIdx (e16.symm (α 2)).1) (artIdx (e16.symm (α 3)).1)) :=
    bridge6Cocycle_restrict_covArt16_apply α
  have hPω1 : (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4 (bridge6Art 4 3 ⟨rfl⟩ α) := rfl
  have hPω2 : (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        ((Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α) := rfl
  have hPπ1 : (Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      deRhamMap (secPullback idPiU1_comp_sU1xP3 hWW_π) 4 (S.artCocycle16P3 testNumR1P3 4 3 ⟨rfl⟩ α) := rfl
  rw [hPω2, hPω1, hPπ1, hb0, S.artCocycle16P3_apply_43 testNumR1P3 hP α]
  let j : Fin 4 → Fin 4 := fun r => (e16.symm (α r)).1
  have huP3 : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0_P3 (dehomP3 k0 (S.g8 ((j r).natAdd 4)))) :=
    fun r => S.isUnit_g8_on_inter (ak := ((j r).natAdd 4, (e16.symm (α r)).2)) hk0_P3
      (opensInter_le S.covArt16P3.open_ α r)
  rw [S.matScalar_eq_of_isUnit testNumR1P3 k0 hk0_P3 (fun r => (j r).natAdd 4) huP3,
    S.detQ8_natAdd j]
  by_cases hj : Function.Injective j
  · exact bridge6Art_omega_sum_apply_43_inj S hf α hj
  · have hbr0 : bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0 := by
      dsimp only [bridge6Scalar]
      rw [bridge6_art_eq_zero_of_not_injective _ _ _ hj, mul_zero, zero_mul]
    have hpdet0 : permDetR (MvPolynomial (Fin 4) R1) j = 0 := permDetR_eq_zero_of_not_injective hj
    have hL0 : dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))) = 0 := by
      rw [hbr0, dtMulOmegaTK4_zero]
    have hR0 : dtMulOmegaP3 k0 hk0_P3
        (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
          ∏ r : Fin 4, (huP3 r).unit⁻¹.1) = 0 := by
      rw [hpdet0, mul_zero, map_zero (dehomP3 k0), map_zero (secRes sU1xP3 hk0_P3), zero_mul, dtMulOmegaP3_zero]
    have hmω : deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4 0 = 0 := LinearMap.map_zero _
    have hmπ : deRhamMap (secPullback idPiU1_comp_sU1xP3 hWW_π) 4 0 = 0 := LinearMap.map_zero _
    rw [hL0, hR0, hmω, hmω, hmπ, add_zero, add_zero, neg_zero]

private lemma mem_boundaries_of_sub_eq_zero {C : KComplex.{0, 0} K} {n : ℤ}
    {x y : C.cycles n} (h : x.1 = y.1) : x - y ∈ C.boundariesInCycles n := by
  have hxy : x = y := Subtype.ext h
  rw [hxy, sub_self]; exact zero_mem _

/-- **Master `ω_T`-Average Identity:**
In `H^7_{dR}(U₁ ×_K T_K / K)`,
`[bridge6] + idOmegaU1^* [bridge6] + (idOmegaU1^*)² [bridge6] = - idPiU1^* [artClassU1xP3 testNumR1P3]`! -/
theorem bridge6Class_omega_sum_eq_neg_idPiU1_artClass (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4) :
    bridge6Class +
      H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class +
      H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7
        (H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class) =
      -(H_dR_pullback idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ 7
        (S.artClassU1xP3 testNumR1P3 (by rw [hd]; exact testNumR1P3_isHomogeneous))) := by
  have hP : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) := by
    rw [hd]; exact testNumR1P3_isHomogeneous
  let br0 : (cechDeRhamComplex sU1xTK cov24).obj (Int.ofNat 7) := bridge6Cocycle
  let bridge6Art : (cechDeRhamComplex sU1xTK covArt16).obj (Int.ofNat 7) :=
    (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) br0
  have hbridge6Art_closed : (cechDeRhamComplex sU1xTK covArt16).d (Int.ofNat 7) bridge6Art = 0 := by
    have hcomm := LinearMap.congr_fun
      ((refinementMap sU1xTK cov24 covArt16 ρArt hρArt).comm (Int.ofNat 7)) br0
    have hzero : (cechDeRhamComplex sU1xTK cov24).d (Int.ofNat 7) br0 = 0 := bridge6Cocycle_closed
    change ((cechDeRhamComplex sU1xTK covArt16).d (Int.ofNat 7) ∘ₗ
      (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7)) br0 = 0
    rw [hcomm, LinearMap.comp_apply, hzero, map_zero]
  have hbr_eq : bridge6Class = H_dR_equiv sU1xTK ⟨cov24⟩ covArt16 7
      ((cechDeRhamComplex sU1xTK covArt16).mkH 7 bridge6Art hbridge6Art_closed) := by
    have h1 := LinearEquiv.congr_fun
      (H_dR_equiv_comp_coverIso sU1xTK ⟨cov24⟩ cov24 covArt16 7)
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed)
    refine h1.symm.trans ?_
    simp only [LinearEquiv.trans_apply]
    congr 1
    exact (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sU1xTK cov24 covArt16 ρArt hρArt 7)
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed)).symm
  let Pω := pullbackChainMap idOmegaU1_comp_sU1xTK covArt16 covArt16 id
    (fun a => le_of_eq (idOmegaU1_preimage_covArt16 a).symm)
  let Pπ := pullbackChainMap idPiU1_comp_sU1xP3 covArt16 S.covArt16P3 id
    (fun a => le_of_eq (idPiU1_preimage_covArt16P3 S hf a).symm)
  have hcochain :
      bridge6Art + Pω.f (Int.ofNat 7) bridge6Art + Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) =
        -(Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3)) := by
    funext p q hpq
    by_cases h43 : p = 4 ∧ q = 3
    · rcases h43 with ⟨rfl, rfl⟩
      funext α
      exact bridge6Art_omega_sum_apply_43 S hf hP α
    · funext α
      have hbr0 : (bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
        have href := refinementMap_apply sU1xTK cov24 covArt16 ρArt hρArt 7 p q hpq bridge6Cocycle α
        change (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle p q hpq α = 0
        rw [href, bridge6Cocycle_apply_eq_zero_of_ne hpq h43]
        exact map_zero (deRhamSecRes sU1xTK _ p)
      have hart0 : S.artCocycle16P3 testNumR1P3 p q hpq α = 0 := by
        have href := refinementMap_apply sU1xP3 S.cov32 S.covArt16P3 ArtSysR1.ρArt S.hρArt 7 p q hpq
          (S.matCocycle32 testNumR1P3) α
        change (refinementMap sU1xP3 S.cov32 S.covArt16P3 ArtSysR1.ρArt S.hρArt).f (Int.ofNat 7)
          (S.matCocycle32 testNumR1P3) p q hpq α = 0
        rw [href, S.matCocycle32_apply_eq_zero_of_ne testNumR1P3 hpq h43]
        exact map_zero (deRhamSecRes sU1xP3 _ p)
      have hPω1 : (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
        change deRhamMap _ p ((bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α) = 0
        rw [hbr0, map_zero]
      have hPω2 : (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
            (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
        change deRhamMap _ p ((Pω.f (Int.ofNat 7) bridge6Art :
          (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α) = 0
        rw [hPω1, map_zero]
      have hPπ1 : (Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
            (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
        change deRhamMap _ p (S.artCocycle16P3 testNumR1P3 p q hpq α) = 0
        rw [hart0, map_zero]
      change (bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α +
          (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α +
          (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
            (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α =
        -((Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
          (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α)
      rw [hbr0, hPω1, hPω2, hPπ1, add_zero, add_zero, neg_zero]
  rw [hbr_eq, S.artClassU1xP3_eq_artCocycle16P3 testNumR1P3 hP]
  rw [H_dR_pullback_eq_pullbackChainMap idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ covArt16 covArt16 id
      (fun a => le_of_eq (idOmegaU1_preimage_covArt16 a).symm) 7,
    H_dR_pullback_eq_pullbackChainMap idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ covArt16 S.covArt16P3 id
      (fun a => le_of_eq (idPiU1_preimage_covArt16P3 S hf a).symm) 7]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    ← map_add, ← map_neg]
  congr 1
  refine (Submodule.Quotient.eq _).mpr (mem_boundaries_of_sub_eq_zero ?_)
  let art16 : (cechDeRhamComplex sU1xP3 S.covArt16P3).obj (Int.ofNat 7) := S.artCocycle16P3 testNumR1P3
  change bridge6Art + Pω.f (Int.ofNat 7) bridge6Art + Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) =
    Pπ.f (Int.ofNat 7) (-art16)
  rw [map_neg]
  exact hcochain

end MatrixEulerCocycleU1xP3

/-! ## Part 4: Standard Euler Cup Expansion & Master Künneth Pushforward -/

section StdEulerAndKunnethPushforward

/-! ### Part 4a: 1-Form Cocycle `r1OneFormCocycle` on `U₁` -/

/-- Global 1-form `c • dt` on `curveU1` for any `c : R1`. -/
def r1OneFormSec (c : R1) : deRhamSec (curveU1.ι ≫ sC) ⊤ 1 :=
  ⟨r1SecEquiv c • ExteriorAlgebra.ι (Sec (curveU1.ι ≫ sC) ⊤)
      (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1)),
    Submodule.smul_mem _ _ (by simp)⟩

/-- Total 1-cocycle `c • dt` in bidegree `(1, 0)` on `curveU1Cover1`. -/
def r1OneFormCocycle (c : R1) : (cechDeRhamBicomplex (curveU1.ι ≫ sC) curveU1Cover1).totObj 1 :=
  fun p q _ =>
    if h : p = 1 ∧ q = 0 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      exact deRhamSecRes (curveU1.ι ≫ sC) (opensInter_le curveU1Cover1.open_ α 0) 1 (r1OneFormSec c)
    else 0

lemma r1OneFormCocycle_eq_zero_of_ne (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1))
    (hne : ¬ (p = 1 ∧ q = 0)) :
    (r1OneFormCocycle c p q hpq : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ p q) = 0 := by
  unfold r1OneFormCocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma r1OneFormCocycle_apply_eq_zero_of_ne (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1))
    (hne : ¬ (p = 1 ∧ q = 0)) (α : Fin (q + 1) → Fin curveU1Cover1.m) :
    r1OneFormCocycle c p q hpq α = 0 :=
  congrFun (r1OneFormCocycle_eq_zero_of_ne c hpq hne) α

lemma r1OneFormCocycle_closed (c : R1) :
    (cechDeRhamBicomplex (curveU1.ι ≫ sC) curveU1Cover1).totD 1 (r1OneFormCocycle c) = 0 := by
  funext p q hpq
  have hpq' : p + q = 2 := hpq.down
  by_cases h20 : p = 2 ∧ q = 0
  · rcases h20 with ⟨rfl, rfl⟩
    funext α
    change deRhamDiff K _ 1 (r1OneFormCocycle c 1 0 ⟨rfl⟩ α) + 0 = 0
    rw [add_zero]
    unfold r1OneFormCocycle
    simp only [and_self, ↓reduceDIte]
    rw [← deRhamMap_diff]
    suffices hd0 : deRhamDiff K (Sec (curveU1.ι ≫ sC) ⊤) 1 (r1OneFormSec c) = 0 by
      rw [hd0, map_zero]
    apply Subtype.ext
    change deRhamTotalDiff K (Sec (curveU1.ι ≫ sC) ⊤)
      (r1SecEquiv c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (r1SecEquiv tParamR1))) = 0
    rw [deRhamTotalDiff_smul, deRhamTotalDiff_ι_D, smul_zero, add_zero]
    have hDc : KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv c) =
        r1SecEquiv (derR1 c) • KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1) := by
      change KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv.toAlgHom c) = _
      rw [← kaehlerMap_D r1SecEquiv.toAlgHom c, kaehler_D_R1 c, kaehlerMap_smul, kaehlerMap_D]; rfl
    change ExteriorAlgebra.ι _ (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv c)) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1)) = 0
    rw [hDc, map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]
  · by_cases h11 : p = 1 ∧ q = 1
    · rcases h11 with ⟨rfl, rfl⟩
      funext α
      have h0 : r1OneFormCocycle c 0 1 ⟨rfl⟩ α = 0 :=
        r1OneFormCocycle_apply_eq_zero_of_ne c ⟨rfl⟩ (by decide) α
      change deRhamDiff K _ 0 (r1OneFormCocycle c 0 1 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (1 : ℕ) • cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 1 0
          (r1OneFormCocycle c 1 0 ⟨rfl⟩) α = 0
      rw [h0]
      simp only [map_zero, zero_add]
      suffices hcech : cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 1 0
          (r1OneFormCocycle c 1 0 ⟨rfl⟩) α = 0 by rw [hcech, smul_zero]
      change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
        deRhamSecRes (curveU1.ι ≫ sC) (opensInter_le_face curveU1Cover1.open_ α i) 1
          (r1OneFormCocycle c 1 0 ⟨rfl⟩ (α ∘ i.succAbove)) = 0
      rw [Fin.sum_univ_two]
      unfold r1OneFormCocycle
      simp only [and_self, ↓reduceDIte, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        one_zsmul, neg_one_zsmul]
      simp_rw [← LinearMap.comp_apply, deRhamSecRes_comp]
      exact add_neg_cancel _
    · cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 0 q'
              (r1OneFormCocycle c 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (r1OneFormCocycle_apply_eq_zero_of_ne c ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec (curveU1.ι ≫ sC) (opensInter curveU1Cover1.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 0 q'
              (r1OneFormCocycle c 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' => omega

/-- Cohomology class `[c • dt] ∈ H¹_{dR}(U₁ / K)`. -/
def r1OneFormClass (c : R1) : H_dR (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ 1 :=
  H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 1
    ((cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).mkH 1 (r1OneFormCocycle c) (r1OneFormCocycle_closed c))

lemma r1OneFormClass_zero : r1OneFormClass 0 = 0 := by
  unfold r1OneFormClass
  rw [← map_zero (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 1)]
  congr 1
  refine (Submodule.Quotient.eq _).mpr ?_
  have h0 : r1OneFormCocycle 0 = 0 := by
    funext p q hpq α
    by_cases h : p = 1 ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩
      have hs0 : r1OneFormSec 0 = 0 := by
        apply Subtype.ext; change r1SecEquiv 0 • _ = 0; rw [map_zero, zero_smul]
      change deRhamSecRes (curveU1.ι ≫ sC) (opensInter_le curveU1Cover1.open_ α 0) 1 (r1OneFormSec 0) = 0
      rw [hs0, map_zero]
    · exact r1OneFormCocycle_apply_eq_zero_of_ne 0 hpq h α
  have hsub0 : (⟨r1OneFormCocycle 0, r1OneFormCocycle_closed 0⟩ :
      (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).cycles 1) - 0 = 0 := by
    apply Subtype.ext
    change (r1OneFormCocycle 0 : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj 1) - 0 = 0
    rw [sub_zero]; exact h0
  change (⟨r1OneFormCocycle 0, r1OneFormCocycle_closed 0⟩ :
    (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).cycles 1) - 0 ∈ _
  rw [hsub0]; exact zero_mem _

/-! ### Part 4b: Standard Monomial Euler 6-Cocycle `stdEulerCocycle` on `ℙ³_K` -/

/-- Diagonal residue exponent `(N - 1, N - 1, N - 1, N - 1)`. -/
def diagExpP3 (N : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => N - 1

lemma diagExpP3_apply (N : ℕ) (j : Fin 4) : diagExpP3 N j = N - 1 := rfl

lemma sum_diagExpP3 {N : ℕ} (hN : 1 ≤ N) : ∑ j : Fin 4, diagExpP3 N j = 4 * N - 4 := by
  rw [Fin.sum_univ_four]
  simp only [diagExpP3_apply]
  omega

/-- On `p3Open k`, every Kähler differential is generated by `D(p3ChartSecEquiv k (p3CoordAlg k j))`. -/
private lemma kaehler_span_p3Open (k : Fin 4) (a : Sec sP3 (p3Open k)) :
    KaehlerDifferential.D K (Sec sP3 (p3Open k)) a ∈
      Submodule.span (Sec sP3 (p3Open k))
        (Set.range fun j : Fin 4 => KaehlerDifferential.D K (Sec sP3 (p3Open k))
          (p3ChartSecEquiv k (p3CoordAlg k j))) := by
  let A := Sec sP3 (p3Open k)
  let M := Submodule.span A (Set.range fun j : Fin 4 =>
    KaehlerDifferential.D K A (p3ChartSecEquiv k (p3CoordAlg k j)))
  let subA : Subalgebra K A :=
    { carrier := {x : A | KaehlerDifferential.D K A x ∈ M}
      mul_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x * y) ∈ M
        rw [Derivation.leibniz]; exact M.add_mem (M.smul_mem x hy) (M.smul_mem y hx)
      one_mem' := by change KaehlerDifferential.D K A 1 ∈ M; rw [Derivation.map_one_eq_zero]; exact M.zero_mem
      add_mem' := fun {x y} hx hy => by change KaehlerDifferential.D K A (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change KaehlerDifferential.D K A 0 ∈ M; rw [map_zero]; exact M.zero_mem
      algebraMap_mem' := fun c => by
        change KaehlerDifferential.D K A (algebraMap K A c) ∈ M; rw [Derivation.map_algebraMap]; exact M.zero_mem }
  have ha : a = p3ChartSecEquiv k ((p3ChartSecEquiv k).symm a) := ((p3ChartSecEquiv k).apply_symm_apply a).symm
  rw [ha]
  have hmem := p3ChartRing_mem_adjoin k ((p3ChartSecEquiv k).symm a)
  refine Algebra.adjoin_induction ?_
    (fun c => by rw [AlgEquiv.commutes]; exact subA.algebraMap_mem c)
    (fun x y _ _ hx hy => by rw [map_add]; exact subA.add_mem hx hy)
    (fun x y _ _ hx hy => by rw [map_mul]; exact subA.mul_mem hx hy) hmem
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Vertical `d_dR` vanishes on every multiple of `omegaP3_P3 k` over any localization of `p3Open k`. -/
lemma totDiff_omegaP3_P3_of_isLocalization (k : Fin 4) {W : P3_K.Opens} (hW : W ≤ p3Open k)
    (g : Sec sP3 (p3Open k))
    (hloc : letI : Algebra (Sec sP3 (p3Open k)) (Sec sP3 W) := (secRes sP3 hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sP3 W))
    (c : Sec sP3 W) :
    deRhamTotalDiff K (Sec sP3 W) (c • (deRhamSecRes sP3 hW 3 (omegaP3_P3 k)).1) = 0 := by
  let A := Sec sP3 W
  let res := secRes sP3 hW
  let dy : Fin 4 → ExteriorAlgebra A (KaehlerDifferential K A) :=
    fun j => ExteriorAlgebra.ι A (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k j))))
  have hdy_k : dy k = 0 := by
    dsimp only [dy]; rw [p3CoordAlg_self, map_one, map_one, Derivation.map_one_eq_zero, map_zero]
  have hω_eq : (deRhamSecRes sP3 hW 3 (omegaP3_P3 k)).1 =
      ((-1 : K) ^ k.1) • (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) := by
    change deRhamAlgMap res (omegaP3_P3 k).1 = _
    change deRhamAlgMap res (((-1 : K) ^ k.1) • _) = _
    simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
    rfl
  have hdy_sq : ∀ j : Fin 4, dy j * dy j = 0 := fun j => ExteriorAlgebra.ι_sq_zero _
  have hanti : ∀ x y : KaehlerDifferential K A,
      ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
    fun x y => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  have hkill_dy : ∀ j : Fin 4,
      dy j * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk; rw [hdy_k, zero_mul]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk
      subst hr
      fin_cases r
      · change dy (k.succAbove 0) * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0
        rw [← mul_assoc, ← mul_assoc, hdy_sq, zero_mul, zero_mul]
      · change dy (k.succAbove 1) * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0
        rw [← mul_assoc, ← mul_assoc, hanti (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1))))) _,
          neg_mul, mul_assoc (dy (k.succAbove 0)), hdy_sq, mul_zero, neg_zero, zero_mul]
      · change dy (k.succAbove 2) * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0
        rw [← mul_assoc, ← mul_assoc, hanti (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2))))) _,
          neg_mul, mul_assoc (dy (k.succAbove 0)), hanti (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2))))) _,
          mul_neg, neg_neg, mul_assoc (dy (k.succAbove 0)), mul_assoc (dy (k.succAbove 1)),
          hdy_sq, mul_zero, mul_zero]
  have hD_kill : ∀ a : A,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) *
        (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0 := by
    let Z : Submodule A (KaehlerDifferential K A) :=
      { carrier := {ω | ExteriorAlgebra.ι A ω *
          (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          change ExteriorAlgebra.ι A (x + y) * _ = 0
          rw [map_add, add_mul, hx, hy, add_zero]
        smul_mem' := fun r {x} hx => by
          change ExteriorAlgebra.ι A (r • x) * _ = 0
          rw [map_smul, smul_mul_assoc, hx, smul_zero] }
    have hres_mem : ∀ x : Sec sP3 (p3Open k), KaehlerDifferential.D K A (res x) ∈ Z := by
      intro x
      have hx := kaehler_span_p3Open k x
      rw [← kaehlerMap_D res x]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩; rw [kaehlerMap_D]; exact hkill_dy j
      · rw [map_zero]; exact Z.zero_mem
      · intro u v _ _ hu hv; rw [map_add]; exact Z.add_mem hu hv
      · intro r u _ hu; rw [kaehlerMap_smul]; exact Z.smul_mem (res r) hu
    intro a
    let _ : Algebra (Sec sP3 (p3Open k)) A := res.toRingHom.toAlgebra
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (M := Submonoid.powers g) (S := A) a
    have ha_eq : res s.1 * a = res x := by rw [mul_comm]; exact hxs
    have hDa := congrArg (KaehlerDifferential.D K A) ha_eq
    rw [Derivation.leibniz] at hDa
    have hs_unit : IsUnit (res s.1) := IsLocalization.map_units (S := A) s
    have hD_prod : res s.1 • KaehlerDifferential.D K A a ∈ Z := by
      have hsub : res s.1 • KaehlerDifferential.D K A a =
          KaehlerDifferential.D K A (res x) - a • KaehlerDifferential.D K A (res s.1) := by
        rw [← hDa]; abel
      rw [hsub]
      exact Z.sub_mem (hres_mem x) (Z.smul_mem a (hres_mem s.1))
    have hfinal := Z.smul_mem hs_unit.unit⁻¹.1 hD_prod
    rwa [smul_smul, hs_unit.val_inv_mul, one_smul] at hfinal
  have hd_dy : ∀ j : Fin 4, deRhamTotalDiff K A (dy j) = 0 := fun j =>
    deRhamTotalDiff_ι_D K A (res (p3ChartSecEquiv k (p3CoordAlg k j)))
  have hd_prod : deRhamTotalDiff K A (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0 := by
    rw [deRhamTotalDiff_mul, deRhamTotalDiff_mul, hd_dy, hd_dy, hd_dy]; simp
  rw [hω_eq, smul_comm c ((-1 : K) ^ k.1), map_smul, deRhamTotalDiff_smul, hd_prod, smul_zero, add_zero]
  change ((-1 : K) ^ k.1) • (ExteriorAlgebra.ι A (KaehlerDifferential.D K A c) *
    (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
  rw [hD_kill c, smul_zero]

lemma p3StdCover_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    ∃ g : Sec sP3 (p3Open (α 0)),
      letI : Algebra (Sec sP3 (p3Open (α 0))) (Sec sP3 (opensInter p3StdCover.open_ α)) :=
        (secRes sP3 (opensInter_le p3StdCover.open_ α 0)).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sP3 (opensInter p3StdCover.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_p3Open (α 0))
    (fun i => p3StdCover.open_ (α i))
    (fun i => ⟨p3ChartSecEquiv (α 0) (p3CoordAlg (α 0) (α i)), p3Open_inf_eq_basicOpen (α 0) (α i)⟩)
    (le_refl _)

lemma isUnit_p3Coord_on_inter {k0 ℓ : Fin 4} {W : P3_K.Opens}
    (hk0 : W ≤ p3Open k0) (hℓ : W ≤ p3Open ℓ) :
    IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ))) := by
  obtain ⟨hL_inv, _⟩ := p3Chart_overlap k0 ℓ
  have hW : W ≤ p3Open k0 ⊓ p3Open ℓ := le_inf hk0 hℓ
  have hmul := congrArg (secRes sP3 hW) hL_inv
  rw [map_mul, map_one] at hmul
  have hc1 : secRes sP3 hW (secRes sP3 inf_le_right (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k0))) =
      secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k0)) :=
    AlgHom.congr_fun (secRes_comp sP3 hW inf_le_right) _
  have hc2 : secRes sP3 hW (secRes sP3 inf_le_left (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ))) =
      secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ)) :=
    AlgHom.congr_fun (secRes_comp sP3 hW inf_le_left) _
  rw [hc1, hc2] at hmul
  exact ⟨⟨_, _, by rwa [mul_comm], hmul⟩, rfl⟩

/-- Standard monomial Euler scalar `permDetR α * ∏_j x_j^{e_j} / ∏_r x_{α r}^N` on `W ≤ p3Open k`. -/
def stdEulerScalar (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4) : Sec sP3 W :=
  open Classical in
  if hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N) then
    (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
      ∏ r : Fin 4, (hu r).unit⁻¹.1
  else 0

lemma stdEulerScalar_eq_of_isUnit (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    stdEulerScalar N e k hW α =
      (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1 := by
  unfold stdEulerScalar
  exact dite_eq_left hu

lemma stdEulerScalar_res (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W V : P3_K.Opens}
    (hW : W ≤ p3Open k) (hVW : V ≤ W) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    secRes sP3 hVW (stdEulerScalar N e k hW α) = stdEulerScalar N e k (hVW.trans hW) α := by
  have hcomp : ∀ x, secRes sP3 hVW (secRes sP3 hW x) = secRes sP3 (hVW.trans hW) x :=
    fun x => AlgHom.congr_fun (secRes_comp sP3 hVW hW) x
  have huV : ∀ r : Fin 4, IsUnit (secRes sP3 (hVW.trans hW) (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N) := fun r => by
    rw [← hcomp, ← map_pow]; exact (hu r).map (secRes sP3 hVW).toRingHom
  rw [stdEulerScalar_eq_of_isUnit N e k hW α hu, stdEulerScalar_eq_of_isUnit N e k (hVW.trans hW) α huV,
    map_mul, map_mul, permDetR_map_algHom (secRes sP3 hVW), map_prod, map_prod]
  refine congrArg₂ (· * ·)
    (congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => by rw [map_pow, hcomp]))
    (Finset.prod_congr rfl fun r _ => ?_)
  have hmul := congrArg (secRes sP3 hVW) (hu r).val_inv_mul
  rw [map_mul, map_pow, hcomp, map_one] at hmul
  exact (huV r).mul_right_cancel (hmul.trans (huV r).val_inv_mul.symm)

lemma stdEulerForm_chart_change {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) (k ℓ : Fin 4) {W : P3_K.Opens}
    (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) (α : Fin 4 → Fin 4) :
    stdEulerScalar N e ℓ hℓ α • deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      stdEulerScalar N e k hk α • deRhamSecRes sP3 hk 3 (omegaP3_P3 k) := by
  rw [omegaP3_P3_chart_change k ℓ hk hℓ, smul_smul]
  congr 1
  obtain ⟨hL_inv0, hcoord0⟩ := p3Chart_overlap k ℓ
  have hW : W ≤ p3Open k ⊓ p3Open ℓ := le_inf hk hℓ
  have hck : ∀ x, secRes sP3 hW (secRes sP3 inf_le_left x) = secRes sP3 hk x :=
    fun x => AlgHom.congr_fun (secRes_comp sP3 hW inf_le_left) x
  have hcℓ : ∀ x, secRes sP3 hW (secRes sP3 inf_le_right x) = secRes sP3 hℓ x :=
    fun x => AlgHom.congr_fun (secRes_comp sP3 hW inf_le_right) x
  set L := secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
  set Linv := secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
  have hL_inv : L * Linv = 1 := by
    have h := congrArg (secRes sP3 hW) hL_inv0
    simpa only [map_mul, map_one, hck, hcℓ] using h
  have hLinv_L : Linv * L = 1 := by rwa [mul_comm]
  have hL_unit : IsUnit L := ⟨⟨L, Linv, hL_inv, hLinv_L⟩, rfl⟩
  have hcoord : ∀ j : Fin 4, secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)) := fun j => by
    have h := congrArg (secRes sP3 hW) (hcoord0 j)
    simpa only [map_mul, hck, hcℓ] using h
  have hu_iff : (∀ r : Fin 4, IsUnit (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ (α r))) ^ N)) ↔
      (∀ r : Fin 4, IsUnit (secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) := by
    constructor
    · intro h r; have hr := h r; rw [hcoord (α r), mul_pow] at hr; exact (IsUnit.mul_iff.mp hr).2
    · intro h r; rw [hcoord (α r), mul_pow]; exact (hL_unit.pow N).mul (h r)
  by_cases huk : ∀ r : Fin 4, IsUnit (secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)
  · have huℓ : ∀ r : Fin 4, IsUnit (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ (α r))) ^ N) := hu_iff.mpr huk
    rw [stdEulerScalar_eq_of_isUnit N e ℓ hℓ α huℓ, stdEulerScalar_eq_of_isUnit N e k hk α huk]
    have hnum : (∏ j : Fin 4, secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) ^ e j) =
        L ^ (4 * N - 4) * ∏ j : Fin 4, secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j := by
      simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
    have hinv : ∀ r : Fin 4, (huℓ r).unit⁻¹.1 = Linv ^ N * (huk r).unit⁻¹.1 := fun r => by
      apply (huℓ r).mul_right_cancel
      rw [(huℓ r).val_inv_mul, hcoord (α r), mul_pow]
      symm
      calc Linv ^ N * (huk r).unit⁻¹.1 *
            (L ^ N * secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)
          = (Linv * L) ^ N *
              ((huk r).unit⁻¹.1 * secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N) := by
            rw [mul_pow]; ring
        _ = 1 := by rw [hLinv_L, one_pow, (huk r).val_inv_mul, mul_one]
    have hden : (∏ r : Fin 4, (huℓ r).unit⁻¹.1) =
        Linv ^ (4 * N) * ∏ r : Fin 4, (huk r).unit⁻¹.1 := by
      simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm N 4]
    rw [hnum, hden]
    have hLcancel : L ^ (4 * N - 4) * Linv ^ (4 * N) * L ^ 4 = 1 := by
      calc L ^ (4 * N - 4) * Linv ^ (4 * N) * L ^ 4
          = (L ^ (4 * N - 4) * L ^ 4) * Linv ^ (4 * N) := by ring
        _ = L ^ (4 * N) * Linv ^ (4 * N) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = (L * Linv) ^ (4 * N) := (mul_pow _ _ _).symm
        _ = 1 := by rw [hL_inv, one_pow]
    linear_combination
      ((permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (huk r).unit⁻¹.1) * hLcancel
  · have huℓ : ¬ ∀ r : Fin 4, IsUnit (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ (α r))) ^ N) :=
      fun h => huk (hu_iff.mp h)
    unfold stdEulerScalar
    simp only [huℓ, huk, ↓reduceDIte, zero_mul]

/-- **Standard Monomial Euler 6-Cocycle on `ℙ³_K` (`p3StdCover`):** supported in `(3, 3)`. -/
def stdEulerCocycle (N : ℕ) (e : Fin 4 →₀ ℕ) : (cechDeRhamBicomplex sP3 p3StdCover).totObj 6 :=
  fun p q _ =>
    if h : p = 3 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      exact stdEulerScalar N e (α 0) (opensInter_le p3StdCover.open_ α 0) α •
        deRhamSecRes sP3 (opensInter_le p3StdCover.open_ α 0) 3 (omegaP3_P3 (α 0))
    else 0

lemma stdEulerCocycle_eq_zero_of_ne (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 3 ∧ q = 3)) :
    (stdEulerCocycle N e p q hpq : cechObj sP3 p3StdCover.open_ p q) = 0 := by
  unfold stdEulerCocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma stdEulerCocycle_apply_eq_zero_of_ne (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 3 ∧ q = 3)) (α : Fin (q + 1) → Fin p3StdCover.m) :
    stdEulerCocycle N e p q hpq α = 0 :=
  congrFun (stdEulerCocycle_eq_zero_of_ne N e hpq hne) α

/-- **`stdEulerCocycle` is Closed (`totD 6 = 0`) for any `N ≥ 1` and `∑ e_j = 4 N - 4`!** -/
theorem stdEulerCocycle_closed {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    (cechDeRhamBicomplex sP3 p3StdCover).totD 6 (stdEulerCocycle N e) = 0 := by
  funext p q hpq
  have hpq' : p + q = 7 := hpq.down
  by_cases h43 : p = 4 ∧ q = 3
  · rcases h43 with ⟨rfl, rfl⟩
    funext α
    have h0c : cechDiff sP3 p3StdCover.open_ 4 2 (stdEulerCocycle N e 4 2 ⟨rfl⟩) α = 0 :=
      cechDiff_eq_zero_of_apply_eq_zero_P3 (stdEulerCocycle_apply_eq_zero_of_ne N e ⟨rfl⟩ (by decide)) α
    change deRhamDiff K _ 3 (stdEulerCocycle N e 3 3 ⟨rfl⟩ α) +
      (-1 : ℤ) ^ (4 : ℕ) • cechDiff sP3 p3StdCover.open_ 4 2 (stdEulerCocycle N e 4 2 ⟨rfl⟩) α = 0
    rw [h0c, smul_zero, add_zero]
    apply Subtype.ext
    change deRhamTotalDiff K _ _ = 0
    unfold stdEulerCocycle
    simp only [and_self, ↓reduceDIte]
    obtain ⟨g, hloc⟩ := p3StdCover_opensInter_isLocalization α
    exact totDiff_omegaP3_P3_of_isLocalization (α 0) _ g hloc _
  · by_cases h34 : p = 3 ∧ q = 4
    · rcases h34 with ⟨rfl, rfl⟩
      funext α
      have h0 : stdEulerCocycle N e 2 4 ⟨rfl⟩ α = 0 :=
        stdEulerCocycle_apply_eq_zero_of_ne N e ⟨rfl⟩ (by decide) α
      change deRhamDiff K _ 2 (stdEulerCocycle N e 2 4 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (3 : ℕ) • cechDiff sP3 p3StdCover.open_ 3 3 (stdEulerCocycle N e 3 3 ⟨rfl⟩) α = 0
      rw [h0, map_zero, zero_add]
      suffices hcech : cechDiff sP3 p3StdCover.open_ 3 3 (stdEulerCocycle N e 3 3 ⟨rfl⟩) α = 0 by
        rw [hcech, smul_zero]
      let k0 := α 0
      let W := opensInter p3StdCover.open_ α
      have hk0 : W ≤ p3Open k0 := opensInter_le p3StdCover.open_ α 0
      have hface : ∀ i : Fin 5,
          deRhamSecRes sP3 (opensInter_le_face p3StdCover.open_ α i) 3
            (stdEulerCocycle N e 3 3 ⟨rfl⟩ (α ∘ i.succAbove)) =
          stdEulerScalar N e k0 hk0 (α ∘ i.succAbove) • deRhamSecRes sP3 hk0 3 (omegaP3_P3 k0) := by
        intro i
        unfold stdEulerCocycle
        simp only [and_self, ↓reduceDIte]
        change deRhamMap (secRes sP3 (opensInter_le_face p3StdCover.open_ α i)) 3 _ = _
        rw [deRhamMap_smul]
        let ki := α (i.succAbove 0)
        let Wi := opensInter p3StdCover.open_ (α ∘ i.succAbove)
        have hWi : Wi ≤ p3Open ki := opensInter_le p3StdCover.open_ (α ∘ i.succAbove) 0
        have hki : W ≤ p3Open ki := (opensInter_le_face p3StdCover.open_ α i).trans hWi
        have hui : ∀ r : Fin 4, IsUnit (secRes sP3 hWi (p3ChartSecEquiv ki (p3CoordAlg ki (α (i.succAbove r)))) ^ N) :=
          fun r => (isUnit_p3Coord_on_inter hWi (opensInter_le p3StdCover.open_ (α ∘ i.succAbove) r)).pow N
        have hcomp : deRhamSecRes sP3 (opensInter_le_face p3StdCover.open_ α i) 3
            (deRhamSecRes sP3 hWi 3 (omegaP3_P3 ki)) = deRhamSecRes sP3 hki 3 (omegaP3_P3 ki) :=
          LinearMap.congr_fun (deRhamSecRes_comp sP3 (opensInter_le_face p3StdCover.open_ α i) hWi 3) _
        dsimp only [Function.comp_apply]
        change secRes sP3 (opensInter_le_face p3StdCover.open_ α i) (stdEulerScalar N e ki hWi (α ∘ i.succAbove)) •
            deRhamSecRes sP3 (opensInter_le_face p3StdCover.open_ α i) 3 (deRhamSecRes sP3 hWi 3 (omegaP3_P3 ki)) = _
        rw [hcomp, stdEulerScalar_res N e ki hWi (opensInter_le_face p3StdCover.open_ α i) (α ∘ i.succAbove) hui,
          stdEulerForm_chart_change hN e he k0 ki hk0 hki]
      change ∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
          deRhamSecRes sP3 (opensInter_le_face p3StdCover.open_ α i) 3
            (stdEulerCocycle N e 3 3 ⟨rfl⟩ (α ∘ i.succAbove)) = 0
      simp_rw [hface]
      have hpull : (∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
            (stdEulerScalar N e k0 hk0 (α ∘ i.succAbove) • deRhamSecRes sP3 hk0 3 (omegaP3_P3 k0))) =
          (∑ i : Fin 5, (-1 : Sec sP3 W) ^ i.1 * stdEulerScalar N e k0 hk0 (α ∘ i.succAbove)) •
            deRhamSecRes sP3 hk0 3 (omegaP3_P3 k0) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_assoc, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [hpull]
      suffices hsum0 : (∑ i : Fin 5, (-1 : Sec sP3 W) ^ i.1 * stdEulerScalar N e k0 hk0 (α ∘ i.succAbove)) = 0 by
        rw [hsum0, zero_smul]
      by_cases hsurj : Function.Surjective α
      · -- Every `j : Fin 4` lies in the image of `α`, so every `x_j^N` is a unit on `W`!
        have huAll : ∀ j : Fin 4, IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 j)) ^ N) := by
          intro j
          obtain ⟨m, hm⟩ := hsurj j
          have h1 := isUnit_p3Coord_on_inter hk0 (opensInter_le p3StdCover.open_ α m)
          rw [hm] at h1
          exact h1.pow N
        have hterm : ∀ i : Fin 5,
            stdEulerScalar N e k0 hk0 (α ∘ i.succAbove) =
              permDetR (Sec sP3 W) (α ∘ i.succAbove) *
                ((∏ j : Fin 4, secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 j)) ^ e j) *
                  ∏ j : Fin 4, (huAll j).unit⁻¹.1) := by
          intro i
          rw [stdEulerScalar_eq_of_isUnit N e k0 hk0 (α ∘ i.succAbove) (fun r => huAll (α (i.succAbove r)))]
          by_cases hinj : Function.Injective (α ∘ i.succAbove)
          · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (α ∘ i.succAbove)
              (Finite.injective_iff_bijective.mp hinj)
            have hprod : (∏ r : Fin 4, (huAll (α (i.succAbove r))).unit⁻¹.1) =
                ∏ j : Fin 4, (huAll j).unit⁻¹.1 :=
              Equiv.prod_comp σ (fun j => (huAll j).unit⁻¹.1)
            rw [hprod, mul_assoc]
          · rw [permDetR_eq_zero_of_not_injective hinj, zero_mul, zero_mul, zero_mul]
        simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
        have hlap := laplace_col0_comb_eq_zero (R := Sec sP3 W)
          (fun _ : Fin 5 => (1 : Sec sP3 W))
          (fun m c => if α m = c then (1 : Sec sP3 W) else 0)
          (fun _ : Fin 4 => (1 : Sec sP3 W))
          (fun m => by simp)
        have hlap' : (∑ i : Fin 5, (-1 : Sec sP3 W) ^ i.1 * permDetR (Sec sP3 W) (α ∘ i.succAbove)) = 0 := by
          simpa only [mul_one, permDetR, Function.comp_apply] using hlap
        rw [hlap', zero_mul, zero_mul]
      · -- Not surjective: every face `α ∘ i.succAbove : Fin 4 → Fin 4` is not injective!
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnotinj : ¬ Function.Injective (α ∘ i.succAbove) := fun hinj => by
          have hbij := Finite.injective_iff_bijective.mp hinj
          exact hsurj fun j => let ⟨r, hr⟩ := hbij.2 j; ⟨i.succAbove r, hr⟩
        have h0 : stdEulerScalar N e k0 hk0 (α ∘ i.succAbove) = 0 := by
          unfold stdEulerScalar
          split_ifs
          · rw [permDetR_eq_zero_of_not_injective hnotinj, zero_mul, zero_mul]
          · rfl
        rw [h0, mul_zero]
    · cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff sP3 p3StdCover.open_ 0 q' (stdEulerCocycle N e 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (stdEulerCocycle_apply_eq_zero_of_ne N e ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec sP3 (opensInter p3StdCover.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff sP3 p3StdCover.open_ 0 q' (stdEulerCocycle N e 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have h0 : stdEulerCocycle N e p' 0 ⟨by omega⟩ α = 0 :=
            stdEulerCocycle_apply_eq_zero_of_ne N e ⟨by omega⟩ (by omega) α
          change deRhamDiff K _ p' (stdEulerCocycle N e p' 0 ⟨by omega⟩ α) + 0 = 0
          rw [h0, map_zero, add_zero]
        | succ q' =>
          funext α
          have h1 : ¬ (p' = 3 ∧ q' + 1 = 3) := fun h => h43 ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 3 ∧ q' = 3) := fun h => h34 ⟨h.1, by omega⟩
          have hb1 : stdEulerCocycle N e p' (q' + 1) ⟨by omega⟩ α = 0 :=
            stdEulerCocycle_apply_eq_zero_of_ne N e ⟨by omega⟩ h1 α
          have hb2c : cechDiff sP3 p3StdCover.open_ (p' + 1) q' (stdEulerCocycle N e (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (stdEulerCocycle_apply_eq_zero_of_ne N e ⟨by omega⟩ h2) α
          change deRhamDiff K _ p' (stdEulerCocycle N e p' (q' + 1) ⟨by omega⟩ α) +
            (-1 : ℤ) ^ (p' + 1) • cechDiff sP3 p3StdCover.open_ (p' + 1) q'
              (stdEulerCocycle N e (p' + 1) q' ⟨by omega⟩) α = 0
          rw [hb1, hb2c, map_zero, smul_zero, add_zero]

/-- Cohomology class `[stdEulerCocycle N e] ∈ H^6_{dR}(ℙ³_K / K)`. -/
def stdEulerClass {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    H_dR sP3 ⟨p3StdCover⟩ 6 :=
  H_dR_equiv sP3 ⟨p3StdCover⟩ p3StdCover 6
    ((cechDeRhamComplex sP3 p3StdCover).mkH 6 (stdEulerCocycle N e) (stdEulerCocycle_closed hN e he))

/-- Exact value of `stdEulerCocycle N e` on the identity 4-tuple `id : Fin 4 → Fin 4` (`k0 = 0`). -/
lemma stdEulerCocycle_apply_id_eq {N : ℕ} (e : Fin 4 →₀ ℕ) :
    let hk0 : opensInter p3StdCover.open_ (id : Fin 4 → Fin 4) ≤ p3Open 0 :=
      opensInter_le p3StdCover.open_ id 0
    let hu : ∀ j : Fin 4, IsUnit (secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ N) :=
      fun j => (isUnit_p3Coord_on_inter hk0 (opensInter_le p3StdCover.open_ id j)).pow N
    stdEulerCocycle N e 3 3 ⟨rfl⟩ (id : Fin 4 → Fin 4) =
      ((∏ j : Fin 4, secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ e j) *
        ∏ j : Fin 4, (hu j).unit⁻¹.1) • deRhamSecRes sP3 hk0 3 (omegaP3_P3 0) := by
  intro hk0 hu
  unfold stdEulerCocycle
  simp only [and_self, ↓reduceDIte, id_eq]
  rw [stdEulerScalar_eq_of_isUnit N e 0 hk0 id hu, permDetR_id, one_mul]

/-! ### Part 4c: Exact Cup-Product Expansion of `stdCocycle4P3` & Künneth Pushforward -/

lemma ArtSysR1.P_mul_detA_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (P * S.A.det).IsHomogeneous (4 * S.N - 4) := by
  have h1 := (S.P_mul_detQ8_homog P hP (fun r : Fin 4 => (id r).castAdd 4)).1
  rw [S.detQ8_castAdd id, permDetR_id, one_mul] at h1
  dsimp only [id_eq] at h1
  have hd8 : ∑ r : Fin 4, S.d8 (r.castAdd 4) = 4 * S.N := by
    simp only [S.d8_castAdd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rwa [hd8] at h1

private def castForm_P3 {A : Type} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

private lemma opensInter_finCongr_P3 {Z : Scheme.{0}} {m q₁ q₂ : ℕ} (V : Fin m → Z.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

private def cupPiece_P3 {Z : Scheme.{0}} (sZ : Z ⟶ SpecK) (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sZ (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm_P3 hp
      (deRhamSecRes sZ (le_of_eq (opensInter_finCongr_P3 U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sZ (U.inter γ)) p₁ p₂
          (deRhamSecRes sZ (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sZ (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCup_apply_P3 {Z : Scheme.{0}} (sZ : Z ⟶ SpecK) (U : FinAffineCover Z) (m n : ℕ)
    (x : (cechDeRhamBicomplex sZ U).totObj m) (y : (cechDeRhamBicomplex sZ U).totObj n)
    (p q : ℕ) (h : PLift (p + q = m + n)) (α : Fin (q + 1) → Fin U.m) :
    cechCup sZ U m n x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          cupPiece_P3 sZ U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (m - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

private lemma cupPiece_P3_zero_left {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (hx : ∀ γ, x γ = 0) (α : Fin (q + 1) → Fin U.m) :
    cupPiece_P3 sZ U hp hq x y α = 0 := by
  dsimp only [cupPiece_P3]
  rw [hx, map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero]

private lemma cupPiece_P3_zero_right {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (hy : ∀ γ, y γ = 0) (α : Fin (q + 1) → Fin U.m) :
    cupPiece_P3 sZ U hp hq x y α = 0 := by
  dsimp only [cupPiece_P3]
  rw [hy, map_zero, map_zero, map_zero, map_zero, smul_zero]

private lemma cupPiece_P3_coe {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    (cupPiece_P3 sZ U hp hq x y α).1 =
      (-1 : ℤ) ^ (q₁ * p₂) •
        (deRhamAlgMap (secRes sZ
            ((le_of_eq (opensInter_finCongr_P3 U.open_ α (by omega))).trans
              (opensInter_le_awFront U.open_ (α ∘ finCongr (by omega)))))
            (x ((α ∘ finCongr (by omega)) ∘ awFront q₁ q₂)).1 *
          deRhamAlgMap (secRes sZ
            ((le_of_eq (opensInter_finCongr_P3 U.open_ α (by omega))).trans
              (opensInter_le_awBack U.open_ (α ∘ finCongr (by omega)))))
            (y ((α ∘ finCongr (by omega)) ∘ awBack q₁ q₂)).1) := by
  subst hp
  let hq1 : q₁ + q₂ + 1 = q + 1 := by omega
  have hcomp : ∀ {O₁ O₂ O₃ : Z.Opens} (h1 : O₁ ≤ O₂) (h2 : O₂ ≤ O₃) (w : DeRhamAlg K (Sec sZ O₃)),
      deRhamAlgMap (secRes sZ h1) (deRhamAlgMap (secRes sZ h2) w) =
        deRhamAlgMap (secRes sZ (h1.trans h2)) w := fun h1 h2 w => by
    have := congrArg (fun φ => deRhamAlgMap φ w) (secRes_comp sZ h1 h2)
    simp only [deRhamAlgMap_comp, AlgHom.comp_apply] at this
    exact this
  change (-1 : ℤ) ^ (q₁ * p₂) •
    deRhamAlgMap (secRes sZ (le_of_eq (opensInter_finCongr_P3 U.open_ α hq1)))
      (deRhamAlgMap (secRes sZ (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ (α ∘ finCongr hq1)))
          (x ((α ∘ finCongr hq1) ∘ awFront q₁ q₂)).1 *
       deRhamAlgMap (secRes sZ (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ (α ∘ finCongr hq1)))
          (y ((α ∘ finCongr hq1) ∘ awBack q₁ q₂)).1) = _
  rw [map_mul, hcomp, hcomp]

private lemma deRhamAlgMap_secRes_cech_congr_P3 {Z : Scheme.{0}} {sZ : Z ⟶ SpecK}
    {m p q : ℕ} (V : Fin m → Z.Opens) (c : cechObj sZ V p q)
    {O : Z.Opens} {α₁ α₂ : Fin (q + 1) → Fin m} (hα : α₁ = α₂)
    (h₁ : O ≤ opensInter V α₁) (h₂ : O ≤ opensInter V α₂) :
    deRhamAlgMap (secRes sZ h₁) (c α₁).1 = deRhamAlgMap (secRes sZ h₂) (c α₂).1 := by
  subst hα; rfl

/-- Abstract fast evaluation of `cechCup 1 6 X Y` outside `(4, 3)` when `X` lives in `(1, 0)` and
`Y` lives in `(3, 3)`. -/
private lemma cechCup_10_33_eq_zero_of_ne {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    (X : (cechDeRhamBicomplex sZ U).totObj 1)
    (Y : (cechDeRhamBicomplex sZ U).totObj 6)
    (hX : ∀ {a b : ℕ} (hab : PLift (a + b = 1)), ¬ (a = 1 ∧ b = 0) → ∀ γ, X a b hab γ = 0)
    (hY : ∀ {a b : ℕ} (hab : PLift (a + b = 6)), ¬ (a = 3 ∧ b = 3) → ∀ γ, Y a b hab γ = 0)
    {p q : ℕ} (hpq : PLift (p + q = 1 + 6)) (hne : ¬ (p = 4 ∧ q = 3))
    (α : Fin (q + 1) → Fin U.m) :
    cechCup sZ U 1 6 X Y p q hpq α = 0 := by
  rw [cechCup_apply_P3]
  refine Finset.sum_eq_zero fun p₁ _ => ?_
  split_ifs with hq₁
  · by_cases h1 : p₁.1 = 1 ∧ 1 - p₁.1 = 0
    · exact cupPiece_P3_zero_right U _ _ _ _
        (hY ⟨by have := hpq.down; omega⟩ (by have := hpq.down; omega)) α
    · exact cupPiece_P3_zero_left U _ _ _ _ (hX ⟨by omega⟩ h1) α
  · rfl

/-- Abstract fast evaluation of `cechCup 1 6 X Y` at `(4, 3)` when `X` lives in `(1, 0)`. -/
private lemma cechCup_10_33_43 {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    (X : (cechDeRhamBicomplex sZ U).totObj 1)
    (Y : (cechDeRhamBicomplex sZ U).totObj 6)
    (hX01 : ∀ γ, X 0 1 ⟨rfl⟩ γ = 0)
    (α : Fin 4 → Fin U.m) :
    cechCup sZ U 1 6 X Y 4 3 ⟨rfl⟩ α =
      deRhamWedge K (Sec sZ (U.inter α)) 1 3
        (deRhamSecRes sZ (opensInter_le_awFront (q₁ := 0) (q₂ := 3) U.open_ α) 1 (X 1 0 ⟨rfl⟩ (α ∘ awFront 0 3)))
        (deRhamSecRes sZ (opensInter_le_awBack (q₁ := 0) (q₂ := 3) U.open_ α) 3 (Y 3 3 ⟨rfl⟩ (α ∘ awBack 0 3))) := by
  rw [cechCup_apply_P3, Finset.sum_eq_single (1 : Fin 5)]
  · simp only [show (1 : Fin 5).1 = 1 by rfl, Nat.le_refl, Nat.sub_self, Nat.zero_le,
      and_self, ↓reduceDIte]
    apply Subtype.ext
    have hcoe := cupPiece_P3_coe U (p₁ := 1) (q₁ := 0) (p₂ := 3) (q₂ := 3) rfl rfl
      (X 1 0 ⟨rfl⟩) (Y 3 3 ⟨rfl⟩) α
    change (cupPiece_P3 sZ U (p₁ := 1) (q₁ := 0) (p₂ := 3) (q₂ := 3) rfl rfl
        (X 1 0 ⟨rfl⟩) (Y 3 3 ⟨rfl⟩) α).1 = _
    rw [hcoe, zero_mul, pow_zero, one_zsmul]
    have hγ : α ∘ finCongr (rfl : 0 + 3 + 1 = 3 + 1) = α := by funext k; rfl
    change deRhamAlgMap _ _ * deRhamAlgMap _ _ =
      deRhamAlgMap (secRes sZ (opensInter_le_awFront (q₁ := 0) (q₂ := 3) U.open_ α))
        (X 1 0 ⟨rfl⟩ (α ∘ awFront 0 3)).1 *
      deRhamAlgMap (secRes sZ (opensInter_le_awBack (q₁ := 0) (q₂ := 3) U.open_ α))
        (Y 3 3 ⟨rfl⟩ (α ∘ awBack 0 3)).1
    exact congrArg₂ (· * ·)
      (deRhamAlgMap_secRes_cech_congr_P3 U.open_ (X 1 0 ⟨rfl⟩) (congrArg (· ∘ awFront 0 3) hγ) _ _)
      (deRhamAlgMap_secRes_cech_congr_P3 U.open_ (Y 3 3 ⟨rfl⟩) (congrArg (· ∘ awBack 0 3) hγ) _ _)
  · intro p₁ _ hp1
    split_ifs with hq₁
    · have hp1_zero : p₁.1 = 0 := by
        have h1 : p₁.1 ≠ 1 := fun h => hp1 (Fin.ext h)
        omega
      have hsub : ∀ (a : ℕ) (ha : a = 0) (γ : Fin (1 - a + 1) → Fin U.m),
          X a (1 - a) ⟨by omega⟩ γ = 0 := fun a ha => by
        subst ha; exact hX01
      exact cupPiece_P3_zero_left U _ _ _ _ (hsub p₁.1 hp1_zero) α
    · rfl
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma artClassU1xP3_cup_43 (S : ArtSysR1) (c : R1) (e : Fin 4 →₀ ℕ) (α : Fin 4 → Fin 4) :
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    let hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N) := fun r => by
      have hle : opensInter rectP3Cover.open_ α ≤ S.open32 ((α r).castAdd 4, α r) := by
        have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
        rwa [← S.open32_std_eq_rectP3 (α r)] at h0
      have h1 := S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r)) hk0 hle
      simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1
    cechCup sU1xP3 rectP3Cover 1 6
        (P1.f (Int.ofNat 1) (r1OneFormCocycle c :
          (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1)))
        (P2.f (Int.ofNat 6) (stdEulerCocycle S.N e :
          (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))) 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0
        (secRes sU1xP3 hk0 (fromR1P3 k0 c) *
          ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
            ∏ r : Fin 4, (hu r).unit⁻¹.1)) := by
  intro P1 P2 k0 W hk0 hu
  let X1 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 1 :=
    P1.f (Int.ofNat 1) (r1OneFormCocycle c :
      (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1))
  let Y2 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 6 :=
    P2.f (Int.ofNat 6) (stdEulerCocycle S.N e :
      (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))
  change cechCup sU1xP3 rectP3Cover 1 6 X1 Y2 4 3 ⟨rfl⟩ α = _
  rw [cechCup_10_33_43 rectP3Cover X1 Y2
    (fun γ => by
      change deRhamMap _ _ (r1OneFormCocycle c 0 1 ⟨rfl⟩ _) = 0
      rw [r1OneFormCocycle_apply_eq_zero_of_ne c ⟨rfl⟩ (by decide), map_zero]) α]
  apply Subtype.ext
  have hk0_front : opensInter rectP3Cover.open_ (α ∘ awFront 0 3) ≤ rectP3 k0 :=
    opensInter_le rectP3Cover.open_ (α ∘ awFront 0 3) 0
  have hP1 : X1 1 0 ⟨rfl⟩ (α ∘ awFront 0 3) =
      deRhamSecRes sU1xP3 hk0_front 1
        ⟨fromR1P3 k0 c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (tP3 k0)),
          Submodule.smul_mem _ _ (by simp)⟩ := by
    apply Subtype.ext
    let V1 := opensInter curveU1Cover1.open_ ((fun _ : Fin 4 => (0 : Fin 1)) ∘ (α ∘ awFront 0 3))
    have hV1 : V1 ≤ ⊤ := opensInter_le curveU1Cover1.open_ _ 0
    have hW1 : opensInter rectP3Cover.open_ (α ∘ awFront 0 3) ≤ prodDataU1xP3.π₁ ⁻¹ᵁ V1 := by
      intro x hx
      change prodDataU1xP3.π₁ x ∈ opensInter curveU1Cover1.open_ _
      rw [mem_opensInter]
      intro m
      exact (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open _))
        (opensInter_le rectP3Cover.open_ (α ∘ awFront 0 3) m hx)
    change deRhamAlgMap (secPullback prodDataU1xP3.h₁ hW1)
        (deRhamAlgMap (secRes (curveU1.ι ≫ sC) hV1) (r1OneFormSec c).1) =
      deRhamAlgMap (secRes sU1xP3 hk0_front) _
    have h1 : ∀ a : R1,
        secPullback prodDataU1xP3.h₁ hW1 (secRes (curveU1.ι ≫ sC) hV1 (r1SecEquiv a)) =
          secRes sU1xP3 hk0_front (fromR1P3 k0 a) := fun a => by
      rw [secPullback_secRes_apply]
      exact (secRes_secPullback_apply prodDataU1xP3.h₁
        (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k0)) hk0_front (r1SecEquiv a)).symm
    dsimp only [r1OneFormSec]
    rw [deRhamAlgMap_smul, deRhamAlgMap_smul, deRhamAlgMap_smul,
      deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
      kaehlerMap_D, kaehlerMap_D, kaehlerMap_D, h1 c, h1 tParamR1]
    rfl
  have hP2_le : W ≤ prodDataU1xP3.π₂ ⁻¹ᵁ opensInter p3StdCover.open_ α := by
    intro x hx; change prodDataU1xP3.π₂ x ∈ opensInter p3StdCover.open_ α
    rw [mem_opensInter]; intro m
    exact (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open (α m)))
      (opensInter_le rectP3Cover.open_ α m hx)
  have hP2_coord : ∀ j : Fin 4,
      secPullback prodDataU1xP3.h₂ hP2_le
          (secRes sP3 (opensInter_le p3StdCover.open_ α 0) (p3ChartSecEquiv k0 (p3CoordAlg k0 j))) =
        secRes sU1xP3 hk0 (coordP3 k0 j) := fun j => by
    rw [secPullback_secRes_apply]
    change secPullback prodDataU1xP3.h₂ _ (p3ChartSecEquiv k0 (p3CoordAlg k0 j)) =
      secRes sU1xP3 hk0 (secPullback prodDataU1xP3.h₂ _ (p3ChartSecEquiv k0 (p3CoordAlg k0 j)))
    rw [secRes_secPullback_apply]
  have hP2_om : deRhamMap (secPullback prodDataU1xP3.h₂ hP2_le) 3
        (deRhamSecRes sP3 (opensInter_le p3StdCover.open_ α 0) 3 (omegaP3_P3 k0)) =
      deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0) := by
    have hcomm : (secPullback prodDataU1xP3.h₂ hP2_le).comp (secRes sP3 (opensInter_le p3StdCover.open_ α 0)) =
        (secRes sU1xP3 hk0).comp (secPullback prodDataU1xP3.h₂
          (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k0))) := by
      ext x; exact (secPullback_secRes_apply prodDataU1xP3.h₂ _ _ x).trans
        (secRes_secPullback_apply prodDataU1xP3.h₂ _ _ x).symm
    have h1 := LinearMap.congr_fun
      (deRhamMap_comp (secPullback prodDataU1xP3.h₂ hP2_le)
        (secRes sP3 (opensInter_le p3StdCover.open_ α 0)) 3) (omegaP3_P3 k0)
    have h2 := LinearMap.congr_fun
      (deRhamMap_comp (secRes sU1xP3 hk0)
        (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k0))) 3)
      (omegaP3_P3 k0)
    change ((deRhamMap (secPullback prodDataU1xP3.h₂ hP2_le) 3).comp
      (deRhamMap (secRes sP3 (opensInter_le p3StdCover.open_ α 0)) 3)) (omegaP3_P3 k0) = _
    rw [← h1, hcomm, h2]; rfl
  have hu_p3 : ∀ r : Fin 4,
      IsUnit (secRes sP3 (opensInter_le p3StdCover.open_ α 0) (p3ChartSecEquiv k0 (p3CoordAlg k0 (α r))) ^ S.N) :=
    fun r => (isUnit_p3Coord_on_inter (opensInter_le p3StdCover.open_ α 0)
      (opensInter_le p3StdCover.open_ α r)).pow S.N
  have hP2_inv : ∀ r : Fin 4,
      secPullback prodDataU1xP3.h₂ hP2_le (hu_p3 r).unit⁻¹.1 = (hu r).unit⁻¹.1 := fun r => by
    have h := congrArg (secPullback prodDataU1xP3.h₂ hP2_le) (hu_p3 r).val_inv_mul
    rw [map_mul, map_pow, hP2_coord (α r), map_one] at h
    exact (hu r).mul_right_cancel (h.trans (hu r).val_inv_mul.symm)
  have hP2_val : Y2 3 3 ⟨rfl⟩ α =
      ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1) • deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0) := by
    change deRhamMap (secPullback prodDataU1xP3.h₂ hP2_le) 3 (stdEulerCocycle S.N e 3 3 ⟨rfl⟩ α) = _
    unfold stdEulerCocycle
    simp only [and_self, ↓reduceDIte]
    rw [stdEulerScalar_eq_of_isUnit S.N e k0 _ α hu_p3, deRhamMap_smul, hP2_om,
      map_mul, map_mul, permDetR_map_algHom (secPullback prodDataU1xP3.h₂ hP2_le), map_prod, map_prod]
    congr 1
    exact congrArg₂ (· * ·)
      (congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => by rw [map_pow, hP2_coord j]))
      (Finset.prod_congr rfl fun r _ => hP2_inv r)
  have hback : α ∘ awBack 0 3 = α := funext fun r => congrArg α (Fin.ext (Nat.zero_add r.1))
  have hres2 : (deRhamSecRes sU1xP3 (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 3
        (Y2 3 3 ⟨rfl⟩ (α ∘ awBack 0 3))).1 =
      ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1) • (deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0)).1 := by
    have hcongr := deRhamAlgMap_secRes_cech_congr_P3 rectP3Cover.open_ (Y2 3 3 ⟨rfl⟩) hback
      (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) (le_refl W)
    change deRhamAlgMap (secRes sU1xP3 (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α))
      (Y2 3 3 ⟨rfl⟩ (α ∘ awBack 0 3)).1 = _
    rw [hcongr, hP2_val]
    change (deRhamMap (secRes sU1xP3 (le_refl W)) 3 _).1 = _
    rw [secRes_id, deRhamMap_id]; rfl
  change (deRhamSecRes sU1xP3 (opensInter_le_awFront (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 1
      (X1 1 0 ⟨rfl⟩ (α ∘ awFront 0 3))).1 *
      (deRhamSecRes sU1xP3 (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 3
      (Y2 3 3 ⟨rfl⟩ (α ∘ awBack 0 3))).1 = _
  rw [hP1]
  have hres1 : (deRhamSecRes sU1xP3 (opensInter_le_awFront (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 1
        (deRhamSecRes sU1xP3 hk0_front 1
          ⟨fromR1P3 k0 c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (tP3 k0)),
            Submodule.smul_mem _ _ (by simp)⟩)).1 =
      secRes sU1xP3 hk0 (fromR1P3 k0 c) •
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xP3 hk0 (tP3 k0))) := by
    rw [← LinearMap.comp_apply, deRhamSecRes_comp]
    change deRhamAlgMap (secRes sU1xP3 hk0) _ = _
    rw [deRhamAlgMap_smul, deRhamAlgMap_ι, kaehlerMap_D]
  rw [hres1, hres2, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_smul_comm]; rfl

private lemma KComplex_mkH_sum {L : Type} [CommRing L] {ι : Type*} [DecidableEq ι]
    (C : KComplex.{0, 0} L) (n : ℤ) (s : Finset ι) (F : ι → C.obj n)
    (hF : ∀ e ∈ s, C.d n (F e) = 0) :
    (∑ e ∈ s.attach, C.mkH n (F e.1) (hF e.1 e.2)) =
      C.mkH n (∑ e ∈ s, F e) (by rw [map_sum]; exact Finset.sum_eq_zero hF) := by
  let g : s → C.cycles n := fun e => ⟨F e.1, LinearMap.mem_ker.mpr (hF e.1 e.2)⟩
  change (∑ e ∈ s.attach, Submodule.mkQ (C.boundariesInCycles n) (g e)) =
    Submodule.mkQ (C.boundariesInCycles n)
      ⟨∑ e ∈ s, F e, LinearMap.mem_ker.mpr (by rw [map_sum]; exact Finset.sum_eq_zero hF)⟩
  rw [← map_sum]
  congr 1; apply Subtype.ext
  rw [Submodule.coe_sum]
  exact Finset.sum_attach s F

/-- **Exact Künneth Expansion of `artClassU1xP3` into Pure Tensors `r1OneFormClass ⊗ stdEulerClass`:** -/
theorem ArtSysR1.artClassU1xP3_eq_sum_kunneth (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      ∑ e ∈ (P * S.A.det).support.attach,
        H_dR_kunnethMap prodDataU1xP3 ⟨curveU1Cover1⟩ ⟨p3StdCover⟩ ⟨rectP3Cover⟩ (1 + 6)
          (HdRTensor.single (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ sP3 ⟨p3StdCover⟩ 1 6
            (r1OneFormClass ((P * S.A.det).coeff e.1) ⊗ₜ[K]
              stdEulerClass S.hN e.1 (by
                have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))) := by
  let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
    (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
  let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
    (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
  let x1 : R1 → (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1) :=
    fun c => r1OneFormCocycle c
  let y2 : (Fin 4 →₀ ℕ) → (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6) :=
    fun e => stdEulerCocycle S.N e
  have hcochain :
      (S.stdCocycle4P3 P : (cechDeRhamComplex sU1xP3 rectP3Cover).obj (Int.ofNat 7)) =
        ∑ e ∈ (P * S.A.det).support,
          cechCup sU1xP3 rectP3Cover 1 6
            (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e)))
            (P2.f (Int.ofNat 6) (y2 e)) := by
    have hcup_ne : ∀ (c : R1) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 1 + 6))
        (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin rectP3Cover.m),
        cechCup sU1xP3 rectP3Cover 1 6
          (P1.f (Int.ofNat 1) (x1 c))
          (P2.f (Int.ofNat 6) (y2 e)) p q hpq α = 0 := fun c e _ _ hpq hne α =>
      cechCup_10_33_eq_zero_of_ne rectP3Cover _ _
        (fun hab hneq γ => by
          change deRhamMap _ _ (r1OneFormCocycle c _ _ hab _) = 0
          rw [r1OneFormCocycle_apply_eq_zero_of_ne c hab hneq, map_zero])
        (fun hab hneq γ => by
          change deRhamMap _ _ (stdEulerCocycle S.N e _ _ hab _) = 0
          rw [stdEulerCocycle_apply_eq_zero_of_ne S.N e hab hneq, map_zero])
        hpq hne α
    funext p q hpq α
    have hsum_eval : ∀ (s : Finset (Fin 4 →₀ ℕ))
        (F : (Fin 4 →₀ ℕ) → (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 7),
        (∑ e ∈ s, F e) p q hpq α = ∑ e ∈ s, F e p q hpq α := by
      intro s F; classical
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
    rw [hsum_eval]
    by_cases h43 : p = 4 ∧ q = 3
    · rcases h43 with ⟨rfl, rfl⟩
      rw [S.stdCocycle4P3_apply_43 P hP α]
      have hcup_sum : (∑ e ∈ (P * S.A.det).support,
            cechCup sU1xP3 rectP3Cover 1 6
              (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e)))
              (P2.f (Int.ofNat 6) (y2 e)) 4 3 ⟨rfl⟩ α) =
          ∑ e ∈ (P * S.A.det).support,
            dtMulOmegaP3 (α 0) (opensInter_le rectP3Cover.open_ α 0)
              (secRes sU1xP3 (opensInter_le rectP3Cover.open_ α 0) (fromR1P3 (α 0) ((P * S.A.det).coeff e)) *
                ((permDetR (Sec sU1xP3 (opensInter rectP3Cover.open_ α)) α *
                    ∏ j : Fin 4, secRes sU1xP3 (opensInter_le rectP3Cover.open_ α 0) (coordP3 (α 0) j) ^ e j) *
                  ∏ r : Fin 4, ((by
                    have hle : opensInter rectP3Cover.open_ α ≤ S.open32 ((α r).castAdd 4, α r) := by
                      have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
                      rwa [← S.open32_std_eq_rectP3 (α r)] at h0
                    have h1 := S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r))
                      (opensInter_le rectP3Cover.open_ α 0) hle
                    simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1 :
                    IsUnit (secRes sU1xP3 (opensInter_le rectP3Cover.open_ α 0) (coordP3 (α 0) (α r)) ^ S.N))).unit⁻¹.1)) :=
        Finset.sum_congr rfl fun e _ => artClassU1xP3_cup_43 S ((P * S.A.det).coeff e) e α
      rw [hcup_sum, ← dtMulOmegaP3_sum]
      let k0 := α 0
      let W := opensInter rectP3Cover.open_ α
      have hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
      have hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ((α r).castAdd 4)))) := fun r => by
        have hle : W ≤ S.open32 ((α r).castAdd 4, α r) := by
          have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
          rwa [← S.open32_std_eq_rectP3 (α r)] at h0
        exact S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r)) hk0 hle
      rw [S.matScalar_eq_of_isUnit P k0 hk0 (fun r => (α r).castAdd 4) hu, S.detQ8_castAdd α]
      congr 1
      have hprod_inv : (∏ r : Fin 4, (hu r).unit⁻¹.1) =
          ∏ r : Fin 4, ((by
            have h1 := hu r; simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1 :
            IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N))).unit⁻¹.1 :=
        Finset.prod_congr rfl fun r _ => by
          have heq : secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ((α r).castAdd 4))) =
              secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N := by
            rw [S.g8_castAdd, map_pow, dehomP3_X, map_pow]
          have hmul : (hu r).unit⁻¹.1 * secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N = 1 := by
            rw [← heq]; exact (hu r).val_inv_mul
          have hu' : IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N) := by rw [← heq]; exact hu r
          exact hu'.mul_right_cancel (hmul.trans hu'.val_inv_mul.symm)
      rw [hprod_inv]
      have hpoly_exp : secRes sU1xP3 hk0 (dehomP3 k0 (P * (permDetR (MvPolynomial (Fin 4) R1) α * S.A.det))) =
          permDetR (Sec sU1xP3 W) α *
            ∑ e ∈ (P * S.A.det).support,
              secRes sU1xP3 hk0 (fromR1P3 k0 ((P * S.A.det).coeff e)) *
                ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j := by
        rw [show P * (permDetR (MvPolynomial (Fin 4) R1) α * S.A.det) =
            permDetR (MvPolynomial (Fin 4) R1) α * (P * S.A.det) by ring,
          map_mul, map_mul, permDetR_map (dehomP3 k0), permDetR_map_algHom (secRes sU1xP3 hk0)]
        congr 1
        conv_lhs => rw [(P * S.A.det).as_sum]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, dehomP3_C,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
        congr 1; refine Finset.prod_congr rfl fun j _ => by rw [map_pow, dehomP3_X, map_pow]
      rw [hpoly_exp, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by ring
    · have hL0 : S.stdCocycle4P3 P p q hpq α = 0 := by
        have href := refinementMap_apply sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd 7 p q hpq
          (S.matCocycle32 P) α
        exact href.trans (by
          rw [S.matCocycle32_apply_eq_zero_of_ne P hpq h43]
          exact map_zero (deRhamSecRes sU1xP3 _ p))
      rw [hL0]
      symm
      exact Finset.sum_eq_zero fun e _ => hcup_ne ((P * S.A.det).coeff e) e hpq h43 α
  rw [S.artClassU1xP3_eq_stdCocycle4P3 P hP]
  let Fterm : (Fin 4 →₀ ℕ) → (cechDeRhamComplex sU1xP3 rectP3Cover).obj 7 :=
    fun e => cechCup sU1xP3 rectP3Cover 1 6
      (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e))) (P2.f (Int.ofNat 6) (y2 e))
  have hFterm : ∀ e ∈ (P * S.A.det).support, (cechDeRhamComplex sU1xP3 rectP3Cover).d 7 (Fterm e) = 0 := by
    intro e he
    let a1 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 1 :=
      P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e))
    let b2 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 6 := P2.f (Int.ofNat 6) (y2 e)
    have h1d : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 1 a1 = 0 := by
      have hc := LinearMap.congr_fun (P1.comm (Int.ofNat 1)) (x1 ((P * S.A.det).coeff e))
      have h0 : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).d (Int.ofNat 1)
          (x1 ((P * S.A.det).coeff e)) = 0 := r1OneFormCocycle_closed _
      change ((cechDeRhamComplex sU1xP3 rectP3Cover).d (Int.ofNat 1) ∘ₗ P1.f (Int.ofNat 1))
        (x1 ((P * S.A.det).coeff e)) = 0
      rw [hc, LinearMap.comp_apply, h0, map_zero]
    have h2d : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 6 b2 = 0 := by
      have hc := LinearMap.congr_fun (P2.comm (Int.ofNat 6)) (y2 e)
      have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp he)
      have hdeg : ∑ j : Fin 4, e j = 4 * S.N - 4 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh
      have h0 : (cechDeRhamComplex sP3 p3StdCover).d (Int.ofNat 6) (y2 e) = 0 :=
        stdEulerCocycle_closed S.hN e hdeg
      change ((cechDeRhamComplex sU1xP3 rectP3Cover).d (Int.ofNat 6) ∘ₗ P2.f (Int.ofNat 6)) (y2 e) = 0
      rw [hc, LinearMap.comp_apply, h0, map_zero]
    change (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD (1 + 6)
      (cechCup sU1xP3 rectP3Cover 1 6 a1 b2) = 0
    rw [cechCup_totD, h1d, h2d, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]
  have hterm : ∀ e : {e // e ∈ (P * S.A.det).support},
      H_dR_kunnethMap prodDataU1xP3 ⟨curveU1Cover1⟩ ⟨p3StdCover⟩ ⟨rectP3Cover⟩ (1 + 6)
        (HdRTensor.single (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ sP3 ⟨p3StdCover⟩ 1 6
          (r1OneFormClass ((P * S.A.det).coeff e.1) ⊗ₜ[K]
            stdEulerClass S.hN e.1 (by
              have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))) =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover 7
        ((cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (Fterm e.1) (hFterm e.1 e.2)) := by
    intro e
    rw [H_dR_kunnethMap_single_tmul, H_dR_cup_eq_cechCupH sU1xP3 ⟨rectP3Cover⟩ rectP3Cover 1 6,
      H_dR_pullback_eq_pullbackChainMap prodDataU1xP3.h₁ ⟨rectP3Cover⟩ ⟨curveU1Cover1⟩
        rectP3Cover curveU1Cover1 (fun _ => 0)
        (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)) (Int.ofNat 1),
      H_dR_pullback_eq_pullbackChainMap prodDataU1xP3.h₂ ⟨rectP3Cover⟩ ⟨p3StdCover⟩
        rectP3Cover p3StdCover id
        (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)) (Int.ofNat 6)]
    have hx1_d : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).d (Int.ofNat 1)
        (x1 ((P * S.A.det).coeff e.1)) = 0 :=
      r1OneFormCocycle_closed _
    have hy2_d : (cechDeRhamComplex sP3 p3StdCover).d (Int.ofNat 6) (y2 e.1) = 0 :=
      stdEulerCocycle_closed S.hN e.1 (by
        have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh)
    have h1eq : (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 (Int.ofNat 1)).symm
        (r1OneFormClass ((P * S.A.det).coeff e.1)) =
        (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).mkH (Int.ofNat 1)
          (x1 ((P * S.A.det).coeff e.1)) hx1_d :=
      (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 1).symm_apply_apply _
    have h2eq : (H_dR_equiv sP3 ⟨p3StdCover⟩ p3StdCover (Int.ofNat 6)).symm
        (stdEulerClass S.hN e.1 (by
          have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh)) =
        (cechDeRhamComplex sP3 p3StdCover).mkH (Int.ofNat 6) (y2 e.1) hy2_d :=
      (H_dR_equiv sP3 ⟨p3StdCover⟩ p3StdCover 6).symm_apply_apply _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [h1eq, h2eq]
    change H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover (Int.ofNat (1 + 6))
        (cechCupH sU1xP3 rectP3Cover 1 6
          (P1.mapH (Int.ofNat 1) ((cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).mkH (Int.ofNat 1)
            (x1 ((P * S.A.det).coeff e.1)) hx1_d))
          (P2.mapH (Int.ofNat 6) ((cechDeRhamComplex sP3 p3StdCover).mkH (Int.ofNat 6)
            (y2 e.1) hy2_d))) = _
    rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH]
    exact congrArg (H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover (Int.ofNat (1 + 6)))
      (cechCupH_mkH sU1xP3 rectP3Cover 1 6 _ _ _ _)
  simp_rw [hterm]
  rw [← map_sum]
  congr 1
  change (cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (S.stdCocycle4P3 P) (S.stdCocycle4P3_closed P hP) =
    ∑ e ∈ (P * S.A.det).support.attach,
      (cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (Fterm e.1) (hFterm e.1 e.2)
  rw [KComplex_mkH_sum (cechDeRhamComplex sU1xP3 rectP3Cover) 7 (P * S.A.det).support Fterm hFterm]
  refine (Submodule.Quotient.eq _).mpr (mem_boundaries_of_sub_eq_zero ?_)
  exact hcochain

/-- Plain-function wrapper for `H_dR_pullback` avoiding linear-map `Semiring` instance unfolding. -/
def applyPullbackP3 {L : Type} [CommRing L] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) : H_dR sX hX n :=
  H_dR_pullback hf hX hY n x

/-- Field-level `L`-linear map constructor on `H_dR` from a plain additive/homogeneous function. -/
def mkHdRLinMap {L : Type} [Field L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X)) (n : ℤ)
    (f : H_dR sX hX n → L)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : L) (x : H_dR sX hX n), f (c • x) = c * f x) :
    H_dR sX hX n →ₗ[L] L where
  toFun := f
  map_add' := hadd
  map_smul' := hsmul

/-- **Künneth Pushforward of `artClassU1xP3` along any normalized residue functional on `ℙ³_K`:**
equals `r1OneFormClass ((P * S.A.det).coeff (diagExpP3 S.N))`! -/
theorem ArtSysR1.kunnethPushforward_artClassU1xP3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4))
    (Lfun : H_dR sP3 ⟨p3StdCover⟩ 6 → K)
    (hL_add : ∀ x y, Lfun (x + y) = Lfun x + Lfun y)
    (hL_smul : ∀ (c : K) (x : H_dR sP3 ⟨p3StdCover⟩ 6), Lfun (c • x) = c * Lfun x)
    (hL : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      Lfun (stdEulerClass S.hN e he) = if e = diagExpP3 S.N then 1 else 0) :
    kunnethPushforward prodDataU1xP3 ⟨curveU1Cover1⟩ ⟨p3StdCover⟩ ⟨rectP3Cover⟩ 1 6
        (mkHdRLinMap ⟨p3StdCover⟩ 6 Lfun hL_add hL_smul) (S.artClassU1xP3 P hP) =
      r1OneFormClass ((P * S.A.det).coeff (diagExpP3 S.N)) := by
  rw [S.artClassU1xP3_eq_sum_kunneth P hP, map_sum]
  simp_rw [kunnethPushforward_single_tmul]
  have hL' : ∀ e : {e // e ∈ (P * S.A.det).support},
      mkHdRLinMap ⟨p3StdCover⟩ 6 Lfun hL_add hL_smul
        (stdEulerClass S.hN e.1 (by
          have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh)) =
        if e.1 = diagExpP3 S.N then 1 else 0 := fun e => hL e.1 _
  simp_rw [hL']
  by_cases hmem : diagExpP3 S.N ∈ (P * S.A.det).support
  · rw [Finset.sum_eq_single ⟨diagExpP3 S.N, hmem⟩]
    · simp only [↓reduceIte, one_smul]
    · intro e _ hne
      have hne' : e.1 ≠ diagExpP3 S.N := fun h => hne (Subtype.ext h)
      simp only [hne', ↓reduceIte, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem, r1OneFormClass_zero]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hne' : e.1 ≠ diagExpP3 S.N := fun h => hmem (h ▸ e.2)
    simp only [hne', ↓reduceIte, zero_smul]

/-! ### Part 4d: Right-Naturality of `kunnethPushforward` & Master Pushforward of `bridge6Class` -/

/-- **Naturality of `kunnethPushforward` in the fiber `Y` (polymorphic over any char-0 field `L`):**
for `F : KProdHom D' D` with `F.fX = 𝟙 X` (`id × g : X × Y' ⟶ X × Y`), pushing forward a pullback
`F.fP^* z` along `tr'` equals pushing forward `z` along `tr' ∘ g^*`! -/
theorem kunnethPushforward_natural_right {L : Type} [Field L] [CharZero L]
    {X Y Y' P P' : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Y'.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sY' : Y' ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
    {sP' : P' ⟶ Spec (CommRingCat.of L)}
    {D' : KProdData sX sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFX : F.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hY' : Nonempty (FinAffineCover Y')) (hP : Nonempty (FinAffineCover P))
    (hP' : Nonempty (FinAffineCover P')) (p d : ℕ)
    (tr' : H_dR sY' hY' (Int.ofNat d) →ₗ[L] L)
    (z : H_dR sP hP (Int.ofNat (p + d))) :
    kunnethPushforward D' hX hY' hP' p d tr' (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z) =
      kunnethPushforward D hX hY hP p d (tr'.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d))) z := by
  let t := (H_dR_kunnethEquiv D hX hY hP (p + d)).symm z
  have hz : z = H_dR_kunnethMap D hX hY hP (p + d) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + d)).apply_symm_apply z).symm
  rw [hz, H_dR_kunnethMap_natural_apply F hX hY' hP' hX hY hP (p + d) t,
    kunnethPushforward_kunnethMap, kunnethPushforward_kunnethMap]
  have hXid : H_dR_pullback F.hX hX hX (Int.ofNat p) = LinearMap.id := by
    have hsub : ∀ (f : X ⟶ X) (hf : f = 𝟙 X) (hfs : f ≫ sX = sX),
        H_dR_pullback hfs hX hX (Int.ofNat p) = LinearMap.id := fun f hf hfs => by
      subst hf; exact H_dR_pullback_id sX hX (Int.ofNat p)
    exact hsub F.fX hFX F.hX
  change (TensorProduct.rid L _) (tr'.lTensor _ (TensorProduct.map (H_dR_pullback F.hX hX hX (Int.ofNat p))
    (H_dR_pullback F.hY hY' hY (Int.ofNat d)) (t p d ⟨rfl⟩))) =
    (TensorProduct.rid L _) ((tr'.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d))).lTensor _ (t p d ⟨rfl⟩))
  rw [hXid]
  obtain ⟨v, hv⟩ : ∃ v : H_dR sX hX (Int.ofNat p) ⊗[L] H_dR sY hY (Int.ofNat d),
      v = t p d ⟨rfl⟩ := ⟨_, rfl⟩
  rw [← hv]; clear hv
  induction v using TensorProduct.inductionOn with
  | tmul u w =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, TensorProduct.rid_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Abstract `ω`-averaging pushforward identity over any char-0 field `L`. -/
theorem kunnethPushforward_of_omega_avg {L : Type} [Field L] [CharZero L]
    {X Y₁ Y₂ P₁ P₂ : Scheme.{0}} [X.IsSeparated] [Y₁.IsSeparated] [Y₂.IsSeparated]
    [P₁.IsSeparated] [P₂.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY₁ : Y₁ ⟶ Spec (CommRingCat.of L)}
    {sY₂ : Y₂ ⟶ Spec (CommRingCat.of L)} {sP₁ : P₁ ⟶ Spec (CommRingCat.of L)}
    {sP₂ : P₂ ⟶ Spec (CommRingCat.of L)}
    {D₁ : KProdData sX sY₁ sP₁} {D₂ : KProdData sX sY₂ sP₂}
    (Fω : KProdHom D₁ D₁) (hFωX : Fω.fX = 𝟙 X)
    (Fπ : KProdHom D₁ D₂) (hFπX : Fπ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY₁ : Nonempty (FinAffineCover Y₁))
    (hY₂ : Nonempty (FinAffineCover Y₂)) (hP₁ : Nonempty (FinAffineCover P₁))
    (hP₂ : Nonempty (FinAffineCover P₂))
    (tr : H_dR sY₁ hY₁ 6 →ₗ[L] L)
    (htr_omega : ∀ y : H_dR sY₁ hY₁ 6,
      tr (H_dR_pullback Fω.hY hY₁ hY₁ 6 y) = tr y)
    (b : H_dR sP₁ hP₁ 7) (a : H_dR sP₂ hP₂ 7)
    (havg : b + H_dR_pullback Fω.hP hP₁ hP₁ 7 b +
        H_dR_pullback Fω.hP hP₁ hP₁ 7 (H_dR_pullback Fω.hP hP₁ hP₁ 7 b) =
      -(H_dR_pullback Fπ.hP hP₁ hP₂ 7 a)) :
    kunnethPushforward D₁ hX hY₁ hP₁ 1 6 tr b =
      (-(1 / 3 : L)) • kunnethPushforward D₂ hX hY₂ hP₂ 1 6
        (tr.comp (H_dR_pullback Fπ.hY hY₁ hY₂ 6)) a := by
  have htr_comp_omega : tr.comp (H_dR_pullback Fω.hY hY₁ hY₁ (Int.ofNat 6)) = tr :=
    LinearMap.ext htr_omega
  let pf := kunnethPushforward D₁ hX hY₁ hP₁ 1 6 tr
  have hpf_omega : ∀ z : H_dR sP₁ hP₁ 7,
      pf (H_dR_pullback Fω.hP hP₁ hP₁ 7 z) = pf z := fun z => by
    have hnat := kunnethPushforward_natural_right Fω hFωX hX hY₁ hY₁ hP₁ hP₁ 1 6 tr z
    refine hnat.trans ?_
    change kunnethPushforward D₁ hX hY₁ hP₁ 1 6
      (tr.comp (H_dR_pullback Fω.hY hY₁ hY₁ (Int.ofNat 6))) z = pf z
    rw [htr_comp_omega]
  have hpf_avg := congrArg pf havg
  rw [map_add, map_add, map_neg, hpf_omega, hpf_omega, hpf_omega] at hpf_avg
  have hpi_nat : pf (H_dR_pullback Fπ.hP hP₁ hP₂ 7 a) =
      kunnethPushforward D₂ hX hY₂ hP₂ 1 6 (tr.comp (H_dR_pullback Fπ.hY hY₁ hY₂ 6)) a :=
    kunnethPushforward_natural_right Fπ hFπX hX hY₂ hY₁ hP₂ hP₁ 1 6 tr a
  rw [hpi_nat] at hpf_avg
  have h3 : (3 : L) • pf b = -(kunnethPushforward D₂ hX hY₂ hP₂ 1 6
      (tr.comp (H_dR_pullback Fπ.hY hY₁ hY₂ 6)) a) := by
    have hsum3 : pf b + pf b + pf b = (3 : L) • pf b := by
      rw [show (3 : L) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
    exact hsum3.symm.trans hpf_avg
  have h3ne : (3 : L) ≠ 0 := three_ne_zero
  have hscaled := congrArg ((3 : L)⁻¹ • ·) h3
  rw [smul_smul, inv_mul_cancel₀ h3ne, one_smul, smul_neg, ← neg_smul] at hscaled
  simpa only [one_div] using hscaled

/-- Abstract `ω`-averaging pushforward applied to a finite Künneth tensor sum over any char-0 field `L`,
using plain-function wrappers `applyPullbackP3` and `mkHdRLinMap` for fast kernel checking. -/
theorem kunnethPushforward_of_omega_avg_sum {L : Type} [Field L] [CharZero L]
    {X Y₁ Y₂ P₁ P₂ : Scheme.{0}} [X.IsSeparated] [Y₁.IsSeparated] [Y₂.IsSeparated]
    [P₁.IsSeparated] [P₂.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY₁ : Y₁ ⟶ Spec (CommRingCat.of L)}
    {sY₂ : Y₂ ⟶ Spec (CommRingCat.of L)} {sP₁ : P₁ ⟶ Spec (CommRingCat.of L)}
    {sP₂ : P₂ ⟶ Spec (CommRingCat.of L)}
    {D₁ : KProdData sX sY₁ sP₁} {D₂ : KProdData sX sY₂ sP₂}
    (Fω : KProdHom D₁ D₁) (hFωX : Fω.fX = 𝟙 X)
    (Fπ : KProdHom D₁ D₂) (hFπX : Fπ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY₁ : Nonempty (FinAffineCover Y₁))
    (hY₂ : Nonempty (FinAffineCover Y₂)) (hP₁ : Nonempty (FinAffineCover P₁))
    (hP₂ : Nonempty (FinAffineCover P₂))
    (trFun : H_dR sY₁ hY₁ 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY₁ hY₁ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sY₁ hY₁ 6,
      trFun (applyPullbackP3 Fω.hY hY₁ hY₁ 6 y) = trFun y)
    (b : H_dR sP₁ hP₁ 7) (a : H_dR sP₂ hP₂ 7)
    (havg : b + applyPullbackP3 Fω.hP hP₁ hP₁ 7 b +
        applyPullbackP3 Fω.hP hP₁ hP₁ 7 (applyPullbackP3 Fω.hP hP₁ hP₁ 7 b) =
      -(applyPullbackP3 Fπ.hP hP₁ hP₂ 7 a))
    {ι : Type} (s : Finset ι)
    (u : ι → H_dR sX hX 1) (v : ι → H_dR sY₂ hY₂ 6) (c : ι → L)
    (ha_sum : a = ∑ e ∈ s, H_dR_kunnethMap D₂ hX hY₂ hP₂ (1 + 6)
      (HdRTensor.single sX hX sY₂ hY₂ 1 6 (u e ⊗ₜ[L] v e)))
    (htr_pi : ∀ e ∈ s, trFun (applyPullbackP3 Fπ.hY hY₁ hY₂ 6 (v e)) = c e) :
    kunnethPushforward D₁ hX hY₁ hP₁ 1 6 (mkHdRLinMap hY₁ 6 trFun htr_add htr_smul) b =
      (-(1 / 3 : L)) • ∑ e ∈ s, c e • u e := by
  have h1 := kunnethPushforward_of_omega_avg Fω hFωX Fπ hFπX hX hY₁ hY₂ hP₁ hP₂
    (mkHdRLinMap hY₁ 6 trFun htr_add htr_smul) htr_omega b a havg
  rw [h1, ha_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [kunnethPushforward_single_tmul, LinearMap.comp_apply]
  exact congrArg (· • u e) (htr_pi e he)

/-- **Master Pushforward Theorem:**
For any Artinian transformation matrix `S : ArtSysR1` for `gensArtR1` (`S.f = gensArtR1, S.d = degsArt4`)
and any `ω_T`-invariant trace functional `trFun : H^6_{dR}(T_K / K) → K` whose pullback to `ℙ³_K`
evaluates `stdEulerClass S.hN e` to `δ_{e, diagExpP3 S.N}`,
the Künneth fiber pushforward of `bridge6Class` along `trFun` equals
`-(1 / 3 : K) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))`. -/
theorem kunnethPushforward_bridge6_eq_r1OneForm (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK_P3 ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0) :
    kunnethPushforward prodDataU1xTK ⟨curveU1Cover1⟩ ⟨tkCover4⟩ ⟨cov24⟩ 1 6
        (mkHdRLinMap ⟨tkCover4⟩ 6 trFun htr_add htr_smul) bridge6Class =
      (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) := by
  have hP : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) := by
    rw [hd]; exact testNumR1P3_isHomogeneous
  have htr_omega' : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 omegaTK_comp_sTK_P3 ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := htr_omega
  have htr_pi' : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (applyPullbackP3 piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0 := htr_pi
  have havg' : bridge6Class +
      applyPullbackP3 idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class +
      applyPullbackP3 idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7
        (applyPullbackP3 idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class) =
      -(applyPullbackP3 idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ 7
        (S.artClassU1xP3 testNumR1P3 hP)) :=
    bridge6Class_omega_sum_eq_neg_idPiU1_artClass S hf hd
  have h1 := kunnethPushforward_of_omega_avg_sum (L := K) idOmegaU1ProdHom rfl idPiU1ProdHom rfl
    ⟨curveU1Cover1⟩ ⟨tkCover4⟩ ⟨p3StdCover⟩ ⟨cov24⟩ ⟨rectP3Cover⟩
    trFun htr_add htr_smul htr_omega'
    bridge6Class (S.artClassU1xP3 testNumR1P3 hP) havg'
    (testNumR1P3 * S.A.det).support.attach
    (fun e => r1OneFormClass ((testNumR1P3 * S.A.det).coeff e.1))
    (fun e => stdEulerClass S.hN e.1 (by
      have hh := S.P_mul_detA_homog testNumR1P3 hP (MvPolynomial.mem_support_iff.mp e.2)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))
    (fun e => if e.1 = diagExpP3 S.N then (1 : K) else 0)
    (S.artClassU1xP3_eq_sum_kunneth testNumR1P3 hP)
    (fun e _ => htr_pi' e.1 _)
  rw [h1]
  congr 1
  by_cases hmem : diagExpP3 S.N ∈ (testNumR1P3 * S.A.det).support
  · rw [Finset.sum_eq_single ⟨diagExpP3 S.N, hmem⟩]
    · simp only [↓reduceIte, one_smul]
    · intro e _ hne
      have hne' : e.1 ≠ diagExpP3 S.N := fun h => hne (Subtype.ext h)
      simp only [hne', ↓reduceIte, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem, r1OneFormClass_zero]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hne' : e.1 ≠ diagExpP3 S.N := fun h => hmem (h ▸ e.2)
    simp only [hne', ↓reduceIte, zero_smul]

end StdEulerAndKunnethPushforward

end FptGysinBindP3
