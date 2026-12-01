import HodgeComputer.Constructions.CechDeRham.KunnethScheme
import HodgeComputer.Constructions.CechDeRham.KunnethPullback

/-!
# KunnethInduction: General Scheme-Level Algebraic de Rham Künneth Quasi-Isomorphism

Over a base field `K`, this module proves cover-size induction for the Künneth quasi-isomorphism.
Using two-variable Mayer–Vietoris induction on the sizes of the finite affine covers `U` of `X`
and `V` of `Y` (`ExcisionCoverQuad.isQuasiIso_of_sup_eq_top` + `KChainMap.isQuasiIso_of_mv` +
`tensor_excision_left/right` + `KProdData.restrictLeft/Right`), it proves:

* `kunnethChainMap_isQuasiIso`: for ANY separated `K`-schemes `X, Y, P`, ANY product data
  `D : KProdData sX sY sP` (in particular `KProdData.ofPullback sX sY` on `X ×_K Y`), and ANY
  finite affine covers `U` of `X` and `V` of `Y`, the external cross product
  `kunnethChainMap D U V : C(X, U) ⊗_K C(Y, V) → C(P, D.cover U V)` is a quasi-isomorphism!
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [Field K]

section CoverInvariance

variable {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Refinement invariance of `(kunnethChainMap D U V).IsQuasiIso`: if `U'` refines `U` and `V'`
refines `V`, then `kunnethChainMap D U V` is a quasi-iso iff `kunnethChainMap D U' V'` is. -/
lemma kunnethChainMap_isQuasiIso_iff_refinement (D : KProdData sX sY sP)
    (U U' : FinAffineCover X) (V V' : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ j, V'.open_ j ≤ V.open_ (ρV j)) :
    (kunnethChainMap D U V).IsQuasiIso ↔ (kunnethChainMap D U' V').IsQuasiIso := by
  have hnat := kunnethChainMap_natural (KProdHom.id D) U' U V' V ρU hρU ρV hρV
  have hP : (pullbackChainMap (KProdHom.id D).hP (D.cover U' V') (D.cover U V) (prodIdx ρU ρV)
      ((KProdHom.id D).cover_le U' U V' V ρU hρU ρV hρV)).IsQuasiIso :=
    refinementMap_isQuasiIso sP (D.cover U V) (D.cover U' V') (prodIdx ρU ρV)
      ((KProdHom.id D).cover_le U' U V' V ρU hρU ρV hρV)
  have hXY : (tensorChainMap (pullbackChainMap (KProdHom.id D).hX U' U ρU hρU)
      (pullbackChainMap (KProdHom.id D).hY V' V ρV hρV)).IsQuasiIso :=
    tensorChainMap_isQuasiIso
      (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V)
      (cechDeRhamComplex_isNatSupported sX U') (cechDeRhamComplex_isNatSupported sY V')
      (refinementMap_isQuasiIso sX U U' ρU hρU) (refinementMap_isQuasiIso sY V V' ρV hρV)
  constructor
  · intro h
    have hcomp : ((pullbackChainMap (KProdHom.id D).hP (D.cover U' V') (D.cover U V)
        (prodIdx ρU ρV) _).comp (kunnethChainMap D U V)).IsQuasiIso := hP.comp h
    rw [hnat] at hcomp
    exact KChainMap.isQuasiIso_of_comp_right hcomp hXY
  · intro h
    have hcomp : ((kunnethChainMap D U' V').comp
        (tensorChainMap (pullbackChainMap (KProdHom.id D).hX U' U ρU hρU)
          (pullbackChainMap (KProdHom.id D).hY V' V ρV hρV))).IsQuasiIso := h.comp hXY
    rw [← hnat] at hcomp
    exact KChainMap.isQuasiIso_of_comp_left hcomp hP

/-- Cover independence of `(kunnethChainMap D U V).IsQuasiIso` for ANY covers `U₁, U₂` of `X`
and `V₁, V₂` of `Y`. -/
lemma kunnethChainMap_isQuasiIso_iff (D : KProdData sX sY sP)
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y) :
    (kunnethChainMap D U₁ V₁).IsQuasiIso ↔ (kunnethChainMap D U₂ V₂).IsQuasiIso := by
  let U₁₂ := U₁.interCover U₂
  let V₁₂ := V₁.interCover V₂
  have h1 := kunnethChainMap_isQuasiIso_iff_refinement D U₁ U₁₂ V₁ V₁₂
    (U₁.interCoverLeft U₂) (U₁.interCoverLeft_le U₂)
    (V₁.interCoverLeft V₂) (V₁.interCoverLeft_le V₂)
  have h2 := kunnethChainMap_isQuasiIso_iff_refinement D U₂ U₁₂ V₂ V₁₂
    (U₁.interCoverRight U₂) (U₁.interCoverRight_le U₂)
    (V₁.interCoverRight V₂) (V₁.interCoverRight_le V₂)
  exact h1.trans h2.symm

end CoverInvariance

section AffineSmallCovers

/-- A scheme admitting a `0`-open affine cover is empty, hence affine. -/
lemma isAffine_of_cover_zero {X : Scheme.{u}} (U : FinAffineCover X) (hm : U.m = 0) :
    IsAffine X := by
  have htop : (⊤ : X.Opens) = ⊥ := by
    rw [← U.covers]
    refine Opens.ext (Set.ext fun x => ?_)
    change x ∈ ⨆ i : Fin U.m, U.open_ i ↔ False
    simp only [Opens.mem_iSup, iff_false, not_exists]
    intro i; exact Fin.elim0 (hm ▸ i)
  have haff : IsAffineOpen (⊤ : X.Opens) := by rw [htop]; exact isAffineOpen_bot X
  have : IsAffine (⊤ : X.Opens) := haff
  exact IsAffine.of_isIso (Scheme.topIso X).inv

/-- A scheme admitting a `1`-open affine cover is affine. -/
lemma isAffine_of_cover_one {X : Scheme.{u}} (U : FinAffineCover X) (hm : U.m = 1) :
    IsAffine X := by
  let i0 : Fin U.m := ⟨0, by omega⟩
  have htop : (⊤ : X.Opens) = U.open_ i0 := by
    rw [← U.covers]
    refine le_antisymm ?_ (le_iSup U.open_ i0)
    refine iSup_le fun i => ?_
    have hi : i = i0 := Fin.ext (by omega)
    rw [hi]
  have haff : IsAffineOpen (⊤ : X.Opens) := by rw [htop]; exact U.isAffine i0
  have : IsAffine (⊤ : X.Opens) := haff
  exact IsAffine.of_isIso (Scheme.topIso X).inv

end AffineSmallCovers

section LeftExcision

variable {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Product morphism `D.restrictLeft W → D` along `W.ι × id_Y`. -/
def KProdHom.ofRestrictLeft (D : KProdData sX sY sP) (W : X.Opens) :
    KProdHom (D.restrictLeft W) D where
  fX := W.ι
  fY := 𝟙 Y
  fP := (D.π₁ ⁻¹ᵁ W).ι
  hX := rfl
  hY := Category.id_comp sY
  hP := rfl
  h₁ := (D.restrictLeft_π₁_ι W).symm
  h₂ := by rw [D.restrictLeft_π₂, Category.comp_id]

/-- Product morphism `D.restrictLeft W₁ → D.restrictLeft W₂` for `W₁ ≤ W₂`. -/
def KProdHom.ofRestrictLeftLE (D : KProdData sX sY sP) {W₁ W₂ : X.Opens} (hW : W₁ ≤ W₂) :
    KProdHom (D.restrictLeft W₁) (D.restrictLeft W₂) where
  fX := X.homOfLE hW
  fY := 𝟙 Y
  fP := P.homOfLE (show D.π₁ ⁻¹ᵁ W₁ ≤ D.π₁ ⁻¹ᵁ W₂ from fun _ hx => hW hx)
  hX := by rw [← Category.assoc, Scheme.homOfLE_ι]
  hY := Category.id_comp sY
  hP := by rw [← Category.assoc, Scheme.homOfLE_ι]
  h₁ := by
    rw [← cancel_mono W₂.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      D.restrictLeft_π₁_ι W₂, D.restrictLeft_π₁_ι W₁, ← Category.assoc, Scheme.homOfLE_ι]
  h₂ := by
    rw [D.restrictLeft_π₂, D.restrictLeft_π₂, Category.comp_id, ← Category.assoc,
      Scheme.homOfLE_ι]

/-- Lifting an `ExcisionCoverQuad U₁ U₂` on `X` to `ExcisionCoverQuad (π₁ ⁻¹ U₁) (π₁ ⁻¹ U₂)` on `P`
by crossing every cover with a fixed cover `V` of `Y`. -/
def prodExcisionQuadLeft (D : KProdData sX sY sP) {U₁ U₂ : X.Opens}
    (Q : ExcisionCoverQuad U₁ U₂) (V : FinAffineCover Y) :
    ExcisionCoverQuad (D.π₁ ⁻¹ᵁ U₁) (D.π₁ ⁻¹ᵁ U₂) where
  CovX := D.cover Q.CovX V
  CovU := (D.restrictLeft U₁).cover Q.CovU V
  CovV := (D.restrictLeft U₂).cover Q.CovV V
  CovUV := (D.restrictLeft (U₁ ⊓ U₂)).cover Q.CovUV V
  ρX := prodIdx Q.ρX id
  hρX := (KProdHom.ofRestrictLeft D U₁).cover_le Q.CovU Q.CovX V V Q.ρX Q.hρX id (fun _ => le_refl _)
  ρV := prodIdx Q.ρV id
  hρV := (KProdHom.ofRestrictLeftLE D (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).cover_le Q.CovUV Q.CovV V V
    Q.ρV Q.hρV id (fun _ => le_refl _)
  πV := prodIdx Q.πV id
  hπV := (KProdHom.ofRestrictLeft D U₂).cover_le Q.CovV Q.CovX V V Q.πV Q.hπV id (fun _ => le_refl _)
  πUV := prodIdx Q.πUV id
  hπUV := (KProdHom.ofRestrictLeftLE D (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).cover_le Q.CovUV Q.CovU V V
    Q.πUV Q.hπUV id (fun _ => le_refl _)
  hidx := by
    funext k
    change prodIdx Q.πV id (prodIdx Q.ρV id k) = prodIdx Q.ρX id (prodIdx Q.πUV id k)
    simp only [prodIdx, KProdData.coverFst, KProdData.coverSnd, Equiv.symm_apply_apply, id_eq]
    exact congrArg finProdFinEquiv (Prod.ext (congrFun Q.hidx (finProdFinEquiv.symm k).1) rfl)

omit [Y.IsSeparated] in
/-- **Left Mayer–Vietoris step for Künneth:** if `U₁ ⊔ U₂ = ⊤` on `X` and `kunnethChainMap` is a
quasi-iso on `U₁`, `U₂`, and `U₁ ⊓ U₂` (against `V` on `Y`), then it is a quasi-iso on `X`. -/
theorem kunnethChainMap_isQuasiIso_of_excision_left (D : KProdData sX sY sP)
    {U₁ U₂ : X.Opens} (hUV : U₁ ⊔ U₂ = ⊤) (Q : ExcisionCoverQuad U₁ U₂) (V : FinAffineCover Y)
    (h1 : (kunnethChainMap (D.restrictLeft U₁) Q.CovU V).IsQuasiIso)
    (h2 : (kunnethChainMap (D.restrictLeft U₂) Q.CovV V).IsQuasiIso)
    (h12 : (kunnethChainMap (D.restrictLeft (U₁ ⊓ U₂)) Q.CovUV V).IsQuasiIso) :
    (kunnethChainMap D Q.CovX V).IsQuasiIso := by
  let QP := prodExcisionQuadLeft D Q V
  have hUV_P : (D.π₁ ⁻¹ᵁ U₁) ⊔ (D.π₁ ⁻¹ᵁ U₂) = ⊤ := by
    apply Opens.ext; ext x
    change D.π₁ x ∈ U₁ ∨ D.π₁ x ∈ U₂ ↔ True
    have hx : D.π₁ x ∈ U₁ ⊔ U₂ := by rw [hUV]; trivial
    simpa [Opens.mem_sup] using hx
  have hexX := Q.isQuasiIso_of_sup_eq_top sX hUV
  have hexP := QP.isQuasiIso_of_sup_eq_top sP hUV_P
  let rX := pullbackChainMap (f := U₁.ι) (sY := sX) rfl Q.CovU Q.CovX Q.ρX Q.hρX
  let sX_V := pullbackChainMap (f := U₂.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV
  let rX' := pullbackChainMap (f := X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) (sY := U₂.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovV Q.ρV Q.hρV
  let sX₁ := pullbackChainMap (f := X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) (sY := U₁.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV
  have hsqX : rX'.comp sX_V = sX₁.comp rX := Q.comm_sq sX
  have hsqA : (tensorChainMap rX' (KChainMap.id (cechDeRhamComplex sY V))).comp
      (tensorChainMap sX_V (KChainMap.id (cechDeRhamComplex sY V))) =
      (tensorChainMap sX₁ (KChainMap.id (cechDeRhamComplex sY V))).comp
        (tensorChainMap rX (KChainMap.id (cechDeRhamComplex sY V))) := by
    rw [← tensorChainMap_comp, ← tensorChainMap_comp, hsqX]
  have hexA := tensor_excision_left (C := cechDeRhamComplex sY V) hsqX
    (cechDeRhamComplex_isNatSupported sX Q.CovX)
    (cechDeRhamComplex_isNatSupported (U₁.ι ≫ sX) Q.CovU)
    (cechDeRhamComplex_isNatSupported (U₂.ι ≫ sX) Q.CovV)
    (cechDeRhamComplex_isNatSupported ((U₁ ⊓ U₂).ι ≫ sX) Q.CovUV)
    (cechDeRhamComplex_isNatSupported sY V) hsqA hexX
  have hnat_id : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sA' sY sP'} {D₂' : KProdData sB' sY sQ'}
      (F : KProdHom D₁' D₂') (hFY : F.fY = 𝟙 Y)
      (CA : FinAffineCover A') (CB : FinAffineCover B')
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fX ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover CA V) (D₂'.cover CB V) (prodIdx ρ id)
        (F.cover_le CA CB V V ρ hρ id (by intro j; rw [hFY]; exact le_refl _))).comp
        (kunnethChainMap D₂' CB V) =
      (kunnethChainMap D₁' CA V).comp
        (tensorChainMap (pullbackChainMap F.hX CA CB ρ hρ)
          (KChainMap.id (cechDeRhamComplex sY V))) := by
    intro A' B' P' Q' sA' sB' sP' sQ' D₁' D₂' F hFY CA CB ρ hρ
    have hn := kunnethChainMap_natural F CA CB V V ρ hρ id (by intro j; rw [hFY]; exact le_refl _)
    have hid : pullbackChainMap F.hY V V id (by intro j; rw [hFY]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sY V) := by
      have h1 := pullbackChainMap_congr hFY F.hY (Category.id_comp sY) V V rfl
        (by intro j; rw [hFY]; exact le_refl _) (fun _ => le_refl _)
      exact h1.trans (refinementMap_id sY V)
    rw [hid] at hn
    exact hn
  exact KChainMap.isQuasiIso_of_mv hsqA (QP.comm_sq sP)
    (kunnethChainMap D Q.CovX V)
    (kunnethChainMap (D.restrictLeft U₁) Q.CovU V)
    (kunnethChainMap (D.restrictLeft U₂) Q.CovV V)
    (kunnethChainMap (D.restrictLeft (U₁ ⊓ U₂)) Q.CovUV V)
    (hnat_id (KProdHom.ofRestrictLeft D U₁) rfl Q.CovU Q.CovX Q.ρX Q.hρX)
    (hnat_id (KProdHom.ofRestrictLeft D U₂) rfl Q.CovV Q.CovX Q.πV Q.hπV)
    (hnat_id (KProdHom.ofRestrictLeftLE D inf_le_right) rfl Q.CovUV Q.CovV Q.ρV Q.hρV)
    (hnat_id (KProdHom.ofRestrictLeftLE D inf_le_left) rfl Q.CovUV Q.CovU Q.πUV Q.hπUV)
    hexA hexP h1 h2 h12

/-- **Left induction on `U.m`:** fix a separated `K`-scheme `Y` and cover `V`. If
`kunnethChainMap` is a quasi-iso whenever `X` is affine, then it is a quasi-iso for ALL separated
`X` and ALL finite affine covers `U` of `X`! -/
theorem kunnethChainMap_isQuasiIso_left_induct
    {Y : Scheme.{u}} [Y.IsSeparated] {sY : Y ⟶ Spec (CommRingCat.of K)} (V : FinAffineCover Y)
    (hBase : ∀ {X P : Scheme.{u}} [X.IsSeparated] [P.IsSeparated] [IsAffine X]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
      (D : KProdData sX sY sP) (U : FinAffineCover X),
      (kunnethChainMap D U V).IsQuasiIso) :
    ∀ (n : ℕ) {X P : Scheme.{u}} [X.IsSeparated] [P.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
      (D : KProdData sX sY sP) (U : FinAffineCover X),
      U.m = n → (kunnethChainMap D U V).IsQuasiIso := by
  intro n
  induction n with
  | zero =>
    intro X P _ _ sX sP D U hm
    have : IsAffine X := isAffine_of_cover_zero U hm
    exact hBase D U
  | succ m ih =>
    intro X P _ _ sX sP D U hm
    cases m with
    | zero =>
      have : IsAffine X := isAffine_of_cover_one U hm
      exact hBase D U
    | succ m' =>
      let U₁ : X.Opens := ⨆ i : Fin (m' + 1), U.open_ (Fin.cast (by omega) i.castSucc)
      let U₂ : X.Opens := U.open_ (Fin.cast (by omega) (Fin.last (m' + 1)))
      have hU₂_aff : IsAffineOpen U₂ := U.isAffine _
      have hUV : U₁ ⊔ U₂ = ⊤ := by
        rw [← U.covers]
        refine le_antisymm (by rw [U.covers]; exact le_top) (iSup_le fun i => ?_)
        have hi : i = Fin.cast (by omega) (Fin.cast (by omega) i : Fin (m' + 1 + 1)) := by
          ext; rfl
        rw [hi]
        generalize (Fin.cast (by omega) i : Fin (m' + 1 + 1)) = j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact le_sup_right
        · exact (le_iSup (fun k : Fin (m' + 1) => U.open_ (Fin.cast (by omega) k.castSucc)) k).trans
            le_sup_left
      let CovU₁ : FinAffineCover U₁.toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => U.open_ (Fin.cast (by omega) i.castSucc))
        (fun i => le_iSup (fun j : Fin (m' + 1) => U.open_ (Fin.cast (by omega) j.castSucc)) i)
        (fun i => U.isAffine _) rfl
      let CovU₂ : FinAffineCover U₂.toScheme := FinAffineCover.ofIsAffineOpen hU₂_aff
      let CovU₁₂ : FinAffineCover (U₁ ⊓ U₂).toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => U.open_ (Fin.cast (by omega) i.castSucc) ⊓ U₂)
        (fun i => le_inf (inf_le_left.trans
          (le_iSup (fun j : Fin (m' + 1) => U.open_ (Fin.cast (by omega) j.castSucc)) i)) inf_le_right)
        (fun i => (U.isAffine _).inf hU₂_aff)
        (by
          apply Opens.ext; ext x
          change x ∈ ⨆ i : Fin (m' + 1), U.open_ (Fin.cast (by omega) i.castSucc) ⊓ U₂ ↔
            x ∈ U₁ ⊓ U₂
          simp only [U₁, Opens.mem_iSup, Opens.mem_inf]
          exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, h2⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, h2⟩⟩)
      let Q := ExcisionCoverQuad.ofCovers hUV CovU₁ CovU₂
      have h1 : (kunnethChainMap (D.restrictLeft U₁) Q.CovU V).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictLeft U₁) CovU₁ Q.CovU V V).mp
          (ih (D.restrictLeft U₁) CovU₁ rfl)
      have : IsAffine U₂.toScheme := hU₂_aff
      have h2 : (kunnethChainMap (D.restrictLeft U₂) Q.CovV V).IsQuasiIso :=
        hBase (D.restrictLeft U₂) Q.CovV
      have h12 : (kunnethChainMap (D.restrictLeft (U₁ ⊓ U₂)) Q.CovUV V).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictLeft (U₁ ⊓ U₂)) CovU₁₂ Q.CovUV V V).mp
          (ih (D.restrictLeft (U₁ ⊓ U₂)) CovU₁₂ rfl)
      exact (kunnethChainMap_isQuasiIso_iff D Q.CovX U V V).mp
        (kunnethChainMap_isQuasiIso_of_excision_left D hUV Q V h1 h2 h12)

end LeftExcision

section RightExcision

variable {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Product morphism `D.restrictRight W → D` along `id_X × W.ι`. -/
def KProdHom.ofRestrictRight (D : KProdData sX sY sP) (W : Y.Opens) :
    KProdHom (D.restrictRight W) D where
  fX := 𝟙 X
  fY := W.ι
  fP := (D.π₂ ⁻¹ᵁ W).ι
  hX := Category.id_comp sX
  hY := rfl
  hP := rfl
  h₁ := by rw [D.restrictRight_π₁, Category.comp_id]
  h₂ := (D.restrictRight_π₂_ι W).symm

/-- Product morphism `D.restrictRight W₁ → D.restrictRight W₂` for `W₁ ≤ W₂`. -/
def KProdHom.ofRestrictRightLE (D : KProdData sX sY sP) {W₁ W₂ : Y.Opens} (hW : W₁ ≤ W₂) :
    KProdHom (D.restrictRight W₁) (D.restrictRight W₂) where
  fX := 𝟙 X
  fY := Y.homOfLE hW
  fP := P.homOfLE (show D.π₂ ⁻¹ᵁ W₁ ≤ D.π₂ ⁻¹ᵁ W₂ from fun _ hx => hW hx)
  hX := Category.id_comp sX
  hY := by rw [← Category.assoc, Scheme.homOfLE_ι]
  hP := by rw [← Category.assoc, Scheme.homOfLE_ι]
  h₁ := by
    rw [D.restrictRight_π₁, D.restrictRight_π₁, Category.comp_id, ← Category.assoc,
      Scheme.homOfLE_ι]
  h₂ := by
    rw [← cancel_mono W₂.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      D.restrictRight_π₂_ι W₂, D.restrictRight_π₂_ι W₁, ← Category.assoc, Scheme.homOfLE_ι]

/-- Lifting an `ExcisionCoverQuad V₁ V₂` on `Y` to `ExcisionCoverQuad (π₂ ⁻¹ V₁) (π₂ ⁻¹ V₂)` on `P`
by crossing every cover with a fixed cover `U` of `X`. -/
def prodExcisionQuadRight (D : KProdData sX sY sP) (U : FinAffineCover X)
    {V₁ V₂ : Y.Opens} (Q : ExcisionCoverQuad V₁ V₂) :
    ExcisionCoverQuad (D.π₂ ⁻¹ᵁ V₁) (D.π₂ ⁻¹ᵁ V₂) where
  CovX := D.cover U Q.CovX
  CovU := (D.restrictRight V₁).cover U Q.CovU
  CovV := (D.restrictRight V₂).cover U Q.CovV
  CovUV := (D.restrictRight (V₁ ⊓ V₂)).cover U Q.CovUV
  ρX := prodIdx id Q.ρX
  hρX := (KProdHom.ofRestrictRight D V₁).cover_le U U Q.CovU Q.CovX id (fun _ => le_refl _) Q.ρX Q.hρX
  ρV := prodIdx id Q.ρV
  hρV := (KProdHom.ofRestrictRightLE D (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).cover_le U U Q.CovUV Q.CovV
    id (fun _ => le_refl _) Q.ρV Q.hρV
  πV := prodIdx id Q.πV
  hπV := (KProdHom.ofRestrictRight D V₂).cover_le U U Q.CovV Q.CovX id (fun _ => le_refl _) Q.πV Q.hπV
  πUV := prodIdx id Q.πUV
  hπUV := (KProdHom.ofRestrictRightLE D (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).cover_le U U Q.CovUV Q.CovU
    id (fun _ => le_refl _) Q.πUV Q.hπUV
  hidx := by
    funext k
    change prodIdx id Q.πV (prodIdx id Q.ρV k) = prodIdx id Q.ρX (prodIdx id Q.πUV k)
    simp only [prodIdx, KProdData.coverFst, KProdData.coverSnd, Equiv.symm_apply_apply, id_eq]
    exact congrArg finProdFinEquiv (Prod.ext rfl (congrFun Q.hidx (finProdFinEquiv.symm k).2))

omit [X.IsSeparated] in
/-- **Right Mayer–Vietoris step for Künneth:** if `V₁ ⊔ V₂ = ⊤` on `Y` and `kunnethChainMap` is a
quasi-iso on `V₁`, `V₂`, and `V₁ ⊓ V₂` (against `U` on `X`), then it is a quasi-iso on `Y`. -/
theorem kunnethChainMap_isQuasiIso_of_excision_right (D : KProdData sX sY sP)
    (U : FinAffineCover X) {V₁ V₂ : Y.Opens} (hV : V₁ ⊔ V₂ = ⊤) (Q : ExcisionCoverQuad V₁ V₂)
    (h1 : (kunnethChainMap (D.restrictRight V₁) U Q.CovU).IsQuasiIso)
    (h2 : (kunnethChainMap (D.restrictRight V₂) U Q.CovV).IsQuasiIso)
    (h12 : (kunnethChainMap (D.restrictRight (V₁ ⊓ V₂)) U Q.CovUV).IsQuasiIso) :
    (kunnethChainMap D U Q.CovX).IsQuasiIso := by
  let QP := prodExcisionQuadRight D U Q
  have hV_P : (D.π₂ ⁻¹ᵁ V₁) ⊔ (D.π₂ ⁻¹ᵁ V₂) = ⊤ := by
    apply Opens.ext; ext x
    change D.π₂ x ∈ V₁ ∨ D.π₂ x ∈ V₂ ↔ True
    have hx : D.π₂ x ∈ V₁ ⊔ V₂ := by rw [hV]; trivial
    simpa [Opens.mem_sup] using hx
  have hexY := Q.isQuasiIso_of_sup_eq_top sY hV
  have hexP := QP.isQuasiIso_of_sup_eq_top sP hV_P
  let rY := pullbackChainMap (f := V₁.ι) (sY := sY) rfl Q.CovU Q.CovX Q.ρX Q.hρX
  let sY_V := pullbackChainMap (f := V₂.ι) (sY := sY) rfl Q.CovV Q.CovX Q.πV Q.hπV
  let rY' := pullbackChainMap (f := Y.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) (sY := V₂.ι ≫ sY)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovV Q.ρV Q.hρV
  let sY₁ := pullbackChainMap (f := Y.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) (sY := V₁.ι ≫ sY)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV
  have hsqY : rY'.comp sY_V = sY₁.comp rY := Q.comm_sq sY
  have hsqA : (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) rY').comp
      (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) sY_V) =
      (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) sY₁).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) rY) := by
    rw [← tensorChainMap_comp, ← tensorChainMap_comp, hsqY]
  have hexA := tensor_excision_right (C := cechDeRhamComplex sX U) hsqY
    (cechDeRhamComplex_isNatSupported sY Q.CovX)
    (cechDeRhamComplex_isNatSupported (V₁.ι ≫ sY) Q.CovU)
    (cechDeRhamComplex_isNatSupported (V₂.ι ≫ sY) Q.CovV)
    (cechDeRhamComplex_isNatSupported ((V₁ ⊓ V₂).ι ≫ sY) Q.CovUV)
    (cechDeRhamComplex_isNatSupported sX U) hsqA hexY
  have hnat_id : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sX sA' sP'} {D₂' : KProdData sX sB' sQ'}
      (F : KProdHom D₁' D₂') (hFX : F.fX = 𝟙 X)
      (CA : FinAffineCover A') (CB : FinAffineCover B')
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fY ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover U CA) (D₂'.cover U CB) (prodIdx id ρ)
        (F.cover_le U U CA CB id (by intro j; rw [hFX]; exact le_refl _) ρ hρ)).comp
        (kunnethChainMap D₂' U CB) =
      (kunnethChainMap D₁' U CA).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U))
          (pullbackChainMap F.hY CA CB ρ hρ)) := by
    intro A' B' P' Q' sA' sB' sP' sQ' D₁' D₂' F hFX CA CB ρ hρ
    have hn := kunnethChainMap_natural F U U CA CB id (by intro j; rw [hFX]; exact le_refl _) ρ hρ
    have hid : pullbackChainMap F.hX U U id (by intro j; rw [hFX]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sX U) := by
      have h1 := pullbackChainMap_congr hFX F.hX (Category.id_comp sX) U U rfl
        (by intro j; rw [hFX]; exact le_refl _) (fun _ => le_refl _)
      exact h1.trans (refinementMap_id sX U)
    rw [hid] at hn
    exact hn
  exact KChainMap.isQuasiIso_of_mv hsqA (QP.comm_sq sP)
    (kunnethChainMap D U Q.CovX)
    (kunnethChainMap (D.restrictRight V₁) U Q.CovU)
    (kunnethChainMap (D.restrictRight V₂) U Q.CovV)
    (kunnethChainMap (D.restrictRight (V₁ ⊓ V₂)) U Q.CovUV)
    (hnat_id (KProdHom.ofRestrictRight D V₁) rfl Q.CovU Q.CovX Q.ρX Q.hρX)
    (hnat_id (KProdHom.ofRestrictRight D V₂) rfl Q.CovV Q.CovX Q.πV Q.hπV)
    (hnat_id (KProdHom.ofRestrictRightLE D inf_le_right) rfl Q.CovUV Q.CovV Q.ρV Q.hρV)
    (hnat_id (KProdHom.ofRestrictRightLE D inf_le_left) rfl Q.CovUV Q.CovU Q.πUV Q.hπUV)
    hexA hexP h1 h2 h12

/-- **Right induction on `V.m` for affine `X`:** `kunnethChainMap D U V` is a quasi-iso whenever
`X` is affine and `Y` is any separated `K`-scheme with finite affine cover `V`. -/
theorem kunnethChainMap_isQuasiIso_affine_left
    {X : Scheme.{u}} [X.IsSeparated] [IsAffine X] {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : FinAffineCover X) :
    ∀ (n : ℕ) {Y P : Scheme.{u}} [Y.IsSeparated] [P.IsSeparated]
      {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
      (D : KProdData sX sY sP) (V : FinAffineCover Y),
      V.m = n → (kunnethChainMap D U V).IsQuasiIso := by
  intro n
  induction n with
  | zero =>
    intro Y P _ _ sY sP D V hm
    have : IsAffine Y := isAffine_of_cover_zero V hm
    exact kunnethChainMap_isQuasiIso_affine D U V
  | succ m ih =>
    intro Y P _ _ sY sP D V hm
    cases m with
    | zero =>
      have : IsAffine Y := isAffine_of_cover_one V hm
      exact kunnethChainMap_isQuasiIso_affine D U V
    | succ m' =>
      let V₁ : Y.Opens := ⨆ i : Fin (m' + 1), V.open_ (Fin.cast (by omega) i.castSucc)
      let V₂ : Y.Opens := V.open_ (Fin.cast (by omega) (Fin.last (m' + 1)))
      have hV₂_aff : IsAffineOpen V₂ := V.isAffine _
      have hV : V₁ ⊔ V₂ = ⊤ := by
        rw [← V.covers]
        refine le_antisymm (by rw [V.covers]; exact le_top) (iSup_le fun i => ?_)
        have hi : i = Fin.cast (by omega) (Fin.cast (by omega) i : Fin (m' + 1 + 1)) := by
          ext; rfl
        rw [hi]
        generalize (Fin.cast (by omega) i : Fin (m' + 1 + 1)) = j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact le_sup_right
        · exact (le_iSup (fun k : Fin (m' + 1) => V.open_ (Fin.cast (by omega) k.castSucc)) k).trans
            le_sup_left
      let CovV₁ : FinAffineCover V₁.toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => V.open_ (Fin.cast (by omega) i.castSucc))
        (fun i => le_iSup (fun j : Fin (m' + 1) => V.open_ (Fin.cast (by omega) j.castSucc)) i)
        (fun i => V.isAffine _) rfl
      let CovV₂ : FinAffineCover V₂.toScheme := FinAffineCover.ofIsAffineOpen hV₂_aff
      let CovV₁₂ : FinAffineCover (V₁ ⊓ V₂).toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => V.open_ (Fin.cast (by omega) i.castSucc) ⊓ V₂)
        (fun i => le_inf (inf_le_left.trans
          (le_iSup (fun j : Fin (m' + 1) => V.open_ (Fin.cast (by omega) j.castSucc)) i)) inf_le_right)
        (fun i => (V.isAffine _).inf hV₂_aff)
        (by
          apply Opens.ext; ext x
          change x ∈ ⨆ i : Fin (m' + 1), V.open_ (Fin.cast (by omega) i.castSucc) ⊓ V₂ ↔
            x ∈ V₁ ⊓ V₂
          simp only [V₁, Opens.mem_iSup, Opens.mem_inf]
          exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, h2⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, h2⟩⟩)
      let Q := ExcisionCoverQuad.ofCovers hV CovV₁ CovV₂
      have h1 : (kunnethChainMap (D.restrictRight V₁) U Q.CovU).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictRight V₁) U U CovV₁ Q.CovU).mp
          (ih (D.restrictRight V₁) CovV₁ rfl)
      have : IsAffine V₂.toScheme := hV₂_aff
      have h2 : (kunnethChainMap (D.restrictRight V₂) U Q.CovV).IsQuasiIso :=
        kunnethChainMap_isQuasiIso_affine (D.restrictRight V₂) U Q.CovV
      have h12 : (kunnethChainMap (D.restrictRight (V₁ ⊓ V₂)) U Q.CovUV).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictRight (V₁ ⊓ V₂)) U U CovV₁₂ Q.CovUV).mp
          (ih (D.restrictRight (V₁ ⊓ V₂)) CovV₁₂ rfl)
      exact (kunnethChainMap_isQuasiIso_iff D U U Q.CovX V).mp
        (kunnethChainMap_isQuasiIso_of_excision_right D U hV Q h1 h2 h12)

end RightExcision

/-- **Scheme-Level Algebraic de Rham Künneth Quasi-Isomorphism:**
For ANY separated `K`-schemes `X, Y, P` over a field `K`, ANY product data `D : KProdData sX sY sP`
(in particular `KProdData.ofPullback sX sY` on `X ×_K Y`), and ANY finite affine covers `U` of `X`
and `V` of `Y`, the external cross product `kunnethChainMap D U V` is a quasi-isomorphism! -/
theorem kunnethChainMap_isQuasiIso {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    (kunnethChainMap D U V).IsQuasiIso :=
  kunnethChainMap_isQuasiIso_left_induct V
    (fun D' U' => kunnethChainMap_isQuasiIso_affine_left U' V.m D' V rfl)
    U.m D U rfl

end HodgeComputer.CechDeRham
