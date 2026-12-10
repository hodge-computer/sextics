import Proposal.QcrGysinBTGlobalOuterUnit

/-!
# Global unit pullback, refinement, local identification, and chart restriction

Consolidates the intersection normal-data unit closure:
one-open inverse-roof reduction, indexed cover refinement, geometric pullback
through the supported roof, explicit local augmented-to-fiber and local-support
chain maps, degree-six pure-cycle sign comparison, local regular-immersion unit
identification (`oneOpenSupportRowEquiv_localRegularImmersionClassOn`), and
chart restriction sealing `curveGlobalGysin_one_eq_gammaSupported_of_oneOpenLocal_one`.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

/-! ## Part 1: One-open intersection-unit inverse roof and complement charts -/

namespace QcrGysinBTGlobalUnitSeal

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalOuterUnitEnd
open QcrGysinBTGlobalNormalInst

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH outerRoofEquiv
attribute [local irreducible] outerAugComplex_oneOpenEquiv concentratedTotalEquiv

section OneOpen

variable {K : Type} [Field K] {X Z : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable {iZ : Z ⟶ X}
variable (D : IntersectionNormalData s V iZ (fun _ : Fin 1 ↦ ⊤))
variable (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))

/-- The inverse one-open outer roof on the intersection normal unit is the
inverse local concentration roof on its intersection unit class. -/
theorem oneOpen_inverseRoof_intersection_unit :
    outerAugComplex_oneOpenEquiv s V 6
      ((outerRoofEquiv s V (fun _ : Fin 1 ↦ ⊤) h 6).symm
        (shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0
          ((intersectionOuterNormalChainMap s V iZ D).mapH 0
            (familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤))))) =
      (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
        (oneOpen_columnConcentrated s V h) 6).symm (oneOpenIntersectionUnitClass D) := by
  apply (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
    (oneOpen_columnConcentrated s V h) 6).injective
  rw [← outerRoofEquiv_oneOpen s V h 6, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact outerSupportedRow_oneOpenEquiv_intersectionUnit D

end OneOpen

section ComplementCharts

open QcrGysinClass QcrGysinClassClosing QcrGysinBT
open QcrGysinBTGlobalOuterConcentrated

attribute [local irreducible] H_dR H_dR_support
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

/-- The actual intersection-data Gysin image has the required restriction on
each incidence-cover chart contained in the complement. -/
theorem curveGlobalGysin_chart_restrict_of_le
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (k : Fin curveCover.m) (hk : curveCover.open_ k ≤ U_C) :
    finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k
      (globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
        CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ curveNormalData
        curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
        (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0 curveGlobalUnit) =
      curveLocalClass k :=
  chart_restrict_eq_curveLocalClass_of_le k hk _

end ComplementCharts

end QcrGysinBTGlobalUnitSeal

/-! ## Part 2: One-open intersection unit row and supported cover refinement -/

namespace QcrGysinBTGlobalUnitDone

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalOuterUnitEnd
open QcrGysinBTGlobalNormalInst QcrGysinBTGlobalUnitSeal

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KBicomplex.tot cechObj cechObj.addCommGroup cechObj.module
attribute [local irreducible] deRhamDiff
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KChainMap.mapH outerRoofEquiv
attribute [local irreducible] outerAugComplex_oneOpenEquiv concentratedTotalEquiv
attribute [local irreducible] augmentationFiberToSupportEquiv
attribute [local irreducible] supportedRowFiberEquiv oneOpenSupportRowEquiv
attribute [local irreducible] globalGysinFromIntersectionData globalUnit familyUnitClass
attribute [local irreducible] oneOpenIntersectionUnitClass shiftCohomologyEquiv
attribute [local irreducible] outerFiberComparison outerAugmentation
attribute [local irreducible] normalTarget sourceSectionsComplex augSections
attribute [local implicit_reducible] normalSourceCover familyBicomplex familyDH
attribute [local implicit_reducible] cechDeRhamComplex cechDeRhamBicomplex cechDeRhamDH
attribute [local irreducible] KComplex.boundariesInCycles KChainMap.comp
attribute [local irreducible] KBicomplexHom.totMap

section OneOpen

variable {K : Type} [Field K] {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (U : X.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
variable (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
variable (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable (D : IntersectionNormalData s V iZ (fun _ : Fin 1 ↦ ⊤))
variable (haff : ∀ _ : Fin 1, IsAffineOpen (iZ ⁻¹ᵁ (⊤ : X.Opens)))
variable (hsrc : ⨆ _ : Fin 1, iZ ⁻¹ᵁ (⊤ : X.Opens) = ⊤)

/-- The one-open intersection-data unit is its local unit under the actual
inverse-prism supported-row equivalence. -/
theorem oneOpen_globalGysinFromIntersectionData_unit_row :
    oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU 6
      (globalGysinFromIntersectionData (iZ := iZ) (hZ := hZ) s U V hVle hV hcov (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top)
        (by dsimp only [singleOpenCover]; exact D) h haff hsrc hX hU 0
        (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc)) =
      oneOpenIntersectionUnitClass (s := s) (V := V) (iZ := iZ) D := by
  let F : (familyBicomplex (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤)).tot.H 0 →ₗ[K]
      H_dR_support (j := U.ι) (sX := s) rfl hX hU 6 :=
    (augmentationFiberToSupportEquiv s U V hVle hV hcov (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top) hX hU 6).toLinearMap.comp
      ((supportedRowFiberEquiv s V (fun _ : Fin 1 ↦ ⊤) h 6).toLinearMap.comp
        ((shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0).toLinearMap.comp
          ((intersectionOuterNormalChainMap s V iZ D).mapH 0)))
  have hg : globalGysinFromIntersectionData (iZ := iZ) (hZ := hZ)
      s U V hVle hV hcov (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ le_top)
      (by dsimp only [singleOpenCover]; exact D) h haff hsrc hX hU 0
      (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc) =
      F (familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤)) := by
    unfold globalGysinFromIntersectionData
    change F ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hsrc) 0).symm
      (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc)) = _
    exact congrArg F (globalUnit_sourceCover s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc)
  rw [hg]
  dsimp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  simp only [oneOpenSupportRowEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  unfold supportedRowFiberEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [oneOpen_inverseRoof_intersection_unit s V D h,
    LinearEquiv.apply_symm_apply]

end OneOpen

section Refinement

variable {K : Type} [CommRing K] {X Z : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (iZ : Z ⟶ X) {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
variable (D : IntersectionNormalData s V iZ W) (E : IntersectionNormalData s V iZ T)
variable (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
variable (hc : D.Compatible E ρ hρ)
variable (hW : OuterConcentrated s V W) (hT : OuterConcentrated s V T)

include hc in
/-- Indexed refinement of the inverse roof uses only intersection normal data. -/
theorem intersectionToAugmentationFiber_natural (n : ℤ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.H n) :
    (outerFiberRestriction s V W T ρ hρ).mapH (n + 6)
      (supportedRowFiberEquiv s V W hW (n + 6)
        (shiftCohomologyEquiv (outerSupportedRow s V W) 6 n
          ((intersectionOuterNormalChainMap s V iZ D).mapH n x))) =
    supportedRowFiberEquiv s V T hT (n + 6)
      (shiftCohomologyEquiv (outerSupportedRow s V T) 6 n
        ((intersectionOuterNormalChainMap s V iZ E).mapH n
          ((sourceFamilyRestriction s iZ W T ρ hρ).totMap.mapH n x))) := by
  rw [supportedRowFiberEquiv_natural s V W T ρ hρ hW hT]
  erw [← QcrGysinBTGlobalOuterGysin.shiftCohomologyEquiv_natural
    ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap) 6 n]
  apply congrArg (fun y ↦ supportedRowFiberEquiv s V T hT (n + 6)
    (shiftCohomologyEquiv (outerSupportedRow s V T) 6 n y))
  have hn := LinearMap.congr_fun
    (congrArg (fun f ↦ f.mapH n)
      (intersectionOuterNormalChainMap_natural s V iZ D E ρ hρ hc)) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply,
    QcrGysinBTGlobalOuterNormal.shiftChainMap,
    QcrGysinBTGlobalOuterGysin.shiftChainMap] using hn

end Refinement

section CanonicalSourceRefinement

variable {K : Type} [CommRing K] {X Z : Scheme} [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (iZ : Z ⟶ X)
variable {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
variable (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
variable (hZ : Nonempty (FinAffineCover Z))
variable (haffW : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W i)) (hcovW : ⨆ i, iZ ⁻¹ᵁ W i = ⊤)
variable (haffT : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ T i)) (hcovT : ⨆ i, iZ ⁻¹ᵁ T i = ⊤)

/-- On canonical source cohomology, the two inverse cover comparisons agree
with the indexed source refinement. -/
theorem sourceFamilyRestriction_deRham (n : ℤ) (x : H_dR (iZ ≫ s) hZ n) :
    (sourceFamilyRestriction s iZ W T ρ hρ).totMap.mapH n
      ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x) =
    (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffT hcovT) n).symm x := by
  have hr := QcrGysinBTGlobalOuterGysin.sourceFamilyRestriction_eq_refinement
    (s := s) (iZ := iZ) (W := W) T ρ hρ haffW hcovW haffT hcovT
  change (sourceFamilyRestriction s iZ W T ρ hρ).totMap = _ at hr
  erw [hr, refinementMap_mapH_eq_coverIso]
  change coverIso (iZ ≫ s) (normalSourceCover haffW hcovW) (normalSourceCover haffT hcovT) n
      ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x) =
    (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffT hcovT) n).symm x
  apply (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffT hcovT) n).injective
  have he := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso (iZ ≫ s) hZ (normalSourceCover haffW hcovW)
      (normalSourceCover haffT hcovT) n)
    ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x)
  change H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffT hcovT) n
      (coverIso (iZ ≫ s) (normalSourceCover haffW hcovW) (normalSourceCover haffT hcovT) n
        ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x)) =
    H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n
      ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x) at he
  rw [LinearEquiv.apply_symm_apply] at he ⊢
  exact he

end CanonicalSourceRefinement

section SupportedRefinement

open QcrGysinBTGlobalOuterSeal

variable {K : Type} [CommRing K] {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
variable (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
variable (W T : FinAffineCover X) (τ : Fin T.m → Fin W.m)
variable (hτ : ∀ i, T.open_ i ≤ W.open_ (τ i))
variable (σ : Fin m → Fin T.m) (hσ : ∀ i, V i ≤ T.open_ (σ i))
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable (D : IntersectionNormalData s V iZ W.open_)
variable (E : IntersectionNormalData s V iZ T.open_)
variable (hc : D.Compatible E τ hτ)
variable (hW : OuterConcentrated s V W.open_) (hT : OuterConcentrated s V T.open_)
variable (haffW : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
variable (hsrcW : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
variable (haffT : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ T.open_ i))
variable (hsrcT : ⨆ i, iZ ⁻¹ᵁ T.open_ i = ⊤)
variable (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))

include hc in
/-- The complete inverse-prism supported construction respects any compatible
refinement of intersection normal data. -/
theorem globalGysinFromIntersectionData_refinement (n : ℕ)
    (x : H_dR (iZ ≫ s) hZ n) :
    supportCoverRefinement s W T τ hτ U V hVle hV hcov σ hσ hX hU (n + 6)
      (globalGysinFromIntersectionData (iZ := iZ) (hZ := hZ)
        s U V hVle hV hcov W (τ ∘ σ)
        (fun i ↦ (hσ i).trans (hτ (σ i))) D hW haffW hsrcW hX hU n x) =
    globalGysinFromIntersectionData (iZ := iZ) (hZ := hZ)
      s U V hVle hV hcov T σ hσ E hT haffT hsrcT hX hU n x := by
  unfold globalGysinFromIntersectionData
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [augmentationFiberToSupportEquiv_refinement]
  erw [intersectionToAugmentationFiber_natural (s := s) (V := V) (iZ := iZ)
    (W := W.open_) (T := T.open_) (D := D) (E := E) (ρ := τ) (hρ := hτ)
    (hc := hc) (hW := hW) (hT := hT)]
  erw [sourceFamilyRestriction_deRham (s := s) (iZ := iZ)
    (W := W.open_) (T := T.open_) (ρ := τ) (hρ := hτ)
    (hZ := hZ) (haffW := haffW) (hcovW := hsrcW) (haffT := haffT) (hcovT := hsrcT)]

end SupportedRefinement

end QcrGysinBTGlobalUnitDone

/-! ## Part 3: Geometric pullback of intersection normal data and degree-zero unit -/

namespace QcrGysinBTGlobalUnitFinal

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalNormalInst

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local implicit_reducible] normalSourceCover familyBicomplex familyDH
attribute [local implicit_reducible] cechDeRhamComplex cechDeRhamBicomplex cechDeRhamDH

section Pullback

variable {K : Type} [CommRing K] {X Y ZX ZY : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))
variable {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
variable (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
variable (DX : IntersectionNormalData sX V iX P.open_)
variable (DY : IntersectionNormalData sY W iY Q.open_)

/-- Geometric compatibility is needed only on the intersections used by the
outer Čech construction. -/
def IntersectionPullbackCompatible : Prop :=
  ∀ a b (α : Fin (b + 1) → Fin Q.m)
    (x : deRhamSec (iX ≫ sX) (iX ⁻¹ᵁ opensInter P.open_ (τ ∘ α)) a),
    (cohomologyRowMap
        (augFixedPullback hf V W hV (familyPullbackInter P.open_ Q.open_ τ hτ α)) 3).totMap.f
        (Int.ofNat (6 + a)) (DX.rowSlot a b (τ ∘ α) x) =
      DY.rowSlot a b α
        (deRhamMap (secPullback hg
          (sourceOpenPullback hsq (familyPullbackInter P.open_ Q.open_ τ hτ α))) a x)

include hf hV hτ in
/-- Intersection normal coefficients commute with the actual geometric outer map. -/
theorem intersectionNormalOuter_pullback
    (hN : IntersectionPullbackCompatible hf V W hV P Q τ hτ hsq hg DX DY) :
    ((normalTargetPullback hf V W hV).outer P.open_ Q.open_ τ hτ).totMap.comp
        DX.outerBicomplexMap.totMap =
      DY.outerBicomplexMap.totMap.comp
        ((sourceSectionsPullback hsq hg).outer P.open_ Q.open_ τ hτ).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext a b e α
    exact hN a b α (x a b e (τ ∘ α))

/-- The degree-six normal chain map respects geometric pullback using only
intersection coefficients. -/
theorem intersectionOuterNormalChainMap_pullback
    (hN : IntersectionPullbackCompatible hf V W hV P Q τ hτ hsq hg DX DY) :
    (shiftChainMap (outerRowPullback hf V W hV P Q τ hτ) 6).comp
        (intersectionOuterNormalChainMap sX V iX DX) =
      (intersectionOuterNormalChainMap sY W iY DY).comp
        (sourceFamilyPullback P Q τ hτ hsq hg).totMap := by
  dsimp only [intersectionOuterNormalChainMap, outerRowPullback]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6),
    normalTargetOuter_pullback]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun φ ↦
    (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6).comp
      ((normalTargetOuter sY W Q.open_).totMap.comp φ))
  rw [← KChainMap.comp_assoc,
    intersectionNormalOuter_pullback hf V W hV P Q τ hτ hsq hg DX DY hN,
    KChainMap.comp_assoc, ← sourceFamilyComparison_pullback P Q τ hτ hsq hg]

/-- Geometric naturality after shift removal and the inverse concentration roof. -/
theorem intersectionToAugmentationFiber_pullback
    (hN : IntersectionPullbackCompatible hf V W hV P Q τ hτ hsq hg DX DY)
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ)
    (x : (familyBicomplex (iX ≫ sX) (fun i ↦ iX ⁻¹ᵁ P.open_ i)).tot.H n) :
    (outerFiberPullback hf V W hV P Q τ hτ).mapH (n + 6)
      (supportedRowFiberEquiv sX V P.open_ hP (n + 6)
        (shiftCohomologyEquiv (outerSupportedRow sX V P.open_) 6 n
          ((intersectionOuterNormalChainMap sX V iX DX).mapH n x))) =
      supportedRowFiberEquiv sY W Q.open_ hQ (n + 6)
        (shiftCohomologyEquiv (outerSupportedRow sY W Q.open_) 6 n
          ((intersectionOuterNormalChainMap sY W iY DY).mapH n
            ((sourceFamilyPullback P Q τ hτ hsq hg).totMap.mapH n x))) := by
  rw [supportedRowFiberEquiv_pullback hf V W hV P Q τ hτ hP hQ]
  erw [← QcrGysinBTGlobalOuterGysin.shiftCohomologyEquiv_natural
    (outerRowPullback hf V W hV P Q τ hτ) 6 n]
  apply congrArg (fun y ↦ supportedRowFiberEquiv sY W Q.open_ hQ (n + 6)
    (shiftCohomologyEquiv (outerSupportedRow sY W Q.open_) 6 n y))
  have hn := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n)
    (intersectionOuterNormalChainMap_pullback hf V W hV P Q τ hτ hsq hg DX DY hN)) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply,
    QcrGysinBTGlobalOuterNormal.shiftChainMap,
    QcrGysinBTGlobalOuterGysin.shiftChainMap] using hn

variable [ZX.IsSeparated] [ZY.IsSeparated]
variable (hZX : Nonempty (FinAffineCover ZX)) (hZY : Nonempty (FinAffineCover ZY))
variable (haffX : ∀ i, IsAffineOpen (iX ⁻¹ᵁ P.open_ i))
variable (hsrcX : ⨆ i, iX ⁻¹ᵁ P.open_ i = ⊤)
variable (haffY : ∀ i, IsAffineOpen (iY ⁻¹ᵁ Q.open_ i))
variable (hsrcY : ⨆ i, iY ⁻¹ᵁ Q.open_ i = ⊤)

attribute [local irreducible] KBicomplex.tot in
/-- The source-cover inverse intertwines geometric pullback on intersection families. -/
theorem sourceFamilyPullback_deRham (n : ℤ) (x : H_dR (iX ≫ sX) hZX n) :
    (sourceFamilyPullback P Q τ hτ hsq hg).totMap.mapH n
      ((H_dR_equiv (iX ≫ sX) hZX (normalSourceCover haffX hsrcX) n).symm x) =
    (H_dR_equiv (iY ≫ sY) hZY (normalSourceCover haffY hsrcY) n).symm
      (H_dR_pullback hg hZY hZX n x) := by
  rw [sourceFamilyPullback_eq_pullbackChainMap P Q τ hτ hsq hg haffX hsrcX haffY hsrcY,
    H_dR_pullback_eq_pullbackChainMap hg hZY hZX
      (normalSourceCover haffY hsrcY) (normalSourceCover haffX hsrcX) τ
      (fun i ↦ sourceOpenPullback hsq (hτ i)) n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

variable [X.IsSeparated] [Y.IsSeparated]
variable (UX : X.Opens) (UY : Y.Opens)
variable (hVX : ∀ i, IsAffineOpen (V i)) (hWY : ∀ i, IsAffineOpen (W i))
variable (hVle : ∀ i, V i ≤ UX) (hWle : ∀ i, W i ≤ UY)
variable (hcovX : ⨆ i, V i = UX) (hcovY : ⨆ i, W i = UY)
variable (σ : Fin m → Fin Q.m) (hσ : ∀ i, W i ≤ Q.open_ (σ i))
variable (hρ : ∀ i, V i ≤ P.open_ (τ (σ i)))
variable (hX : Nonempty (FinAffineCover X)) (hUX : Nonempty (FinAffineCover UX.toScheme))
variable (hY : Nonempty (FinAffineCover Y)) (hUY : Nonempty (FinAffineCover UY.toScheme))

attribute [local irreducible] KBicomplex.tot in
/-- The complete intersection-data construction respects geometric pullback
through the actual inverse-prism roof for compatible family indices. -/
theorem globalGysinFromIntersectionData_pullback
    (hN : IntersectionPullbackCompatible hf V W hV P Q τ hτ hsq hg DX DY)
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℕ) (x : H_dR (iX ≫ sX) hZX n) :
    supportPullbackOfFamilies hf V W hV P Q τ hτ σ hσ hρ UX UY hVX hWY
      hVle hWle hcovX hcovY hX hUX hY hUY (n + 6)
      (globalGysinFromIntersectionData (hZ := hZX) sX UX V hVle hVX hcovX
        P (τ ∘ σ) hρ DX hP haffX hsrcX hX hUX n x) =
    globalGysinFromIntersectionData (hZ := hZY) sY UY W hWle hWY hcovY
      Q σ hσ DY hQ haffY hsrcY hY hUY n (H_dR_pullback hg hZY hZX n x) := by
  unfold globalGysinFromIntersectionData
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [augmentationFiberToSupportEquiv_pullback]
  erw [intersectionToAugmentationFiber_pullback hf V W hV P Q τ hτ hsq hg DX DY hN hP hQ]
  erw [sourceFamilyPullback_deRham P Q τ hτ hsq hg hZX hZY haffX hsrcX haffY hsrcY]

end Pullback

section UnitPullback

open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitClose
open QcrGysinBTCoherentRowCompat

variable {K : Type} [Field K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (τ : Fin k → Fin m) (hτ : ∀ i, W i ≤ f ⁻¹ᵁ V (τ i))
attribute [local semireducible] KChainMap.mapH in
/-- Geometric pullback preserves the class of the constant family unit. -/
theorem familyPullback_unitClass :
    (familyPullback hf V W τ hτ).totMap.mapH 0 (familyUnitClass sX V) =
      familyUnitClass sY W := by
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext p q e α
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e.down
  exact deRhamMap_one _

variable {ZX ZY : Scheme} [ZX.IsSeparated] [ZY.IsSeparated]
variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τPQ : Fin Q.m → Fin P.m) (hτPQ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τPQ i))
variable {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
variable (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
variable (hZX : Nonempty (FinAffineCover ZX)) (hZY : Nonempty (FinAffineCover ZY))
variable (haffX : ∀ i, IsAffineOpen (iX ⁻¹ᵁ P.open_ i))
variable (hsrcX : ⨆ i, iX ⁻¹ᵁ P.open_ i = ⊤)
variable (haffY : ∀ i, IsAffineOpen (iY ⁻¹ᵁ Q.open_ i))
variable (hsrcY : ⨆ i, iY ⁻¹ᵁ Q.open_ i = ⊤)
attribute [local irreducible] H_dR_pullback KBicomplex.tot

include τPQ hτPQ hsq in
/-- The canonical degree-zero unit is preserved by the compatible source square. -/
theorem globalUnit_pullback :
    H_dR_pullback hg hZY hZX 0 (globalUnit sX iX hZX P.open_ haffX hsrcX) =
      globalUnit sY iY hZY Q.open_ haffY hsrcY := by
  rw [H_dR_pullback_eq_pullbackChainMap hg hZY hZX
    (normalSourceCover haffY hsrcY) (normalSourceCover haffX hsrcX) τPQ
    (fun i ↦ sourceOpenPullback hsq (hτPQ i)) 0]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, globalUnit_sourceCover]
  change H_dR_equiv (iY ≫ sY) hZY (normalSourceCover haffY hsrcY) 0 _ =
    H_dR_equiv (iY ≫ sY) hZY (normalSourceCover haffY hsrcY) 0 _
  apply congrArg (H_dR_equiv (iY ≫ sY) hZY (normalSourceCover haffY hsrcY) 0)
  have hu := familyPullback_unitClass hg
    (fun i ↦ iX ⁻¹ᵁ P.open_ i) (fun i ↦ iY ⁻¹ᵁ Q.open_ i) τPQ
    (fun i ↦ sourceOpenPullback hsq (hτPQ i))
  change (sourceFamilyPullback P Q τPQ hτPQ hsq hg).totMap.mapH 0
    (familyUnitClass (iX ≫ sX) (fun i ↦ iX ⁻¹ᵁ P.open_ i)) = _ at hu
  have he := congrArg (fun φ ↦ φ.mapH 0
    (familyUnitClass (iX ≫ sX) (fun i ↦ iX ⁻¹ᵁ P.open_ i)))
    (sourceFamilyPullback_eq_pullbackChainMap P Q τPQ hτPQ hsq hg haffX hsrcX haffY hsrcY)
  exact he.symm.trans hu

end UnitPullback

end QcrGysinBTGlobalUnitFinal

/-! ## Part 4: Explicit chain maps for the one-open local augmented support model -/

namespace QcrGysinBTGlobalUnitClose

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalOuterUnitEnd
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTGlobalNormalInst

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH KComplex.boundariesInCycles

section Evaluation

variable {K : Type} [CommRing K] {X : Scheme}

private theorem topInter (q : ℕ) (α : Fin (q + 1) → Fin 1) :
    opensInter (fun _ : Fin 1 ↦ (⊤ : X.Opens)) α = ⊤ := by
  simp only [opensInter, iInf_const]

variable (A : SectionsComplex K X)

/-- Evaluation in outer degree zero is a retraction of one-open augmentation. -/
private def oneOpenEvaluation :
    KChainMap (A.outer (fun _ : Fin 1 ↦ ⊤)).tot (A.localComplex ⊤) where
  f n := match n with
    | Int.negSucc _ => 0
    | Int.ofNat n =>
      { toFun := fun x ↦ (A.sections n).res (topInter 0 (fun _ ↦ 0)).ge
          (x n 0 ⟨Nat.add_zero n⟩ (fun _ ↦ 0))
        map_add' := fun x y ↦ map_add _ _ _
        map_smul' := fun r x ↦ map_smul _ _ _ }
  comm n := by
    cases n with
    | negSucc n =>
      cases n <;> exact LinearMap.ext fun _ ↦ (map_zero _).symm
    | ofNat n =>
      apply LinearMap.ext
      intro x
      change (A.outer (fun _ : Fin 1 ↦ ⊤)).totObj n at x
      change A.d n ⊤ ((A.sections n).res _ (x n 0 ⟨Nat.add_zero n⟩ (fun _ ↦ 0))) =
        (A.sections (n + 1)).res _
          ((A.outer (fun _ : Fin 1 ↦ ⊤)).totD n x (n + 1) 0 ⟨Nat.add_zero (n + 1)⟩
            (fun _ ↦ 0))
      rw [KBicomplex.totD_succ_zero]
      exact (A.natural n _ _).symm

private theorem oneOpenEvaluation_augmentation :
    (oneOpenEvaluation A).comp (oneOpenAugmentation A) = KChainMap.id _ := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change (A.sections n).res _ ((A.sections n).res _ x) = x
    exact ((A.sections n).res_comp _ _ x).trans ((A.sections n).res_id ⊤ x)

private theorem oneOpenEvaluation_natural {B : SectionsComplex K X}
    (f : SectionsComplex.Map A B) :
    (f.localMap ⊤).comp (oneOpenEvaluation A) =
      (oneOpenEvaluation B).comp (f.outer (fun _ : Fin 1 ↦ ⊤)).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    exact f.natural n _ (x n 0 ⟨Nat.add_zero n⟩ (fun _ ↦ 0))

private theorem oneOpenEvaluation_mapH (n : ℤ)
    (x : (A.outer (fun _ : Fin 1 ↦ ⊤)).tot.H n) :
    (oneOpenEvaluation A).mapH n x = oneOpenOuterEquiv A n x := by
  obtain ⟨y, rfl⟩ := (oneOpenAugmentation_isQuasiIso A).equiv n |>.surjective x
  change (oneOpenEvaluation A).mapH n ((oneOpenAugmentation A).mapH n y) = _
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, oneOpenEvaluation_augmentation,
    KChainMap.mapH_id, LinearMap.id_apply]
  exact ((oneOpenAugmentation_isQuasiIso A).equiv n).symm_apply_apply y |>.symm

end Evaluation

section LocalFiber

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

private def oneOpenFiberEvaluation :
    KChainMap (KComplex.fib (outerAugmentation s V (fun _ : Fin 1 ↦ ⊤)))
      (KComplex.fib ((augmentation s V).localMap ⊤)) :=
  KComplex.fibMap (oneOpenEvaluation (ambientSections s))
    (oneOpenEvaluation (tailSections s V).total)
    (oneOpenEvaluation_natural (ambientSections s) (augmentation s V))

private theorem oneOpenFiberEvaluation_augmentation :
    (oneOpenFiberEvaluation s V).comp (oneOpenFiberAugmentation s V) = KChainMap.id _ := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · exact LinearMap.congr_fun (congrArg (fun φ ↦ φ.f n)
      (oneOpenEvaluation_augmentation (ambientSections s))) x.1
  · exact LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (n - 1))
      (oneOpenEvaluation_augmentation (tailSections s V).total)) x.2

private theorem oneOpenFiberEvaluation_mapH (n : ℤ)
    (x : (KComplex.fib (outerAugmentation s V (fun _ : Fin 1 ↦ ⊤))).H n) :
    (oneOpenFiberEvaluation s V).mapH n x =
      ((oneOpenFiberAugmentation_isQuasiIso s V).equiv n).symm x := by
  obtain ⟨y, rfl⟩ := (oneOpenFiberAugmentation_isQuasiIso s V).equiv n |>.surjective x
  change (oneOpenFiberEvaluation s V).mapH n ((oneOpenFiberAugmentation s V).mapH n y) = _
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, oneOpenFiberEvaluation_augmentation,
    KChainMap.mapH_id, LinearMap.id_apply]
  exact ((oneOpenFiberAugmentation_isQuasiIso s V).equiv n).symm_apply_apply y |>.symm

/-- The local augmented-to-fiber comparison as an actual chain map. -/
def localAugmentedFiberComparison :
    KChainMap (augFixedBicomplex s V ⊤).tot
      (KComplex.fib ((augmentation s V).localMap ⊤)) :=
  (oneOpenFiberEvaluation s V).comp
    ((outerFiberComparison s V (fun _ : Fin 1 ↦ ⊤)).comp
      (oneOpenAugmentation (augSections s V).total))

attribute [local irreducible] outerFiberComparison oneOpenAugmentation
attribute [local irreducible] localAugmentedFiberComparison oneOpenLocalAugmentedFiberEquiv
attribute [local implicit_reducible] augSections augFixedBicomplex SectionsComplex.localComplex
attribute [local implicit_reducible] BicomplexSections.total BicomplexSections.totalSections outerAugBicomplex KBicomplex.tot

/-- The frozen one-open equivalence is induced by the explicit local chain map. -/
theorem oneOpenLocalAugmentedFiberEquiv_eq_mapH (n : ℤ)
    (x : (augFixedBicomplex s V ⊤).tot.H n) :
    oneOpenLocalAugmentedFiberEquiv s V n x =
      (localAugmentedFiberComparison s V).mapH n x := by
  simp only [localAugmentedFiberComparison, KChainMap.mapH_comp, LinearMap.comp_apply,
    oneOpenFiberEvaluation_mapH]
  simp only [oneOpenLocalAugmentedFiberEquiv, outerAugComplex_oneOpenEquiv,
    oneOpenOuterEquiv, LinearEquiv.trans_apply]
  rfl

/-- The explicit local augmented-to-fiber comparison is a quasi-isomorphism. -/
theorem localAugmentedFiberComparison_isQuasiIso :
    (localAugmentedFiberComparison s V).IsQuasiIso := by
  intro n
  have he : (localAugmentedFiberComparison s V).mapH n =
      (oneOpenLocalAugmentedFiberEquiv s V n).toLinearMap :=
    LinearMap.ext fun x ↦ (oneOpenLocalAugmentedFiberEquiv_eq_mapH s V n x).symm
  rw [he]
  exact (oneOpenLocalAugmentedFiberEquiv s V n).bijective

/-- In degree six the mapping-fiber tail has the negative totalization sign. -/
theorem localAugmentedFiberComparison_six
    (x : (augFixedBicomplex s V ⊤).totObj 6) :
    (localAugmentedFiberComparison s V).f 6 x =
      (x 6 0 ⟨rfl⟩, (show (familyBicomplex s (fixedFamily V ⊤)).totObj 5 from
        fun p q e ↦ -x p (q + 1) ⟨by have := e.down; omega⟩)) := by
  unfold localAugmentedFiberComparison
  unfold outerFiberComparison oneOpenAugmentation
  apply Prod.ext
  · change deRhamSecRes s _ 6 (deRhamSecRes s _ 6 (x 6 0 ⟨rfl⟩)) = x 6 0 ⟨rfl⟩
    erw [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]
  · funext p q e α
    have he : p + q = 5 := e.down
    change deRhamSecRes s _ p ((-1 : ℤ) ^ 5 • deRhamSecRes s _ p
      (x p (q + 1) ⟨by omega⟩ α)) = -x p (q + 1) _ α
    erw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]
    norm_num

end LocalFiber

section LocalSupport

open QcrGysinBTGlobalOuterUnitFinal

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (U : X.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
variable (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))

/-- A chain-level realization of the one-open local augmented support model. -/
def localAugmentedSupportComparison :
    KChainMap (augFixedBicomplex s V ⊤).tot
      (supportComplex (j := U.ι) (sX := s) rfl (singleOpenCover hTop)
        (complementCover U V hVle hV hcov) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) :=
  (complementFiberComparison s U V hVle hV hcov (singleOpenCover hTop)
    (fun _ ↦ 0) (fun _ ↦ le_top)).comp
    ((oneOpenLocalFamilyFiberAugmentation s V hTop).comp
      (localAugmentedFiberComparison s V))

attribute [local irreducible] localAugmentedSupportComparison

/-- The frozen support equivalence is induced by the explicit chain comparison. -/
theorem oneOpenLocalAugmentedSupportEquiv_eq_mapH (n : ℤ)
    (x : (augFixedBicomplex s V ⊤).tot.H n) :
    oneOpenLocalAugmentedSupportEquiv s V hV hTop U hVle hcov hX hU n x =
      H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU (singleOpenCover hTop)
        (complementCover U V hVle hV hcov) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) n
        ((localAugmentedSupportComparison s V hV hTop U hVle hcov).mapH n x) := by
  unfold oneOpenLocalAugmentedSupportEquiv
  dsimp only [LinearEquiv.trans_apply]
  rw [oneOpenLocalFiberToSupportEquiv_apply,
    oneOpenLocalAugmentedFiberEquiv_eq_mapH]
  unfold oneOpenLocalFiberToSupport localAugmentedSupportComparison
  conv_rhs =>
    erw [KChainMap.mapH_comp, KChainMap.mapH_comp]
  rfl

/-- On this explicit geometric model the supported row map is the local
concentration roof. -/
theorem oneOpenSupportRowEquiv_explicitLocalModel
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤)) (n : ℤ)
    (x : (augFixedBicomplex s V ⊤).tot.H n) :
    oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU n
      (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU (singleOpenCover hTop)
        (complementCover U V hVle hV hcov) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) n
        ((localAugmentedSupportComparison s V hV hTop U hVle hcov).mapH n x)) =
      concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
        (oneOpen_columnConcentrated s V h) n x := by
  rw [← oneOpenLocalAugmentedSupportEquiv_eq_mapH,
    oneOpenSupportRowEquiv_eq_localRoof]
  exact congrArg (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
    (oneOpen_columnConcentrated s V h) n)
    ((oneOpenLocalAugmentedSupportEquiv s V hV hTop U hVle hcov hX hU n).symm_apply_apply x)

end LocalSupport

end QcrGysinBTGlobalUnitClose

/-! ## Part 5: Degree-six sign comparison, concentration naturality, and pure cycles -/

namespace QcrGysinBTGlobalUnitComplete

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalOuterUnitEnd
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTGlobalNormalInst
open QcrGysinBTGlobalUnitClose QcrGysinBTCoherentRowGlobal

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH KComplex.boundariesInCycles

section Sign

variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) (t : Fin 3 → Sec s ⊤)

/-- The affine fiber-to-algebraic comparison has the same negative tail sign
as `localAugmentedFiberComparison_six`. -/
theorem fibAltToAlg_six_tail
    (x : (KComplex.fib (pullbackAltSingle s hTop t)).obj 6)
    (p q : ℕ) (e : PLift (p + q = 5)) :
    (fibAltToAlg s hTop t).f 6 x p (q + 1)
      ⟨show p + (q + 1) = 6 by have := e.down; omega⟩ =
      -cechAltToOrd s hTop t p q (fibAltSnd s hTop t 5 x p q e) := by
  change (-1 : ℤ) ^ (p + q) •
    cechAltToOrd s hTop t p q (fibAltSnd s hTop t 5 x p q e) = _
  rw [e.down]
  norm_num

end Sign

section Concentration

variable {K : Type} [CommRing K]
variable (B : KBicomplex K) (r : ℕ)
variable (h : ∀ p q : ℕ, q ≠ r → Subsingleton ((KBicomplexHom.colComplex B p).H q))

private theorem concentratedTotalEquiv_incl (n : ℤ)
    (x : (smartTrunc B r).tot.H n) :
    concentratedTotalEquiv B r h n ((smartTruncIncl B r).totMap.mapH n x) =
      (smartProjection B r).totMap.mapH n x := by
  change (smartProjection B r).totMap.mapH n
    (((KBicomplexHom.totMap_isQuasiIso_of_col (smartTruncIncl B r)
      (fun p ↦ smartTruncIncl_col_isQuasiIso B r p
        (fun q hq ↦ h p q (by omega)))).equiv n).symm
      (((KBicomplexHom.totMap_isQuasiIso_of_col (smartTruncIncl B r)
        (fun p ↦ smartTruncIncl_col_isQuasiIso B r p
          (fun q hq ↦ h p q (by omega)))).equiv n) x)) = _
  rw [LinearEquiv.symm_apply_apply]

end Concentration

section ConcentrationNaturality

variable {K : Type} [CommRing K] {B C : KBicomplex K}
variable (f : KBicomplexHom B C) (r : ℕ)
variable (hB : ∀ p q : ℕ, q ≠ r → Subsingleton ((KBicomplexHom.colComplex B p).H q))
variable (hC : ∀ p q : ℕ, q ≠ r → Subsingleton ((KBicomplexHom.colComplex C p).H q))

/-- The local concentration roof respects maps of augmented bicomplexes. -/
theorem concentratedTotalEquiv_natural (n : ℤ) (x : B.tot.H n) :
    (cohomologyRowMap f r).totMap.mapH n (concentratedTotalEquiv B r hB n x) =
      concentratedTotalEquiv C r hC n (f.totMap.mapH n x) := by
  obtain ⟨y, rfl⟩ := (KBicomplexHom.totMap_isQuasiIso_of_col (smartTruncIncl B r)
    (fun p ↦ smartTruncIncl_col_isQuasiIso B r p (fun q hq ↦ hB p q (by omega)))) n |>.2 x
  have hi : f.totMap.comp (smartTruncIncl B r).totMap =
      (smartTruncIncl C r).totMap.comp (smartTruncMap f r).totMap := by
    exact KChainMap.ext fun n ↦ match n with
      | .negSucc _ => rfl
      | .ofNat _ => LinearMap.ext fun _ ↦ rfl
  have hp : (cohomologyRowMap f r).totMap.comp (smartProjection B r).totMap =
      (smartProjection C r).totMap.comp (smartTruncMap f r).totMap := by
    exact KChainMap.ext fun n ↦ match n with
      | .negSucc _ => rfl
      | .ofNat _ => LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun e ↦
          LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (q : ℤ))
            (smartProjection_natural f r p)) (x p q e)
  have hiH := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n) hi) y
  have hpH := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n) hp) y
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hiH hpH
  rw [concentratedTotalEquiv_incl, hpH, hiH, concentratedTotalEquiv_incl]

end ConcentrationNaturality

section PureCycle

variable {K : Type} [CommRing K] (B : KBicomplex K)
variable (z : (KBicomplexHom.colComplex B 3).cycles 3)
variable (hDH : B.dH 3 3 z.val = 0)

private def pureSmartSlot : (smartTrunc B 3).obj 3 3 :=
  ⟨z.val, ⟨fun _ ↦ z.property, fun h ↦ (Nat.lt_irrefl 3 h).elim⟩⟩

private def pureSmartCycle : (smartTrunc B 3).tot.cycles 6 :=
  ⟨(smartTrunc B 3).totSingle rfl (pureSmartSlot B z),
    (smartTrunc B 3).totSingle_closed rfl (pureSmartSlot B z)
      (Subtype.ext hDH) (Subtype.ext z.property)⟩

private theorem pureSmartCycle_incl :
    (smartTruncIncl B 3).totMap.f 6 (pureSmartCycle B z hDH).val =
      B.totSingle rfl z.val := by
  funext p q e
  by_cases hp : p = 3
  · subst p
    have hq : q = 3 := by have he : 3 + q = 6 := e.down; omega
    subst q
    change ((smartTrunc B 3).totSingle rfl (pureSmartSlot B z) 3 3 e).val = _
    erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
    rfl
  · change ((smartTrunc B 3).totSingle rfl (pureSmartSlot B z) p q e).val = _
    simp only [KBicomplex.totSingle, hp, ↓reduceDIte]
    rfl

/-- On a closed pure `(3,3)` representative, the smart roof keeps its
unsigned augmented column class. -/
theorem concentratedTotalEquiv_pure_six
    (h : ∀ p q : ℕ, q ≠ 3 → Subsingleton ((KBicomplexHom.colComplex B p).H q)) :
    concentratedTotalEquiv B 3 h 6
      (B.tot.mkH 6 (B.totSingle rfl z.val)
        (B.totSingle_closed rfl z.val hDH z.property)) =
      (smartProjection B 3).totMap.mapH 6
        ((smartTrunc B 3).tot.mkH 6 (pureSmartCycle B z hDH).val
          (pureSmartCycle B z hDH).property) := by
  have he : B.tot.mkH 6 (B.totSingle rfl z.val)
      (B.totSingle_closed rfl z.val hDH z.property) =
      (smartTruncIncl B 3).totMap.mapH 6
        ((smartTrunc B 3).tot.mkH 6 (pureSmartCycle B z hDH).val
          (pureSmartCycle B z hDH).property) := by
    unfold KChainMap.mapH
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext (pureSmartCycle_incl B z hDH).symm
  rw [he, concentratedTotalEquiv_incl]

end PureCycle

section LocalPureCycle

attribute [local irreducible] H_dR_support H_dR_support_equiv
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

/-- A pure augmented `(3,3)` coefficient enters the mapping fiber with
negative tail and zero head in degree six. -/
theorem localAugmentedFiberComparison_pure_six
    (z : (augFixedBicomplex s V ⊤).obj 3 3) :
    (localAugmentedFiberComparison s V).f 6
        ((augFixedBicomplex s V ⊤).totSingle (p₀ := 3) (q₀ := 3) rfl z) =
      (0, -(familyBicomplex s (fixedFamily V ⊤)).totSingle (p₀ := 3) (q₀ := 2) rfl z) := by
  rw [localAugmentedFiberComparison_six]
  apply Prod.ext
  · change (augFixedBicomplex s V ⊤).totSingle (p₀ := 3) (q₀ := 3) rfl z
      6 0 ⟨rfl⟩ = 0
    simp only [KBicomplex.totSingle, show (6 : ℕ) ≠ 3 from by decide, ↓reduceDIte]
  · funext p q e
    change -((augFixedBicomplex s V ⊤).totSingle (p₀ := 3) (q₀ := 3) rfl z p (q + 1) _) =
      -((familyBicomplex s (fixedFamily V ⊤)).totSingle (p₀ := 3) (q₀ := 2) rfl z p q e)
    congr 1
    by_cases hp : p = 3
    · subst p
      have hq : q = 2 := by have he : 3 + q = 5 := e.down; omega
      subst q
      rfl
    · simp only [KBicomplex.totSingle, hp, ↓reduceDIte]
      rfl

variable [X.IsSeparated]
variable (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (U : X.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
variable (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
variable (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))

/-- Explicit reduction of the geometric support roof on a pure closed local
representative, using the frozen comparison theorem. -/
theorem oneOpenSupportRowEquiv_pure_six
    (z : (KBicomplexHom.colComplex (augFixedBicomplex s V ⊤) 3).cycles 3)
    (hDH : (augFixedBicomplex s V ⊤).dH 3 3 z.val = 0) :
    oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU 6
      (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU (singleOpenCover hTop)
        (complementCover U V hVle hV hcov) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) 6
        ((localAugmentedSupportComparison s V hV hTop U hVle hcov).mapH 6
          ((augFixedBicomplex s V ⊤).tot.mkH 6
            ((augFixedBicomplex s V ⊤).totSingle (p₀ := 3) (q₀ := 3) rfl z.val)
            ((augFixedBicomplex s V ⊤).totSingle_closed (p₀ := 3) (q₀ := 3) rfl z.val hDH z.property)))) =
      (smartProjection (augFixedBicomplex s V ⊤) 3).totMap.mapH 6
        ((smartTrunc (augFixedBicomplex s V ⊤) 3).tot.mkH 6
          (pureSmartCycle (augFixedBicomplex s V ⊤) z hDH).val
          (pureSmartCycle (augFixedBicomplex s V ⊤) z hDH).property) := by
  rw [oneOpenSupportRowEquiv_explicitLocalModel]
  exact concentratedTotalEquiv_pure_six _ z hDH (oneOpen_columnConcentrated s V h)

end LocalPureCycle

end QcrGysinBTGlobalUnitComplete

/-! ## Part 6: Cover refinement, coherent theta, principal log class, and local unit -/

namespace QcrGysinBTGlobalUnitLocal

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalOuterUnitEnd
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTGlobalNormalInst
open QcrGysinBTGlobalUnitClose QcrGysinBTGlobalUnitComplete
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinCoherent
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowCompat
open QcrGysinBTGlobalUnitDone QcrGysinBTGlobalOuterUnitFinal

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH KComplex.boundariesInCycles
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] oneOpenSupportRowEquiv oneOpenLocalAugmentedSupportEquiv
attribute [local irreducible] concentratedTotalEquiv localAugmentedSupportComparison

section CoverRefinement

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
variable (V : Fin m → X.Opens) (W : Fin k → X.Opens)
variable (ρ : Fin k → Fin m) (hρ : ∀ i, W i ≤ V (ρ i))

/-- Refinement of the complement cover retains the ambient augmentation. -/
def augFamilyRefinement (T : X.Opens) :
    KBicomplexHom (augFixedBicomplex s V T) (augFixedBicomplex s W T) where
  map p q := match q with
    | 0 => LinearMap.id
    | q + 1 => familyCechRestriction s (fixedFamily V T) (fixedFamily W T) ρ
        (fun i ↦ inf_le_inf_left T (hρ i)) p q
  commH p q x := by
    cases q with
    | zero => rfl
    | succ q =>
      exact funext fun _ ↦ deRhamMap_diff _ p (x _)
  commV p q x := by
    cases q with
    | zero =>
      exact funext fun _ ↦ deRhamSecRes_comp_apply s _ _ p x
    | succ q =>
      exact (familyCechRestriction_diff s _ _ ρ
        (fun i ↦ inf_le_inf_left T (hρ i)) p q x).symm

end CoverRefinement

section PositiveRefinement

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
variable (V : Fin m → X.Opens) (W : Fin k → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hW : ∀ i, IsAffineOpen (W i))
variable (ρ : Fin k → Fin m) (hρ : ∀ i, W i ≤ V (ρ i))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) {U : X.Opens}
variable (hcovV : ⨆ i, V i = U) (hcovW : ⨆ i, W i = U)
variable (t : Fin 3 → Sec s ⊤) (ht : ⊤ ⊓ U = ⨆ i, basicOpenFam s t i)

omit [CharZero K] [X.IsSeparated] in
private theorem familyCechRestrictionMap_id (p : ℕ) :
    familyCechRestrictionMap s V V id (fun _ ↦ le_rfl) p =
      KChainMap.id _ := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext α
    exact LinearMap.congr_fun (deRhamSecRes_id s _ p) (x α)

/-- The unsigned fraction comparison commutes with refinement of the
complement cover. -/
theorem genFracToCoherentTwo_refinement (p : ℕ)
    (x : QcrGysinBTMonicFractions.GenFrac (deRhamSec s ⊤ p) t) :
    genFracToCoherentTwo s W hW hTop hcovW t ht p x =
      (familyCechRestrictionMap s (fixedFamily V ⊤) (fixedFamily W ⊤) ρ
        (fun i ↦ inf_le_inf_left ⊤ (hρ i)) p).mapH 2
        (genFracToCoherentTwo s V hV hTop hcovV t ht p x) := by
  have hn := coefficientCoverEquiv_familyMap s (basicOpenFam s t) (fixedFamily V ⊤)
    (basicOpenFam s t) (fixedFamily W ⊤) id ρ (fun _ ↦ le_rfl)
    (fun i ↦ inf_le_inf_left ⊤ (hρ i))
    (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) (fun i ↦ hTop.inf (hV i))
    (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) (fun i ↦ hTop.inf (hW i))
    (ht.symm.trans (fixedFamily_union V hcovV).symm)
    (ht.symm.trans (fixedFamily_union W hcovW).symm) p 2
  rw [familyCechRestrictionMap_id, KChainMap.mapH_id] at hn
  exact hn _

omit [CharZero K] [X.IsSeparated] in
attribute [local semireducible] KComplex.boundariesInCycles KChainMap.mapH in
/-- The degree shift from augmented degree three to Čech degree two
commutes with complement refinement. -/
theorem augCoherentEquiv_refinement (p : ℕ)
    (x : (augFixedColumn s V p ⊤).H 3) :
    augCoherentEquiv s W p ⊤
        (((augFamilyRefinement s V W ρ hρ ⊤).colMap p).mapH 3 x) =
      (familyCechRestrictionMap s (fixedFamily V ⊤) (fixedFamily W ⊤) ρ
        (fun i ↦ inf_le_inf_left ⊤ (hρ i)) p).mapH 2
        (augCoherentEquiv s V p ⊤ x) := by
  rfl

/-- Refining the complement cover commutes with the entire fraction row map. -/
theorem genFracToCoherentRow_refinement :
    (cohomologyRowMap (augFamilyRefinement s V W ρ hρ ⊤) 3).totMap.comp
        (genFracToCoherentRow s V hV hTop hcovV t ht).totMap =
      (genFracToCoherentRow s W hW hTop hcovW t ht).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e hq
    obtain ⟨rfl⟩ := hq
    apply (augCoherentEquiv s W p ⊤).injective
    change augCoherentEquiv s W p ⊤
      (((augFamilyRefinement s V W ρ hρ ⊤).colMap p).mapH 3
        ((augCoherentEquiv s V p ⊤).symm
          (genFracToCoherentTwo s V hV hTop hcovV t ht p (x p 3 e ⟨rfl⟩)))) =
      augCoherentEquiv s W p ⊤ ((augCoherentEquiv s W p ⊤).symm
        (genFracToCoherentTwo s W hW hTop hcovW t ht p (x p 3 e ⟨rfl⟩)))
    rw [augCoherentEquiv_refinement, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact (genFracToCoherentTwo_refinement s V W hV hW ρ hρ hTop hcovV hcovW t ht p _).symm

/-- Complement refinement preserves the positive normalization with sign `+1`. -/
theorem positiveCoherentUnitClass_refinement :
    (cohomologyRowMap (augFamilyRefinement s V W ρ hρ ⊤) 3).totMap.mapH 6
      (positiveCoherentUnitClass s V hV hTop hcovV t ht) =
      positiveCoherentUnitClass s W hW hTop hcovW t ht := by
  unfold positiveCoherentUnitClass
  rw [map_neg]
  apply congrArg Neg.neg
  have he := congrArg (fun f ↦ f.mapH 6)
    (genFracToCoherentRow_refinement s V W hV hW ρ hρ hTop hcovV hcovW t ht)
  rw [KChainMap.mapH_comp] at he
  exact LinearMap.congr_fun he _

include hV hW hTop hcovV hcovW ht in
/-- Refinement is an isomorphism on the surviving row whenever both covers
have the prescribed regular-chart complement. -/
theorem cohomologyRow_refinement_isQuasiIso :
    (cohomologyRowMap (augFamilyRefinement s V W ρ hρ ⊤) 3).totMap.IsQuasiIso := by
  intro n
  have he := congrArg (fun f ↦ f.mapH n)
    (genFracToCoherentRow_refinement s V W hV hW ρ hρ hTop hcovV hcovW t ht)
  rw [KChainMap.mapH_comp] at he
  apply (Function.Bijective.of_comp_iff
    ((cohomologyRowMap (augFamilyRefinement s V W ρ hρ ⊤) 3).totMap.mapH n)
    (genFracToCoherentRow_isQuasiIso s V hV hTop hcovV t ht n)).mp
  change Function.Bijective (_ ∘ₗ _)
  rw [he]
  exact genFracToCoherentRow_isQuasiIso s W hW hTop hcovW t ht n

end PositiveRefinement

section CechTwo

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}
variable (V : Fin m → X.Opens) (p : ℕ)

private def restrictedCech {q : ℕ} (c : cechObj s V p q) {T : X.Opens}
    (α : Fin (q + 1) → Fin m) (h : ∀ i, T ≤ V (α i)) : deRhamSec s T p :=
  deRhamSecRes s (le_iInf h) p (c α)

private theorem restrictedCech_res {q : ℕ} (c : cechObj s V p q)
    {T S : X.Opens} (hTS : T ≤ S) (α : Fin (q + 1) → Fin m)
    (hS : ∀ i, S ≤ V (α i)) :
    deRhamSecRes s hTS p (restrictedCech s V p c α hS) =
      restrictedCech s V p c α (fun i ↦ hTS.trans (hS i)) :=
  deRhamSecRes_comp_apply s hTS (le_iInf hS) p (c α)

private theorem restrictedCech_congr {q : ℕ} (c : cechObj s V p q)
    {T : X.Opens} {α β : Fin (q + 1) → Fin m} (e : α = β)
    (hα : ∀ i, T ≤ V (α i)) (hβ : ∀ i, T ≤ V (β i)) :
    restrictedCech s V p c α hα = restrictedCech s V p c β hβ :=
  deRhamSecRes_cech_congr s V c e _ _

private theorem restrictedCech_closed (c : cechObj s V p 2)
    (hc : cechDiff s V p 2 c = 0) {T : X.Opens}
    (α : Fin 4 → Fin m) (h : ∀ i, T ≤ V (α i)) :
    ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
      restrictedCech s V p c (α ∘ i.succAbove) (fun j ↦ h (i.succAbove j)) = 0 := by
  have he := congrArg (deRhamSecRes s (le_iInf h) p) (congrFun hc α)
  change deRhamSecRes s (le_iInf h) p
    (∑ i : Fin 4, (-1 : ℤ) ^ i.val • deRhamSecRes s _ p (c (α ∘ i.succAbove))) =
      deRhamSecRes s (le_iInf h) p 0 at he
  rw [map_sum, map_zero] at he
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans he
  rw [map_zsmul]
  exact congrArg (fun x ↦ (-1 : ℤ) ^ i.val • x)
    (deRhamSecRes_comp_apply s (le_iInf h) (opensInter_le_face V α i) p
      (c (α ∘ i.succAbove))).symm

private def twoPrismLeft (c : cechObj s V p 2) :
    (pureDoubleCech s V V p).obj 1 0 := fun α β ↦
  restrictedCech s V p c ![α 0, α 1, β 0] (fun i ↦ by
    fin_cases i
    · exact inf_le_left.trans (opensInter_le V α 0)
    · exact inf_le_left.trans (opensInter_le V α 1)
    · exact inf_le_right.trans (opensInter_le V β 0))

private def twoPrismRight (c : cechObj s V p 2) :
    (pureDoubleCech s V V p).obj 0 1 := fun α β ↦
  restrictedCech s V p c ![α 0, β 0, β 1] (fun i ↦ by
    fin_cases i
    · exact inf_le_left.trans (opensInter_le V α 0)
    · exact inf_le_right.trans (opensInter_le V β 0)
    · exact inf_le_right.trans (opensInter_le V β 1))

private def twoPrism (c : cechObj s V p 2) : (pureDoubleCech s V V p).totObj 1 :=
  (pureDoubleCech s V V p).totSingle (p₀ := 1) (q₀ := 0) rfl (twoPrismLeft s V p c) -
    (pureDoubleCech s V V p).totSingle (p₀ := 0) (q₀ := 1) rfl (twoPrismRight s V p c)

private theorem twoPrism_middle (c : cechObj s V p 2)
    (hc : cechDiff s V p 2 c = 0) :
    (pureDoubleCech s V V p).dH 0 1 (twoPrismRight s V p c) +
      (pureDoubleCech s V V p).dV 1 0 (twoPrismLeft s V p c) = 0 := by
  funext α β
  have he := restrictedCech_closed s V p c hc ![α 0, α 1, β 0, β 1]
    (T := opensInter V α ⊓ opensInter V β) (fun i ↦ by
      fin_cases i
      · exact inf_le_left.trans (opensInter_le V α 0)
      · exact inf_le_left.trans (opensInter_le V α 1)
      · exact inf_le_right.trans (opensInter_le V β 0)
      · exact inf_le_right.trans (opensInter_le V β 1))
  change
    (∑ i : Fin 2, (-1 : ℤ) ^ i.val • deRhamSecRes s _ p
      (twoPrismRight s V p c (α ∘ i.succAbove) β)) +
      (∑ i : Fin 2, (-1 : ℤ) ^ i.val • deRhamSecRes s _ p
        (twoPrismLeft s V p c α (β ∘ i.succAbove))) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_smul, twoPrismRight, twoPrismLeft]
  erw [restrictedCech_res, restrictedCech_res, restrictedCech_res, restrictedCech_res]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
    one_zsmul, pow_succ, Fin.sum_univ_zero,
    add_zero] at he
  norm_num only [one_mul, neg_mul_neg, neg_smul, one_zsmul] at he
  simp only [add_assoc]
  refine (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (congrArg Neg.neg ?_)
    (congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)))).trans he
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl

private theorem twoPrism_left (c : cechObj s V p 2)
    (hc : cechDiff s V p 2 c = 0) :
    (pureDoubleCech s V V p).dH 1 0 (twoPrismLeft s V p c) =
      pureDoubleCechAugV s V V p 2 c := by
  funext α β
  have he := restrictedCech_closed s V p c hc ![α 0, α 1, α 2, β 0]
    (T := opensInter V α ⊓ opensInter V β) (fun i ↦ by
      fin_cases i
      · exact inf_le_left.trans (opensInter_le V α 0)
      · exact inf_le_left.trans (opensInter_le V α 1)
      · exact inf_le_left.trans (opensInter_le V α 2)
      · exact inf_le_right.trans (opensInter_le V β 0))
  change ∑ i : Fin 3, (-1 : ℤ) ^ i.val • deRhamSecRes s _ p
      (twoPrismLeft s V p c (α ∘ i.succAbove) β) =
    deRhamSecRes s inf_le_left p (c α)
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, twoPrismLeft]
  norm_num only [one_zsmul, neg_smul]
  erw [restrictedCech_res, restrictedCech_res, restrictedCech_res]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
    pow_succ, Fin.sum_univ_zero, add_zero] at he
  norm_num only [one_mul, neg_mul_neg, neg_smul, one_zsmul] at he
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  simp only [add_assoc]
  refine (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (congrArg Neg.neg ?_)
    (congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)))).trans he
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · exact restrictedCech_congr s V p c (by ext i; fin_cases i <;> rfl)
      (fun i ↦ inf_le_left.trans (opensInter_le V α i)) _

private theorem twoPrism_right (c : cechObj s V p 2)
    (hc : cechDiff s V p 2 c = 0) :
    (pureDoubleCech s V V p).dV 0 1 (twoPrismRight s V p c) =
      pureDoubleCechAugD s V V p 2 c := by
  funext α β
  have he := restrictedCech_closed s V p c hc ![α 0, β 0, β 1, β 2]
    (T := opensInter V α ⊓ opensInter V β) (fun i ↦ by
      fin_cases i
      · exact inf_le_left.trans (opensInter_le V α 0)
      · exact inf_le_right.trans (opensInter_le V β 0)
      · exact inf_le_right.trans (opensInter_le V β 1)
      · exact inf_le_right.trans (opensInter_le V β 2))
  change ∑ j : Fin 3, (-1 : ℤ) ^ j.val • deRhamSecRes s _ p
      (twoPrismRight s V p c α (β ∘ j.succAbove)) =
    deRhamSecRes s inf_le_right p (c β)
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, twoPrismRight]
  norm_num only [one_zsmul, neg_smul]
  erw [restrictedCech_res, restrictedCech_res, restrictedCech_res]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
    pow_succ, Fin.sum_univ_zero, add_zero] at he
  norm_num only [one_mul, neg_mul_neg, neg_smul, one_zsmul] at he
  apply eq_of_sub_eq_zero
  apply neg_injective
  rw [neg_zero, neg_sub]
  refine (show _ = deRhamSecRes s inf_le_right p (c β) +
      (-restrictedCech s V p c ![α 0, (β ∘ Fin.succAbove 0) 0, (β ∘ Fin.succAbove 0) 1] _ +
        (restrictedCech s V p c ![α 0, (β ∘ Fin.succAbove 1) 0, (β ∘ Fin.succAbove 1) 1] _ +
          -restrictedCech s V p c ![α 0, (β ∘ Fin.succAbove 2) 0, (β ∘ Fin.succAbove 2) 1] _))
      by abel).trans ?_
  refine (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (congrArg Neg.neg ?_)
    (congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)))).trans he
  · exact restrictedCech_congr s V p c (by ext i; fin_cases i <;> rfl)
      (fun i ↦ inf_le_right.trans (opensInter_le V β i)) _
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl
  · apply restrictedCech_congr; ext i; fin_cases i <;> rfl

private theorem twoPrism_totD (c : cechObj s V p 2)
    (hc : cechDiff s V p 2 c = 0) :
    (pureDoubleCech s V V p).totD 1 (twoPrism s V p c) =
      (pureDoubleCechColMap s V V p).f 2 c - (pureDoubleCechRowMap s V V p).f 2 c := by
  funext a b e
  have hab : a + b = 2 := e.down
  match a, b with
  | 2, 0 =>
    rw [KBicomplex.totD_succ_zero]
    have hL : twoPrism s V p c 1 0 ⟨rfl⟩ = twoPrismLeft s V p c := by
      simp only [twoPrism, Pi.sub_apply, KBicomplex.totSingle, ↓reduceDIte,
        show (1 : ℕ) ≠ 0 from by decide, sub_zero]
    rw [hL, twoPrism_left s V p c hc]
    change pureDoubleCechAugV s V V p 2 c =
      pureDoubleCechAugV s V V p 2 c - (-1 : ℤ) ^ (2 * 0) • (0 : (pureDoubleCech s V V p).obj 2 0)
    rw [smul_zero, sub_zero]
  | 1, 1 =>
    rw [KBicomplex.totD_succ_succ]
    have h10 : twoPrism s V p c 1 0 ⟨rfl⟩ = twoPrismLeft s V p c := by
      simp only [twoPrism, Pi.sub_apply, KBicomplex.totSingle, ↓reduceDIte,
        show (1 : ℕ) ≠ 0 from by decide, sub_zero]
    have h01 : twoPrism s V p c 0 1 ⟨rfl⟩ = -twoPrismRight s V p c := by
      simp only [twoPrism, Pi.sub_apply, KBicomplex.totSingle, ↓reduceDIte,
        show (0 : ℕ) ≠ 1 from by decide, zero_sub]
    rw [h10, h01, map_neg, pow_one, neg_one_zsmul, ← neg_add, twoPrism_middle s V p c hc, neg_zero]
    change (0 : (pureDoubleCech s V V p).obj 1 1) = 0 - (-1 : ℤ) ^ (1 * 1) • 0
    rw [smul_zero, sub_zero]
  | 0, 2 =>
    rw [KBicomplex.totD_zero_succ]
    have h01 : twoPrism s V p c 0 1 ⟨rfl⟩ = -twoPrismRight s V p c := by
      simp only [twoPrism, Pi.sub_apply, KBicomplex.totSingle, ↓reduceDIte,
        show (0 : ℕ) ≠ 1 from by decide, zero_sub]
    rw [h01, map_neg, twoPrism_right s V p c hc]
    change -pureDoubleCechAugD s V V p 2 c =
      0 - (-1 : ℤ) ^ (0 * 2) • pureDoubleCechAugD s V V p 2 c
    rw [zero_mul, pow_zero, one_zsmul, zero_sub]
  | 0, 0 | 0, 1 | 0, _ + 3 | 1, 0 | 1, _ + 2 | 2, _ + 1 | _ + 3, _ =>
    exfalso; omega

/-- Self cover comparison is the identity in Čech degree two. -/
theorem coefficientCoverEquiv_self_two [X.IsSeparated]
    (hV : ∀ i, IsAffineOpen (V i)) (x : (cechCohomComplex s V p).H 2) :
    coefficientCoverEquiv s V V hV hV rfl p 2 x = x := by
  apply (commonCoverRow_isQuasiIso s V V hV hV rfl p 2).1
  rw [coefficientCoverEquiv_common]
  induction x using Submodule.Quotient.induction_on with | H x =>
  unfold KChainMap.mapH
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  unfold KComplex.boundariesInCycles
  change (pureDoubleCechColMap s V V p).f 2 x.1 - (pureDoubleCechRowMap s V V p).f 2 x.1 ∈
    (pureDoubleCech s V V p).tot.boundaries 2
  apply ((pureDoubleCech s V V p).tot.mem_boundaries_succ_iff 1 _).mpr
  exact ⟨twoPrism s V p x.1, twoPrism_totD s V p x.1 x.2⟩

/-- On the principal 3-open cover itself, `principalToCoherentTwo` cancels
`principalUnfix` with sign `+1`. -/
theorem principalToCoherentTwo_principalUnfix [X.IsSeparated]
    (hTop : IsAffineOpen (⊤ : X.Opens)) (t : Fin 3 → Sec s ⊤)
    (ht : ⊤ ⊓ basicOpenSup s t = ⨆ i, basicOpenFam s t i)
    (x : coherentTwo s (basicOpenFam s t) p ⊤) :
    principalToCoherentTwo s (basicOpenFam s t)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop rfl t ht p
        (((principalUnfix_isQuasiIso s t p).equiv 2) x) = x := by
  have hVt : ∀ i, IsAffineOpen (basicOpenFam s t i) :=
    fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))
  have hFVt : ∀ i, IsAffineOpen (fixedFamily (basicOpenFam s t) ⊤ i) :=
    fun i ↦ hTop.inf (hVt i)
  have hn := coefficientCoverEquiv_familyMap s
    (fixedFamily (basicOpenFam s t) ⊤) (fixedFamily (basicOpenFam s t) ⊤)
    (basicOpenFam s t) (fixedFamily (basicOpenFam s t) ⊤)
    id id (fun i ↦ le_inf (basicOpenFam_le s t i) le_rfl) (fun _ ↦ le_rfl)
    hFVt hFVt hVt hFVt rfl
    (ht.symm.trans (fixedFamily_union (basicOpenFam s t) rfl).symm) p 2 x
  rw [coefficientCoverEquiv_self_two s (fixedFamily (basicOpenFam s t) ⊤) p hFVt x,
    familyCechRestrictionMap_id, KChainMap.mapH_id] at hn
  exact hn

end CechTwo

section PrincipalLogClass

open scoped TensorProduct

section CoherentTheta

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}

private theorem coherentFractionEquiv_genFrac_local (t : Fin r → A) (p : ℕ)
    (ω : deRhamModule K A p) :
    coherentFractionEquiv t p (genFrac ω t) =
      (localDeRhamSub K A t p).mkQ
        (IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull A t) •
          deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) p ω) := by
  change Submodule.Quotient.mk
    (deRhamModuleBaseChange K A (LocFull A t) p
      (IsLocalization.Away.invSelf (∏ i, t i) ⊗ₜ[A] ω)) = _
  rw [deRhamModuleBaseChange_tmul]
  rfl

private theorem coherentQuotient_smul_map_local (t : Fin r → A) (p : ℕ)
    (ω : deRhamModule K A p) :
    coherentQuotient t p
      (IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull A t) •
        deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) p ω) = genFrac ω t := by
  apply (coherentFractionEquiv t p).injective
  rw [coherentFractionEquiv_genFrac_local]
  simp only [coherentQuotient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

private theorem coherentQuotient_theta_local (t : Fin r → A)
    (u : Fin r → (LocFull A t)ˣ)
    (hu : ∀ i, (u i : LocFull A t) = algebraMap A (LocFull A t) (t i)) :
    coherentQuotient t r (regularImmersionTheta (K := K) u) =
      genFrac (normalWedge t) t := by
  have hinv : (∏ i, (↑((u i)⁻¹) : LocFull A t)) =
      IsLocalization.Away.invSelf (∏ i, t i) := by
    apply (IsLocalization.Away.algebraMap_isUnit (∏ i, t i)
      (S := LocFull A t)).mul_left_cancel
    rw [IsLocalization.Away.mul_invSelf, map_prod, ← Finset.prod_mul_distrib]
    simp only [← hu, Units.mul_inv, Finset.prod_const_one]
  have hw : exteriorPower.ιMulti (LocFull A t) r
      (fun i ↦ KaehlerDifferential.D K (LocFull A t) (u i : LocFull A t)) =
      deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) r (normalWedge t) := by
    simp only [normalWedge, deRhamMap_ιMulti, kaehlerMap_D, hu]
    rfl
  rw [regularImmersionTheta_eq, hinv, hw]
  exact coherentQuotient_smul_map_local t r _

end CoherentTheta

section OpenPullbackInj

attribute [local semireducible] Sec Sec.commRing Sec.algebra

private def openImmersionSecEquivLocal {K : Type} [CommRing K] {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U) :
    Sec sX W ≃ₐ[K] Sec (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) :=
  let hImg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hWU]
  have hcomp : ∀ a : Sec sX W,
      (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a = (X.presheaf.map (eqToHom hImg).op).hom a := by
    intro a; rw [Scheme.Opens.ι_appLE]; rfl
  have hinvL : X.presheaf.map (eqToHom hImg).op ≫ X.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]
  have hinvR : X.presheaf.map (eqToHom hImg.symm).op ≫ X.presheaf.map (eqToHom hImg).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]
  AlgEquiv.ofAlgHom
    (secPullback (f := U.ι) rfl (le_refl (U.ι ⁻¹ᵁ W)))
    { toRingHom := (X.presheaf.map (eqToHom hImg.symm).op).hom
      commutes' := fun k ↦ by
        have hc := (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))).commutes k
        have h1 := congrArg (X.presheaf.map (eqToHom hImg.symm).op).hom hc
        have h2 : (X.presheaf.map (eqToHom hImg.symm).op).hom
            ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom (algebraMap K (Sec sX W) k)) =
            algebraMap K (Sec sX W) k := by
          rw [hcomp]
          change (X.presheaf.map (eqToHom hImg).op ≫
            X.presheaf.map (eqToHom hImg.symm).op).hom _ = _
          rw [hinvL]; rfl
        exact h1.symm.trans h2 }
    (by
      ext a
      let a' : Sec sX W := (X.presheaf.map (eqToHom hImg.symm).op).hom a
      change (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a' = a
      rw [hcomp a']
      change (X.presheaf.map (eqToHom hImg.symm).op ≫
        X.presheaf.map (eqToHom hImg).op).hom a = a
      rw [hinvR]; rfl)
    (by
      ext a
      change (X.presheaf.map (eqToHom hImg.symm).op).hom
          ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a) = a
      rw [hcomp]
      change (X.presheaf.map (eqToHom hImg).op ≫
        X.presheaf.map (eqToHom hImg.symm).op).hom a = a
      rw [hinvL]; rfl)

private theorem openPullback_injective {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U)
    {T : U.toScheme.Opens} (e : T = U.ι ⁻¹ᵁ W) (h : T ≤ U.ι ⁻¹ᵁ W) (p : ℕ) :
    Function.Injective (deRhamMap (secPullback (f := U.ι) (sY := s) rfl h) p) := by
  subst T
  let eqv := openImmersionSecEquivLocal s U W hWU
  intro x₁ x₂ hEq
  have h1 := congrArg (deRhamMap eqv.symm.toAlgHom p) hEq
  change ((deRhamMap eqv.symm.toAlgHom p).comp (deRhamMap eqv.toAlgHom p)) x₁ =
    ((deRhamMap eqv.symm.toAlgHom p).comp (deRhamMap eqv.toAlgHom p)) x₂ at h1
  rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id] at h1
  exact h1

end OpenPullbackInj

variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (t : Fin 3 → Sec s ⊤)

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private def principalLogUnit (α : Fin 3 → Fin 3) (i : Fin 3) :
    (Sec s (opensInter (basicOpenFam s t) α))ˣ :=
  have hu : IsUnit (secRes s (basicOpenFam_le s t (α i)) (t (α i))) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ s ⊤ (t (α i)))
  (hu.map (secRes s (opensInter_le (basicOpenFam s t) α i)).toRingHom).unit

omit [CharZero K] in
attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem principalLogUnit_val (α : Fin 3 → Fin 3) (i : Fin 3) :
    (principalLogUnit s t α i : Sec s (opensInter (basicOpenFam s t) α)) =
      secRes s ((opensInter_le (basicOpenFam s t) α i).trans (basicOpenFam_le s t (α i)))
        (t (α i)) := by
  change secRes s (opensInter_le (basicOpenFam s t) α i)
      (secRes s (basicOpenFam_le s t (α i)) (t (α i))) = _
  exact (AlgHom.congr_fun (secRes_comp s _ _) (t (α i)))

private def logPrincipalCech : cechObj s (basicOpenFam s t) 3 2 :=
  fun α ↦ regularImmersionTheta (K := K) (principalLogUnit s t α)

omit [CharZero K] in
private theorem logPrincipalCech_dH :
    familyDH s (basicOpenFam s t) 3 2 (logPrincipalCech s t) = 0 := by
  funext α
  exact regularImmersionTheta_closed (K := K) (principalLogUnit s t α)

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem logPrincipalCech_pullback :
    (familyComplementPullback s (basicOpenSup s t) (basicOpenFam s t)
      (fun i ↦ le_iSup (basicOpenFam s t) i)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl).map 3 2
        (logPrincipalCech s t) =
      (localRegularImmersionCech s hTop t).val := by
  funext α
  change deRhamMap (secPullback (f := (basicOpenSup s t).ι) (sY := s) rfl _) 3
      (regularImmersionTheta (K := K) (principalLogUnit s t α)) =
    regularImmersionTheta (K := K)
      (logarithmicCechUnit ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t)
        (principalComplementGenerators s t) (principalComplementGenerators_isUnit s hTop t) α)
  rw [regularImmersionTheta_map]
  congr 1
  funext i
  apply Units.ext
  change secPullback (f := (basicOpenSup s t).ι) (sY := s) rfl _
      (principalLogUnit s t α i : Sec s (opensInter (basicOpenFam s t) α)) = _
  erw [principalLogUnit_val, logarithmicCechUnit_val]
  change (X.presheaf.map (homOfLE _).op ≫ (basicOpenSup s t).ι.appLE _ _ _).hom (t (α i)) =
    ((basicOpenSup s t).ι.appLE ⊤ ⊤ _ ≫
      (basicOpenSup s t).toScheme.presheaf.map (homOfLE _).op).hom (t (α i))
  exact congrArg (fun f : Γ(X, ⊤) ⟶ Γ((basicOpenSup s t).toScheme, (basicOpenCover s hTop t).inter α) ↦
    f.hom (t (α i))) ((Scheme.Hom.map_appLE (basicOpenSup s t).ι _ _).trans
      (Scheme.Hom.appLE_map (basicOpenSup s t).ι _ _).symm)

include hTop in
private theorem logPrincipalCech_dV :
    cechDiff s (basicOpenFam s t) 3 2 (logPrincipalCech s t) = 0 := by
  funext α
  apply openPullback_injective s (basicOpenSup s t) (opensInter (basicOpenFam s t) α)
    ((opensInter_le (basicOpenFam s t) α 0).trans (le_iSup (basicOpenFam s t) (α 0)))
    (preimageInter (basicOpenSup s t).ι (basicOpenFam s t) α)
    (preimageInter (basicOpenSup s t).ι (basicOpenFam s t) α).le 3
  have hc := congrFun ((familyComplementPullback s (basicOpenSup s t) (basicOpenFam s t)
    (fun i ↦ le_iSup (basicOpenFam s t) i)
    (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl).commV 3 2 (logPrincipalCech s t)) α
  rw [logPrincipalCech_pullback s hTop t] at hc
  exact hc.trans ((congrFun (localRegularImmersionCech s hTop t).cech_closed α).trans
    (map_zero _).symm)

private def logFixedCech : (augFixedBicomplex s (basicOpenFam s t) ⊤).obj 3 3 :=
  (principalUnfixEquiv s t 3 2).symm (logPrincipalCech s t)

omit [CharZero K] in
private theorem logFixedCech_unfix :
    principalUnfixEquiv s t 3 2 (logFixedCech s t) = logPrincipalCech s t :=
  (principalUnfixEquiv s t 3 2).apply_symm_apply _

omit [CharZero K] in
private theorem logFixedCech_dH :
    (augFixedBicomplex s (basicOpenFam s t) ⊤).dH 3 3 (logFixedCech s t) = 0 := by
  apply (principalUnfixEquiv s t 4 2).injective
  let y : cechObj s (fixedFamily (basicOpenFam s t) ⊤) 3 2 := logFixedCech s t
  exact (principalUnfixEquiv_d s t 3 2 y).trans
    ((congrArg (familyDH s (basicOpenFam s t) 3 2) (logFixedCech_unfix s t)).trans
      ((logPrincipalCech_dH s t).trans (map_zero (principalUnfixEquiv s t 4 2)).symm))

include hTop in
private theorem logFixedCech_dV :
    (augFixedBicomplex s (basicOpenFam s t) ⊤).dV 3 3 (logFixedCech s t) = 0 := by
  apply (principalUnfixEquiv s t 3 3).injective
  have hv := (principalUnfixBicomplex s t).commV 3 2 (logFixedCech s t)
  change principalUnfixEquiv s t 3 3 ((augFixedBicomplex s (basicOpenFam s t) ⊤).dV 3 3
      (logFixedCech s t)) =
    cechDiff s (basicOpenFam s t) 3 2 (principalUnfixEquiv s t 3 2 (logFixedCech s t)) at hv
  exact hv.trans ((congrArg (cechDiff s (basicOpenFam s t) 3 2) (logFixedCech_unfix s t)).trans
    ((logPrincipalCech_dV s hTop t).trans (map_zero (principalUnfixEquiv s t 3 3)).symm))

omit [CharZero K] in
private theorem topRowProjection_logPrincipalCech :
    topRowProjection t 3 (principalCoefficientRestriction s hTop t 3 2 (logPrincipalCech s t)) =
      genFrac (normalWedge t) t := by
  change coherentQuotient t 3
    (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (ordRefl 3)))) 3
      (deRhamMap (localizationToIntersection s hTop t (ordRefl 3)).symm.toAlgHom 3
        (regularImmersionTheta (K := K) (principalLogUnit s t (ordRefl 3))))) = _
  rw [← deRhamMap_comp_apply, regularImmersionTheta_map]
  apply coherentQuotient_theta_local
  intro i
  change locSubMap t (Finset.subset_univ (ordFinset (ordRefl 3)))
    ((localizationToIntersection s hTop t (ordRefl 3)).symm
      (principalLogUnit s t (ordRefl 3) i : Sec s _)) = _
  rw [principalLogUnit_val]
  change locSubMap t (Finset.subset_univ (ordFinset (ordRefl 3)))
    ((localizationToIntersection s hTop t (ordRefl 3)).symm (secRes s _ (t i))) = _
  rw [← localizationToIntersection_algebraMap s hTop t (ordRefl 3) (t i),
    AlgEquiv.symm_apply_apply, locSubMap_algebraMap]

section PrincipalFraction

attribute [local irreducible] deRhamMap deRhamWedge normalWedge deRhamDiff algCechDeRhamDV
attribute [local semireducible] KChainMap.mapH KComplex.boundariesInCycles

omit [CharZero K] in
private theorem principalComparison_H_local
    {W : X.Opens} (hW : IsAffineOpen W) (u : Fin 3 → Sec s W) (p : ℕ)
    (z : (augFixedColumn s (basicOpenFam s u) p W).H 3) :
    (principalCechToOrdered s hW u p).mapH 2
        (((principalUnfix_isQuasiIso s u p).equiv 2)
          (augCoherentEquiv s (basicOpenFam s u) p W z)) =
      (((algebraicToOriginal (K := K) u).colMap p).mapH 3)
        ((principalAugColumnToAlgebraic s hW u p).mapH 3 z) := by
  induction z using Submodule.Quotient.induction_on with | H z =>
  rfl

private theorem principalFraction_compare_local [X.IsSeparated]
    {W : X.Opens} (hW : IsAffineOpen W) (u : Fin 3 → Sec s W) (p : ℕ)
    (x : GenFrac (deRhamSec s W p) u) :
    (principalCechToOrdered s hW u p).mapH 2
      (principalFractionEquivOfQuasiIso s hW u p
        (principalAugColumnToAlgebraic_isQuasiIso s hW u p) x) =
      fractionToAlgebraicColumn u p x := by
  change (principalCechToOrdered s hW u p).mapH 2
    (((principalUnfix_isQuasiIso s u p).equiv 2)
      (augCoherentEquiv s (basicOpenFam s u) p W
        (((principalAugColumnToAlgebraic_isQuasiIso s hW u p).equiv 3).symm
          (fractionToNormalizedColumn u p x)))) = _
  rw [principalComparison_H_local]
  change ((algebraicToOriginal_isQuasiIso (K := K) u p).equiv 3)
    (((principalAugColumnToAlgebraic_isQuasiIso s hW u p).equiv 3)
      (((principalAugColumnToAlgebraic_isQuasiIso s hW u p).equiv 3).symm
        (fractionToNormalizedColumn u p x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact ((algebraicToOriginal_isQuasiIso (K := K) u p).equiv 3).apply_symm_apply _

private def principalFractionInverse_local [X.IsSeparated]
    {W : X.Opens} (hW : IsAffineOpen W) (u : Fin 3 → Sec s W) (p : ℕ) :
    (cechCohomComplex s (basicOpenFam s u) p).H 2 ≃ₗ[K] GenFrac (deRhamSec s W p) u :=
  ((principalCechToOrdered_isQuasiIso s hW u p).equiv 2).trans
    (fractionToAlgebraicColumn u p).symm

private theorem principalFractionInverse_local_apply [X.IsSeparated]
    {W : X.Opens} (hW : IsAffineOpen W) (u : Fin 3 → Sec s W) (p : ℕ)
    (x : GenFrac (deRhamSec s W p) u) :
    principalFractionInverse_local s hW u p
      (principalFractionEquivOfQuasiIso s hW u p
        (principalAugColumnToAlgebraic_isQuasiIso s hW u p) x) = x :=
  (congrArg (fractionToAlgebraicColumn u p).symm
    (principalFraction_compare_local s hW u p x)).trans
      ((fractionToAlgebraicColumn u p).symm_apply_apply x)

private theorem principalFractionInverse_local_mkH [X.IsSeparated]
    {W : X.Opens} (hW : IsAffineOpen W) (u : Fin 3 → Sec s W) (p : ℕ)
    (c : cechObj s (basicOpenFam s u) p 2) (hc : cechDiff s (basicOpenFam s u) p 2 c = 0) :
    principalFractionInverse_local s hW u p
      ((cechCohomComplex s (basicOpenFam s u) p).mkH 2 c hc) =
      topRowProjection u p (principalCoefficientRestriction s hW u p 2 c) :=
  rfl

private theorem principalFraction_normalWedge [X.IsSeparated] :
    principalFractionEquivOfQuasiIso s hTop t 3
        (principalAugColumnToAlgebraic_isQuasiIso s hTop t 3)
        (genFrac (normalWedge t) t) =
      (cechCohomComplex s (basicOpenFam s t) 3).mkH 2
        (logPrincipalCech s t) (logPrincipalCech_dV s hTop t) := by
  apply (principalFractionInverse_local s hTop t 3).injective
  rw [principalFractionInverse_local_apply, principalFractionInverse_local_mkH]
  exact (topRowProjection_logPrincipalCech s hTop t).symm

end PrincipalFraction

private theorem genFracToCoherentTwo_normalWedge_principal [X.IsSeparated]
    (ht : ⊤ ⊓ basicOpenSup s t = ⨆ i, basicOpenFam s t i) :
    genFracToCoherentTwo s (basicOpenFam s t)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop rfl t ht 3
        (genFrac (normalWedge t) t) =
      (cechCohomComplex s (fixedFamily (basicOpenFam s t) ⊤) 3).mkH 2
        (logFixedCech s t) (logFixedCech_dV s hTop t) := by
  change principalToCoherentTwo s (basicOpenFam s t)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop rfl t ht 3
      (principalFractionEquivOfQuasiIso s hTop t 3
        (principalAugColumnToAlgebraic_isQuasiIso s hTop t 3)
        (genFrac (normalWedge t) t)) = _
  rw [principalFraction_normalWedge s hTop t]
  have hu : (cechCohomComplex s (basicOpenFam s t) 3).mkH 2
        (logPrincipalCech s t) (logPrincipalCech_dV s hTop t) =
      ((principalUnfix_isQuasiIso s t 3).equiv 2)
        ((cechCohomComplex s (fixedFamily (basicOpenFam s t) ⊤) 3).mkH 2
          (logFixedCech s t) (logFixedCech_dV s hTop t)) := by
    change Submodule.Quotient.mk _ =
      (familyCechRestrictionMap s (fixedFamily (basicOpenFam s t) ⊤) (basicOpenFam s t)
        id (fun i ↦ le_inf (basicOpenFam_le s t i) le_rfl) 3).mapH 2 _
    unfold KChainMap.mapH
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext (logFixedCech_unfix s t).symm
  rw [hu]
  exact principalToCoherentTwo_principalUnfix s 3 hTop t ht _

private theorem localAugmentedSupportComparison_logFixedCech [X.IsSeparated] :
    (localAugmentedSupportComparison s (basicOpenFam s t)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop (basicOpenSup s t)
      (fun i ↦ le_iSup (basicOpenFam s t) i) rfl).f 6
        ((augFixedBicomplex s (basicOpenFam s t) ⊤).totSingle (p₀ := 3) (q₀ := 3) rfl
          (logFixedCech s t)) =
      -localRegularImmersionCocycle s hTop t := by
  unfold localAugmentedSupportComparison
  change (complementFiberComparison s (basicOpenSup s t) (basicOpenFam s t)
      (fun i ↦ le_iSup (basicOpenFam s t) i)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl
      (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ le_top)).f 6
    ((oneOpenLocalFamilyFiberAugmentation s (basicOpenFam s t) hTop).f 6
      ((localAugmentedFiberComparison s (basicOpenFam s t)).f 6
        ((augFixedBicomplex s (basicOpenFam s t) ⊤).totSingle (p₀ := 3) (q₀ := 3) rfl
          (logFixedCech s t)))) = _
  rw [localAugmentedFiberComparison_pure_six]
  apply Prod.ext
  · change ((ambientCoverComparison s (singleOpenCover hTop)).totMap.f 6
      ((oneOpenAugmentation (ambientSections s)).f 6 0)) = -(0 : _)
    rw [map_zero, map_zero, neg_zero]
  · change (familyComplementPullback s (basicOpenSup s t) (basicOpenFam s t)
        (fun i ↦ le_iSup (basicOpenFam s t) i)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl).totMap.f 5
      ((familyRestriction s (fixedFamily (basicOpenFam s t) ⊤) (basicOpenFam s t)
        id (fun _ ↦ le_inf le_top le_rfl)).totMap.f 5
          (-(familyBicomplex s (fixedFamily (basicOpenFam s t) ⊤)).totSingle
            (p₀ := 3) (q₀ := 2) rfl (logFixedCech s t))) =
      -((cechDeRhamBicomplex ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t)).totSingle
        (p₀ := 3) (q₀ := 2) rfl (localRegularImmersionCech s hTop t).val)
    erw [map_neg, map_neg]
    congr 1
    funext p q e
    by_cases hp : p = 3
    · subst p
      have hq : q = 2 := by have he : 3 + q = 5 := e.down; omega
      subst q
      change (familyComplementPullback s (basicOpenSup s t) (basicOpenFam s t)
          (fun i ↦ le_iSup (basicOpenFam s t) i)
          (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl).map 3 2
        (principalUnfixEquiv s t 3 2 (logFixedCech s t)) =
        (localRegularImmersionCech s hTop t).val
      rw [logFixedCech_unfix, logPrincipalCech_pullback]
    · change (familyComplementPullback s (basicOpenSup s t) (basicOpenFam s t)
          (fun i ↦ le_iSup (basicOpenFam s t) i)
          (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl).map p q
        (familyCechRestriction s (fixedFamily (basicOpenFam s t) ⊤) (basicOpenFam s t)
          id (fun _ ↦ le_inf le_top le_rfl) p q
            ((familyBicomplex s (fixedFamily (basicOpenFam s t) ⊤)).totSingle
              (p₀ := 3) (q₀ := 2) rfl (logFixedCech s t) p q e)) =
        (cechDeRhamBicomplex ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t)).totSingle
          (p₀ := 3) (q₀ := 2) rfl (localRegularImmersionCech s hTop t).val p q e
      simp only [KBicomplex.totSingle, hp, ↓reduceDIte]
      exact (congrArg ((familyComplementPullback s (basicOpenSup s t) (basicOpenFam s t)
        (fun i ↦ le_iSup (basicOpenFam s t) i)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl).map p q)
        (map_zero _)).trans (map_zero _)

private def localPureSmartSlot (B : KBicomplex K)
    (z : (KBicomplexHom.colComplex B 3).cycles 3) : (smartTrunc B 3).obj 3 3 :=
  ⟨z.val, ⟨fun _ ↦ z.property, fun h ↦ (Nat.lt_irrefl 3 h).elim⟩⟩

private def localPureSmartCycle (B : KBicomplex K)
    (z : (KBicomplexHom.colComplex B 3).cycles 3) (hDH : B.dH 3 3 z.val = 0) :
    (smartTrunc B 3).tot.cycles 6 :=
  ⟨(smartTrunc B 3).totSingle rfl (localPureSmartSlot B z),
    (smartTrunc B 3).totSingle_closed rfl (localPureSmartSlot B z)
      (Subtype.ext hDH) (Subtype.ext z.property)⟩

omit [CharZero K] in
private theorem concentratedTotalEquiv_localPure_six (B : KBicomplex K)
    (z : (KBicomplexHom.colComplex B 3).cycles 3) (hDH : B.dH 3 3 z.val = 0)
    (h : ∀ p q : ℕ, q ≠ 3 → Subsingleton ((KBicomplexHom.colComplex B p).H q)) :
    concentratedTotalEquiv B 3 h 6
      (B.tot.mkH 6 (B.totSingle rfl z.val)
        (B.totSingle_closed rfl z.val hDH z.property)) =
      (smartProjection B 3).totMap.mapH 6
        ((smartTrunc B 3).tot.mkH 6 (localPureSmartCycle B z hDH).val
          (localPureSmartCycle B z hDH).property) := by
  have hi : (smartTruncIncl B 3).totMap.f 6 (localPureSmartCycle B z hDH).val =
      B.totSingle rfl z.val := by
    funext p q e
    by_cases hp : p = 3
    · subst p
      have hq : q = 3 := by have he : 3 + q = 6 := e.down; omega
      subst q
      change ((smartTrunc B 3).totSingle rfl (localPureSmartSlot B z) 3 3 e).val = _
      erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
      rfl
    · change ((smartTrunc B 3).totSingle rfl (localPureSmartSlot B z) p q e).val = _
      simp only [KBicomplex.totSingle, hp, ↓reduceDIte]
      rfl
  have he : B.tot.mkH 6 (B.totSingle rfl z.val)
      (B.totSingle_closed rfl z.val hDH z.property) =
      (smartTruncIncl B 3).totMap.mapH 6
        ((smartTrunc B 3).tot.mkH 6 (localPureSmartCycle B z hDH).val
          (localPureSmartCycle B z hDH).property) := by
    unfold KChainMap.mapH
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext hi.symm
  rw [he]
  unfold concentratedTotalEquiv
  change (smartProjection B 3).totMap.mapH 6
    (((KBicomplexHom.totMap_isQuasiIso_of_col (smartTruncIncl B 3)
      (fun p ↦ smartTruncIncl_col_isQuasiIso B 3 p
        (fun q hq ↦ h p q (by omega)))).equiv 6).symm
      (((KBicomplexHom.totMap_isQuasiIso_of_col (smartTruncIncl B 3)
        (fun p ↦ smartTruncIncl_col_isQuasiIso B 3 p
          (fun q hq ↦ h p q (by omega)))).equiv 6) _)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem localRegularImmersionClass_eq_complement [X.IsSeparated]
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup s t).toScheme)) :
    localRegularImmersionClass s hTop t hX hOff =
      H_dR_support_equiv (j := (basicOpenSup s t).ι) (sX := s) rfl hX hOff
        (singleOpenCover hTop)
        (complementCover (basicOpenSup s t) (basicOpenFam s t)
          (fun i ↦ le_iSup (basicOpenFam s t) i)
          (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl)
        (fun _ ↦ 0) (fun _ ↦ (basicOpenSup s t).ι.preimage_mono (le_top : _ ≤ ⊤)) 6
        ((supportComplex (j := (basicOpenSup s t).ι) (sX := s) rfl (singleOpenCover hTop)
          (complementCover (basicOpenSup s t) (basicOpenFam s t)
            (fun i ↦ le_iSup (basicOpenFam s t) i)
            (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl)
          (fun _ ↦ 0) (fun _ ↦ (basicOpenSup s t).ι.preimage_mono (le_top : _ ≤ ⊤))).mkH 6
          (localRegularImmersionCocycle s hTop t)
          (localRegularImmersionCocycle_closed s hTop t)) :=
  localRegularImmersionClass_eq s hTop t hX hOff

omit [CharZero K] in
attribute [local semireducible] KComplex.boundariesInCycles in
private theorem augCoherentEquiv_mkH_three {m : ℕ} (V : Fin m → X.Opens) (p : ℕ)
    (c : cechObj s (fixedFamily V ⊤) p 2) (hc : cechDiff s (fixedFamily V ⊤) p 2 c = 0) :
    augCoherentEquiv s V p ⊤ ((augFixedColumn s V p ⊤).mkH 3 c hc) =
      (cechCohomComplex s (fixedFamily V ⊤) p).mkH 2 c hc := rfl

/-- On the principal 3-open cover, the one-open support roof maps the frozen
local regular-immersion class to `positiveCoherentUnitClass` with sign `+1`. -/
theorem oneOpenSupportRowEquiv_localRegularImmersionClass_principal [X.IsSeparated]
    (ht : ⊤ ⊓ basicOpenSup s t = ⨆ i, basicOpenFam s t i)
    (h : OuterConcentrated s (basicOpenFam s t) (fun _ : Fin 1 ↦ ⊤))
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup s t).toScheme)) :
    oneOpenSupportRowEquiv s (basicOpenFam s t)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop (basicOpenSup s t)
        (fun i ↦ le_iSup (basicOpenFam s t) i) rfl h hX hOff 6
        (localRegularImmersionClass s hTop t hX hOff) =
      positiveCoherentUnitClass s (basicOpenFam s t)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop rfl t ht := by
  let B := augFixedBicomplex s (basicOpenFam s t) ⊤
  let z : (KBicomplexHom.colComplex B 3).cycles 3 := ⟨logFixedCech s t, logFixedCech_dV s hTop t⟩
  have hDH : B.dH 3 3 z.val = 0 := logFixedCech_dH s t
  have hcls : localRegularImmersionClass s hTop t hX hOff =
      -(H_dR_support_equiv (j := (basicOpenSup s t).ι) (sX := s) rfl hX hOff
        (singleOpenCover hTop)
        (complementCover (basicOpenSup s t) (basicOpenFam s t)
          (fun i ↦ le_iSup (basicOpenFam s t) i)
          (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl)
        (fun _ ↦ 0) (fun _ ↦ (basicOpenSup s t).ι.preimage_mono (le_top : _ ≤ ⊤)) 6
        ((localAugmentedSupportComparison s (basicOpenFam s t)
          (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop (basicOpenSup s t)
          (fun i ↦ le_iSup (basicOpenFam s t) i) rfl).mapH 6
          (B.tot.mkH 6 (B.totSingle (p₀ := 3) (q₀ := 3) rfl z.val)
            (B.totSingle_closed (p₀ := 3) (q₀ := 3) rfl z.val hDH z.property)))) := by
    rw [localRegularImmersionClass_eq_complement s hTop t hX hOff, ← map_neg]
    apply congrArg (H_dR_support_equiv (j := (basicOpenSup s t).ι) (sX := s) rfl hX hOff
      (singleOpenCover hTop)
      (complementCover (basicOpenSup s t) (basicOpenFam s t)
        (fun i ↦ le_iSup (basicOpenFam s t) i)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) rfl)
      (fun _ ↦ 0) (fun _ ↦ (basicOpenSup s t).ι.preimage_mono (le_top : _ ≤ ⊤)) 6)
    have hmk : ∀ (C : KComplex K) (a b : C.cycles 6), a.1 = -b.1 →
        Submodule.Quotient.mk (p := C.boundariesInCycles 6) a =
          -(Submodule.Quotient.mk (p := C.boundariesInCycles 6) b) := fun C a b hab ↦ by
      rw [← Submodule.Quotient.mk_neg]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hab)
    unfold KChainMap.mapH
    apply hmk
    exact (neg_neg (localRegularImmersionCocycle s hTop t)).symm.trans
      (congrArg Neg.neg (localAugmentedSupportComparison_logFixedCech s hTop t).symm)
  have hrow := oneOpenSupportRowEquiv_explicitLocalModel s (basicOpenFam s t)
    (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop (basicOpenSup s t)
    (fun i ↦ le_iSup (basicOpenFam s t) i) rfl hX hOff h 6
    (B.tot.mkH 6 (B.totSingle (p₀ := 3) (q₀ := 3) rfl z.val)
      (B.totSingle_closed (p₀ := 3) (q₀ := 3) rfl z.val hDH z.property))
  have hstep1 : oneOpenSupportRowEquiv s (basicOpenFam s t)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop (basicOpenSup s t)
      (fun i ↦ le_iSup (basicOpenFam s t) i) rfl h hX hOff 6
      (localRegularImmersionClass s hTop t hX hOff) =
      -(concentratedTotalEquiv B 3 (oneOpen_columnConcentrated s (basicOpenFam s t) h) 6
        (B.tot.mkH 6 (B.totSingle (p₀ := 3) (q₀ := 3) rfl z.val)
          (B.totSingle_closed (p₀ := 3) (q₀ := 3) rfl z.val hDH z.property))) := by
    refine (congrArg (oneOpenSupportRowEquiv s (basicOpenFam s t)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop (basicOpenSup s t)
      (fun i ↦ le_iSup (basicOpenFam s t) i) rfl h hX hOff 6) hcls).trans ?_
    exact (map_neg _ _).trans (congrArg Neg.neg hrow)
  have hstep2 : -(concentratedTotalEquiv B 3 (oneOpen_columnConcentrated s (basicOpenFam s t) h) 6
      (B.tot.mkH 6 (B.totSingle (p₀ := 3) (q₀ := 3) rfl z.val)
        (B.totSingle_closed (p₀ := 3) (q₀ := 3) rfl z.val hDH z.property))) =
      -((smartProjection B 3).totMap.mapH 6
        ((smartTrunc B 3).tot.mkH 6 (localPureSmartCycle B z hDH).val
          (localPureSmartCycle B z hDH).property)) :=
    congrArg Neg.neg
      (concentratedTotalEquiv_localPure_six B z hDH
        (oneOpen_columnConcentrated s (basicOpenFam s t) h))
  refine hstep1.trans (hstep2.trans (Eq.trans ?_
    (positiveCoherentUnitClass_representative s (basicOpenFam s t)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop rfl t ht).symm))
  unfold KChainMap.mapH
  change -(Submodule.Quotient.mk _) = Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_neg]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext p q e hq
  obtain ⟨rfl⟩ := hq
  have hp : p = 3 := by have he : p + 3 = 6 := e.down; omega
  subst p
  cases e
  apply (augCoherentEquiv s (basicOpenFam s t) 3 ⊤).injective
  have hL : augCoherentEquiv s (basicOpenFam s t) 3 ⊤
      (-(((smartProjection B 3).totMap.f 6 (localPureSmartCycle B z hDH).val) 3 3 ⟨rfl⟩ ⟨rfl⟩)) =
      -((cechCohomComplex s (fixedFamily (basicOpenFam s t) ⊤) 3).mkH 2
        (logFixedCech s t) (logFixedCech_dV s hTop t)) := by
    refine (map_neg (augCoherentEquiv s (basicOpenFam s t) 3 ⊤) _).trans ?_
    congr 1
    change augCoherentEquiv s (basicOpenFam s t) 3 ⊤
      ((KBicomplexHom.colComplex B 3).mkH 3
        (((smartTrunc B 3).totSingle rfl (localPureSmartSlot B z) 3 3 ⟨rfl⟩).val) _) = _
    have hval : ((smartTrunc B 3).totSingle rfl (localPureSmartSlot B z) 3 3 ⟨rfl⟩).val =
        z.val :=
      congrArg Subtype.val (KBicomplex.totSingle_self (smartTrunc B 3) rfl (localPureSmartSlot B z))
    have hmk : ∀ (x y : (KBicomplexHom.colComplex B 3).obj 3)
        (hx : (KBicomplexHom.colComplex B 3).d 3 x = 0)
        (hy : (KBicomplexHom.colComplex B 3).d 3 y = 0), x = y →
        (KBicomplexHom.colComplex B 3).mkH 3 x hx = (KBicomplexHom.colComplex B 3).mkH 3 y hy :=
      fun _ _ _ _ hxy ↦ congrArg Submodule.Quotient.mk (Subtype.ext hxy)
    exact (congrArg (augCoherentEquiv s (basicOpenFam s t) 3 ⊤) (hmk _ _ _ _ hval)).trans
      (augCoherentEquiv_mkH_three s (basicOpenFam s t) 3 (logFixedCech s t) (logFixedCech_dV s hTop t))
  have hR : augCoherentEquiv s (basicOpenFam s t) 3 ⊤
      (positiveCoherentUnitCochain s (basicOpenFam s t)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop rfl t ht 3 3 ⟨rfl⟩ ⟨rfl⟩) =
      -((cechCohomComplex s (fixedFamily (basicOpenFam s t) ⊤) 3).mkH 2
        (logFixedCech s t) (logFixedCech_dV s hTop t)) := by
    change augCoherentEquiv s (basicOpenFam s t) 3 ⊤
      ((augCoherentEquiv s (basicOpenFam s t) 3 ⊤).symm
        (genFracToCoherentTwo s (basicOpenFam s t)
          (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))) hTop rfl t ht 3
          (positiveNormalRowMap t 0 (deRhamOne (K := K))))) = _
    rw [LinearEquiv.apply_symm_apply, positiveNormalRowMap_one, map_neg,
      genFracToCoherentTwo_normalWedge_principal s hTop t ht]
    rfl
  exact hL.trans hR.symm

end PrincipalLogClass

section OuterConcentrationTransfer

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
variable (V : Fin m → X.Opens) (W : Fin k → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hW : ∀ i, IsAffineOpen (W i))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) {U : X.Opens}
variable (hcovV : ⨆ i, V i = U) (hcovW : ⨆ i, W i = U)

private def augClassLocal {n : ℕ} (F : Fin n → X.Opens) (hF : ∀ i, F i ≤ ⊤)
    (p : ℕ) (x : deRhamSec s ⊤ p) : (cechCohomComplex s F p).H 0 :=
  (cechCohomComplex s F p).mkH 0 (cechAug s F ⊤ hF p x)
    (LinearMap.congr_fun (cechDiff_comp_cechAug s F ⊤ hF p) x)

omit [X.IsSeparated] in
private theorem cechH0_inj_local {n : ℕ} (F : Fin n → X.Opens) (p : ℕ)
    (x y : cechObj s F p 0) (hx : cechDiff s F p 0 x = 0)
    (hy : cechDiff s F p 0 y = 0)
    (h : (cechCohomComplex s F p).mkH 0 x hx = (cechCohomComplex s F p).mkH 0 y hy) :
    x = y := by
  obtain ⟨z, hz⟩ := ((cechCohomComplex s F p).mkH_eq_mkH_iff 0 x y hx hy).mp h
  change 0 = x - y at hz
  exact sub_eq_zero.mp hz.symm

private theorem coefficientCoverEquiv_aug_local {n l : ℕ}
    (F : Fin n → X.Opens) (G : Fin l → X.Opens)
    (hFa : ∀ i, IsAffineOpen (F i)) (hGa : ∀ i, IsAffineOpen (G i))
    (hcov : ⨆ i, F i = ⨆ j, G j) (hF : ∀ i, F i ≤ ⊤) (hG : ∀ i, G i ≤ ⊤)
    (p : ℕ) (x : deRhamSec s ⊤ p) :
    coefficientCoverEquiv s F G hFa hGa hcov p 0 (augClassLocal s F hF p x) =
      augClassLocal s G hG p x := by
  apply (commonCoverRow_isQuasiIso s F G hFa hGa hcov p 0).1
  rw [coefficientCoverEquiv_common]
  unfold KChainMap.mapH
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext a b h
  have hab : a + b = (0 : ℕ) := h.down
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst a; subst b
  funext α β
  change deRhamSecRes s _ p (deRhamSecRes s _ p x) =
    (-1 : ℤ) ^ (0 * 0) • deRhamSecRes s _ p (deRhamSecRes s _ p x)
  rw [pow_zero, one_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

include hV hW hTop hcovV hcovW in
/-- One-open outer concentration transfers between any two finite affine open
covers of the same complement `U`. -/
theorem outerConcentrated_of_cover_eq
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤)) :
    OuterConcentrated s W (fun _ : Fin 1 ↦ ⊤) := by
  intro b α p q hq
  have htop : opensInter (fun _ : Fin 1 ↦ (⊤ : X.Opens)) α = ⊤ := by
    simp only [opensInter, iInf_const]
  rw [htop]
  have hp : ∀ n : ℕ, n ≠ 3 → Subsingleton ((augFixedColumn s V p ⊤).H n) :=
    fun n hn ↦ oneOpen_columnConcentrated s V h p n hn
  let FV := fixedFamily V ⊤
  let FW := fixedFamily W ⊤
  have hFV : ∀ i, IsAffineOpen (FV i) := fun i ↦ hTop.inf (hV i)
  have hFW : ∀ i, IsAffineOpen (FW i) := fun i ↦ hTop.inf (hW i)
  have hE : ⨆ i, FW i = ⨆ j, FV j := by
    change ⨆ i, ⊤ ⊓ W i = ⨆ j, ⊤ ⊓ V j
    rw [← inf_iSup_eq, ← inf_iSup_eq, hcovW, hcovV]
  let e := coefficientCoverEquiv s FW FV hFW hFV hE p 0
  have haug : ∀ x : deRhamSec s ⊤ p,
      e (augClassLocal s FW (fun _ ↦ inf_le_left) p x) =
        augClassLocal s FV (fun _ ↦ inf_le_left) p x :=
    coefficientCoverEquiv_aug_local s FW FV hFW hFV hE (fun _ ↦ inf_le_left)
      (fun _ ↦ inf_le_left) p
  cases q with
  | zero =>
    apply (KComplex.H_subsingleton_iff _ _).mpr
    intro x hx
    change deRhamSec s ⊤ p at x
    change cechAug s FW ⊤ (fun _ ↦ inf_le_left) p x = 0 at hx
    have hclass : augClassLocal s FV (fun _ ↦ inf_le_left) p x = 0 := by
      have hz : augClassLocal s FW (fun _ ↦ inf_le_left) p x = 0 := by
        apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
        rw [hx]; exact Submodule.zero_mem _
      exact (haug x).symm.trans ((congrArg e hz).trans (map_zero e))
    have hcycle : (augFixedColumn s V p ⊤).d 0 x = 0 :=
      cechH0_inj_local s FV p _ 0 _ (map_zero _) hclass
    have hz := (KComplex.H_subsingleton_iff _ 0).mp (hp 0 (by decide)) hcycle
    obtain ⟨y, hy⟩ := hz
    have hx0 : x = 0 := hy.symm
    rw [hx0]; exact Submodule.zero_mem _
  | succ q =>
    cases q with
    | zero =>
      apply (KComplex.H_subsingleton_iff _ _).mpr
      intro y hy
      let C := cechCohomComplex s FV p
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (C.boundariesInCycles 0)
        (e ((cechCohomComplex s FW p).mkH 0 y hy))
      have hzb : z.1 ∈ (augFixedColumn s V p ⊤).boundaries 1 :=
        (KComplex.H_subsingleton_iff _ 1).mp (hp 1 (by decide)) z.2
      obtain ⟨x, hx⟩ := ((augFixedColumn s V p ⊤).mem_boundaries_succ_iff 0 _).mp hzb
      apply ((augFixedColumn s W p ⊤).mem_boundaries_succ_iff 0 y).mpr
      refine ⟨x, ?_⟩
      apply cechH0_inj_local s FW p _ y _ hy
      apply e.injective
      change deRhamSec s ⊤ p at x
      change e (augClassLocal s FW (fun _ ↦ inf_le_left) p x) = _
      rw [haug, ← hz]
      apply congrArg Submodule.Quotient.mk
      exact Subtype.ext hx
    | succ q =>
      have hpd := hp (q + 2) hq
      have hVc : Subsingleton ((cechCohomComplex s FV p).H (Int.ofNat (q + 1))) := by
        apply (KComplex.H_subsingleton_iff _ _).mpr
        intro x hx
        have hbd := (KComplex.H_subsingleton_iff _ _).mp hpd hx
        obtain ⟨y, hy⟩ := ((augFixedColumn s V p ⊤).mem_boundaries_succ_iff
          (Int.ofNat (q + 1)) x).mp hbd
        exact ((cechCohomComplex s FV p).mem_boundaries_succ_iff (q : ℤ) x).mpr ⟨y, hy⟩
      have heq := coefficientCoverEquiv s FW FV hFW hFV hE p (Int.ofNat (q + 1))
      have := hVc
      have hWc : Subsingleton ((cechCohomComplex s FW p).H (Int.ofNat (q + 1))) :=
        heq.injective.subsingleton
      apply (KComplex.H_subsingleton_iff _ _).mpr
      intro x hx
      have hbd := (KComplex.H_subsingleton_iff _ _).mp hWc hx
      obtain ⟨y, hy⟩ := ((cechCohomComplex s FW p).mem_boundaries_succ_iff
        (q : ℤ) x).mp hbd
      exact ((augFixedColumn s W p ⊤).mem_boundaries_succ_iff
        (Int.ofNat (q + 1)) x).mpr ⟨y, hy⟩

end OuterConcentrationTransfer

section SupportRowRefinement

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
variable (V : Fin m → X.Opens) (W : Fin k → X.Opens)
variable (ρ : Fin k → Fin m) (hρ : ∀ i, W i ≤ V (ρ i))
variable (hV : ∀ i, IsAffineOpen (V i)) (hW : ∀ i, IsAffineOpen (W i))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) (U : X.Opens)
variable (hVle : ∀ i, V i ≤ U) (hWle : ∀ i, W i ≤ U)
variable (hcovV : ⨆ i, V i = U) (hcovW : ⨆ i, W i = U)

omit [X.IsSeparated] in
attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem complementPullback_refinement_sq :
    (pullbackChainMap (f := U.ι) (sY := s) rfl (complementCover U W hWle hW hcovW)
        (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))).comp
        (KChainMap.id (cechDeRhamComplex s (singleOpenCover hTop))) =
      (refinementMap (U.ι ≫ s) (complementCover U V hVle hV hcovV)
        (complementCover U W hWle hW hcovW) ρ (fun i ↦ U.ι.preimage_mono (hρ i))).comp
        (pullbackChainMap (f := U.ι) (sY := s) rfl (complementCover U V hVle hV hcovV)
          (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e α
    change deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p (x p q e (fun _ ↦ 0)) =
      deRhamMap (secPullback (f := 𝟙 U.toScheme) (sY := U.ι ≫ s) (Category.id_comp _) _) p
        (deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p (x p q e (fun _ ↦ 0)))
    rw [← deRhamMap_comp_apply]
    apply congrArg (fun φ ↦ deRhamMap φ p (x p q e (fun _ ↦ 0)))
    ext a
    change (U.ι.appLE _ _ _).hom a =
      (U.ι.appLE _ _ _ ≫ Scheme.Hom.appLE (𝟙 U.toScheme) _ _ _).hom a
    rw [Scheme.Hom.appLE_comp_appLE]
    have haux : ∀ (f₁ f₂ : U.toScheme ⟶ X) (hf : f₁ = f₂)
        (h1 : (complementCover U W hWle hW hcovW).inter α ≤
          f₁ ⁻¹ᵁ (singleOpenCover hTop).inter (fun _ ↦ 0))
        (h2 : (complementCover U W hWle hW hcovW).inter α ≤
          f₂ ⁻¹ᵁ (singleOpenCover hTop).inter (fun _ ↦ 0)),
        (f₁.appLE _ _ h1).hom a = (f₂.appLE _ _ h2).hom a := by
      intro f₁ f₂ hf h1 h2; subst hf; rfl
    exact haux U.ι (𝟙 U.toScheme ≫ U.ι) (Category.id_comp U.ι).symm _ _

private def complementSupportRefinement :
    KChainMap
      (supportComplex (j := U.ι) (sX := s) rfl (singleOpenCover hTop)
        (complementCover U V hVle hV hcovV) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)))
      (supportComplex (j := U.ι) (sX := s) rfl (singleOpenCover hTop)
        (complementCover U W hWle hW hcovW) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) :=
  KComplex.fibMap
    (KChainMap.id (cechDeRhamComplex s (singleOpenCover hTop)))
    (refinementMap (U.ι ≫ s) (complementCover U V hVle hV hcovV)
      (complementCover U W hWle hW hcovW) ρ (fun i ↦ U.ι.preimage_mono (hρ i)))
    (complementPullback_refinement_sq s V W ρ hρ hV hW hTop U hVle hWle hcovV hcovW)

omit [X.IsSeparated] in
attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem secPullback_id_comp_res
    {O₀ O₁ O₂ : X.Opens} {T₁ T₂ : U.toScheme.Opens}
    (h01 : O₁ ≤ O₀) (h02 : O₂ ≤ O₀)
    (h1 : T₁ ≤ U.ι ⁻¹ᵁ O₁) (h2 : T₂ ≤ U.ι ⁻¹ᵁ O₂) (h12 : T₂ ≤ (𝟙 U.toScheme) ⁻¹ᵁ T₁) :
    (secPullback (f := 𝟙 U.toScheme) (sY := U.ι ≫ s) (Category.id_comp _) h12).comp
        ((secPullback (f := U.ι) (sY := s) rfl h1).comp (secRes s h01)) =
      (secPullback (f := U.ι) (sY := s) rfl h2).comp (secRes s h02) := by
  ext a
  change ((X.presheaf.map (homOfLE h01).op ≫ U.ι.appLE O₁ T₁ h1) ≫
    Scheme.Hom.appLE (𝟙 U.toScheme) T₁ T₂ h12).hom a =
    (X.presheaf.map (homOfLE h02).op ≫ U.ι.appLE O₂ T₂ h2).hom a
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE]
  have haux : ∀ (f₁ f₂ : U.toScheme ⟶ X) (hf : f₁ = f₂)
      (p1 : T₂ ≤ f₁ ⁻¹ᵁ O₀) (p2 : T₂ ≤ f₂ ⁻¹ᵁ O₀),
      (f₁.appLE O₀ T₂ p1).hom a = (f₂.appLE O₀ T₂ p2).hom a := by
    intro f₁ f₂ hf p1 p2; subst hf; rfl
  exact haux (𝟙 U.toScheme ≫ U.ι) U.ι (Category.id_comp U.ι) _ _

omit [X.IsSeparated] in
private theorem localAugmentedSupportComparison_refinement_six
    (x : (augFixedBicomplex s V ⊤).totObj 6) :
    (complementSupportRefinement s V W ρ hρ hV hW hTop U hVle hWle hcovV hcovW).f 6
        ((localAugmentedSupportComparison s V hV hTop U hVle hcovV).f 6 x) =
      (localAugmentedSupportComparison s W hW hTop U hWle hcovW).f 6
        ((augFamilyRefinement s V W ρ hρ ⊤).totMap.f 6 x) := by
  have hV6 := localAugmentedFiberComparison_six s V x
  have hW6 := localAugmentedFiberComparison_six s W
    ((augFamilyRefinement s V W ρ hρ ⊤).totMap.f 6 x)
  unfold localAugmentedSupportComparison
  change (complementSupportRefinement s V W ρ hρ hV hW hTop U hVle hWle hcovV hcovW).f 6
      ((complementFiberComparison s U V hVle hV hcovV (singleOpenCover hTop) (fun _ ↦ 0)
        (fun _ ↦ le_top)).f 6
        ((oneOpenLocalFamilyFiberAugmentation s V hTop).f 6
          ((localAugmentedFiberComparison s V).f 6 x))) =
    (complementFiberComparison s U W hWle hW hcovW (singleOpenCover hTop) (fun _ ↦ 0)
      (fun _ ↦ le_top)).f 6
      ((oneOpenLocalFamilyFiberAugmentation s W hTop).f 6
        ((localAugmentedFiberComparison s W).f 6
          ((augFamilyRefinement s V W ρ hρ ⊤).totMap.f 6 x)))
  rw [hV6, hW6]
  apply Prod.ext
  · rfl
  · funext p q e α
    have hpq : p + q = 5 := e.down
    change deRhamMap (secPullback (f := 𝟙 U.toScheme) (sY := U.ι ≫ s) (Category.id_comp _) _) p
        (deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p
          (deRhamSecRes s _ p (-x p (q + 1) ⟨by omega⟩ (ρ ∘ α)))) =
      deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p
        (deRhamSecRes s _ p
          (-(deRhamSecRes s _ p (x p (q + 1) ⟨by omega⟩ (ρ ∘ α)))))
    simp only [map_neg]
    congr 1
    rw [deRhamSecRes_comp_apply, ← deRhamMap_comp_apply, ← deRhamMap_comp_apply,
      ← deRhamMap_comp_apply]
    exact congrArg (fun φ ↦ deRhamMap φ p (x p (q + 1) ⟨by omega⟩ (ρ ∘ α)))
      (secPullback_id_comp_res s U _ _ _ _ _)

/-- Complement refinement intertwines `oneOpenSupportRowEquiv` on every
degree-six canonical connecting class. -/
theorem oneOpenSupportRowEquiv_refinement_connecting
    (hVconc : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
    (hWconc : OuterConcentrated s W (fun _ : Fin 1 ↦ ⊤))
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (β : H_dR (U.ι ≫ s) hU 5) :
    (cohomologyRowMap (augFamilyRefinement s V W ρ hρ ⊤) 3).totMap.mapH 6
        (oneOpenSupportRowEquiv s V hV hTop U hVle hcovV hVconc hX hU 6
          (H_dR_support_connecting (j := U.ι) (sX := s) rfl hX hU 6 β)) =
      oneOpenSupportRowEquiv s W hW hTop U hWle hcovW hWconc hX hU 6
        (H_dR_support_connecting (j := U.ι) (sX := s) rfl hX hU 6 β) := by
  let x := H_dR_support_connecting (j := U.ι) (sX := s) rfl hX hU 6 β
  let bV := (H_dR_equiv (U.ι ≫ s) hU (complementCover U V hVle hV hcovV) 5).symm β
  have hxV : x = H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU (singleOpenCover hTop)
      (complementCover U V hVle hV hcovV) (fun _ ↦ 0)
      (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) 6
      (KComplex.fibConnecting (pullbackChainMap (f := U.ι) (sY := s) rfl
        (complementCover U V hVle hV hcovV) (singleOpenCover hTop) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) 6 bV) := by
    erw [H_dR_support_connecting_equiv, LinearEquiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := (oneOpenLocalAugmentedSupportEquiv s V hV hTop U hVle hcovV hX hU 6).surjective x
  rw [oneOpenLocalAugmentedSupportEquiv_eq_mapH] at hy
  have hyb : (localAugmentedSupportComparison s V hV hTop U hVle hcovV).mapH 6 y =
      KComplex.fibConnecting (pullbackChainMap (f := U.ι) (sY := s) rfl
        (complementCover U V hVle hV hcovV) (singleOpenCover hTop) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) 6 bV :=
    (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU (singleOpenCover hTop)
      (complementCover U V hVle hV hcovV) (fun _ ↦ 0)
      (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) 6).injective (hy.trans hxV)
  have hsq : (complementSupportRefinement s V W ρ hρ hV hW hTop U hVle hWle hcovV hcovW).mapH 6
      ((localAugmentedSupportComparison s V hV hTop U hVle hcovV).mapH 6 y) =
      (localAugmentedSupportComparison s W hW hTop U hWle hcovW).mapH 6
        ((augFamilyRefinement s V W ρ hρ ⊤).totMap.mapH 6 y) := by
    induction y using Submodule.Quotient.induction_on with | H y =>
    unfold KChainMap.mapH
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact localAugmentedSupportComparison_refinement_six s V W ρ hρ hV hW hTop U
      hVle hWle hcovV hcovW y.1
  have hR : (complementSupportRefinement s V W ρ hρ hV hW hTop U hVle hWle hcovV hcovW).mapH 6
      (KComplex.fibConnecting (pullbackChainMap (f := U.ι) (sY := s) rfl
        (complementCover U V hVle hV hcovV) (singleOpenCover hTop) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) 6 bV) =
      KComplex.fibConnecting (pullbackChainMap (f := U.ι) (sY := s) rfl
        (complementCover U W hWle hW hcovW) (singleOpenCover hTop) (fun _ ↦ 0)
        (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) 6
        (coverIso (U.ι ≫ s) (complementCover U V hVle hV hcovV)
          (complementCover U W hWle hW hcovW) 5 bV) := by
    unfold complementSupportRefinement
    have hc := LinearMap.congr_fun (KComplex.fibMap_connecting
      (KChainMap.id (cechDeRhamComplex s (singleOpenCover hTop)))
      (refinementMap (U.ι ≫ s) (complementCover U V hVle hV hcovV)
        (complementCover U W hWle hW hcovW) ρ (fun i ↦ U.ι.preimage_mono (hρ i)))
      (complementPullback_refinement_sq s V W ρ hρ hV hW hTop U hVle hWle hcovV hcovW) 6) bV
    simp only [LinearMap.comp_apply] at hc
    exact hc.trans (congrArg _ (LinearMap.congr_fun
      (refinementMap_mapH_eq_coverIso (U.ι ≫ s) (complementCover U V hVle hV hcovV)
        (complementCover U W hWle hW hcovW) ρ (fun i ↦ U.ι.preimage_mono (hρ i)) 5) bV))
  have hxW : x = H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU (singleOpenCover hTop)
      (complementCover U W hWle hW hcovW) (fun _ ↦ 0)
      (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) 6
      ((localAugmentedSupportComparison s W hW hTop U hWle hcovW).mapH 6
        ((augFamilyRefinement s V W ρ hρ ⊤).totMap.mapH 6 y)) := by
    rw [← hsq, hyb, hR]
    erw [H_dR_support_connecting_equiv]
    have hev := LinearEquiv.congr_fun
      (H_dR_equiv_comp_coverIso (U.ι ≫ s) hU (complementCover U V hVle hV hcovV)
        (complementCover U W hWle hW hcovW) 5) bV
    change H_dR_equiv (U.ι ≫ s) hU (complementCover U W hWle hW hcovW) 5
        (coverIso (U.ι ≫ s) (complementCover U V hVle hV hcovV)
          (complementCover U W hWle hW hcovW) 5 bV) =
      H_dR_equiv (U.ι ≫ s) hU (complementCover U V hVle hV hcovV) 5 bV at hev
    change x = H_dR_support_connecting (j := U.ι) (sX := s) rfl hX hU 6
      (H_dR_equiv (U.ι ≫ s) hU (complementCover U W hWle hW hcovW) 5
        (coverIso (U.ι ≫ s) (complementCover U V hVle hV hcovV)
          (complementCover U W hWle hW hcovW) 5 bV))
    rw [hev, LinearEquiv.apply_symm_apply]
  change (cohomologyRowMap (augFamilyRefinement s V W ρ hρ ⊤) 3).totMap.mapH 6
      (oneOpenSupportRowEquiv s V hV hTop U hVle hcovV hVconc hX hU 6 x) =
    oneOpenSupportRowEquiv s W hW hTop U hWle hcovW hWconc hX hU 6 x
  conv_lhs => rw [← hy]
  conv_rhs => rw [hxW]
  rw [oneOpenSupportRowEquiv_explicitLocalModel, oneOpenSupportRowEquiv_explicitLocalModel]
  exact concentratedTotalEquiv_natural (augFamilyRefinement s V W ρ hρ ⊤) 3
    (oneOpen_columnConcentrated s V hVconc) (oneOpen_columnConcentrated s W hWconc) 6 y

end SupportRowRefinement

section Main

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens))

/-- On an affine scheme `X` with any finite affine open cover `V` of the
complement `U = basicOpenSup s t` of a 3-equation chart `t`, the one-open
inverse-prism support roof sends `localRegularImmersionClass` to
`positiveCoherentUnitClass` with exact sign `+1`. -/
theorem oneOpenSupportRowEquiv_localRegularImmersionClass
    (t : Fin 3 → Sec s ⊤)
    (hVle : ∀ i, V i ≤ basicOpenSup s t)
    (hcov : ⨆ i, V i = basicOpenSup s t)
    (ht : ⊤ ⊓ basicOpenSup s t = ⨆ i, basicOpenFam s t i)
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup s t).toScheme)) :
    oneOpenSupportRowEquiv s V hV hTop (basicOpenSup s t) hVle hcov h hX hOff 6
        (localRegularImmersionClass s hTop t hX hOff) =
      positiveCoherentUnitClass s V hV hTop hcov t ht := by
  let U := basicOpenSup s t
  let Vt := basicOpenFam s t
  have hVt : ∀ i, IsAffineOpen (Vt i) := fun i ↦ hTop.basicOpen (secToΓ s ⊤ (t i))
  have hVtle : ∀ i, Vt i ≤ U := fun i ↦ le_iSup Vt i
  let W : Fin (m * 3) → X.Opens := fun k ↦
    V (finProdFinEquiv.symm k).1 ⊓ Vt (finProdFinEquiv.symm k).2
  have hW : ∀ k, IsAffineOpen (W k) := fun k ↦ (hV _).inf (hVt _)
  let ρ₁ : Fin (m * 3) → Fin m := fun k ↦ (finProdFinEquiv.symm k).1
  let ρ₂ : Fin (m * 3) → Fin 3 := fun k ↦ (finProdFinEquiv.symm k).2
  have hρ₁ : ∀ k, W k ≤ V (ρ₁ k) := fun _ ↦ inf_le_left
  have hρ₂ : ∀ k, W k ≤ Vt (ρ₂ k) := fun _ ↦ inf_le_right
  have hWle : ∀ k, W k ≤ U := fun k ↦ (hρ₁ k).trans (hVle (ρ₁ k))
  have hcovW : ⨆ k, W k = U := by
    apply le_antisymm
    · exact iSup_le hWle
    · intro x hx
      have hxV : x ∈ ⨆ i, V i := hcov.symm ▸ hx
      have hxVt : x ∈ ⨆ j, Vt j := hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxV
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxVt
      refine Opens.mem_iSup.mpr ⟨finProdFinEquiv (i, j), ?_⟩
      change x ∈ V (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ⊓
        Vt (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
      rw [Equiv.symm_apply_apply]
      exact ⟨hi, hj⟩
  have hVtconc : OuterConcentrated s Vt (fun _ : Fin 1 ↦ ⊤) :=
    outerConcentrated_of_cover_eq s V Vt hV hVt hTop hcov rfl h
  have hWconc : OuterConcentrated s W (fun _ : Fin 1 ↦ ⊤) :=
    outerConcentrated_of_cover_eq s V W hV hW hTop hcov hcovW h
  have hconn : localRegularImmersionClass s hTop t hX hOff =
      H_dR_support_connecting (j := U.ι) (sX := s) rfl hX hOff 6
        (H_dR_equiv (U.ι ≫ s) hOff (basicOpenCover s hTop t) 5
          ((cechDeRhamComplex (U.ι ≫ s) (basicOpenCover s hTop t)).H_equiv rfl
            (localRegularImmersionCech s hTop t).toTotalClass)) :=
    H_dR_support_connecting_equiv (j := U.ι) (sX := s) rfl hX hOff
      (singleOpenCover hTop) (basicOpenCover s hTop t) (fun _ ↦ 0)
      (fun _ ↦ le_preimage_top U.ι _) 6 _
  apply (cohomologyRow_refinement_isQuasiIso s V W hV hW ρ₁ hρ₁ hTop hcov hcovW t ht 6).1
  rw [hconn]
  rw [oneOpenSupportRowEquiv_refinement_connecting s V W ρ₁ hρ₁ hV hW hTop U hVle hWle
    hcov hcovW h hWconc hX hOff]
  rw [← oneOpenSupportRowEquiv_refinement_connecting s Vt W ρ₂ hρ₂ hVt hW hTop U hVtle hWle
    rfl hcovW hVtconc hWconc hX hOff]
  rw [← hconn]
  rw [oneOpenSupportRowEquiv_localRegularImmersionClass_principal s hTop t ht hVtconc hX hOff]
  rw [positiveCoherentUnitClass_refinement s Vt W hVt hW ρ₂ hρ₂ hTop rfl hcovW t ht]
  rw [positiveCoherentUnitClass_refinement s V W hV hW ρ₁ hρ₁ hTop hcov hcovW t ht]
  rfl

/-- Fixed-complement form of `oneOpenSupportRowEquiv_localRegularImmersionClass`
for any open `U` with `⊤ ⊓ U = ⨆ i, basicOpenFam s t i`. -/
theorem oneOpenSupportRowEquiv_localRegularImmersionClassOn
    (U : X.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
    (t : Fin 3 → Sec s ⊤) (ht : ⊤ ⊓ U = ⨆ i, basicOpenFam s t i)
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) :
    oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU 6
        (localRegularImmersionClassOn (j := U.ι) (sX := s) rfl hTop t
          (by rw [Scheme.Opens.opensRange_ι, ← top_inf_eq U, ht]; rfl) hX hU) =
      positiveCoherentUnitClass s V hV hTop hcov t ht := by
  have hUeq : U = basicOpenSup s t := (top_inf_eq U).symm.trans ht
  subst hUeq
  exact oneOpenSupportRowEquiv_localRegularImmersionClass s V hV hTop t hVle hcov ht h hX hU

/-- On a 1-open affine chart, any intersection normal datum whose local unit
equals `positiveCoherentUnitClass` sends the canonical source unit to
`localRegularImmersionClass` with exact sign `+1`. -/
theorem oneOpen_globalGysinFromIntersectionData_eq_localRegularImmersionClass
    {Z : Scheme} [Z.IsSeparated] {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
    (t : Fin 3 → Sec s ⊤)
    (hVle : ∀ i, V i ≤ basicOpenSup s t)
    (hcov : ⨆ i, V i = basicOpenSup s t)
    (ht : ⊤ ⊓ basicOpenSup s t = ⨆ i, basicOpenFam s t i)
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup s t).toScheme))
    (D : IntersectionNormalData s V iZ (fun _ : Fin 1 ↦ ⊤))
    (haff : ∀ _ : Fin 1, IsAffineOpen (iZ ⁻¹ᵁ (⊤ : X.Opens)))
    (hsrc : ⨆ _ : Fin 1, iZ ⁻¹ᵁ (⊤ : X.Opens) = ⊤)
    (hunit : oneOpenIntersectionUnitClass (s := s) (V := V) (iZ := iZ) D =
      positiveCoherentUnitClass s V hV hTop hcov t ht) :
    globalGysinFromIntersectionData (iZ := iZ) (hZ := hZ) s (basicOpenSup s t) V hVle hV hcov
        (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ le_top)
        (by dsimp only [singleOpenCover]; exact D) h haff hsrc hX hOff 0
        (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc) =
      localRegularImmersionClass s hTop t hX hOff := by
  apply (oneOpenSupportRowEquiv s V hV hTop (basicOpenSup s t) hVle hcov h hX hOff 6).injective
  rw [oneOpen_globalGysinFromIntersectionData_unit_row, hunit,
    oneOpenSupportRowEquiv_localRegularImmersionClass s V hV hTop t hVle hcov ht h hX hOff]

/-- Fixed-complement form of
`oneOpen_globalGysinFromIntersectionData_eq_localRegularImmersionClass`
for any open `U` with `⊤ ⊓ U = ⨆ i, basicOpenFam s t i`. -/
theorem oneOpen_globalGysinFromIntersectionData_eq_localRegularImmersionClassOn
    {Z : Scheme} [Z.IsSeparated] {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
    (U : X.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
    (t : Fin 3 → Sec s ⊤) (ht : ⊤ ⊓ U = ⨆ i, basicOpenFam s t i)
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (D : IntersectionNormalData s V iZ (fun _ : Fin 1 ↦ ⊤))
    (haff : ∀ _ : Fin 1, IsAffineOpen (iZ ⁻¹ᵁ (⊤ : X.Opens)))
    (hsrc : ⨆ _ : Fin 1, iZ ⁻¹ᵁ (⊤ : X.Opens) = ⊤)
    (hunit : oneOpenIntersectionUnitClass (s := s) (V := V) (iZ := iZ) D =
      positiveCoherentUnitClass s V hV hTop hcov t ht) :
    globalGysinFromIntersectionData (iZ := iZ) (hZ := hZ) s U V hVle hV hcov
        (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ le_top)
        (by dsimp only [singleOpenCover]; exact D) h haff hsrc hX hU 0
        (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc) =
      localRegularImmersionClassOn (j := U.ι) (sX := s) rfl hTop t
        (by rw [Scheme.Opens.opensRange_ι, ← top_inf_eq U, ht]; rfl) hX hU := by
  apply (oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU 6).injective
  rw [oneOpen_globalGysinFromIntersectionData_unit_row, hunit,
    oneOpenSupportRowEquiv_localRegularImmersionClassOn s V hV hTop U hVle hcov t ht h hX hU]

end Main

end QcrGysinBTGlobalUnitLocal

/-! ## Part 7: Chart geometry, support coherence, coefficient pullback, and global unit seal -/

namespace QcrGysinBTGlobalUnitRestrict

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalNormalInst QcrGysinBTGlobalUnitFinal
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrGysinBT
open QcrGysinBTGlobalCurveGysinBridge
open QcrGysinBTCoherentRowCompat QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTCoherentDescent QcrGysinBTGlobalOuterConcentrated
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalUnitDone
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBinding
open scoped BigOperators

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KChainMap.mapH
attribute [local implicit_reducible] normalSourceCover familyBicomplex familyDH
attribute [local implicit_reducible] cechDeRhamComplex cechDeRhamBicomplex cechDeRhamDH

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsMonoid {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (formsGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

attribute [local instance 2000] formsGroup formsMonoid formsModule

@[instance_reducible] private def cohomologyGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def cohomologyMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) :=
  (cohomologyGroup C n).toAddCommMonoid

@[instance_reducible] private def cohomologyModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

@[instance_reducible] private def totalGroup {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommGroup (C.totObj n) := inferInstance

@[instance_reducible] private def totalMonoid {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommMonoid (C.totObj n) :=
  (totalGroup C n).toAddCommMonoid

@[instance_reducible] private def totalModule {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : Module K (C.totObj n) := inferInstance

attribute [local instance 2000] cohomologyGroup cohomologyMonoid cohomologyModule
  totalGroup totalMonoid totalModule

section Transport

variable {K : Type} [CommRing K]

private theorem inverseNaturality {A B C E : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup E]
    [Module K A] [Module K B] [Module K C] [Module K E]
    (e : A ≃ₗ[K] B) (f : C ≃ₗ[K] E) (u : A →ₗ[K] C) (v : B →ₗ[K] E)
    (h : ∀ x, v (e x) = f (u x)) (x : B) :
    f.symm (v x) = u (e.symm x) := by
  apply f.injective
  simpa only [LinearEquiv.apply_symm_apply] using h (e.symm x)

variable {X Y : Scheme} {f : Y ⟶ X}
variable {A B : SectionsComplex K X} {C E : SectionsComplex K Y}
variable (F : SectionsPullback (f := f) A C) (G : SectionsPullback (f := f) B E)
variable {k : ℕ} (W : Fin k → X.Opens) (T : Fin k → Y.Opens)
variable (hWT : ∀ i, T i ≤ f ⁻¹ᵁ W i)
variable (hback : ∀ b c (α : Fin (b + 1) → Fin k) (β : Fin (c + 1) → Fin k),
  opensInter T β ≤ opensInter T α → opensInter W β ≤ opensInter W α)
variable (hbij : ∀ a b (α : Fin (b + 1) → Fin k),
  Function.Bijective (F.app a (familyPullbackInter W T id hWT α)))

private def sourceSlotEquiv (a b : ℕ) (α : Fin (b + 1) → Fin k) :=
  LinearEquiv.ofBijective (F.app a (familyPullbackInter W T id hWT α)) (hbij a b α)

/-- Transport intersection data through invertible source pullbacks. -/
def transportIntersectionSectionData (D : IntersectionSectionData A B W) :
    IntersectionSectionData C E T where
  map a b α := (G.app a (familyPullbackInter W T id hWT α)).comp
    ((D.map a b α).comp (sourceSlotEquiv F W T hWT hbij a b α).symm.toLinearMap)
  diff a b α η := by
    let e := sourceSlotEquiv F W T hWT hbij a b α
    let e' := sourceSlotEquiv F W T hWT hbij (a + 1) b α
    have hi : e'.symm (C.d a (opensInter T α) η) =
        A.d a (opensInter W α) (e.symm η) :=
      inverseNaturality e e' (A.d a _) (C.d a _)
        (fun x ↦ (F.comm a (familyPullbackInter W T id hWT α) x).symm) η
    exact (G.comm a (familyPullbackInter W T id hWT α) (D.map a b α (e.symm η))).symm.trans
      ((congrArg (G.app (a + 1) (familyPullbackInter W T id hWT α))
        (D.diff a b α (e.symm η))).trans
          (congrArg (fun x ↦ G.app (a + 1) (familyPullbackInter W T id hWT α)
            (D.map (a + 1) b α x)) hi.symm))
  res a b c α β h η := by
    let e := sourceSlotEquiv F W T hWT hbij a b α
    let e' := sourceSlotEquiv F W T hWT hbij a c β
    have hi : e'.symm ((C.sections a).res h η) =
        (A.sections a).res (hback b c α β h) (e.symm η) :=
      inverseNaturality e e' ((A.sections a).res (hback b c α β h))
        ((C.sections a).res h)
        (F.natural a (hback b c α β h) h
          (familyPullbackInter W T id hWT α) (familyPullbackInter W T id hWT β)) η
    exact (congrArg (fun x ↦ G.app a (familyPullbackInter W T id hWT β)
      (D.map a c β x)) hi).trans
        ((congrArg (G.app a (familyPullbackInter W T id hWT β))
          (D.res a b c α β (hback b c α β h) (e.symm η))).trans
            (G.natural a (hback b c α β h) h (familyPullbackInter W T id hWT α)
              (familyPullbackInter W T id hWT β) (D.map a b α (e.symm η))).symm)

private theorem transportIntersectionSectionData_refinement {l : ℕ} (P : Fin l → X.Opens)
    (ρ : Fin k → Fin l) (hρ : ∀ i, W i ≤ P (ρ i))
    (D : IntersectionSectionData A B P) (D' : IntersectionSectionData A B W)
    (hD : D.Compatible D' ρ hρ) (a b : ℕ) (α : Fin (b + 1) → Fin k) η :
    (transportIntersectionSectionData F G W T hWT hback hbij D').map a b α
        (F.app a (familyPullbackInter P T ρ
          (fun i ↦ (hWT i).trans (f.preimage_mono (hρ i))) α) η) =
      G.app a (familyPullbackInter P T ρ
        (fun i ↦ (hWT i).trans (f.preimage_mono (hρ i))) α) (D.map a b (ρ ∘ α) η) := by
  let hA := refinementInter P W ρ hρ α
  let hVia := familyPullbackInter W T id hWT α
  let hDirect := familyPullbackInter P T ρ
    (fun i ↦ (hWT i).trans (f.preimage_mono (hρ i))) α
  let e := sourceSlotEquiv F W T hWT hbij a b α
  have hs : F.app a hDirect η = F.app a hVia ((A.sections a).res hA η) := by
    simpa only [(C.sections a).res_id] using
      F.natural a hA (le_refl (opensInter T α)) hDirect hVia η
  have hi : e.symm (F.app a hDirect η) = (A.sections a).res hA η := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hs
  change G.app a hVia (D'.map a b α (e.symm (F.app a hDirect η))) = _
  rw [hi, hD a b α η]
  have ht : G.app a hDirect (D.map a b (ρ ∘ α) η) =
      G.app a hVia ((B.sections a).res hA (D.map a b (ρ ∘ α) η)) := by
    simpa only [(E.sections a).res_id] using
      G.natural a hA (le_refl (opensInter T α)) hDirect hVia (D.map a b (ρ ∘ α) η)
  exact ht.symm

private theorem transportIntersectionSectionData_compatible {l : ℕ}
    (W' : Fin l → X.Opens) (T' : Fin l → Y.Opens)
    (hWT' : ∀ i, T' i ≤ f ⁻¹ᵁ W' i)
    (hback' : ∀ b c (α : Fin (b + 1) → Fin l) (β : Fin (c + 1) → Fin l),
      opensInter T' β ≤ opensInter T' α → opensInter W' β ≤ opensInter W' α)
    (hbij' : ∀ a b (α : Fin (b + 1) → Fin l),
      Function.Bijective (F.app a (familyPullbackInter W' T' id hWT' α)))
    (D : IntersectionSectionData A B W) (D' : IntersectionSectionData A B W')
    (ρ : Fin l → Fin k) (hρ : ∀ i, W' i ≤ W (ρ i))
    (hρ' : ∀ i, T' i ≤ T (ρ i)) (hc : D.Compatible D' ρ hρ) :
    (transportIntersectionSectionData F G W T hWT hback hbij D).Compatible
      (transportIntersectionSectionData F G W' T' hWT' hback' hbij' D') ρ hρ' := by
  intro a b α η
  let hA := refinementInter W W' ρ hρ α
  let hC := refinementInter T T' ρ hρ' α
  let h := familyPullbackInter W T id hWT (ρ ∘ α)
  let h' := familyPullbackInter W' T' id hWT' α
  let e := sourceSlotEquiv F W T hWT hbij a b (ρ ∘ α)
  let e' := sourceSlotEquiv F W' T' hWT' hbij' a b α
  have hi : e'.symm ((C.sections a).res hC η) = (A.sections a).res hA (e.symm η) :=
    inverseNaturality e e' ((A.sections a).res hA) ((C.sections a).res hC)
      (F.natural a hA hC h h') η
  change G.app a h' (D'.map a b α (e'.symm ((C.sections a).res hC η))) = _
  rw [hi, hc a b α (e.symm η)]
  exact (G.natural a hA hC h h' (D.map a b (ρ ∘ α) (e.symm η))).symm

end Transport

section OpenGeometry

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (N : X.Opens)

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem openForms_bijective {A : X.Opens} (hA : A ≤ N)
    {T : N.toScheme.Opens} (hT : T = N.ι ⁻¹ᵁ A) (h : T ≤ N.ι ⁻¹ᵁ A) (a : ℕ) :
    Function.Bijective (deRhamMap (secPullback (sY := s) rfl h) a) := by
  subst T
  exact (formsEquiv (AlgEquiv.ofBijective (secPullback (sY := s) rfl h)
    (by
      change Function.Bijective (N.ι.appLE A (N.ι ⁻¹ᵁ A) h).hom
      exact KunnethPullbackAux.bijective_appLE_of_eq N.ι
        (by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr hA]) _)) a).bijective

private theorem openForms_bijective_over {A : X.Opens} (hA : A ≤ N)
    {t : N.toScheme ⟶ Spec (CommRingCat.of K)} (ht : N.ι ≫ s = t)
    {T : N.toScheme.Opens} (hT : T = N.ι ⁻¹ᵁ A) (h : T ≤ N.ι ⁻¹ᵁ A) (a : ℕ) :
    Function.Bijective (deRhamMap (secPullback ht h) a) := by
  subst t
  exact openForms_bijective s N hA hT h a

end OpenGeometry

section ChartGeometry

variable (k : Fin curveCover.m)

abbrev chartOpen := curveCover.open_ k
abbrev chartBase := (chartOpen k).ι ≫ sAmbientXL
abbrev chartSource := (iC ⁻¹ᵁ chartOpen k).toScheme
abbrev chartImmersion : chartSource k ⟶ (chartOpen k).toScheme :=
  iC.resLE (chartOpen k) (iC ⁻¹ᵁ chartOpen k) le_rfl

private theorem chart_square :
    (iC ⁻¹ᵁ chartOpen k).ι ≫ iC = chartImmersion k ≫ (chartOpen k).ι :=
  (Scheme.Hom.resLE_comp_ι iC (le_refl _)).symm

private theorem chartSource_over :
    (iC ⁻¹ᵁ chartOpen k).ι ≫ (iC ≫ sAmbientXL) = chartImmersion k ≫ chartBase k := by
  rw [← Category.assoc, chart_square, Category.assoc]

abbrev chartComplement := (chartOpen k).ι ⁻¹ᵁ U_C
abbrev chartFamily (i : Fin CW.m) := (chartOpen k).ι ⁻¹ᵁ CW.toAmbient i

private theorem chartFamily_le (i : Fin CW.m) : chartFamily k i ≤ chartComplement k :=
  (chartOpen k).ι.preimage_mono (CW.toAmbient_le i)

private theorem chartFamily_covers : ⨆ i, chartFamily k i = chartComplement k := by
  rw [← Scheme.Hom.preimage_iSup, CW.toAmbient_iSup]

private theorem chartFamily_affine (i : Fin CW.m) : IsAffineOpen (chartFamily k i) := by
  have h := ((curveCover.isAffine k).inf (CW.toAmbient_isAffine i)).preimage_of_isOpenImmersion
    (chartOpen k).ι (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_left)
  simpa only [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq] using h

private def chartCover : FinAffineCover (chartOpen k).toScheme := by
  exact
    { m := curveCover.m
      open_ := fun i ↦ (chartOpen k).ι ⁻¹ᵁ curveCover.open_ i
      isAffine := fun i ↦ by
        have h := ((curveCover.isAffine k).inf (curveCover.isAffine i)).preimage_of_isOpenImmersion
          (chartOpen k).ι (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_left)
        simpa only [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq] using h
      covers := by rw [← Scheme.Hom.preimage_iSup, curveCover.covers, Scheme.Hom.preimage_top] }

private def chartSourcePullback := sourceSectionsPullback (chart_square k) (chartSource_over k)

private def chartTargetPullback := normalTargetPullback (f := (chartOpen k).ι)
  (sX := sAmbientXL) rfl CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl)

variable (c : CurveDifferentialChart (chartOpen k))
variable {l : ℕ} (A : Fin l → ambientXL.Opens)
variable (hA : ∀ i, A i ≤ chartOpen k)
variable (hAff : ∀ b (α : Fin (b + 1) → Fin l), IsAffineOpen (opensInter A α))

include c hA in
private theorem chartAmbientRegular (b : ℕ) (α : Fin (b + 1) → Fin l) :
    QcrGysinBTCurveCoverMV.RegularData (opensInter A α) (hAff b α) := by
  let d := curveChart_restrict c (hAff b α) ((opensInter_le A α 0).trans (hA (α 0)))
  exact Or.inr ⟨d.generators, curveChart_generators_regular d, d.ideal_eq,
    curveComplement_eq_basicOpenSup_of_span _ d.isAffine d.generators d.ideal_eq,
    d.coordinates⟩

private def chartAmbientData : IntersectionNormalData sAmbientXL CW.toAmbient iC A :=
  regularIntersectionNormalData ambientMatrixInvariant A hAff (chartAmbientRegular k c A hA hAff)

include hA in
private theorem chartInter_reflect (b d : ℕ) (α : Fin (b + 1) → Fin l)
    (β : Fin (d + 1) → Fin l)
    (h : opensInter (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) β ≤
      opensInter (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) α) :
    opensInter A β ≤ opensInter A α := by
  rw [preimageInter, preimageInter] at h
  intro x hx
  exact @h ⟨x, (hA (β 0)) ((mem_opensInter A β x).mp hx 0)⟩ hx

private theorem chartSourceInter_eq (b : ℕ) (α : Fin (b + 1) → Fin l) :
    chartImmersion k ⁻¹ᵁ opensInter (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) α =
      (iC ⁻¹ᵁ chartOpen k).ι ⁻¹ᵁ (iC ⁻¹ᵁ opensInter A α) := by
  rw [preimageInter, ← Scheme.Hom.comp_preimage, ← chart_square, Scheme.Hom.comp_preimage]

include hA in
private theorem chartSource_bijective (a b : ℕ) (α : Fin (b + 1) → Fin l) :
    Function.Bijective ((chartSourcePullback k).app a
      (familyPullbackInter A (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) id (fun _ ↦ le_rfl) α)) := by
  exact openForms_bijective_over (iC ≫ sAmbientXL) (iC ⁻¹ᵁ chartOpen k)
    (iC.preimage_mono ((opensInter_le A α 0).trans (hA (α 0)))) (chartSource_over k)
    (chartSourceInter_eq k A b α) _ a

/-- Normal data on a restricted family, obtained by transporting actual normal coefficients. -/
def chartRestrictedData :
    IntersectionNormalData (chartBase k) (chartFamily k) (chartImmersion k)
      (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) :=
  transportIntersectionSectionData (chartSourcePullback k) (chartTargetPullback k) A
    (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) (fun _ ↦ le_rfl)
    (chartInter_reflect k A hA) (chartSource_bijective k A hA)
    (chartAmbientData k c A hA hAff)

/-- The transported coefficients intertwine the original intersection coefficients. -/
theorem chartRestrictedData_pullback
    (ρ : Fin l → Fin curveCover.m) (hρ : ∀ i, A i ≤ curveCover.open_ (ρ i))
    (a b : ℕ) (α : Fin (b + 1) → Fin l)
    (η : deRhamSec (iC ≫ sAmbientXL) (iC ⁻¹ᵁ opensInter curveCover.open_ (ρ ∘ α)) a) :
    (chartRestrictedData k c A hA hAff).map a b α
      ((chartSourcePullback k).app a
        (familyPullbackInter curveCover.open_ (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) ρ
          (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i)) α) η) =
    (chartTargetPullback k).app a
      (familyPullbackInter curveCover.open_ (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) ρ
        (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i)) α)
      (curveNormalData.map a b (ρ ∘ α) η) := by
  exact transportIntersectionSectionData_refinement (chartSourcePullback k) (chartTargetPullback k)
    A (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) (fun _ ↦ le_rfl)
    (chartInter_reflect k A hA) (chartSource_bijective k A hA)
    curveCover.open_ ρ hρ curveNormalData (chartAmbientData k c A hA hAff)
    (regularIntersectionNormalData_compatible ambientMatrixInvariant curveCover.open_ A
      (fun _ α ↦ curveCover.inter_isAffine α) hAff
      (fun _ α ↦ curveCover_inter_regular_data α) (chartAmbientRegular k c A hA hAff) ρ hρ)
    a b α η

private def chartAmbientFamily (i : Fin curveCover.m) := chartOpen k ⊓ curveCover.open_ i

private theorem chartAmbientInter (b : ℕ) (α : Fin (b + 1) → Fin curveCover.m) :
    opensInter (chartAmbientFamily k) α = chartOpen k ⊓ opensInter curveCover.open_ α := by
  apply Opens.ext
  ext x
  exact ⟨fun hx ↦ ⟨((mem_opensInter _ _ _).mp hx 0).1,
      (mem_opensInter _ _ _).mpr fun i ↦ ((mem_opensInter _ _ _).mp hx i).2⟩,
    fun hx ↦ (mem_opensInter _ _ _).mpr fun i ↦ ⟨hx.1, (mem_opensInter _ _ _).mp hx.2 i⟩⟩

private theorem chartAmbientInter_affine (b : ℕ) (α : Fin (b + 1) → Fin curveCover.m) :
    IsAffineOpen (opensInter (chartAmbientFamily k) α) := by
  rw [chartAmbientInter]
  exact (curveCover.isAffine k).inf (curveCover.inter_isAffine α)

private theorem chartCover_family :
    (fun i ↦ (chartOpen k).ι ⁻¹ᵁ chartAmbientFamily k i) = (chartCover k).open_ := by
  funext i
  change (chartOpen k).ι ⁻¹ᵁ (chartOpen k ⊓ curveCover.open_ i) =
    (chartOpen k).ι ⁻¹ᵁ curveCover.open_ i
  rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]

/-- The curve normal record on the inverse-image incidence cover of a regular chart. -/
def chartCoverNormalData :
    IntersectionNormalData (chartBase k) (chartFamily k) (chartImmersion k) (chartCover k).open_ :=
  chartCover_family k ▸ chartRestrictedData k c (chartAmbientFamily k)
    (fun _ ↦ inf_le_left) (chartAmbientInter_affine k)

private theorem chartRestrictedData_pullback_family
    (T : Fin l → (chartOpen k).toScheme.Opens)
    (he : (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) = T)
    (ρ : Fin l → Fin curveCover.m) (hρ : ∀ i, A i ≤ curveCover.open_ (ρ i))
    (a b : ℕ) (α : Fin (b + 1) → Fin l)
    (η : deRhamSec (iC ≫ sAmbientXL) (iC ⁻¹ᵁ opensInter curveCover.open_ (ρ ∘ α)) a) :
    (he ▸ chartRestrictedData k c A hA hAff).map a b α
      ((chartSourcePullback k).app a
        (familyPullbackInter curveCover.open_ T ρ
          (fun i ↦ (congrFun he i).symm.le.trans ((chartOpen k).ι.preimage_mono (hρ i))) α) η) =
    (chartTargetPullback k).app a
      (familyPullbackInter curveCover.open_ T ρ
        (fun i ↦ (congrFun he i).symm.le.trans ((chartOpen k).ι.preimage_mono (hρ i))) α)
      (curveNormalData.map a b (ρ ∘ α) η) := by
  subst T
  exact chartRestrictedData_pullback k c A hA hAff ρ hρ a b α η

attribute [local irreducible] KBicomplexHom.totMap cechObj cechObj.addCommGroup cechObj.module
  deRhamDiff cohomologyRow cohomologyRowMap augFixedBicomplex augFixedPullback
  curveNormalData chartRestrictedData in
/-- Geometric compatibility on every pulled incidence-cover intersection. -/
theorem chartCoverNormalData_pullback :
    IntersectionPullbackCompatible (f := (chartOpen k).ι) rfl
      CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl) curveCover (chartCover k)
      id (fun _ ↦ le_rfl) (chart_square k) (chartSource_over k)
      curveNormalData (chartCoverNormalData k c) := by
  intro a b α η
  exact (chartRestrictedData_pullback_family k c (chartAmbientFamily k)
    (fun _ ↦ inf_le_left) (chartAmbientInter_affine k) (chartCover k).open_
    (chartCover_family k) id (fun _ ↦ inf_le_right) a b α η).symm

end ChartGeometry

section SupportCoherence

variable {K : Type} [CommRing K]

private theorem fibMap_square {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : KComplex K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂} {φ₃ : KChainMap A₃ B₃} {φ₄ : KChainMap A₄ B₄}
    (f₁ : KChainMap A₁ A₂) (g₁ : KChainMap B₁ B₂) (h₁ : φ₂.comp f₁ = g₁.comp φ₁)
    (f₂ : KChainMap A₂ A₄) (g₂ : KChainMap B₂ B₄) (h₂ : φ₄.comp f₂ = g₂.comp φ₂)
    (f₃ : KChainMap A₁ A₃) (g₃ : KChainMap B₁ B₃) (h₃ : φ₃.comp f₃ = g₃.comp φ₁)
    (f₄ : KChainMap A₃ A₄) (g₄ : KChainMap B₃ B₄) (h₄ : φ₄.comp f₄ = g₄.comp φ₃)
    (hf : f₂.comp f₁ = f₄.comp f₃) (hg : g₂.comp g₁ = g₄.comp g₃) :
    (KComplex.fibMap f₂ g₂ h₂).comp (KComplex.fibMap f₁ g₁ h₁) =
      (KComplex.fibMap f₄ g₄ h₄).comp (KComplex.fibMap f₃ g₃ h₃) :=
  KChainMap.ext fun n ↦ LinearMap.ext fun x ↦ Prod.ext
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f n) hf) x.1)
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (n - 1)) hg) x.2)

private theorem fibMap_triangle {A₁ A₂ A₃ B₁ B₂ B₃ : KComplex K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂} {φ₃ : KChainMap A₃ B₃}
    (f₁ : KChainMap A₁ A₂) (g₁ : KChainMap B₁ B₂) (h₁ : φ₂.comp f₁ = g₁.comp φ₁)
    (f₂ : KChainMap A₂ A₃) (g₂ : KChainMap B₂ B₃) (h₂ : φ₃.comp f₂ = g₂.comp φ₂)
    (f₃ : KChainMap A₁ A₃) (g₃ : KChainMap B₁ B₃) (h₃ : φ₃.comp f₃ = g₃.comp φ₁)
    (hf : f₂.comp f₁ = f₃) (hg : g₂.comp g₁ = g₃) :
    (KComplex.fibMap f₂ g₂ h₂).comp (KComplex.fibMap f₁ g₁ h₁) =
      KComplex.fibMap f₃ g₃ h₃ :=
  KChainMap.ext fun n ↦ LinearMap.ext fun x ↦ Prod.ext
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f n) hf) x.1)
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (n - 1)) hg) x.2)

private theorem fibMap_congr {A₁ A₂ B₁ B₂ : KComplex K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    {f₁ f₂ : KChainMap A₁ A₂} {g₁ g₂ : KChainMap B₁ B₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : φ₂.comp f₁ = g₁.comp φ₁) (h₂ : φ₂.comp f₂ = g₂.comp φ₁) :
    KComplex.fibMap f₁ g₁ h₁ = KComplex.fibMap f₂ g₂ h₂ := by
  subst hf
  subst hg
  rfl

private theorem mapH_square {A B C D : KComplex K}
    (f : KChainMap A B) (g : KChainMap B D)
    (h : KChainMap A C) (j : KChainMap C D)
    (hsq : g.comp f = j.comp h) (n : ℤ) (x : A.H n) :
    g.mapH n (f.mapH n x) = j.mapH n (h.mapH n x) :=
  (LinearMap.congr_fun (KChainMap.mapH_comp g f n) x).symm.trans
    ((congrArg (fun φ ↦ φ.mapH n x) hsq).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp j h n) x))

private theorem mapH_triangle {A B C : KComplex K}
    (f : KChainMap A B) (g : KChainMap B C) (h : KChainMap A C)
    (hsq : g.comp f = h) (n : ℤ) (x : A.H n) :
    g.mapH n (f.mapH n x) = h.mapH n x :=
  (LinearMap.congr_fun (KChainMap.mapH_comp g f n) x).symm.trans
    (congrArg (fun φ ↦ φ.mapH n x) hsq)

private theorem pullbackChainMap_congr {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f₁ f₂ : Y ⟶ X} (hf : f₁ = f₂)
    (hf₁ : f₁ ≫ sX = sY) (hf₂ : f₂ ≫ sX = sY)
    (CY : FinAffineCover Y) (CX : FinAffineCover X)
    {ρ₁ ρ₂ : Fin CY.m → Fin CX.m} (hρ : ρ₁ = ρ₂)
    (h₁ : ∀ i, CY.open_ i ≤ f₁ ⁻¹ᵁ CX.open_ (ρ₁ i))
    (h₂ : ∀ i, CY.open_ i ≤ f₂ ⁻¹ᵁ CX.open_ (ρ₂ i)) :
    pullbackChainMap hf₁ CY CX ρ₁ h₁ = pullbackChainMap hf₂ CY CX ρ₂ h₂ := by
  subst hf
  subst hρ
  rfl

private theorem refinementMap_comp_eq {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
    (C₁ C₂ C₃ : FinAffineCover X)
    (α : Fin C₂.m → Fin C₁.m) (hα : ∀ i, C₂.open_ i ≤ C₁.open_ (α i))
    (β : Fin C₃.m → Fin C₂.m) (hβ : ∀ i, C₃.open_ i ≤ C₂.open_ (β i))
    (γ : Fin C₃.m → Fin C₁.m) (hγ : ∀ i, C₃.open_ i ≤ C₁.open_ (γ i))
    (hidx : α ∘ β = γ) :
    (refinementMap s C₂ C₃ β hβ).comp (refinementMap s C₁ C₂ α hα) =
      refinementMap s C₁ C₃ γ hγ := by
  refine (pullbackChainMap_comp (Category.id_comp s) (Category.id_comp s)
    C₃ C₂ C₁ β hβ α hα).trans ?_
  exact pullbackChainMap_congr (Category.id_comp (𝟙 X))
    _ (Category.id_comp s) C₃ C₁ hidx _ hγ

private theorem interCover_pair_le {X : Scheme} [X.IsSeparated] (C₁ C₂ C₀ : FinAffineCover X)
    (α : Fin C₂.m → Fin C₁.m) (hα : ∀ i, C₂.open_ i ≤ C₁.open_ (α i))
    (r : Fin (C₂.interCover C₀).m) :
    (C₂.interCover C₀).open_ r ≤
      (C₁.interCover C₀).open_
        (finProdFinEquiv (α (finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2)) := by
  dsimp only [FinAffineCover.interCover]
  rw [Equiv.symm_apply_apply]
  exact inf_le_inf_right _ (hα _)

private theorem interCover_pair_index_eq {X U : Scheme}
    (CX₁ CX₂ CX₀ : FinAffineCover X) (CU₁ CU₂ CU₀ : FinAffineCover U)
    (ρ₁ : Fin CU₁.m → Fin CX₁.m) (ρ₂ : Fin CU₂.m → Fin CX₂.m) (ρ₀ : Fin CU₀.m → Fin CX₀.m)
    (αX : Fin CX₂.m → Fin CX₁.m) (αU : Fin CU₂.m → Fin CU₁.m)
    (hidx : ρ₁ ∘ αU = αX ∘ ρ₂) :
    (fun r ↦ finProdFinEquiv (αX (finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2)) ∘
      (fun k ↦ finProdFinEquiv (ρ₂ (finProdFinEquiv.symm k).1, ρ₀ (finProdFinEquiv.symm k).2)) =
    (fun k ↦ finProdFinEquiv (ρ₁ (finProdFinEquiv.symm k).1, ρ₀ (finProdFinEquiv.symm k).2)) ∘
      (fun r ↦ finProdFinEquiv (αU (finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2)) := by
  funext r
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  exact Prod.ext (congrFun hidx (finProdFinEquiv.symm r).1).symm rfl

attribute [local irreducible] cechDeRhamComplex pullbackChainMap in
attribute [local semireducible] H_dR_support H_dR_support_equiv supportCoverIso in
/-- Canonical support-cover equivalence is strictly invariant under compatible
refinements of the ambient and complement covers. -/
theorem H_dR_support_equiv_refinement {X U : Scheme} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CX₁ CX₂ : FinAffineCover X) (CU₁ CU₂ : FinAffineCover U)
    (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j ⁻¹ᵁ CX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j ⁻¹ᵁ CX₂.open_ (ρ₂ i))
    (αX : Fin CX₂.m → Fin CX₁.m) (hαX : ∀ i, CX₂.open_ i ≤ CX₁.open_ (αX i))
    (αU : Fin CU₂.m → Fin CU₁.m) (hαU : ∀ i, CU₂.open_ i ≤ CU₁.open_ (αU i))
    (hidx : ρ₁ ∘ αU = αX ∘ ρ₂)
    (hsq : (pullbackChainMap hj CU₂ CX₂ ρ₂ hρ₂).comp (refinementMap sX CX₁ CX₂ αX hαX) =
      (refinementMap sU CU₁ CU₂ αU hαU).comp (pullbackChainMap hj CU₁ CX₁ ρ₁ hρ₁))
    (n : ℤ) (x : (supportComplex hj CX₁ CU₁ ρ₁ hρ₁).H n) :
    H_dR_support_equiv hj hX hU CX₂ CU₂ ρ₂ hρ₂ n
        ((KComplex.fibMap (refinementMap sX CX₁ CX₂ αX hαX)
          (refinementMap sU CU₁ CU₂ αU hαU) hsq).mapH n x) =
      H_dR_support_equiv hj hX hU CX₁ CU₁ ρ₁ hρ₁ n x := by
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  let CovU₀ := hex.choose
  let ρ₀ := hex.choose_spec.choose
  let hρ₀ := hex.choose_spec.choose_spec
  let CX₁₀ := CX₁.interCover CovX₀
  let CX₂₀ := CX₂.interCover CovX₀
  let CU₁₀ := CU₁.interCover CovU₀
  let CU₂₀ := CU₂.interCover CovU₀
  let ρ₁₀ : Fin CU₁₀.m → Fin CX₁₀.m := fun k ↦
    finProdFinEquiv (ρ₁ (finProdFinEquiv.symm k).1, ρ₀ (finProdFinEquiv.symm k).2)
  let hρ₁₀ : ∀ k, CU₁₀.open_ k ≤ j ⁻¹ᵁ CX₁₀.open_ (ρ₁₀ k) := fun k ↦ by
    dsimp only [CU₁₀, CX₁₀, ρ₁₀, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    intro y hy
    exact ⟨hρ₁ _ hy.1, hρ₀ _ hy.2⟩
  let ρ₂₀ : Fin CU₂₀.m → Fin CX₂₀.m := fun k ↦
    finProdFinEquiv (ρ₂ (finProdFinEquiv.symm k).1, ρ₀ (finProdFinEquiv.symm k).2)
  let hρ₂₀ : ∀ k, CU₂₀.open_ k ≤ j ⁻¹ᵁ CX₂₀.open_ (ρ₂₀ k) := fun k ↦ by
    dsimp only [CU₂₀, CX₂₀, ρ₂₀, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    intro y hy
    exact ⟨hρ₂ _ hy.1, hρ₀ _ hy.2⟩
  let mX : Fin CX₂₀.m → Fin CX₁₀.m := fun r ↦
    finProdFinEquiv (αX (finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2)
  let hmX : ∀ r, CX₂₀.open_ r ≤ CX₁₀.open_ (mX r) := interCover_pair_le CX₁ CX₂ CovX₀ αX hαX
  let mU : Fin CU₂₀.m → Fin CU₁₀.m := fun r ↦
    finProdFinEquiv (αU (finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2)
  let hmU : ∀ r, CU₂₀.open_ r ≤ CU₁₀.open_ (mU r) := interCover_pair_le CU₁ CU₂ CovU₀ αU hαU
  have hsqm : (pullbackChainMap hj CU₂₀ CX₂₀ ρ₂₀ hρ₂₀).comp (refinementMap sX CX₁₀ CX₂₀ mX hmX) =
      (refinementMap sU CU₁₀ CU₂₀ mU hmU).comp (pullbackChainMap hj CU₁₀ CX₁₀ ρ₁₀ hρ₁₀) :=
    pullbackChainMap_square (Category.id_comp sX) hj hj (Category.id_comp sU)
      (by simp) CX₁₀ CX₂₀ CU₁₀ CU₂₀ mX hmX ρ₁₀ hρ₁₀ ρ₂₀ hρ₂₀ mU hmU
      (interCover_pair_index_eq CX₁ CX₂ CovX₀ CU₁ CU₂ CovU₀ ρ₁ ρ₂ ρ₀ αX αU hidx)
  let m := KComplex.fibMap (refinementMap sX CX₁₀ CX₂₀ mX hmX)
    (refinementMap sU CU₁₀ CU₂₀ mU hmU) hsqm
  have hsq₁L : (pullbackChainMap hj CU₁₀ CX₁₀ ρ₁₀ hρ₁₀).comp
        (refinementMap sX CX₁ CX₁₀ (CX₁.interCoverLeft CovX₀) (CX₁.interCoverLeft_le CovX₀)) =
      (refinementMap sU CU₁ CU₁₀ (CU₁.interCoverLeft CovU₀) (CU₁.interCoverLeft_le CovU₀)).comp
        (pullbackChainMap hj CU₁ CX₁ ρ₁ hρ₁) :=
    pullbackChainMap_square (Category.id_comp sX) hj hj (Category.id_comp sU) (by simp)
      CX₁ CX₁₀ CU₁ CU₁₀ (CX₁.interCoverLeft CovX₀) (CX₁.interCoverLeft_le CovX₀)
      ρ₁ hρ₁ ρ₁₀ hρ₁₀ (CU₁.interCoverLeft CovU₀) (CU₁.interCoverLeft_le CovU₀)
      (funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
  have hsq₁R : (pullbackChainMap hj CU₁₀ CX₁₀ ρ₁₀ hρ₁₀).comp
        (refinementMap sX CovX₀ CX₁₀ (CX₁.interCoverRight CovX₀) (CX₁.interCoverRight_le CovX₀)) =
      (refinementMap sU CovU₀ CU₁₀ (CU₁.interCoverRight CovU₀) (CU₁.interCoverRight_le CovU₀)).comp
        (pullbackChainMap hj CovU₀ CovX₀ ρ₀ hρ₀) :=
    pullbackChainMap_square (Category.id_comp sX) hj hj (Category.id_comp sU) (by simp)
      CovX₀ CX₁₀ CovU₀ CU₁₀ (CX₁.interCoverRight CovX₀) (CX₁.interCoverRight_le CovX₀)
      ρ₀ hρ₀ ρ₁₀ hρ₁₀ (CU₁.interCoverRight CovU₀) (CU₁.interCoverRight_le CovU₀)
      (funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  have hsq₂L : (pullbackChainMap hj CU₂₀ CX₂₀ ρ₂₀ hρ₂₀).comp
        (refinementMap sX CX₂ CX₂₀ (CX₂.interCoverLeft CovX₀) (CX₂.interCoverLeft_le CovX₀)) =
      (refinementMap sU CU₂ CU₂₀ (CU₂.interCoverLeft CovU₀) (CU₂.interCoverLeft_le CovU₀)).comp
        (pullbackChainMap hj CU₂ CX₂ ρ₂ hρ₂) :=
    pullbackChainMap_square (Category.id_comp sX) hj hj (Category.id_comp sU) (by simp)
      CX₂ CX₂₀ CU₂ CU₂₀ (CX₂.interCoverLeft CovX₀) (CX₂.interCoverLeft_le CovX₀)
      ρ₂ hρ₂ ρ₂₀ hρ₂₀ (CU₂.interCoverLeft CovU₀) (CU₂.interCoverLeft_le CovU₀)
      (funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
  have hsq₂R : (pullbackChainMap hj CU₂₀ CX₂₀ ρ₂₀ hρ₂₀).comp
        (refinementMap sX CovX₀ CX₂₀ (CX₂.interCoverRight CovX₀) (CX₂.interCoverRight_le CovX₀)) =
      (refinementMap sU CovU₀ CU₂₀ (CU₂.interCoverRight CovU₀) (CU₂.interCoverRight_le CovU₀)).comp
        (pullbackChainMap hj CovU₀ CovX₀ ρ₀ hρ₀) :=
    pullbackChainMap_square (Category.id_comp sX) hj hj (Category.id_comp sU) (by simp)
      CovX₀ CX₂₀ CovU₀ CU₂₀ (CX₂.interCoverRight CovX₀) (CX₂.interCoverRight_le CovX₀)
      ρ₀ hρ₀ ρ₂₀ hρ₂₀ (CU₂.interCoverRight CovU₀) (CU₂.interCoverRight_le CovU₀)
      (funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  let q₁L := KComplex.fibMap_isQuasiIso
    (refinementMap sX CX₁ CX₁₀ (CX₁.interCoverLeft CovX₀) (CX₁.interCoverLeft_le CovX₀))
    (refinementMap sU CU₁ CU₁₀ (CU₁.interCoverLeft CovU₀) (CU₁.interCoverLeft_le CovU₀))
    hsq₁L (refinementMap_isQuasiIso sX CX₁ CX₁₀ _ _) (refinementMap_isQuasiIso sU CU₁ CU₁₀ _ _)
  let q₁R := KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₀ CX₁₀ (CX₁.interCoverRight CovX₀) (CX₁.interCoverRight_le CovX₀))
    (refinementMap sU CovU₀ CU₁₀ (CU₁.interCoverRight CovU₀) (CU₁.interCoverRight_le CovU₀))
    hsq₁R (refinementMap_isQuasiIso sX CovX₀ CX₁₀ _ _) (refinementMap_isQuasiIso sU CovU₀ CU₁₀ _ _)
  let q₂L := KComplex.fibMap_isQuasiIso
    (refinementMap sX CX₂ CX₂₀ (CX₂.interCoverLeft CovX₀) (CX₂.interCoverLeft_le CovX₀))
    (refinementMap sU CU₂ CU₂₀ (CU₂.interCoverLeft CovU₀) (CU₂.interCoverLeft_le CovU₀))
    hsq₂L (refinementMap_isQuasiIso sX CX₂ CX₂₀ _ _) (refinementMap_isQuasiIso sU CU₂ CU₂₀ _ _)
  let q₂R := KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₀ CX₂₀ (CX₂.interCoverRight CovX₀) (CX₂.interCoverRight_le CovX₀))
    (refinementMap sU CovU₀ CU₂₀ (CU₂.interCoverRight CovU₀) (CU₂.interCoverRight_le CovU₀))
    hsq₂R (refinementMap_isQuasiIso sX CovX₀ CX₂₀ _ _) (refinementMap_isQuasiIso sU CovU₀ CU₂₀ _ _)
  have hL : m.comp (KComplex.fibMap
        (refinementMap sX CX₁ CX₁₀ (CX₁.interCoverLeft CovX₀) (CX₁.interCoverLeft_le CovX₀))
        (refinementMap sU CU₁ CU₁₀ (CU₁.interCoverLeft CovU₀) (CU₁.interCoverLeft_le CovU₀)) hsq₁L) =
      (KComplex.fibMap
        (refinementMap sX CX₂ CX₂₀ (CX₂.interCoverLeft CovX₀) (CX₂.interCoverLeft_le CovX₀))
        (refinementMap sU CU₂ CU₂₀ (CU₂.interCoverLeft CovU₀) (CU₂.interCoverLeft_le CovU₀)) hsq₂L).comp
        (KComplex.fibMap (refinementMap sX CX₁ CX₂ αX hαX)
          (refinementMap sU CU₁ CU₂ αU hαU) hsq) := by
    refine fibMap_square _ _ hsq₁L _ _ hsqm _ _ hsq _ _ hsq₂L ?_ ?_
    · refine (refinementMap_comp_eq sX CX₁ CX₁₀ CX₂₀ _ _ mX hmX
        (αX ∘ CX₂.interCoverLeft CovX₀) (fun r ↦ (CX₂.interCoverLeft_le CovX₀ r).trans (hαX _)) ?_).trans
        (refinementMap_comp_eq sX CX₁ CX₂ CX₂₀ αX hαX _ _ _ _ rfl).symm
      exact funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _)
    · refine (refinementMap_comp_eq sU CU₁ CU₁₀ CU₂₀ _ _ mU hmU
        (αU ∘ CU₂.interCoverLeft CovU₀) (fun r ↦ (CU₂.interCoverLeft_le CovU₀ r).trans (hαU _)) ?_).trans
        (refinementMap_comp_eq sU CU₁ CU₂ CU₂₀ αU hαU _ _ _ _ rfl).symm
      exact funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _)
  have hR : m.comp (KComplex.fibMap
        (refinementMap sX CovX₀ CX₁₀ (CX₁.interCoverRight CovX₀) (CX₁.interCoverRight_le CovX₀))
        (refinementMap sU CovU₀ CU₁₀ (CU₁.interCoverRight CovU₀) (CU₁.interCoverRight_le CovU₀)) hsq₁R) =
      KComplex.fibMap
        (refinementMap sX CovX₀ CX₂₀ (CX₂.interCoverRight CovX₀) (CX₂.interCoverRight_le CovX₀))
        (refinementMap sU CovU₀ CU₂₀ (CU₂.interCoverRight CovU₀) (CU₂.interCoverRight_le CovU₀)) hsq₂R := by
    refine fibMap_triangle _ _ hsq₁R _ _ hsqm _ _ hsq₂R ?_ ?_
    · refine refinementMap_comp_eq sX CovX₀ CX₁₀ CX₂₀ _ _ mX hmX _ _ ?_
      exact funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _)
    · refine refinementMap_comp_eq sU CovU₀ CU₁₀ CU₂₀ _ _ mU hmU _ _ ?_
      exact funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _)
  unfold H_dR_support_equiv supportCoverIso
  change (q₂R.equiv n).symm ((q₂L.equiv n)
      ((KComplex.fibMap (refinementMap sX CX₁ CX₂ αX hαX)
        (refinementMap sU CU₁ CU₂ αU hαU) hsq).mapH n x)) =
    (q₁R.equiv n).symm ((q₁L.equiv n) x)
  apply (q₂R.equiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hLm := mapH_square _ _ _ _ hL n x
  have hRm := mapH_triangle _ _ _ hR n ((q₁R.equiv n).symm ((q₁L.equiv n) x))
  change m.mapH n (q₁L.equiv n x) = q₂L.equiv n _ at hLm
  change m.mapH n (q₁R.equiv n ((q₁R.equiv n).symm (q₁L.equiv n x))) =
    q₂R.equiv n ((q₁R.equiv n).symm (q₁L.equiv n x)) at hRm
  rw [LinearEquiv.apply_symm_apply] at hRm
  exact hLm.symm.trans hRm

attribute [local irreducible] cechDeRhamComplex pullbackChainMap in
/-- Cover refinement on the same scheme and open complement is the identity on
canonical supported cohomology. -/
theorem supportCoverRefinement_eq_id {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K))
    (W T : FinAffineCover X) (τ : Fin T.m → Fin W.m)
    (hτ : ∀ i, T.open_ i ≤ W.open_ (τ i))
    (U : X.Opens) {m : ℕ} (V : Fin m → X.Opens)
    (hVle : ∀ i, V i ≤ U) (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (σ : Fin m → Fin T.m) (hσ : ∀ i, V i ≤ T.open_ (σ i))
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (x : H_dR_support (j := U.ι) (sX := s) rfl hX hU n) :
    QcrGysinBTGlobalOuterSeal.supportCoverRefinement s W T τ hτ U V hVle hV hcov σ hσ hX hU n x = x := by
  let CU := complementCover U V hVle hV hcov
  let y := (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU W CU (τ ∘ σ)
    (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i)))) n).symm x
  have hsq' : (pullbackChainMap (f := U.ι) (sY := s) rfl CU T σ
      (fun i ↦ U.ι.preimage_mono (hσ i))).comp (refinementMap s W T τ hτ) =
      (refinementMap (U.ι ≫ s) CU CU id (fun _ ↦ le_refl _)).comp
        (pullbackChainMap (f := U.ι) (sY := s) rfl CU W (τ ∘ σ)
          (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i))))) :=
    (QcrGysinBTGlobalOuterSeal.complementCover_refinement_square s W T τ hτ U V hVle hV hcov σ hσ).trans
      (congrArg (fun φ ↦ φ.comp
        (pullbackChainMap (f := U.ι) (sY := s) rfl CU W (τ ∘ σ)
          (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i))))))
        (refinementMap_id (U.ι ≫ s) CU).symm)
  have hfib : KComplex.fibMap (refinementMap s W T τ hτ)
        (KChainMap.id (cechDeRhamComplex (U.ι ≫ s) CU))
        (QcrGysinBTGlobalOuterSeal.complementCover_refinement_square s W T τ hτ U V hVle hV hcov σ hσ) =
      KComplex.fibMap (refinementMap s W T τ hτ)
        (refinementMap (U.ι ≫ s) CU CU id (fun _ ↦ le_refl _)) hsq' :=
    fibMap_congr rfl (refinementMap_id (U.ι ≫ s) CU).symm _ _
  change H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU T CU σ
      (fun i ↦ U.ι.preimage_mono (hσ i)) n
      ((KComplex.fibMap (refinementMap s W T τ hτ)
        (KChainMap.id (cechDeRhamComplex (U.ι ≫ s) CU))
        (QcrGysinBTGlobalOuterSeal.complementCover_refinement_square s W T τ hτ U V hVle hV hcov σ hσ)).mapH n y) = x
  rw [hfib, H_dR_support_equiv_refinement (j := U.ι) (sX := s) rfl hX hU W T CU CU
    (τ ∘ σ) _ σ _ τ hτ id (fun _ ↦ le_refl _) rfl hsq' n y]
  exact LinearEquiv.apply_symm_apply _ x

attribute [local irreducible] cechDeRhamComplex pullbackChainMap in
/-- Geometric pullback on canonical supported cohomology is independent of the
compatible covers chosen on the source and target pairs. -/
theorem supportMapOfCovers_pullback_independent
    {X₁ X₂ U₁ U₂ : Scheme} [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    {f : X₂ ⟶ X₁} {g : U₂ ⟶ U₁}
    (hf : f ≫ sX₁ = sX₂) (hg : g ≫ sU₁ = sU₂) (hgeom : g ≫ j₁ = j₂ ≫ f)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hX₂ : Nonempty (FinAffineCover X₂)) (hU₂ : Nonempty (FinAffineCover U₂))
    (CX₁ CX₁' : FinAffineCover X₁) (CU₁ CU₁' : FinAffineCover U₁)
    (CX₂ CX₂' : FinAffineCover X₂) (CU₂ CU₂' : FinAffineCover U₂)
    (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j₁ ⁻¹ᵁ CX₁.open_ (ρ₁ i))
    (ρ₁' : Fin CU₁'.m → Fin CX₁'.m) (hρ₁' : ∀ i, CU₁'.open_ i ≤ j₁ ⁻¹ᵁ CX₁'.open_ (ρ₁' i))
    (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j₂ ⁻¹ᵁ CX₂.open_ (ρ₂ i))
    (ρ₂' : Fin CU₂'.m → Fin CX₂'.m) (hρ₂' : ∀ i, CU₂'.open_ i ≤ j₂ ⁻¹ᵁ CX₂'.open_ (ρ₂' i))
    (τX : Fin CX₂.m → Fin CX₁.m) (hτX : ∀ i, CX₂.open_ i ≤ f ⁻¹ᵁ CX₁.open_ (τX i))
    (τU : Fin CU₂.m → Fin CU₁.m) (hτU : ∀ i, CU₂.open_ i ≤ g ⁻¹ᵁ CU₁.open_ (τU i))
    (hidx : ρ₁ ∘ τU = τX ∘ ρ₂)
    (τX' : Fin CX₂'.m → Fin CX₁'.m) (hτX' : ∀ i, CX₂'.open_ i ≤ f ⁻¹ᵁ CX₁'.open_ (τX' i))
    (τU' : Fin CU₂'.m → Fin CU₁'.m) (hτU' : ∀ i, CU₂'.open_ i ≤ g ⁻¹ᵁ CU₁'.open_ (τU' i))
    (hidx' : ρ₁' ∘ τU' = τX' ∘ ρ₂')
    (hsq : (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂).comp (pullbackChainMap hf CX₂ CX₁ τX hτX) =
      (pullbackChainMap hg CU₂ CU₁ τU hτU).comp (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁))
    (hsq' : (pullbackChainMap hj₂ CU₂' CX₂' ρ₂' hρ₂').comp (pullbackChainMap hf CX₂' CX₁' τX' hτX') =
      (pullbackChainMap hg CU₂' CU₁' τU' hτU').comp (pullbackChainMap hj₁ CU₁' CX₁' ρ₁' hρ₁'))
    (n : ℤ) (x : H_dR_support hj₁ hX₁ hU₁ n) :
    supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂
        (pullbackChainMap hf CX₂ CX₁ τX hτX) (pullbackChainMap hg CU₂ CU₁ τU hτU) hsq n x =
      supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁' CU₁' CX₂' CU₂' ρ₁' hρ₁' ρ₂' hρ₂'
        (pullbackChainMap hf CX₂' CX₁' τX' hτX') (pullbackChainMap hg CU₂' CU₁' τU' hτU') hsq' n x := by
  let CX₁₂ := CX₁.interCover CX₁'
  let CU₁₂ := CU₁.interCover CU₁'
  let CX₂₂ := CX₂.interCover CX₂'
  let CU₂₂ := CU₂.interCover CU₂'
  let ρ₁₂ : Fin CU₁₂.m → Fin CX₁₂.m := fun k ↦
    finProdFinEquiv (ρ₁ (finProdFinEquiv.symm k).1, ρ₁' (finProdFinEquiv.symm k).2)
  let hρ₁₂ : ∀ k, CU₁₂.open_ k ≤ j₁ ⁻¹ᵁ CX₁₂.open_ (ρ₁₂ k) := fun k ↦ by
    dsimp only [CU₁₂, CX₁₂, ρ₁₂, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    intro y hy
    exact ⟨hρ₁ _ hy.1, hρ₁' _ hy.2⟩
  let ρ₂₂ : Fin CU₂₂.m → Fin CX₂₂.m := fun k ↦
    finProdFinEquiv (ρ₂ (finProdFinEquiv.symm k).1, ρ₂' (finProdFinEquiv.symm k).2)
  let hρ₂₂ : ∀ k, CU₂₂.open_ k ≤ j₂ ⁻¹ᵁ CX₂₂.open_ (ρ₂₂ k) := fun k ↦ by
    dsimp only [CU₂₂, CX₂₂, ρ₂₂, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    intro y hy
    exact ⟨hρ₂ _ hy.1, hρ₂' _ hy.2⟩
  let τX₁₂ : Fin CX₂₂.m → Fin CX₁₂.m := fun k ↦
    finProdFinEquiv (τX (finProdFinEquiv.symm k).1, τX' (finProdFinEquiv.symm k).2)
  let hτX₁₂ : ∀ k, CX₂₂.open_ k ≤ f ⁻¹ᵁ CX₁₂.open_ (τX₁₂ k) := fun k ↦ by
    dsimp only [CX₂₂, CX₁₂, τX₁₂, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    intro y hy
    exact ⟨hτX _ hy.1, hτX' _ hy.2⟩
  let τU₁₂ : Fin CU₂₂.m → Fin CU₁₂.m := fun k ↦
    finProdFinEquiv (τU (finProdFinEquiv.symm k).1, τU' (finProdFinEquiv.symm k).2)
  let hτU₁₂ : ∀ k, CU₂₂.open_ k ≤ g ⁻¹ᵁ CU₁₂.open_ (τU₁₂ k) := fun k ↦ by
    dsimp only [CU₂₂, CU₁₂, τU₁₂, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    intro y hy
    exact ⟨hτU _ hy.1, hτU' _ hy.2⟩
  have hsq₁₂ : (pullbackChainMap hj₂ CU₂₂ CX₂₂ ρ₂₂ hρ₂₂).comp (pullbackChainMap hf CX₂₂ CX₁₂ τX₁₂ hτX₁₂) =
      (pullbackChainMap hg CU₂₂ CU₁₂ τU₁₂ hτU₁₂).comp (pullbackChainMap hj₁ CU₁₂ CX₁₂ ρ₁₂ hρ₁₂) :=
    pullbackChainMap_square hf hj₁ hj₂ hg hgeom.symm CX₁₂ CX₂₂ CU₁₂ CU₂₂ τX₁₂ hτX₁₂
      ρ₁₂ hρ₁₂ ρ₂₂ hρ₂₂ τU₁₂ hτU₁₂ (by
        funext r
        change finProdFinEquiv
            (τX (finProdFinEquiv.symm (finProdFinEquiv (ρ₂ (finProdFinEquiv.symm r).1, ρ₂' (finProdFinEquiv.symm r).2))).1,
             τX' (finProdFinEquiv.symm (finProdFinEquiv (ρ₂ (finProdFinEquiv.symm r).1, ρ₂' (finProdFinEquiv.symm r).2))).2) =
          finProdFinEquiv
            (ρ₁ (finProdFinEquiv.symm (finProdFinEquiv (τU (finProdFinEquiv.symm r).1, τU' (finProdFinEquiv.symm r).2))).1,
             ρ₁' (finProdFinEquiv.symm (finProdFinEquiv (τU (finProdFinEquiv.symm r).1, τU' (finProdFinEquiv.symm r).2))).2)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        congr 1
        exact Prod.ext (congrFun hidx _).symm (congrFun hidx' _).symm)
  have hright :
      supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁' CU₁' CX₂' CU₂' ρ₁' hρ₁' ρ₂' hρ₂'
        (pullbackChainMap hf CX₂' CX₁' τX' hτX') (pullbackChainMap hg CU₂' CU₁' τU' hτU') hsq' n x =
      supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁₂ CU₁₂ CX₂₂ CU₂₂ ρ₁₂ hρ₁₂ ρ₂₂ hρ₂₂
        (pullbackChainMap hf CX₂₂ CX₁₂ τX₁₂ hτX₁₂) (pullbackChainMap hg CU₂₂ CU₁₂ τU₁₂ hτU₁₂)
        hsq₁₂ n x := by
    let y := (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁' CU₁' ρ₁' hρ₁' n).symm x
    have hr₁ := pullbackChainMap_square (Category.id_comp sX₁) hj₁ hj₁ (Category.id_comp sU₁) (by simp)
      CX₁' CX₁₂ CU₁' CU₁₂ (CX₁.interCoverRight CX₁') (CX₁.interCoverRight_le CX₁')
      ρ₁' hρ₁' ρ₁₂ hρ₁₂ (CU₁.interCoverRight CU₁') (CU₁.interCoverRight_le CU₁')
      (funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
        (ρ₁ (finProdFinEquiv.symm r).1, ρ₁' (finProdFinEquiv.symm r).2)))
    have hr₂ := pullbackChainMap_square (Category.id_comp sX₂) hj₂ hj₂ (Category.id_comp sU₂) (by simp)
      CX₂' CX₂₂ CU₂' CU₂₂ (CX₂.interCoverRight CX₂') (CX₂.interCoverRight_le CX₂')
      ρ₂' hρ₂' ρ₂₂ hρ₂₂ (CU₂.interCoverRight CU₂') (CU₂.interCoverRight_le CU₂')
      (funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
        (ρ₂ (finProdFinEquiv.symm r).1, ρ₂' (finProdFinEquiv.symm r).2)))
    have hcomm : (KComplex.fibMap (pullbackChainMap hf CX₂₂ CX₁₂ τX₁₂ hτX₁₂)
          (pullbackChainMap hg CU₂₂ CU₁₂ τU₁₂ hτU₁₂) hsq₁₂).comp
        (KComplex.fibMap (refinementMap sX₁ CX₁' CX₁₂ (CX₁.interCoverRight CX₁') (CX₁.interCoverRight_le CX₁'))
          (refinementMap sU₁ CU₁' CU₁₂ (CU₁.interCoverRight CU₁') (CU₁.interCoverRight_le CU₁')) hr₁) =
        (KComplex.fibMap (refinementMap sX₂ CX₂' CX₂₂ (CX₂.interCoverRight CX₂') (CX₂.interCoverRight_le CX₂'))
          (refinementMap sU₂ CU₂' CU₂₂ (CU₂.interCoverRight CU₂') (CU₂.interCoverRight_le CU₂')) hr₂).comp
        (KComplex.fibMap (pullbackChainMap hf CX₂' CX₁' τX' hτX')
          (pullbackChainMap hg CU₂' CU₁' τU' hτU') hsq') := by
      refine fibMap_square _ _ hr₁ _ _ hsq₁₂ _ _ hsq' _ _ hr₂ ?_ ?_
      · exact pullbackChainMap_square (Category.id_comp sX₁) hf hf (Category.id_comp sX₂)
          (by simp) CX₁' CX₁₂ CX₂' CX₂₂ (CX₁.interCoverRight CX₁') (CX₁.interCoverRight_le CX₁')
          τX' hτX' τX₁₂ hτX₁₂ (CX₂.interCoverRight CX₂') (CX₂.interCoverRight_le CX₂')
          (funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
            (τX (finProdFinEquiv.symm r).1, τX' (finProdFinEquiv.symm r).2)))
      · exact pullbackChainMap_square (Category.id_comp sU₁) hg hg (Category.id_comp sU₂)
          (by simp) CU₁' CU₁₂ CU₂' CU₂₂ (CU₁.interCoverRight CU₁') (CU₁.interCoverRight_le CU₁')
          τU' hτU' τU₁₂ hτU₁₂ (CU₂.interCoverRight CU₂') (CU₂.interCoverRight_le CU₂')
          (funext fun r ↦ congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
            (τU (finProdFinEquiv.symm r).1, τU' (finProdFinEquiv.symm r).2)))
    have hy : (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁₂ CU₁₂ ρ₁₂ hρ₁₂ n).symm x =
        (KComplex.fibMap (refinementMap sX₁ CX₁' CX₁₂ (CX₁.interCoverRight CX₁') (CX₁.interCoverRight_le CX₁'))
          (refinementMap sU₁ CU₁' CU₁₂ (CU₁.interCoverRight CU₁') (CU₁.interCoverRight_le CU₁')) hr₁).mapH n y := by
      apply (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁₂ CU₁₂ ρ₁₂ hρ₁₂ n).injective
      rw [LinearEquiv.apply_symm_apply, H_dR_support_equiv_refinement hj₁ hX₁ hU₁ CX₁' CX₁₂ CU₁' CU₁₂
        ρ₁' hρ₁' ρ₁₂ hρ₁₂ (CX₁.interCoverRight CX₁') (CX₁.interCoverRight_le CX₁')
        (CU₁.interCoverRight CU₁') (CU₁.interCoverRight_le CU₁')
        (funext fun r ↦ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
          (ρ₁ (finProdFinEquiv.symm r).1, ρ₁' (finProdFinEquiv.symm r).2))).symm) hr₁ n y]
      exact (LinearEquiv.apply_symm_apply _ x).symm
    have hstep1 := congrArg
      (fun z ↦ (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂₂ CU₂₂ ρ₂₂ hρ₂₂ n)
        ((KComplex.fibMap (pullbackChainMap hf CX₂₂ CX₁₂ τX₁₂ hτX₁₂)
          (pullbackChainMap hg CU₂₂ CU₁₂ τU₁₂ hτU₁₂) hsq₁₂).mapH n z)) hy
    have hstep2 := congrArg (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂₂ CU₂₂ ρ₂₂ hρ₂₂ n)
      (mapH_square _ _ _ _ hcomm n y)
    have hstep3 := H_dR_support_equiv_refinement hj₂ hX₂ hU₂ CX₂' CX₂₂ CU₂' CU₂₂ ρ₂' hρ₂' ρ₂₂ hρ₂₂
      (CX₂.interCoverRight CX₂') (CX₂.interCoverRight_le CX₂')
      (CU₂.interCoverRight CU₂') (CU₂.interCoverRight_le CU₂')
      (funext fun r ↦ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
        (ρ₂ (finProdFinEquiv.symm r).1, ρ₂' (finProdFinEquiv.symm r).2))).symm) hr₂ n
      ((KComplex.fibMap (pullbackChainMap hf CX₂' CX₁' τX' hτX')
        (pullbackChainMap hg CU₂' CU₁' τU' hτU') hsq').mapH n y)
    exact hstep3.symm.trans (hstep2.symm.trans hstep1.symm)
  have hleft :
      supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂
        (pullbackChainMap hf CX₂ CX₁ τX hτX) (pullbackChainMap hg CU₂ CU₁ τU hτU) hsq n x =
      supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁₂ CU₁₂ CX₂₂ CU₂₂ ρ₁₂ hρ₁₂ ρ₂₂ hρ₂₂
        (pullbackChainMap hf CX₂₂ CX₁₂ τX₁₂ hτX₁₂) (pullbackChainMap hg CU₂₂ CU₁₂ τU₁₂ hτU₁₂)
        hsq₁₂ n x := by
    let y := (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n).symm x
    have hr₁ := pullbackChainMap_square (Category.id_comp sX₁) hj₁ hj₁ (Category.id_comp sU₁) (by simp)
      CX₁ CX₁₂ CU₁ CU₁₂ (CX₁.interCoverLeft CX₁') (CX₁.interCoverLeft_le CX₁')
      ρ₁ hρ₁ ρ₁₂ hρ₁₂ (CU₁.interCoverLeft CU₁') (CU₁.interCoverLeft_le CU₁')
      (funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
        (ρ₁ (finProdFinEquiv.symm r).1, ρ₁' (finProdFinEquiv.symm r).2)))
    have hr₂ := pullbackChainMap_square (Category.id_comp sX₂) hj₂ hj₂ (Category.id_comp sU₂) (by simp)
      CX₂ CX₂₂ CU₂ CU₂₂ (CX₂.interCoverLeft CX₂') (CX₂.interCoverLeft_le CX₂')
      ρ₂ hρ₂ ρ₂₂ hρ₂₂ (CU₂.interCoverLeft CU₂') (CU₂.interCoverLeft_le CU₂')
      (funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
        (ρ₂ (finProdFinEquiv.symm r).1, ρ₂' (finProdFinEquiv.symm r).2)))
    have hcomm : (KComplex.fibMap (pullbackChainMap hf CX₂₂ CX₁₂ τX₁₂ hτX₁₂)
          (pullbackChainMap hg CU₂₂ CU₁₂ τU₁₂ hτU₁₂) hsq₁₂).comp
        (KComplex.fibMap (refinementMap sX₁ CX₁ CX₁₂ (CX₁.interCoverLeft CX₁') (CX₁.interCoverLeft_le CX₁'))
          (refinementMap sU₁ CU₁ CU₁₂ (CU₁.interCoverLeft CU₁') (CU₁.interCoverLeft_le CU₁')) hr₁) =
        (KComplex.fibMap (refinementMap sX₂ CX₂ CX₂₂ (CX₂.interCoverLeft CX₂') (CX₂.interCoverLeft_le CX₂'))
          (refinementMap sU₂ CU₂ CU₂₂ (CU₂.interCoverLeft CU₂') (CU₂.interCoverLeft_le CU₂')) hr₂).comp
        (KComplex.fibMap (pullbackChainMap hf CX₂ CX₁ τX hτX)
          (pullbackChainMap hg CU₂ CU₁ τU hτU) hsq) := by
      refine fibMap_square _ _ hr₁ _ _ hsq₁₂ _ _ hsq _ _ hr₂ ?_ ?_
      · exact pullbackChainMap_square (Category.id_comp sX₁) hf hf (Category.id_comp sX₂)
          (by simp) CX₁ CX₁₂ CX₂ CX₂₂ (CX₁.interCoverLeft CX₁') (CX₁.interCoverLeft_le CX₁')
          τX hτX τX₁₂ hτX₁₂ (CX₂.interCoverLeft CX₂') (CX₂.interCoverLeft_le CX₂')
          (funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
            (τX (finProdFinEquiv.symm r).1, τX' (finProdFinEquiv.symm r).2)))
      · exact pullbackChainMap_square (Category.id_comp sU₁) hg hg (Category.id_comp sU₂)
          (by simp) CU₁ CU₁₂ CU₂ CU₂₂ (CU₁.interCoverLeft CU₁') (CU₁.interCoverLeft_le CU₁')
          τU hτU τU₁₂ hτU₁₂ (CU₂.interCoverLeft CU₂') (CU₂.interCoverLeft_le CU₂')
          (funext fun r ↦ congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
            (τU (finProdFinEquiv.symm r).1, τU' (finProdFinEquiv.symm r).2)))
    have hy : (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁₂ CU₁₂ ρ₁₂ hρ₁₂ n).symm x =
        (KComplex.fibMap (refinementMap sX₁ CX₁ CX₁₂ (CX₁.interCoverLeft CX₁') (CX₁.interCoverLeft_le CX₁'))
          (refinementMap sU₁ CU₁ CU₁₂ (CU₁.interCoverLeft CU₁') (CU₁.interCoverLeft_le CU₁')) hr₁).mapH n y := by
      apply (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁₂ CU₁₂ ρ₁₂ hρ₁₂ n).injective
      rw [LinearEquiv.apply_symm_apply, H_dR_support_equiv_refinement hj₁ hX₁ hU₁ CX₁ CX₁₂ CU₁ CU₁₂
        ρ₁ hρ₁ ρ₁₂ hρ₁₂ (CX₁.interCoverLeft CX₁') (CX₁.interCoverLeft_le CX₁')
        (CU₁.interCoverLeft CU₁') (CU₁.interCoverLeft_le CU₁')
        (funext fun r ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
          (ρ₁ (finProdFinEquiv.symm r).1, ρ₁' (finProdFinEquiv.symm r).2))).symm) hr₁ n y]
      exact (LinearEquiv.apply_symm_apply _ x).symm
    have hstep1 := congrArg
      (fun z ↦ (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂₂ CU₂₂ ρ₂₂ hρ₂₂ n)
        ((KComplex.fibMap (pullbackChainMap hf CX₂₂ CX₁₂ τX₁₂ hτX₁₂)
          (pullbackChainMap hg CU₂₂ CU₁₂ τU₁₂ hτU₁₂) hsq₁₂).mapH n z)) hy
    have hstep2 := congrArg (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂₂ CU₂₂ ρ₂₂ hρ₂₂ n)
      (mapH_square _ _ _ _ hcomm n y)
    have hstep3 := H_dR_support_equiv_refinement hj₂ hX₂ hU₂ CX₂ CX₂₂ CU₂ CU₂₂ ρ₂ hρ₂ ρ₂₂ hρ₂₂
      (CX₂.interCoverLeft CX₂') (CX₂.interCoverLeft_le CX₂')
      (CU₂.interCoverLeft CU₂') (CU₂.interCoverLeft_le CU₂')
      (funext fun r ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
        (ρ₂ (finProdFinEquiv.symm r).1, ρ₂' (finProdFinEquiv.symm r).2))).symm) hr₂ n
      ((KComplex.fibMap (pullbackChainMap hf CX₂ CX₁ τX hτX)
        (pullbackChainMap hg CU₂ CU₁ τU hτU) hsq).mapH n y)
    exact hstep3.symm.trans (hstep2.symm.trans hstep1.symm)
  exact hleft.trans hright.symm

attribute [local semireducible] Sec in
/-- Supported pullback of families agrees with `supportMapOfCovers` for the
induced geometric pullback on covers. -/
theorem supportPullbackOfFamilies_eq_supportMapOfCovers
    {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY)
    {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
    (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
    (P : FinAffineCover X) (Q : FinAffineCover Y)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))
    (σ : Fin m → Fin Q.m) (hσ : ∀ i, W i ≤ Q.open_ (σ i))
    (hρ : ∀ i, V i ≤ P.open_ (τ (σ i)))
    (UX : X.Opens) (UY : Y.Opens) (hUY : UY ≤ f ⁻¹ᵁ UX)
    (hVX : ∀ i, IsAffineOpen (V i)) (hWY : ∀ i, IsAffineOpen (W i))
    (hVle : ∀ i, V i ≤ UX) (hWle : ∀ i, W i ≤ UY)
    (hcovX : ⨆ i, V i = UX) (hcovY : ⨆ i, W i = UY)
    (hX : Nonempty (FinAffineCover X)) (hUX : Nonempty (FinAffineCover UX.toScheme))
    (hY : Nonempty (FinAffineCover Y)) (hUYcov : Nonempty (FinAffineCover UY.toScheme))
    (n : ℤ) (x : H_dR_support (j := UX.ι) (sX := sX) rfl hX hUX n) :
    let g : UY.toScheme ⟶ UX.toScheme := f.resLE UX UY hUY
    let hg : g ≫ (UX.ι ≫ sX) = UY.ι ≫ sY := by
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hf]
    let hW_g : ∀ i, (complementCover UY W hWle hWY hcovY).open_ i ≤
        g ⁻¹ᵁ (complementCover UX V hVle hVX hcovX).open_ i := fun i y hy ↦ by
      change UX.ι (g y) ∈ V i
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
      exact hV i hy
    let hsq : (pullbackChainMap (f := UY.ι) (sY := sY) rfl
        (complementCover UY W hWle hWY hcovY) Q σ (fun i ↦ UY.ι.preimage_mono (hσ i))).comp
          (pullbackChainMap hf Q P τ hτ) =
        (pullbackChainMap hg (complementCover UY W hWle hWY hcovY)
          (complementCover UX V hVle hVX hcovX) id hW_g).comp
          (pullbackChainMap (f := UX.ι) (sY := sX) rfl
            (complementCover UX V hVle hVX hcovX) P (τ ∘ σ) (fun i ↦ UX.ι.preimage_mono (hρ i))) :=
      pullbackChainMap_square hf rfl rfl hg (Scheme.Hom.resLE_comp_ι f hUY).symm P Q
        (complementCover UX V hVle hVX hcovX) (complementCover UY W hWle hWY hcovY)
        τ hτ (τ ∘ σ) (fun i ↦ UX.ι.preimage_mono (hρ i))
        σ (fun i ↦ UY.ι.preimage_mono (hσ i)) id hW_g rfl
    supportPullbackOfFamilies hf V W hV P Q τ hτ σ hσ hρ UX UY hVX hWY
        hVle hWle hcovX hcovY hX hUX hY hUYcov n x =
      supportMapOfCovers (j₁ := UX.ι) (j₂ := UY.ι) rfl rfl hX hUX hY hUYcov
        P (complementCover UX V hVle hVX hcovX) Q (complementCover UY W hWle hWY hcovY)
        (τ ∘ σ) (fun i ↦ UX.ι.preimage_mono (hρ i)) σ (fun i ↦ UY.ι.preimage_mono (hσ i))
        (pullbackChainMap hf Q P τ hτ)
        (pullbackChainMap hg (complementCover UY W hWle hWY hcovY)
          (complementCover UX V hVle hVX hcovX) id hW_g) hsq n x := by
  intro g hg hW_g hsq
  have hcomp_fib :
      (KComplex.fibMap (pullbackChainMap hf Q P τ hτ)
        (pullbackChainMap hg (complementCover UY W hWle hWY hcovY)
          (complementCover UX V hVle hVX hcovX) id hW_g) hsq).comp
        (complementFiberComparison sX UX V hVle hVX hcovX P (τ ∘ σ) hρ) =
      (complementFiberComparison sY UY W hWle hWY hcovY Q σ hσ).comp
        (complementFamilyFiberPullback hf V W hV P Q τ hτ σ hσ hρ) := by
    refine fibMap_square _ _ _ _ _ hsq _ _
      (QcrGysinBTGlobalOuterMVSeal.ambientToComplement_pullback
        hf V W hV P Q τ hτ (τ ∘ σ) hρ σ hσ rfl) _ _ _ ?_ ?_
    · exact KChainMap.ext fun z ↦ match z with
        | .negSucc _ => rfl
        | .ofNat _ => LinearMap.ext fun _ ↦ rfl
    · apply KChainMap.ext
      intro z
      cases z with
      | negSucc _ => rfl
      | ofNat d =>
        apply LinearMap.ext
        intro c
        funext p q e β
        change deRhamMap (secPullback hg _) p
            (deRhamMap (secPullback (f := UX.ι) (sY := sX) rfl _) p (c p q e β)) =
          deRhamMap (secPullback (f := UY.ι) (sY := sY) rfl _) p
            (deRhamMap (secPullback hf _) p (c p q e β))
        rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
        apply congrArg (fun φ ↦ deRhamMap φ p (c p q e β))
        apply AlgHom.ext
        intro a
        have he1 : (complementCover UX V hVle hVX hcovX).inter (id ∘ β) ≤ UX.ι ⁻¹ᵁ opensInter V β :=
          familyPullbackInter V (complementCover UX V hVle hVX hcovX).open_ id (fun _ ↦ le_rfl) (id ∘ β)
        have he2 : (complementCover UY W hWle hWY hcovY).inter β ≤
            g ⁻¹ᵁ (complementCover UX V hVle hVX hcovX).inter (id ∘ β) :=
          familyPullbackInter (complementCover UX V hVle hVX hcovX).open_
            (complementCover UY W hWle hWY hcovY).open_ id hW_g β
        have he1' : opensInter W β ≤ f ⁻¹ᵁ opensInter V β := familyPullbackInter V W id hV β
        have he2' : (complementCover UY W hWle hWY hcovY).inter β ≤ UY.ι ⁻¹ᵁ opensInter W β :=
          familyPullbackInter W (complementCover UY W hWle hWY hcovY).open_ id (fun _ ↦ le_rfl) β
        have h1 := Scheme.Hom.appLE_comp_appLE g UX.ι (opensInter V β)
          ((complementCover UX V hVle hVX hcovX).inter (id ∘ β))
          ((complementCover UY W hWle hWY hcovY).inter β) he1 he2
        have h2 := Scheme.Hom.appLE_comp_appLE UY.ι f (opensInter V β)
          (opensInter W β) ((complementCover UY W hWle hWY hcovY).inter β) he1' he2'
        have haux : ∀ (φ₁ φ₂ : UY.toScheme ⟶ X) (h : φ₁ = φ₂)
            (h₁ : (complementCover UY W hWle hWY hcovY).inter β ≤ φ₁ ⁻¹ᵁ opensInter V β)
            (h₂ : (complementCover UY W hWle hWY hcovY).inter β ≤ φ₂ ⁻¹ᵁ opensInter V β),
            φ₁.appLE _ _ h₁ = φ₂.appLE _ _ h₂ := by
          intro φ₁ φ₂ h h₁ h₂
          subst h
          rfl
        have h3 := h1.trans ((haux _ _ (Scheme.Hom.resLE_comp_ι f hUY) _ _).trans h2.symm)
        exact congrArg (fun ψ ↦ ψ.hom a) h3
  let cX := (complementFiberComparison_isQuasiIso sX UX V hVle hVX hcovX P (τ ∘ σ) hρ).equiv n
  let cY := (complementFiberComparison_isQuasiIso sY UY W hWle hWY hcovY Q σ hσ).equiv n
  let eX := H_dR_support_equiv (j := UX.ι) (sX := sX) rfl hX hUX P
    (complementCover UX V hVle hVX hcovX) (τ ∘ σ) (fun i ↦ UX.ι.preimage_mono (hρ i)) n
  let eY := H_dR_support_equiv (j := UY.ι) (sX := sY) rfl hY hUYcov Q
    (complementCover UY W hWle hWY hcovY) σ (fun i ↦ UY.ι.preimage_mono (hσ i)) n
  let y := cX.symm (eX.symm x)
  have hcm := (congrArg
    ((KComplex.fibMap (pullbackChainMap hf Q P τ hτ)
      (pullbackChainMap hg (complementCover UY W hWle hWY hcovY)
        (complementCover UX V hVle hVX hcovX) id hW_g) hsq).mapH n)
    (cX.apply_symm_apply (eX.symm x))).symm.trans (mapH_square _ _ _ _ hcomp_fib n y)
  change eY (cY ((complementFamilyFiberPullback hf V W hV P Q τ hτ σ hσ hρ).mapH n y)) =
    eY ((KComplex.fibMap (pullbackChainMap hf Q P τ hτ)
      (pullbackChainMap hg (complementCover UY W hWle hWY hcovY)
        (complementCover UX V hVle hVX hcovX) id hW_g) hsq).mapH n (eX.symm x))
  exact congrArg eY hcm.symm

attribute [local irreducible] cechDeRhamComplex pullbackChainMap in
/-- Composition of two compatible pullback `supportMapOfCovers` along a shared
intermediate cover pair equals the composite geometric pullback. -/
theorem supportMapOfCovers_comp_pullback
    {X₁ X₂ X₃ U₁ U₂ U₃ : Scheme}
    [X₁.IsSeparated] [X₂.IsSeparated] [X₃.IsSeparated]
    [U₁.IsSeparated] [U₂.IsSeparated] [U₃.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sX₃ : X₃ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {sU₃ : U₃ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} {j₃ : U₃ ⟶ X₃}
    (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂) (hj₃ : j₃ ≫ sX₃ = sU₃)
    {f₁ : X₂ ⟶ X₁} {g₁ : U₂ ⟶ U₁} {f₂ : X₃ ⟶ X₂} {g₂ : U₃ ⟶ U₂}
    {f₁₂ : X₃ ⟶ X₁} {g₁₂ : U₃ ⟶ U₁}
    (hf₁ : f₁ ≫ sX₁ = sX₂) (hg₁ : g₁ ≫ sU₁ = sU₂)
    (hf₂ : f₂ ≫ sX₂ = sX₃) (hg₂ : g₂ ≫ sU₂ = sU₃)
    (hf₁₂ : f₁₂ ≫ sX₁ = sX₃) (hg₁₂ : g₁₂ ≫ sU₁ = sU₃)
    (hfeq : f₂ ≫ f₁ = f₁₂) (hgeq : g₂ ≫ g₁ = g₁₂)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hX₂ : Nonempty (FinAffineCover X₂)) (hU₂ : Nonempty (FinAffineCover U₂))
    (hX₃ : Nonempty (FinAffineCover X₃)) (hU₃ : Nonempty (FinAffineCover U₃))
    (CX₁ : FinAffineCover X₁) (CU₁ : FinAffineCover U₁)
    (CX₂ : FinAffineCover X₂) (CU₂ : FinAffineCover U₂)
    (CX₃ : FinAffineCover X₃) (CU₃ : FinAffineCover U₃)
    (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j₁ ⁻¹ᵁ CX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j₂ ⁻¹ᵁ CX₂.open_ (ρ₂ i))
    (ρ₃ : Fin CU₃.m → Fin CX₃.m) (hρ₃ : ∀ i, CU₃.open_ i ≤ j₃ ⁻¹ᵁ CX₃.open_ (ρ₃ i))
    (τX₁ : Fin CX₂.m → Fin CX₁.m) (hτX₁ : ∀ i, CX₂.open_ i ≤ f₁ ⁻¹ᵁ CX₁.open_ (τX₁ i))
    (τU₁ : Fin CU₂.m → Fin CU₁.m) (hτU₁ : ∀ i, CU₂.open_ i ≤ g₁ ⁻¹ᵁ CU₁.open_ (τU₁ i))
    (τX₂ : Fin CX₃.m → Fin CX₂.m) (hτX₂ : ∀ i, CX₃.open_ i ≤ f₂ ⁻¹ᵁ CX₂.open_ (τX₂ i))
    (τU₂ : Fin CU₃.m → Fin CU₂.m) (hτU₂ : ∀ i, CU₃.open_ i ≤ g₂ ⁻¹ᵁ CU₂.open_ (τU₂ i))
    (hτX₁₂ : ∀ i, CX₃.open_ i ≤ f₁₂ ⁻¹ᵁ CX₁.open_ ((τX₁ ∘ τX₂) i))
    (hτU₁₂ : ∀ i, CU₃.open_ i ≤ g₁₂ ⁻¹ᵁ CU₁.open_ ((τU₁ ∘ τU₂) i))
    (hsq₁ : (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂).comp (pullbackChainMap hf₁ CX₂ CX₁ τX₁ hτX₁) =
      (pullbackChainMap hg₁ CU₂ CU₁ τU₁ hτU₁).comp (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁))
    (hsq₂ : (pullbackChainMap hj₃ CU₃ CX₃ ρ₃ hρ₃).comp (pullbackChainMap hf₂ CX₃ CX₂ τX₂ hτX₂) =
      (pullbackChainMap hg₂ CU₃ CU₂ τU₂ hτU₂).comp (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂))
    (hsq₁₂ : (pullbackChainMap hj₃ CU₃ CX₃ ρ₃ hρ₃).comp (pullbackChainMap hf₁₂ CX₃ CX₁ (τX₁ ∘ τX₂) hτX₁₂) =
      (pullbackChainMap hg₁₂ CU₃ CU₁ (τU₁ ∘ τU₂) hτU₁₂).comp (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁))
    (n : ℤ) (x : H_dR_support hj₁ hX₁ hU₁ n) :
    supportMapOfCovers hj₂ hj₃ hX₂ hU₂ hX₃ hU₃ CX₂ CU₂ CX₃ CU₃ ρ₂ hρ₂ ρ₃ hρ₃
        (pullbackChainMap hf₂ CX₃ CX₂ τX₂ hτX₂) (pullbackChainMap hg₂ CU₃ CU₂ τU₂ hτU₂) hsq₂ n
        (supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂
          (pullbackChainMap hf₁ CX₂ CX₁ τX₁ hτX₁) (pullbackChainMap hg₁ CU₂ CU₁ τU₁ hτU₁) hsq₁ n x) =
      supportMapOfCovers hj₁ hj₃ hX₁ hU₁ hX₃ hU₃ CX₁ CU₁ CX₃ CU₃ ρ₁ hρ₁ ρ₃ hρ₃
        (pullbackChainMap hf₁₂ CX₃ CX₁ (τX₁ ∘ τX₂) hτX₁₂)
        (pullbackChainMap hg₁₂ CU₃ CU₁ (τU₁ ∘ τU₂) hτU₁₂) hsq₁₂ n x := by
  have htri : (KComplex.fibMap (pullbackChainMap hf₂ CX₃ CX₂ τX₂ hτX₂)
          (pullbackChainMap hg₂ CU₃ CU₂ τU₂ hτU₂) hsq₂).comp
        (KComplex.fibMap (pullbackChainMap hf₁ CX₂ CX₁ τX₁ hτX₁)
          (pullbackChainMap hg₁ CU₂ CU₁ τU₁ hτU₁) hsq₁) =
      KComplex.fibMap (pullbackChainMap hf₁₂ CX₃ CX₁ (τX₁ ∘ τX₂) hτX₁₂)
        (pullbackChainMap hg₁₂ CU₃ CU₁ (τU₁ ∘ τU₂) hτU₁₂) hsq₁₂ :=
    fibMap_triangle _ _ hsq₁ _ _ hsq₂ _ _ hsq₁₂
      ((pullbackChainMap_comp hf₂ hf₁ CX₃ CX₂ CX₁ τX₂ hτX₂ τX₁ hτX₁).trans
        (pullbackChainMap_congr hfeq _ hf₁₂ CX₃ CX₁ rfl _ hτX₁₂))
      ((pullbackChainMap_comp hg₂ hg₁ CU₃ CU₂ CU₁ τU₂ hτU₂ τU₁ hτU₁).trans
        (pullbackChainMap_congr hgeq _ hg₁₂ CU₃ CU₁ rfl _ hτU₁₂))
  let e₁ := H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ n
  let e₂ := H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ n
  let e₃ := H_dR_support_equiv hj₃ hX₃ hU₃ CX₃ CU₃ ρ₃ hρ₃ n
  have h1 : e₂.symm (e₂ ((KComplex.fibMap (pullbackChainMap hf₁ CX₂ CX₁ τX₁ hτX₁)
      (pullbackChainMap hg₁ CU₂ CU₁ τU₁ hτU₁) hsq₁).mapH n (e₁.symm x))) =
      (KComplex.fibMap (pullbackChainMap hf₁ CX₂ CX₁ τX₁ hτX₁)
        (pullbackChainMap hg₁ CU₂ CU₁ τU₁ hτU₁) hsq₁).mapH n (e₁.symm x) :=
    e₂.symm_apply_apply _
  have h2 := congrArg (fun z ↦ e₃ ((KComplex.fibMap (pullbackChainMap hf₂ CX₃ CX₂ τX₂ hτX₂)
    (pullbackChainMap hg₂ CU₃ CU₂ τU₂ hτU₂) hsq₂).mapH n z)) h1
  exact h2.trans (congrArg e₃ (mapH_triangle _ _ _ htri n (e₁.symm x)))

attribute [local irreducible] cechDeRhamComplex pullbackChainMap in
/-- Scheme-isomorphism transport `H_dR_support_iso` agrees with `supportMapOfCovers`
for any compatible cover pair pulled back along the isomorphism. -/
theorem H_dR_support_iso_eq_supportMapOfCovers
    {X₁ X₂ U₁ U₂ : Scheme} [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂)
    (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁) (hgeom : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂))
    (CX₂ : FinAffineCover X₂) (CU₂ : FinAffineCover U₂)
    (CX₁ : FinAffineCover X₁) (CU₁ : FinAffineCover U₁)
    (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j₂ ⁻¹ᵁ CX₂.open_ (ρ₂ i))
    (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j₁ ⁻¹ᵁ CX₁.open_ (ρ₁ i))
    (τX : Fin CX₁.m → Fin CX₂.m) (hτX : ∀ i, CX₁.open_ i ≤ eX.hom ⁻¹ᵁ CX₂.open_ (τX i))
    (τU : Fin CU₁.m → Fin CU₂.m) (hτU : ∀ i, CU₁.open_ i ≤ eU.hom ⁻¹ᵁ CU₂.open_ (τU i))
    (hidx : ρ₂ ∘ τU = τX ∘ ρ₁)
    (hsq : (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁).comp (pullbackChainMap heX CX₁ CX₂ τX hτX) =
      (pullbackChainMap heU CU₁ CU₂ τU hτU).comp (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂))
    (n : ℤ) (x : H_dR_support hj₂ hX₂ hU₂ n) :
    H_dR_support_iso hj₁ hj₂ eX eU heX heU hgeom hX₁ hX₂ hU₁ hU₂ n x =
      supportMapOfCovers hj₂ hj₁ hX₂ hU₂ hX₁ hU₁ CX₂ CU₂ CX₁ CU₁ ρ₂ hρ₂ ρ₁ hρ₁
        (pullbackChainMap heX CX₁ CX₂ τX hτX) (pullbackChainMap heU CU₁ CU₂ τU hτU) hsq n x := by
  let CovX₂ := Classical.choice hX₂
  let exU₂ := FinAffineCover.exists_refining_preimage hU₂ j₂ CovX₂
  let CovU₂ := exU₂.choose
  let ρ₀ := exU₂.choose_spec.choose
  let hρ₀ := exU₂.choose_spec.choose_spec
  let CovX₁ : FinAffineCover X₁ :=
    { m := CovX₂.m
      open_ := fun i ↦ eX.hom ⁻¹ᵁ CovX₂.open_ i
      isAffine := fun i ↦ (CovX₂.isAffine i).preimage eX.hom
      covers := by rw [← Scheme.Hom.preimage_iSup, CovX₂.covers, Scheme.Hom.preimage_top] }
  let CovU₁ : FinAffineCover U₁ :=
    { m := CovU₂.m
      open_ := fun i ↦ eU.hom ⁻¹ᵁ CovU₂.open_ i
      isAffine := fun i ↦ (CovU₂.isAffine i).preimage eU.hom
      covers := by rw [← Scheme.Hom.preimage_iSup, CovU₂.covers, Scheme.Hom.preimage_top] }
  let hρ₁₀ : ∀ i, CovU₁.open_ i ≤ j₁ ⁻¹ᵁ CovX₁.open_ (ρ₀ i) := fun i y hy ↦ by
    change eX.hom (j₁ y) ∈ CovX₂.open_ (ρ₀ i)
    rw [← Scheme.Hom.comp_apply, ← hgeom, Scheme.Hom.comp_apply]
    exact hρ₀ i hy
  have hsq₀ : (pullbackChainMap hj₁ CovU₁ CovX₁ ρ₀ hρ₁₀).comp
        (pullbackChainMap heX CovX₁ CovX₂ id (fun _ ↦ le_refl _)) =
      (pullbackChainMap heU CovU₁ CovU₂ id (fun _ ↦ le_refl _)).comp
        (pullbackChainMap hj₂ CovU₂ CovX₂ ρ₀ hρ₀) :=
    pullbackChainMap_square heX hj₂ hj₁ heU hgeom.symm CovX₂ CovX₁ CovU₂ CovU₁
      id (fun _ ↦ le_refl _) ρ₀ hρ₀ ρ₀ hρ₁₀ id (fun _ ↦ le_refl _) rfl
  have hiso : H_dR_support_iso hj₁ hj₂ eX eU heX heU hgeom hX₁ hX₂ hU₁ hU₂ n x =
      supportMapOfCovers hj₂ hj₁ hX₂ hU₂ hX₁ hU₁ CovX₂ CovU₂ CovX₁ CovU₁ ρ₀ hρ₀ ρ₀ hρ₁₀
        (pullbackChainMap heX CovX₁ CovX₂ id (fun _ ↦ le_refl _))
        (pullbackChainMap heU CovU₁ CovU₂ id (fun _ ↦ le_refl _)) hsq₀ n x := rfl
  exact hiso.trans (supportMapOfCovers_pullback_independent hj₂ hj₁ heX heU hgeom
    hX₂ hU₂ hX₁ hU₁ CovX₂ CX₂ CovU₂ CU₂ CovX₁ CX₁ CovU₁ CU₁
    ρ₀ hρ₀ ρ₂ hρ₂ ρ₀ hρ₁₀ ρ₁ hρ₁ id (fun _ ↦ le_refl _) id (fun _ ↦ le_refl _) rfl
    τX hτX τU hτU hidx hsq₀ hsq n x)

end SupportCoherence

section CoefficientPullback

variable {K : Type} [Field K]

private theorem deRhamMap_normalWedge {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (t : Fin 3 → A) :
    deRhamMap φ 3 (QcrGysinBTCoherentRow.normalWedge (K := K) t) =
      QcrGysinBTCoherentRow.normalWedge (K := K) (φ ∘ t) := by
  simp only [QcrGysinBTCoherentRow.normalWedge, deRhamMap_ιMulti, kaehlerMap_D]
  rfl

private theorem inter_pullback_le {X Y : Scheme.{0}} {f : Y ⟶ X} {m : ℕ}
    (V : Fin m → X.Opens) (V' : Fin m → Y.Opens)
    (hV : ∀ i, V' i ≤ f ⁻¹ᵁ V i) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V' α ≤ f ⁻¹ᵁ opensInter V α :=
  familyPullbackInter V V' id hV α

private theorem doubleInter_pullback_le {X Y : Scheme.{0}} {f : Y ⟶ X} {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (V' : Fin m → Y.Opens) (D' : Fin k → Y.Opens)
    (hV : ∀ i, V' i ≤ f ⁻¹ᵁ V i) (hD : ∀ j, D' j ≤ f ⁻¹ᵁ D j)
    {a b : ℕ} (α : Fin (a + 1) → Fin m) (β : Fin (b + 1) → Fin k) :
    opensInter V' α ⊓ opensInter D' β ≤ f ⁻¹ᵁ (opensInter V α ⊓ opensInter D β) := by
  intro y hy
  exact ⟨inter_pullback_le V V' hV α hy.1, inter_pullback_le D D' hD β hy.2⟩

/-- Pullback of the pure coherent Čech complex along a morphism of schemes. -/
private def familyCechPullbackMap {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {m : ℕ}
    (V : Fin m → X.Opens) (V' : Fin m → Y.Opens)
    (hV : ∀ i, V' i ≤ f ⁻¹ᵁ V i) (p : ℕ) :
    KChainMap (cechCohomComplex sX V p) (cechCohomComplex sY V' p) :=
  (familyPullback hf V V' id hV).colMap p

/-- Pullback of the pure double Čech bicomplex along a morphism of schemes. -/
private def doubleFamilyPullback {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (V' : Fin m → Y.Opens) (D' : Fin k → Y.Opens)
    (hV : ∀ i, V' i ≤ f ⁻¹ᵁ V i) (hD : ∀ j, D' j ≤ f ⁻¹ᵁ D j) (p : ℕ) :
    KBicomplexHom (pureDoubleCech sX V D p) (pureDoubleCech sY V' D' p) where
  map a b :=
    { toFun x α β := deRhamMap (secPullback hf (doubleInter_pullback_le V D V' D' hV hD α β)) p (x α β)
      map_add' _ _ := funext fun _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' c x := funext fun α ↦ funext fun β ↦ map_smul (deRhamMap (secPullback hf _) p) c (x α β) }
  commH a b x := by
    funext α β
    change deRhamMap (secPullback hf _) p
        (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes sX _ p _) =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes sY _ p
        (deRhamMap (secPullback hf _) p _)
    simp only [map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (deRhamSecRes_secPullback hf _ _ _ _ p _).symm
  commV a b x := by
    funext α β
    change deRhamMap (secPullback hf _) p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.val • deRhamSecRes sX _ p _) =
      ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.val • deRhamSecRes sY _ p
        (deRhamMap (secPullback hf _) p _)
    simp only [map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (deRhamSecRes_secPullback hf _ _ _ _ p _).symm

private theorem doubleFamilyPullback_col {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (V' : Fin m → Y.Opens) (D' : Fin k → Y.Opens)
    (hV : ∀ i, V' i ≤ f ⁻¹ᵁ V i) (hD : ∀ j, D' j ≤ f ⁻¹ᵁ D j) (p : ℕ) :
    (doubleFamilyPullback hf V D V' D' hV hD p).totMap.comp (pureDoubleCechColMap sX V D p) =
      (pureDoubleCechColMap sY V' D' p).comp (familyCechPullbackMap hf V V' hV p) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext a b h
    cases b with
    | zero =>
      have ha : q = a := by have := h.down; omega
      subst q
      funext α β
      exact (deRhamSecRes_secPullback hf _ _ _ _ p _).symm
    | succ b =>
      funext α β
      exact map_zero (deRhamMap (secPullback hf _) p)

private theorem doubleFamilyPullback_row {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (V' : Fin m → Y.Opens) (D' : Fin k → Y.Opens)
    (hV : ∀ i, V' i ≤ f ⁻¹ᵁ V i) (hD : ∀ j, D' j ≤ f ⁻¹ᵁ D j) (p : ℕ) :
    (doubleFamilyPullback hf V D V' D' hV hD p).totMap.comp (pureDoubleCechRowMap sX V D p) =
      (pureDoubleCechRowMap sY V' D' p).comp (familyCechPullbackMap hf D D' hD p) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext a b h
    cases a with
    | zero =>
      have hb : q = b := by have := h.down; omega
      subst q
      funext α β
      change deRhamMap (secPullback hf _) p ((-1 : ℤ) ^ (0 * b) • deRhamSecRes sX _ p (x β)) =
        (-1 : ℤ) ^ (0 * b) • deRhamSecRes sY _ p (deRhamMap (secPullback hf _) p (x β))
      rw [map_zsmul]
      congr 1
      exact (deRhamSecRes_secPullback hf _ _ _ _ p _).symm
    | succ a =>
      funext α β
      change deRhamMap (secPullback hf _) p ((-1 : ℤ) ^ ((a + 1) * b) • 0) =
        (-1 : ℤ) ^ ((a + 1) * b) • 0
      simp only [smul_zero, map_zero]

/-- Coefficient cover comparison commutes with geometric pullback along a morphism of schemes. -/
private theorem coefficientCoverEquiv_pullback {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (V' : Fin m → Y.Opens) (D' : Fin k → Y.Opens)
    (hV : ∀ i, V' i ≤ f ⁻¹ᵁ V i) (hD : ∀ j, D' j ≤ f ⁻¹ᵁ D j)
    (hVa : ∀ i, IsAffineOpen (V i)) (hDa : ∀ j, IsAffineOpen (D j))
    (hVa' : ∀ i, IsAffineOpen (V' i)) (hDa' : ∀ j, IsAffineOpen (D' j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (hcov' : ⨆ i, V' i = ⨆ j, D' j)
    (p : ℕ) (n : ℤ) (x : (cechCohomComplex sX V p).H n) :
    coefficientCoverEquiv sY V' D' hVa' hDa' hcov' p n
        ((familyCechPullbackMap hf V V' hV p).mapH n x) =
      (familyCechPullbackMap hf D D' hD p).mapH n
        (coefficientCoverEquiv sX V D hVa hDa hcov p n x) := by
  apply (commonCoverRow_isQuasiIso sY V' D' hVa' hDa' hcov' p n).injective
  rw [coefficientCoverEquiv_common]
  have hc := mapH_square _ _ _ _ (doubleFamilyPullback_col hf V D V' D' hV hD p) n x
  have hr := mapH_square _ _ _ _ (doubleFamilyPullback_row hf V D V' D' hV hD p) n
    (coefficientCoverEquiv sX V D hVa hDa hcov p n x)
  exact hc.symm.trans ((congrArg ((doubleFamilyPullback hf V D V' D' hV hD p).totMap.mapH n)
    (coefficientCoverEquiv_common sX V D hVa hDa hcov p n x).symm).trans hr)

private theorem basicOpenFam_pullback_le {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {W : X.Opens} {W' : Y.Opens} (hW : W' ≤ f ⁻¹ᵁ W)
    (t : Fin 3 → Sec sX W) (i : Fin 3) :
    basicOpenFam sY (secPullback hf hW ∘ t) i ≤ f ⁻¹ᵁ basicOpenFam sX t i := by
  change Y.basicOpen (secToΓ sY W' (secPullback hf hW (t i))) ≤
    f ⁻¹ᵁ X.basicOpen (secToΓ sX W (t i))
  change Y.basicOpen ((f.appLE W W' hW).hom (secToΓ sX W (t i))) ≤ _
  rw [Scheme.basicOpen_appLE]
  exact inf_le_right

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem principal_res_isUnit_local {S : Scheme} (s : S ⟶ Spec (CommRingCat.of K))
    {W U : S.Opens} (a : Sec s W) (hU : U ≤ S.basicOpen (secToΓ s W a)) :
    IsUnit (secRes s (hU.trans (S.basicOpen_le _)) a) := by
  have h : IsUnit (secRes s (S.basicOpen_le (secToΓ s W a)) a) :=
    S.toRingedSpace.isUnit_res_basicOpen (secToΓ s W a)
  have h' := h.map (secRes s hU).toRingHom
  change IsUnit (secRes s hU (secRes s (S.basicOpen_le (secToΓ s W a)) a)) at h'
  rw [← AlgHom.comp_apply, secRes_comp] at h'
  exact h'

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem secPullback_secRes {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {U U' : X.Opens} {T T' : Y.Opens}
    (hU : U' ≤ U) (hT : T' ≤ T) (h : T ≤ f ⁻¹ᵁ U) (h' : T' ≤ f ⁻¹ᵁ U') (a : Sec sX U) :
    secPullback hf h' (secRes sX hU a) = secRes sY hT (secPullback hf h a) := by
  change (X.presheaf.map (homOfLE hU).op ≫ f.appLE U' T' h').hom a =
    (f.appLE U T h ≫ Y.presheaf.map (homOfLE hT).op).hom a
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

attribute [local semireducible] KChainMap.mapH in
private theorem firstPowerCechClass_pullback {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {W : X.Opens} {W' : Y.Opens} (hW : W' ≤ f ⁻¹ᵁ W)
    (t : Fin 3 → Sec sX W) {p : ℕ} (ω : deRhamSec sX W p) :
    (familyCechPullbackMap hf (basicOpenFam sX t) (basicOpenFam sY (secPullback hf hW ∘ t))
        (basicOpenFam_pullback_le hf hW t) p).mapH 2
      (QcrGysinBTMatrixUnionDet.firstPowerCechClass sX t ω) =
      QcrGysinBTMatrixUnionDet.firstPowerCechClass sY (secPullback hf hW ∘ t)
        (deRhamMap (secPullback hf hW) p ω) := by
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext α
  let t' := secPullback hf hW ∘ t
  let hU := opensInter_le_of_le (basicOpenFam_le sX t) α
  let hU' := opensInter_le_of_le (basicOpenFam_le sY t') α
  let hPull := familyPullbackInter (basicOpenFam sX t) (basicOpenFam sY t') id
    (basicOpenFam_pullback_le hf hW t) α
  change deRhamMap (secPullback hf hPull) p
      ((secRes sX hU ((1 : Matrix (Fin 3) (Fin 3) (Sec sX W)).submatrix α id).det *
        ∏ i : Fin 3, Ring.inverse (secRes sX hU (t (α i)))) •
          deRhamSecRes sX hU p ω) =
    (secRes sY hU' ((1 : Matrix (Fin 3) (Fin 3) (Sec sY W')).submatrix α id).det *
      ∏ i : Fin 3, Ring.inverse (secRes sY hU' (t' (α i)))) •
        deRhamSecRes sY hU' p (deRhamMap (secPullback hf hW) p ω)
  rw [deRhamMap_smul, map_mul, map_prod]
  have hdet : secPullback hf hPull
      (secRes sX hU ((1 : Matrix (Fin 3) (Fin 3) (Sec sX W)).submatrix α id).det) =
      secRes sY hU' ((1 : Matrix (Fin 3) (Fin 3) (Sec sY W')).submatrix α id).det := by
    rw [secPullback_secRes hf hU hU' hW hPull]
    apply congrArg (secRes sY hU')
    change (secPullback hf hW).toRingHom ((1 : Matrix (Fin 3) (Fin 3) (Sec sX W)).submatrix α id).det = _
    rw [RingHom.map_det (secPullback hf hW).toRingHom]
    congr 1
    ext i j
    by_cases hij : α i = j
    · subst hij
      change (secPullback hf hW).toRingHom ((1 : Matrix (Fin 3) (Fin 3) (Sec sX W)) (α i) (α i)) =
        (1 : Matrix (Fin 3) (Fin 3) (Sec sY W')) (α i) (α i)
      simp only [Matrix.one_apply_eq, map_one]
    · change (secPullback hf hW).toRingHom ((1 : Matrix (Fin 3) (Fin 3) (Sec sX W)) (α i) j) =
        (1 : Matrix (Fin 3) (Fin 3) (Sec sY W')) (α i) j
      simp only [Matrix.one_apply_ne hij, map_zero]
  have hprod : (∏ i : Fin 3, secPullback hf hPull (Ring.inverse (secRes sX hU (t (α i))))) =
      ∏ i : Fin 3, Ring.inverse (secRes sY hU' (t' (α i))) := by
    apply Finset.prod_congr rfl
    intro i _
    have hu : IsUnit (secRes sX hU (t (α i))) :=
      principal_res_isUnit_local sX (t (α i)) (opensInter_le (basicOpenFam sX t) α i)
    change (secPullback hf hPull).toRingHom (Ring.inverse (secRes sX hU (t (α i)))) = _
    rw [hu.map_ringInverse (secPullback hf hPull).toRingHom]
    exact congrArg Ring.inverse (secPullback_secRes hf hU hU' hW hPull (t (α i)))
  rw [hdet, hprod, deRhamSecRes_secPullback hf hU hU' hPull hW p ω]

attribute [local semireducible] KChainMap.mapH in
private theorem augFixedPullback_colMap_eq {X : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {m : ℕ} (V : Fin m → X.Opens) (N : X.Opens)
    (x : coherentTwo sX V 3 N) :
    ((augFixedPullback (f := N.ι) (sX := sX) (sY := N.ι ≫ sX) rfl V (fun i ↦ N.ι ⁻¹ᵁ V i)
        (fun _ ↦ le_rfl) (Scheme.Opens.ι_preimage_self N).ge).colMap 3).mapH 3
        ((augCoherentEquiv sX V 3 N).symm x) =
      (augCoherentEquiv (N.ι ≫ sX) (fun i ↦ N.ι ⁻¹ᵁ V i) 3 ⊤).symm
        ((familyCechPullbackMap (f := N.ι) (sX := sX) (sY := N.ι ≫ sX) rfl
          (fixedFamily V N) (fixedFamily (fun i ↦ N.ι ⁻¹ᵁ V i) ⊤)
          (fun _ _y hy ↦ ⟨(Scheme.Opens.ι_preimage_self N).ge hy.1, hy.2⟩) 3).mapH 2 x) :=
  Quotient.inductionOn x fun _ ↦ rfl

attribute [local irreducible] KBicomplexHom.totMap cechObj cechObj.addCommGroup
  cechObj.module deRhamDiff augCoherentEquiv rowInsert cohomologyRow cohomologyRowMap
  augFixedBicomplex augFixedPullback positiveCoherentUnitCochain
  QcrGysinBTMatrixUnionDet.firstPowerCechClass QcrGysinBTMatrixUnionDet.genFracToPrincipalCech in
/-- Pulling `positiveCoherentUnitCochainOn` back along an affine open immersion
`N.ι : N.toScheme ⟶ X` yields the top-open `positiveCoherentUnitCochain`. -/
theorem augFixedPullback_positiveCoherentUnitCochainOn [CharZero K] {X : Scheme} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)}
    {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, IsAffineOpen (V i))
    {U N : X.Opens} (hN : IsAffineOpen N) (hcov : ⨆ i, V i = U)
    (t : Fin 3 → Sec sX N) (ht : N ⊓ U = ⨆ i, basicOpenFam sX t i)
    (hVN : ∀ i, IsAffineOpen (N.ι ⁻¹ᵁ V i))
    (hcovN : ⨆ i, N.ι ⁻¹ᵁ V i = N.ι ⁻¹ᵁ U)
    (htN : (⊤ : N.toScheme.Opens) ⊓ (N.ι ⁻¹ᵁ U) =
      ⨆ i, basicOpenFam (N.ι ≫ sX) (openTopSectionMap sX le_rfl ∘ t) i) :
    (cohomologyRowMap (augFixedPullback (f := N.ι) (sX := sX) (sY := N.ι ≫ sX) rfl V
        (fun i ↦ N.ι ⁻¹ᵁ V i) (fun _ ↦ le_rfl) (Scheme.Opens.ι_preimage_self N).ge) 3).totMap.f 6
      (positiveCoherentUnitCochainOn sX V hV hN hcov t ht) =
      positiveCoherentUnitCochain (N.ι ≫ sX) (fun i ↦ N.ι ⁻¹ᵁ V i) hVN
        (regularImmersion_isAffineOpen_top hN) hcovN (openTopSectionMap sX le_rfl ∘ t) htN := by
  let sN := N.ι ≫ sX
  let VN := fun i ↦ N.ι ⁻¹ᵁ V i
  let tN := openTopSectionMap sX le_rfl ∘ t
  let hTop := regularImmersion_isAffineOpen_top hN
  have hFix : ∀ i, fixedFamily VN ⊤ i ≤ N.ι ⁻¹ᵁ fixedFamily V N i :=
    fun _ _y hy ↦ ⟨(Scheme.Opens.ι_preimage_self N).ge hy.1, hy.2⟩
  rw [← positiveCoherentUnitCochainOn_top sN VN hVN hcovN hTop tN htN]
  refine (rowInsert_natural (augFixedPullback (f := N.ι) (sX := sX) (sY := sN) rfl V VN
      (fun _ ↦ le_rfl) (Scheme.Opens.ι_preimage_self N).ge) 3 6 rfl
      ((augCoherentEquiv sX V 3 N).symm
        (positiveCoherentChartMap sX V hV hN hcov t ht 0 (QcrGysinBTCoherentRow.deRhamOne (K := K))))).trans ?_
  rw [augFixedPullback_colMap_eq V N]
  apply congrArg (rowInsert (augFixedBicomplex sN VN ⊤) 3 6 rfl)
  apply congrArg (augCoherentEquiv sN VN 3 ⊤).symm
  have hpos : (familyCechPullbackMap (f := N.ι) (sX := sX) (sY := sN) rfl
        (fixedFamily V N) (fixedFamily VN ⊤) hFix 3).mapH 2
        (principalToCoherentTwo sX V hV hN hcov t ht 3
          (QcrGysinBTMatrixUnionDet.firstPowerCechClass sX t
            (QcrGysinBTCoherentRow.normalWedge t))) =
      principalToCoherentTwo sN VN hVN hTop hcovN tN htN 3
        (QcrGysinBTMatrixUnionDet.firstPowerCechClass sN tN
          (QcrGysinBTCoherentRow.normalWedge tN)) := by
    have hcov_eq := coefficientCoverEquiv_pullback (f := N.ι) (sX := sX) (sY := sN) rfl
      (basicOpenFam sX t) (fixedFamily V N) (basicOpenFam sN tN) (fixedFamily VN ⊤)
      (basicOpenFam_pullback_le (f := N.ι) rfl (Scheme.Opens.ι_preimage_self N).ge t)
      hFix
      (fun i ↦ hN.basicOpen (secToΓ sX N (t i))) (fun i ↦ hN.inf (hV i))
      (fun i ↦ hTop.basicOpen (secToΓ sN ⊤ (tN i))) (fun i ↦ hTop.inf (hVN i))
      (ht.symm.trans (fixedFamily_union V hcov).symm)
      (htN.symm.trans (fixedFamily_union VN hcovN).symm)
      3 2 (QcrGysinBTMatrixUnionDet.firstPowerCechClass sX t (QcrGysinBTCoherentRow.normalWedge t))
    have hfirst := (firstPowerCechClass_pullback (f := N.ι) rfl (Scheme.Opens.ι_preimage_self N).ge t
      (QcrGysinBTCoherentRow.normalWedge t)).trans
      (congrArg (QcrGysinBTMatrixUnionDet.firstPowerCechClass sN tN)
        (deRhamMap_normalWedge (openTopSectionMap sX le_rfl) t))
    exact hcov_eq.symm.trans (congrArg (principalToCoherentTwo sN VN hVN hTop hcovN tN htN 3) hfirst)
  have h1 : QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo sX V hV hN hcov t ht 3
        (positiveNormalRowMap t 0 (QcrGysinBTCoherentRow.deRhamOne (K := K))) =
      -(principalToCoherentTwo sX V hV hN hcov t ht 3
        (QcrGysinBTMatrixUnionDet.firstPowerCechClass sX t
          (QcrGysinBTCoherentRow.normalWedge t))) := by
    rw [positiveNormalRowMap_one, map_neg, ← genFracToCoherentTwo_eq sX hN t 3 V hV hcov ht]
    change -(principalToCoherentTwo sX V hV hN hcov t ht 3
      (QcrGysinBTMatrixUnionDet.genFracToPrincipalCech sX hN t 3
        (QcrGysinBTMonicFractions.genFrac (QcrGysinBTCoherentRow.normalWedge t) t))) = _
    rw [QcrGysinBTMatrixUnionDet.genFracToPrincipalCech_genFrac]
  have h2 : QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo sN VN hVN hTop hcovN tN htN 3
        (positiveNormalRowMap tN 0 (QcrGysinBTCoherentRow.deRhamOne (K := K))) =
      -(principalToCoherentTwo sN VN hVN hTop hcovN tN htN 3
        (QcrGysinBTMatrixUnionDet.firstPowerCechClass sN tN
          (QcrGysinBTCoherentRow.normalWedge tN))) := by
    rw [positiveNormalRowMap_one, map_neg, ← genFracToCoherentTwo_eq sN hTop tN 3 VN hVN hcovN htN]
    change -(principalToCoherentTwo sN VN hVN hTop hcovN tN htN 3
      (QcrGysinBTMatrixUnionDet.genFracToPrincipalCech sN hTop tN 3
        (QcrGysinBTMonicFractions.genFrac (QcrGysinBTCoherentRow.normalWedge tN) tN))) = _
    rw [QcrGysinBTMatrixUnionDet.genFracToPrincipalCech_genFrac]
  exact (congrArg ((familyCechPullbackMap (f := N.ι) (sX := sX) (sY := sN) rfl
      (fixedFamily V N) (fixedFamily VN ⊤) hFix 3).mapH 2) h1).trans
    ((map_neg ((familyCechPullbackMap (f := N.ι) (sX := sX) (sY := sN) rfl
      (fixedFamily V N) (fixedFamily VN ⊤) hFix 3).mapH 2) _).trans
      ((congrArg Neg.neg hpos).trans h2.symm))

end CoefficientPullback

section ChartOneOpen

variable (k : Fin curveCover.m)

/-- The top open of an affine incidence chart is affine. -/
theorem chartTop_isAffine : IsAffineOpen (⊤ : (chartOpen k).toScheme.Opens) :=
  regularImmersion_isAffineOpen_top (curveCover.isAffine k)

/-- The one-open cover of an affine incidence chart. -/
def chartSingleCover : FinAffineCover (chartOpen k).toScheme :=
  singleOpenCover (chartTop_isAffine k)

/-- The complement affine cover on an incidence chart. -/
def chartComplementCover : FinAffineCover (chartComplement k).toScheme :=
  complementCover (chartComplement k) (chartFamily k) (chartFamily_le k)
    (chartFamily_affine k) (chartFamily_covers k)

private theorem chartSource_top_isAffine : IsAffineOpen (⊤ : (chartSource k).Opens) :=
  regularImmersion_isAffineOpen_top ((curveCover.isAffine k).preimage iC)

private theorem chartSourceCoverNonempty : Nonempty (FinAffineCover (chartSource k)) :=
  ⟨singleOpenCover (chartSource_top_isAffine k)⟩

private theorem chartSource_cover_isAffine (i : Fin curveCover.m) :
    IsAffineOpen (chartImmersion k ⁻¹ᵁ (chartCover k).open_ i) := by
  have heq : chartImmersion k ⁻¹ᵁ (chartCover k).open_ i =
      (iC ⁻¹ᵁ chartOpen k).ι ⁻¹ᵁ (iC ⁻¹ᵁ curveCover.open_ i) := by
    change chartImmersion k ⁻¹ᵁ ((chartOpen k).ι ⁻¹ᵁ curveCover.open_ i) = _
    rw [← Scheme.Hom.comp_preimage, ← chart_square, Scheme.Hom.comp_preimage]
  rw [heq]
  have h := (((curveCover.isAffine k).preimage iC).inf ((curveCover.isAffine i).preimage iC)).preimage_of_isOpenImmersion
    (iC ⁻¹ᵁ chartOpen k).ι (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_left)
  simpa only [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq] using h

private theorem chartSource_single_isAffine (_ : Fin 1) :
    IsAffineOpen (chartImmersion k ⁻¹ᵁ (⊤ : (chartOpen k).toScheme.Opens)) := by
  rw [Scheme.Hom.preimage_top]
  exact chartSource_top_isAffine k

private theorem chartSource_single_covers :
    (⨆ _ : Fin 1, chartImmersion k ⁻¹ᵁ (⊤ : (chartOpen k).toScheme.Opens)) = ⊤ := by
  simp only [Scheme.Hom.preimage_top, iSup_const]

/-- The pulled-back generators on an affine incidence chart viewed as an affine scheme. -/
def chartGenerators (c : CurveDifferentialChart (chartOpen k)) : Fin 3 → Sec (chartBase k) ⊤ :=
  openTopSectionMap sAmbientXL le_rfl ∘ c.generators

theorem chartGenerators_complement (c : CurveDifferentialChart (chartOpen k)) :
    (⊤ : (chartOpen k).toScheme.Opens) ⊓ chartComplement k =
      ⨆ i, basicOpenFam (chartBase k) (chartGenerators k c) i := by
  rw [top_inf_eq]
  exact (pullback_generators_complement (chartBase k) sAmbientXL (chartOpen k).ι rfl
    (fun x _ ↦ x.property) c.generators
    (curveComplement_eq_basicOpenSup_of_span _ c.isAffine c.generators c.ideal_eq)).symm

theorem chartGenerators_opensRange (c : CurveDifferentialChart (chartOpen k)) :
    basicOpenSup (chartBase k) (chartGenerators k c) = (chartComplement k).ι.opensRange :=
  (chartGenerators_complement k c).symm.trans
    ((top_inf_eq _).trans (Scheme.Opens.opensRange_ι (chartComplement k)).symm)

private theorem chartAugColumn_isQuasiIso {T : ambientXL.Opens} (hT : T ≤ chartOpen k)
    {T' : (chartOpen k).toScheme.Opens} (hTeq : T' = (chartOpen k).ι ⁻¹ᵁ T)
    (hTle : T' ≤ (chartOpen k).ι ⁻¹ᵁ T) (a : ℕ) :
    ((augFixedPullback (f := (chartOpen k).ι) (sX := sAmbientXL) (sY := chartBase k) rfl
        CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl) hTle).colMap a).IsQuasiIso := by
  subst T'
  apply isQuasiIso_of_degreewise_bijective
  intro q
  cases q with
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[GenericField] PUnit)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat q =>
    cases q with
    | zero => exact openForms_bijective sAmbientXL (chartOpen k) hT rfl le_rfl a
    | succ q =>
      change Function.Bijective (Pi.map fun β ↦
        deRhamMap (secPullback (f := (chartOpen k).ι) (sY := sAmbientXL) rfl _) a)
      apply Function.Bijective.piMap
      intro β
      exact openForms_bijective sAmbientXL (chartOpen k)
        ((opensInter_le _ β 0).trans (inf_le_left.trans hT))
        ((congrArg (fun F : Fin CW.m → (chartOpen k).toScheme.Opens ↦ opensInter F β)
          (funext fun i ↦ (Scheme.Hom.preimage_inf (chartOpen k).ι).symm)).trans
            (preimageInter (chartOpen k).ι (fixedFamily CW.toAmbient T) β)) _ a

/-- Outer concentration on the inverse-image cover of a regular incidence chart. -/
theorem chartCoverOuterConcentrated (c : CurveDifferentialChart (chartOpen k)) :
    OuterConcentrated (chartBase k) (chartFamily k) (chartCover k).open_ := by
  intro b α a d hd
  have hsub : Subsingleton ((augFixedColumn sAmbientXL CW.toAmbient a
      (opensInter (chartAmbientFamily k) α)).H d) :=
    concentrated_of_regularData (chartAmbientInter_affine k b α)
      (chartAmbientRegular k c (chartAmbientFamily k) (fun _ ↦ inf_le_left)
        (chartAmbientInter_affine k) b α) a d hd
  have heq : opensInter (chartCover k).open_ α =
      (chartOpen k).ι ⁻¹ᵁ opensInter (chartAmbientFamily k) α :=
    (congrArg (fun F : Fin curveCover.m → (chartOpen k).toScheme.Opens ↦ opensInter F α)
      (chartCover_family k).symm).trans (preimageInter (chartOpen k).ι (chartAmbientFamily k) α)
  have hq := chartAugColumn_isQuasiIso k ((opensInter_le _ α 0).trans inf_le_left) heq heq.le a
  exact @Equiv.subsingleton _ _ (hq.equiv d).symm.toEquiv hsub

/-- Outer concentration on the one-open cover of a regular incidence chart. -/
theorem chartOneOpenConcentrated (c : CurveDifferentialChart (chartOpen k)) :
    OuterConcentrated (chartBase k) (chartFamily k) (fun _ : Fin 1 ↦ ⊤) := by
  intro b α a d hd
  have hAff : ∀ b' (α' : Fin (b' + 1) → Fin 1), IsAffineOpen (opensInter (fun _ : Fin 1 ↦ chartOpen k) α') :=
    fun _ _ ↦ by simpa only [opensInter, iInf_const] using curveCover.isAffine k
  have hsub : Subsingleton ((augFixedColumn sAmbientXL CW.toAmbient a
      (opensInter (fun _ : Fin 1 ↦ chartOpen k) α)).H d) :=
    concentrated_of_regularData (hAff b α)
      (chartAmbientRegular k c (fun _ : Fin 1 ↦ chartOpen k) (fun _ ↦ le_rfl) hAff b α) a d hd
  have heq : opensInter (fun _ : Fin 1 ↦ (⊤ : (chartOpen k).toScheme.Opens)) α =
      (chartOpen k).ι ⁻¹ᵁ opensInter (fun _ : Fin 1 ↦ chartOpen k) α := by
    simp only [opensInter, iInf_const, Scheme.Opens.ι_preimage_self]
  have hq := chartAugColumn_isQuasiIso k (opensInter_le _ α 0) heq heq.le a
  exact @Equiv.subsingleton _ _ (hq.equiv d).symm.toEquiv hsub

private theorem chartOneOpen_family :
    (fun _ : Fin 1 ↦ (chartOpen k).ι ⁻¹ᵁ chartOpen k) = (fun _ : Fin 1 ↦ (⊤ : (chartOpen k).toScheme.Opens)) :=
  funext fun _ ↦ Scheme.Opens.ι_preimage_self (chartOpen k)

private theorem chartOneOpen_inter_affine (b : ℕ) (α : Fin (b + 1) → Fin 1) :
    IsAffineOpen (opensInter (fun _ : Fin 1 ↦ chartOpen k) α) := by
  simpa only [opensInter, iInf_const] using curveCover.isAffine k

/-- The transported intersection normal data on the one-open cover of a regular chart. -/
def chartOneOpenNormalData (c : CurveDifferentialChart (chartOpen k)) :
    IntersectionNormalData (chartBase k) (chartFamily k) (chartImmersion k) (fun _ : Fin 1 ↦ ⊤) :=
  chartOneOpen_family k ▸ chartRestrictedData k c (fun _ : Fin 1 ↦ chartOpen k)
    (fun _ ↦ le_rfl) (chartOneOpen_inter_affine k)

private theorem chartRestrictedData_compatible_family
    (c : CurveDifferentialChart (chartOpen k))
    {l₁ l₂ : ℕ} (A₁ : Fin l₁ → ambientXL.Opens) (A₂ : Fin l₂ → ambientXL.Opens)
    (hA₁ : ∀ i, A₁ i ≤ chartOpen k) (hA₂ : ∀ i, A₂ i ≤ chartOpen k)
    (hAff₁ : ∀ b (α : Fin (b + 1) → Fin l₁), IsAffineOpen (opensInter A₁ α))
    (hAff₂ : ∀ b (α : Fin (b + 1) → Fin l₂), IsAffineOpen (opensInter A₂ α))
    (T₁ : Fin l₁ → (chartOpen k).toScheme.Opens) (T₂ : Fin l₂ → (chartOpen k).toScheme.Opens)
    (he₁ : (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A₁ i) = T₁)
    (he₂ : (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A₂ i) = T₂)
    (ρ : Fin l₂ → Fin l₁) (hρ : ∀ i, A₂ i ≤ A₁ (ρ i))
    (hρT : ∀ i, T₂ i ≤ T₁ (ρ i)) :
    (he₁ ▸ chartRestrictedData k c A₁ hA₁ hAff₁).Compatible
      (he₂ ▸ chartRestrictedData k c A₂ hA₂ hAff₂) ρ hρT := by
  subst T₁
  subst T₂
  exact transportIntersectionSectionData_compatible (chartSourcePullback k) (chartTargetPullback k)
    A₁ (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A₁ i) (fun _ ↦ le_rfl)
    (chartInter_reflect k A₁ hA₁) (chartSource_bijective k A₁ hA₁)
    A₂ (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A₂ i) (fun _ ↦ le_rfl)
    (chartInter_reflect k A₂ hA₂) (chartSource_bijective k A₂ hA₂)
    (chartAmbientData k c A₁ hA₁ hAff₁) (chartAmbientData k c A₂ hA₂ hAff₂)
    ρ hρ hρT
    (regularIntersectionNormalData_compatible ambientMatrixInvariant A₁ A₂ hAff₁ hAff₂
      (chartAmbientRegular k c A₁ hA₁ hAff₁) (chartAmbientRegular k c A₂ hA₂ hAff₂) ρ hρ)

/-- The one-open and inverse-image chart normal data are compatible under refinement. -/
theorem chartOneOpenNormalData_compatible (c : CurveDifferentialChart (chartOpen k)) :
    (chartOneOpenNormalData k c).Compatible (chartCoverNormalData k c)
      (fun _ ↦ 0) (fun _ ↦ le_top) :=
  chartRestrictedData_compatible_family k c
    (fun _ : Fin 1 ↦ chartOpen k) (chartAmbientFamily k)
    (fun _ ↦ le_rfl) (fun _ ↦ inf_le_left)
    (chartOneOpen_inter_affine k) (chartAmbientInter_affine k)
    (fun _ : Fin 1 ↦ ⊤) (chartCover k).open_
    (chartOneOpen_family k) (chartCover_family k)
    (fun _ ↦ 0) (fun _ ↦ inf_le_left) (fun _ ↦ le_top)

private theorem chartOneOpenUnitCochain_eq_pullback
    (c : CurveDifferentialChart (chartOpen k))
    (A : Fin 1 → ambientXL.Opens) (hA : ∀ i, A i ≤ chartOpen k)
    (hAff : ∀ b (α : Fin (b + 1) → Fin 1), IsAffineOpen (opensInter A α))
    (T : Fin 1 → (chartOpen k).toScheme.Opens)
    (he : (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) = T)
    (hT : opensInter T (fun _ ↦ 0) = ⊤)
    (hTopA : (⊤ : (chartOpen k).toScheme.Opens) ≤ (chartOpen k).ι ⁻¹ᵁ opensInter A (fun _ ↦ 0)) :
    ((((augSections (chartBase k) (chartFamily k)).row 3).total.sections 6).res hT.ge)
      ((he ▸ chartRestrictedData k c A hA hAff).map 0 0 (fun _ ↦ 0)
        (QcrGysinBTCoherentRow.deRhamOne (K := GenericField))) =
    (cohomologyRowMap (augFixedPullback (f := (chartOpen k).ι) (sX := sAmbientXL)
        (sY := chartBase k) rfl CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl) hTopA) 3).totMap.f 6
      ((chartAmbientData k c A hA hAff).map 0 0 (fun _ ↦ 0)
        (QcrGysinBTCoherentRow.deRhamOne (K := GenericField))) := by
  subst T
  let hVia := familyPullbackInter (q := 0) A (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i) id (fun _ ↦ le_rfl) (fun _ ↦ 0)
  let e := sourceSlotEquiv (chartSourcePullback k) A (fun i ↦ (chartOpen k).ι ⁻¹ᵁ A i)
    (fun _ ↦ le_rfl) (chartSource_bijective k A hA) 0 0 (fun _ ↦ 0)
  have he1 : e.symm (QcrGysinBTCoherentRow.deRhamOne (K := GenericField)) =
      QcrGysinBTCoherentRow.deRhamOne (K := GenericField) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (deRhamMap_one _).symm
  change ((((augSections (chartBase k) (chartFamily k)).row 3).total.sections 6).res hT.ge)
      ((chartTargetPullback k).app 0 hVia
        ((chartAmbientData k c A hA hAff).map 0 0 (fun _ ↦ 0)
          (e.symm (QcrGysinBTCoherentRow.deRhamOne (K := GenericField))))) = _
  rw [he1]
  have hnat := (chartTargetPullback k).natural 0 (le_refl (opensInter A (fun _ ↦ 0))) hT.ge hVia hTopA
    ((chartAmbientData k c A hA hAff).map 0 0 (fun _ ↦ 0)
      (QcrGysinBTCoherentRow.deRhamOne (K := GenericField)))
  exact hnat.trans (congrArg ((chartTargetPullback k).app 0 hTopA)
    (((normalTarget sAmbientXL CW.toAmbient).sections 0).res_id _ _))

private theorem chartComplementEq {W : ambientXL.Opens} (c : CurveDifferentialChart W) :
    W ⊓ U_C = ⨆ i, basicOpenFam normalBase c.generators i :=
  (inf_comm W U_C).trans
    (curveComplement_eq_basicOpenSup_of_span W c.isAffine c.generators c.ideal_eq)

private theorem chartAmbientOneOpen_unit (c : CurveDifferentialChart (chartOpen k)) :
    (cohomologyRowMap (augFixedPullback (f := (chartOpen k).ι) (sX := sAmbientXL)
        (sY := chartBase k) rfl CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl)
        (by
          have : opensInter (q := 0) (fun _ : Fin 1 ↦ chartOpen k) (fun _ ↦ 0) = chartOpen k := by
            simp only [opensInter, iInf_const]
          rw [this]
          exact (Scheme.Opens.ι_preimage_self (chartOpen k)).ge)) 3).totMap.f 6
      ((chartAmbientData k c (fun _ : Fin 1 ↦ chartOpen k) (fun _ ↦ le_rfl)
        (chartOneOpen_inter_affine k)).map 0 0 (fun _ ↦ 0)
        (QcrGysinBTCoherentRow.deRhamOne (K := GenericField))) =
    positiveCoherentUnitCochain (chartBase k) (chartFamily k) (chartFamily_affine k)
      (chartTop_isAffine k) (chartFamily_covers k) (chartGenerators k c)
      (chartGenerators_complement k c) := by
  have hW : opensInter (q := 0) (fun _ : Fin 1 ↦ chartOpen k) (fun _ ↦ 0) = chartOpen k := by
    simp only [opensInter, iInf_const]
  let c' : CurveDifferentialChart (opensInter (q := 0) (fun _ : Fin 1 ↦ chartOpen k) (fun _ ↦ 0)) := hW.symm ▸ c
  have hunit : (chartAmbientData k c (fun _ : Fin 1 ↦ chartOpen k) (fun _ ↦ le_rfl)
      (chartOneOpen_inter_affine k)).map 0 0 (fun _ ↦ 0)
      (QcrGysinBTCoherentRow.deRhamOne (K := GenericField)) =
      positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine c'.isAffine
        CW.toAmbient_iSup c'.generators (chartComplementEq c') :=
    QcrGysinBTGlobalOuterNormal.positiveCoherentNormalMap_one ambientMatrixInvariant c'
  rw [hunit]
  have htransport : ∀ (W : ambientXL.Opens) (he : W = chartOpen k) (d : CurveDifferentialChart W)
      (hd : d = he.symm ▸ c) (hTopW : (⊤ : (chartOpen k).toScheme.Opens) ≤ (chartOpen k).ι ⁻¹ᵁ W),
      (cohomologyRowMap (augFixedPullback (f := (chartOpen k).ι) (sX := sAmbientXL)
          (sY := chartBase k) rfl CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl) hTopW) 3).totMap.f 6
        (positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine d.isAffine
          CW.toAmbient_iSup d.generators (chartComplementEq d)) =
      positiveCoherentUnitCochain (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartFamily_covers k) (chartGenerators k c)
        (chartGenerators_complement k c) := by
    intro W he d hd hTopW
    subst he
    subst d
    exact augFixedPullback_positiveCoherentUnitCochainOn (sX := sAmbientXL)
      CW.toAmbient CW.toAmbient_isAffine c.isAffine CW.toAmbient_iSup c.generators
      (chartComplementEq c) (chartFamily_affine k) (chartFamily_covers k)
      (chartGenerators_complement k c)
  exact htransport _ hW c' rfl _

/-- The one-open intersection unit class on a regular chart is precisely the
frozen positive coherent unit class. -/
theorem oneOpenIntersectionUnitClass_chartOneOpenNormalData
    (c : CurveDifferentialChart (chartOpen k)) :
    QcrGysinBTGlobalOuterUnitEnd.oneOpenIntersectionUnitClass (chartOneOpenNormalData k c) =
      positiveCoherentUnitClass (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartFamily_covers k) (chartGenerators k c)
        (chartGenerators_complement k c) := by
  rw [positiveCoherentUnitClass_representative]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact (chartOneOpenUnitCochain_eq_pullback k c (fun _ : Fin 1 ↦ chartOpen k)
    (fun _ ↦ le_rfl) (chartOneOpen_inter_affine k) (fun _ : Fin 1 ↦ ⊤)
    (chartOneOpen_family k) (by simp only [opensInter, iInf_const])
    (by
      have : opensInter (q := 0) (fun _ : Fin 1 ↦ chartOpen k) (fun _ ↦ 0) = chartOpen k := by
        simp only [opensInter, iInf_const]
      rw [this]
      exact (Scheme.Opens.ι_preimage_self (chartOpen k)).ge)).trans
    (chartAmbientOneOpen_unit k c)

end ChartOneOpen

section ChartSupportIdentification

private abbrev curveChartSystem := affineIntersectionCoverSystem curveCover
private abbrev curveComplementSystem := curveChartSystem.complementSystem U_C CW
private abbrev curveSupportInclusion := finiteAffineSupportInclusion curveCover U_C CW

variable (k : Fin curveCover.m)

/-- Canonical isomorphism between the lattice chart open and `chartOpen k`. -/
def chartSupportXIso :
    (curveChartSystem.open_ (affineChartLabel curveCover k)).toScheme ≅ (chartOpen k).toScheme :=
  IsOpenImmersion.isoOfRangeEq
    (curveChartSystem.open_ (affineChartLabel curveCover k)).ι (chartOpen k).ι (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
          ← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]
      exact congrArg SetLike.coe (affineIntersection_open_chart curveCover k))

theorem chartSupportXIso_hom_ι :
    (chartSupportXIso k).hom ≫ (chartOpen k).ι =
      (curveChartSystem.open_ (affineChartLabel curveCover k)).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Canonical isomorphism between the lattice complement open and `chartComplement k`. -/
def chartSupportUIso :
    (curveComplementSystem.open_ (affineChartLabel curveCover k)).toScheme ≅
      (chartComplement k).toScheme :=
  IsOpenImmersion.isoOfRangeEq
    (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι
    ((chartComplement k).ι ≫ (chartOpen k).ι) (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
          ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp,
          Scheme.Opens.opensRange_ι, Scheme.Hom.image_preimage_eq_opensRange_inf,
          Scheme.Opens.opensRange_ι, inf_comm]
      exact congrArg (fun O : ambientXL.Opens ↦ ((U_C ⊓ O : ambientXL.Opens) : Set ambientXL))
        (affineIntersection_open_chart curveCover k))

theorem chartSupportUIso_hom_ι :
    (chartSupportUIso k).hom ≫ (chartComplement k).ι ≫ (chartOpen k).ι =
      (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem chartSupportIso_square :
    (chartSupportUIso k).hom ≫ (chartComplement k).ι =
      ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k)) ≫
        (chartSupportXIso k).hom := by
  apply (cancel_mono (chartOpen k).ι).mp
  rw [Category.assoc, chartSupportUIso_hom_ι, Category.assoc, chartSupportXIso_hom_ι,
      Scheme.homOfLE_ι]

private theorem chartSupportUIso_hom_base :
    (chartSupportUIso k).hom ≫ ((chartComplement k).ι ≫ chartBase k) =
      (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL := by
  dsimp only [chartBase]
  rw [← Category.assoc (chartComplement k).ι, ← Category.assoc, chartSupportUIso_hom_ι]

/-- Canonical identification of the chart supported cohomology group with the
finite-affine-gluing chart slot `Support sAmbientXL (affineChartLabel curveCover k)`. -/
def chartSupportEquiv (n : ℤ) :=
  H_dR_support_iso
    (sX₁ := (curveChartSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL)
    (sX₂ := chartBase k)
    (sU₁ := (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL)
    (sU₂ := (chartComplement k).ι ≫ chartBase k)
    (j₁ := ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k)))
    (j₂ := (chartComplement k).ι)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
    (chartSupportXIso k) (chartSupportUIso k)
    (by rw [← Category.assoc, chartSupportXIso_hom_ι])
    (chartSupportUIso_hom_base k)
    (chartSupportIso_square k)
    ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩ ⟨chartSingleCover k⟩
    ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩ ⟨chartComplementCover k⟩ n

attribute [local irreducible] cechDeRhamComplex pullbackChainMap KBicomplex.tot
  cechObj cechObj.addCommGroup cechObj.module deRhamDiff in
private theorem inclusion_supportRestrict_eq {K : Type} [CommRing K] {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] [OrderTop L]
    {D E : AffineOpenCoverSystem X L} (j : D.Inclusion E)
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : L} (h : V ≤ U) (n : ℤ)
    (x : j.Support sX U n) :
    j.supportRestrict sX h n x =
      supportMapOfCovers
        (sX₁ := (D.open_ U).ι ≫ sX) (sX₂ := (D.open_ V).ι ≫ sX)
        (sU₁ := (E.open_ U).ι ≫ sX) (sU₂ := (E.open_ V).ι ≫ sX)
        (j₁ := X.homOfLE (j.open_le U)) (j₂ := X.homOfLE (j.open_le V))
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        ⟨D.cover U⟩ ⟨E.cover U⟩ ⟨D.cover V⟩ ⟨E.cover V⟩
        (D.cover U) (E.cover U) (D.cover V) (E.cover V)
        j.index (j.cover_le U) j.index (j.cover_le V)
        (pullbackChainMap (f := X.homOfLE (OrderHomClass.mono D.open_ h))
          (sX := (D.open_ V).ι ≫ sX) (sY := (D.open_ U).ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι])
          (D.cover V) (D.cover U) id (D.cover_restrict_le h))
        (pullbackChainMap (f := X.homOfLE (OrderHomClass.mono E.open_ h))
          (sX := (E.open_ V).ι ≫ sX) (sY := (E.open_ U).ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι])
          (E.cover V) (E.cover U) id (E.cover_restrict_le h))
        ((j.chainMap sX).comm h) n x := rfl

attribute [local irreducible] cechDeRhamComplex pullbackChainMap supportMapOfCovers in
/-- Under `chartSupportEquiv`, the geometric family pullback `supportPullbackOfFamilies`
is precisely the canonical chart restriction `finiteAffineSupportRestrict`. -/
theorem chartSupportEquiv_comp_supportPullbackOfFamilies
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (n : ℤ) (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC n) :
    chartSupportEquiv k n
        (supportPullbackOfFamilies (f := (chartOpen k).ι) rfl
          CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl)
          curveCover (chartCover k) id (fun _ ↦ le_rfl)
          ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i)) hρ
          U_C (chartComplement k) CW.toAmbient_isAffine (chartFamily_affine k)
          CW.toAmbient_le (chartFamily_le k) CW.toAmbient_iSup (chartFamily_covers k)
          hAmbient hUC ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ n z) =
      finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC n k z := by
  let gChart : (chartComplement k).toScheme ⟶ U_C.toScheme :=
    (chartOpen k).ι.resLE U_C (chartComplement k) le_rfl
  have hgChart_ι : gChart ≫ U_C.ι = (chartComplement k).ι ≫ (chartOpen k).ι :=
    Scheme.Hom.resLE_comp_ι (chartOpen k).ι le_rfl
  have hgChart : gChart ≫ (U_C.ι ≫ sAmbientXL) = (chartComplement k).ι ≫ chartBase k := by
    rw [← Category.assoc, hgChart_ι, Category.assoc]
  let fL := (chartSupportXIso k).hom ≫ (chartOpen k).ι
  let gL := (chartSupportUIso k).hom ≫ gChart
  have hfL : fL = (curveChartSystem.open_ (affineChartLabel curveCover k)).ι :=
    chartSupportXIso_hom_ι k
  have hgL_ι : gL ≫ U_C.ι = (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι := by
    rw [Category.assoc, hgChart_ι, chartSupportUIso_hom_ι]
  have hfL_s : fL ≫ sAmbientXL =
      (curveChartSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL := by
    rw [hfL]
  have hgL_s : gL ≫ (U_C.ι ≫ sAmbientXL) =
      (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL := by
    rw [← Category.assoc, hgL_ι]
  have hgeomL : gL ≫ U_C.ι =
      ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k)) ≫ fL := by
    rw [hgL_ι, hfL, Scheme.homOfLE_ι]
  have hjChart : ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k)) ≫
      ((curveChartSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL) =
      (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  have heXChart : (chartSupportXIso k).hom ≫ chartBase k =
      (curveChartSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL := by
    rw [← Category.assoc, chartSupportXIso_hom_ι]
  have heUChart : (chartSupportUIso k).hom ≫ ((chartComplement k).ι ≫ chartBase k) =
      (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL :=
    chartSupportUIso_hom_base k
  -- Express LHS as a single `supportMapOfCovers` for `(fL, gL)`
  let CU_X := complementCover U_C CW.toAmbient CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup
  let CU_Y := complementCover (chartComplement k) (chartFamily k) (chartFamily_le k)
    (chartFamily_affine k) (chartFamily_covers k)
  let CX_L : FinAffineCover (curveChartSystem.open_ (affineChartLabel curveCover k)).toScheme :=
    { m := (chartCover k).m
      open_ := fun i ↦ (chartSupportXIso k).hom ⁻¹ᵁ (chartCover k).open_ i
      isAffine := fun i ↦ ((chartCover k).isAffine i).preimage (chartSupportXIso k).hom
      covers := by rw [← Scheme.Hom.preimage_iSup, (chartCover k).covers, Scheme.Hom.preimage_top] }
  let CU_L : FinAffineCover (curveComplementSystem.open_ (affineChartLabel curveCover k)).toScheme :=
    { m := CU_Y.m
      open_ := fun i ↦ (chartSupportUIso k).hom ⁻¹ᵁ CU_Y.open_ i
      isAffine := fun i ↦ (CU_Y.isAffine i).preimage (chartSupportUIso k).hom
      covers := by rw [← Scheme.Hom.preimage_iSup, CU_Y.covers, Scheme.Hom.preimage_top] }
  have hρL : ∀ i, CU_L.open_ i ≤
      ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k)) ⁻¹ᵁ CX_L.open_ (ρ i) := by
    intro i y hy
    change (chartSupportXIso k).hom (ambientXL.homOfLE _ y) ∈ (chartCover k).open_ (ρ i)
    rw [← Scheme.Hom.comp_apply, ← chartSupportIso_square k, Scheme.Hom.comp_apply]
    exact (chartOpen k).ι.preimage_mono (hρ i) hy
  have hW_g : ∀ i, CU_Y.open_ i ≤ gChart ⁻¹ᵁ CU_X.open_ i := fun i y hy ↦ by
    change U_C.ι (gChart y) ∈ CW.toAmbient i
    rw [← Scheme.Hom.comp_apply, hgChart_ι, Scheme.Hom.comp_apply]
    exact hy
  have hL_X : ∀ i, CX_L.open_ i ≤ fL ⁻¹ᵁ curveCover.open_ i := fun _ _ hy ↦ hy
  have hL_U : ∀ i, CU_L.open_ i ≤ gL ⁻¹ᵁ CU_X.open_ i := fun i _ hy ↦ hW_g i hy
  have hsq1 : (pullbackChainMap (f := (chartComplement k).ι) (sY := chartBase k) rfl CU_Y (chartCover k)
      ρ (fun i ↦ (chartComplement k).ι.preimage_mono ((chartOpen k).ι.preimage_mono (hρ i)))).comp
        (pullbackChainMap (f := (chartOpen k).ι) (sX := chartBase k) rfl (chartCover k) curveCover id (fun _ ↦ le_rfl)) =
      (pullbackChainMap hgChart CU_Y CU_X id hW_g).comp
        (pullbackChainMap (f := U_C.ι) (sY := sAmbientXL) rfl CU_X curveCover (id ∘ ρ)
          (fun i ↦ U_C.ι.preimage_mono (hρ i))) :=
    pullbackChainMap_square (sB := chartBase k) rfl rfl rfl hgChart hgChart_ι.symm curveCover (chartCover k) CU_X CU_Y
      id (fun _ ↦ le_rfl) (id ∘ ρ) (fun i ↦ U_C.ι.preimage_mono (hρ i))
      ρ (fun i ↦ (chartComplement k).ι.preimage_mono ((chartOpen k).ι.preimage_mono (hρ i)))
      id hW_g rfl
  have hsq2 : (pullbackChainMap hjChart CU_L CX_L ρ hρL).comp
        (pullbackChainMap heXChart CX_L (chartCover k) id (fun _ ↦ le_rfl)) =
      (pullbackChainMap heUChart CU_L CU_Y id (fun _ ↦ le_rfl)).comp
        (pullbackChainMap (f := (chartComplement k).ι) (sY := chartBase k) rfl CU_Y (chartCover k)
          ρ (fun i ↦ (chartComplement k).ι.preimage_mono ((chartOpen k).ι.preimage_mono (hρ i)))) :=
    pullbackChainMap_square heXChart rfl hjChart heUChart (chartSupportIso_square k).symm
      (chartCover k) CX_L CU_Y CU_L id (fun _ ↦ le_rfl) ρ _ ρ hρL id (fun _ ↦ le_rfl) rfl
  have hsqL : (pullbackChainMap hjChart CU_L CX_L ρ hρL).comp
        (pullbackChainMap hfL_s CX_L curveCover id hL_X) =
      (pullbackChainMap hgL_s CU_L CU_X id hL_U).comp
        (pullbackChainMap (f := U_C.ι) (sY := sAmbientXL) rfl CU_X curveCover ρ
          (fun i ↦ U_C.ι.preimage_mono (hρ i))) :=
    pullbackChainMap_square hfL_s rfl hjChart hgL_s hgeomL.symm
      curveCover CX_L CU_X CU_L id hL_X ρ _ ρ hρL id hL_U rfl
  have hLHS : chartSupportEquiv k n
        (supportPullbackOfFamilies (f := (chartOpen k).ι) rfl
          CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl)
          curveCover (chartCover k) id (fun _ ↦ le_rfl)
          ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i)) hρ
          U_C (chartComplement k) CW.toAmbient_isAffine (chartFamily_affine k)
          CW.toAmbient_le (chartFamily_le k) CW.toAmbient_iSup (chartFamily_covers k)
          hAmbient hUC ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ n z) =
      supportMapOfCovers (j₁ := U_C.ι)
        (j₂ := ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k)))
        rfl hjChart hAmbient hUC
        ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩
        ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩
        curveCover CU_X CX_L CU_L ρ (fun i ↦ U_C.ι.preimage_mono (hρ i)) ρ hρL
        (pullbackChainMap hfL_s CX_L curveCover id hL_X)
        (pullbackChainMap hgL_s CU_L CU_X id hL_U) hsqL n z := by
    have hstep1 := congrArg (chartSupportEquiv k n)
      (supportPullbackOfFamilies_eq_supportMapOfCovers (f := (chartOpen k).ι) (sY := chartBase k) rfl
        CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl) curveCover (chartCover k) id (fun _ ↦ le_rfl)
        ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i)) hρ U_C (chartComplement k) le_rfl
        CW.toAmbient_isAffine (chartFamily_affine k) CW.toAmbient_le (chartFamily_le k)
        CW.toAmbient_iSup (chartFamily_covers k) hAmbient hUC
        ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ n z)
    have hstep3 := supportMapOfCovers_comp_pullback (sX₂ := chartBase k) rfl rfl hjChart rfl hgChart heXChart heUChart
      hfL_s hgL_s rfl rfl hAmbient hUC ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩
      ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩
      ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩
      curveCover CU_X (chartCover k) CU_Y CX_L CU_L (id ∘ ρ) _ ρ _ ρ hρL
      id (fun _ ↦ le_rfl) id hW_g id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl)
      hL_X hL_U hsq1 hsq2 hsqL n z
    exact hstep1.trans ((H_dR_support_iso_eq_supportMapOfCovers hjChart rfl
      (chartSupportXIso k) (chartSupportUIso k) heXChart heUChart (chartSupportIso_square k)
      ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩ ⟨chartSingleCover k⟩
      ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩ ⟨chartComplementCover k⟩
      (chartCover k) CU_Y CX_L CU_L ρ _ ρ hρL id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) rfl hsq2 n _).trans
      hstep3)
  -- Express RHS (`finiteAffineSupportRestrict`) as a single `supportMapOfCovers` for `(fL, gL)`
  have hDtop : curveChartSystem.open_ ⊤ = ⊤ := affineIntersection_open_top curveCover
  have hEtop : curveComplementSystem.open_ ⊤ = U_C := by
    change U_C ⊓ curveChartSystem.open_ ⊤ = U_C
    rw [hDtop, inf_top_eq]
  let eXtop : (curveChartSystem.open_ ⊤).toScheme ≅ ambientXL :=
    IsOpenImmersion.isoOfRangeEq (curveChartSystem.open_ ⊤).ι (𝟙 ambientXL) (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι, hDtop,
          ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
  let eWtop : (curveComplementSystem.open_ ⊤).toScheme ≅ U_C.toScheme :=
    IsOpenImmersion.isoOfRangeEq (curveComplementSystem.open_ ⊤).ι U_C.ι (by rw [hEtop])
  have heXtop : eXtop.hom = (curveChartSystem.open_ ⊤).ι := by
    simpa only [Category.comp_id] using IsOpenImmersion.isoOfRangeEq_hom_fac
      (curveChartSystem.open_ ⊤).ι (𝟙 ambientXL) _
  have heWtop : eWtop.hom ≫ U_C.ι = (curveComplementSystem.open_ ⊤).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hsqTop : eWtop.hom ≫ U_C.ι =
      ambientXL.homOfLE (curveSupportInclusion.open_le ⊤) ≫ eXtop.hom := by
    rw [heXtop, heWtop, Scheme.homOfLE_ι]
  have hjTop : ambientXL.homOfLE (curveSupportInclusion.open_le ⊤) ≫
      ((curveChartSystem.open_ ⊤).ι ≫ sAmbientXL) =
      (curveComplementSystem.open_ ⊤).ι ≫ sAmbientXL := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  have heXtop_s : eXtop.hom ≫ sAmbientXL = (curveChartSystem.open_ ⊤).ι ≫ sAmbientXL := by
    rw [heXtop]
  have heWtop_s : eWtop.hom ≫ (U_C.ι ≫ sAmbientXL) = (curveComplementSystem.open_ ⊤).ι ≫ sAmbientXL := by
    rw [← Category.assoc, heWtop]
  have hresX_s : ambientXL.homOfLE (OrderHomClass.mono curveChartSystem.open_
      (le_top : affineChartLabel curveCover k ≤ ⊤)) ≫ ((curveChartSystem.open_ ⊤).ι ≫ sAmbientXL) =
      (curveChartSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  have hresU_s : ambientXL.homOfLE (OrderHomClass.mono curveComplementSystem.open_
      (le_top : affineChartLabel curveCover k ≤ ⊤)) ≫ ((curveComplementSystem.open_ ⊤).ι ≫ sAmbientXL) =
      (curveComplementSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  have hfR_eq : ambientXL.homOfLE (OrderHomClass.mono curveChartSystem.open_
      (le_top : affineChartLabel curveCover k ≤ ⊤)) ≫ eXtop.hom = fL := by
    rw [heXtop, Scheme.homOfLE_ι, hfL]
  have hgR_eq : ambientXL.homOfLE (OrderHomClass.mono curveComplementSystem.open_
      (le_top : affineChartLabel curveCover k ≤ ⊤)) ≫ eWtop.hom = gL := by
    apply (cancel_mono U_C.ι).mp
    rw [Category.assoc, heWtop, Scheme.homOfLE_ι, hgL_ι]
  let CX_top : FinAffineCover ambientXL :=
    { m := (curveChartSystem.cover ⊤).m
      open_ := fun i ↦ eXtop.inv ⁻¹ᵁ (curveChartSystem.cover ⊤).open_ i
      isAffine := fun i ↦ ((curveChartSystem.cover ⊤).isAffine i).preimage eXtop.inv
      covers := by rw [← Scheme.Hom.preimage_iSup, (curveChartSystem.cover ⊤).covers, Scheme.Hom.preimage_top] }
  let CU_top : FinAffineCover U_C.toScheme :=
    { m := (curveComplementSystem.cover ⊤).m
      open_ := fun i ↦ eWtop.inv ⁻¹ᵁ (curveComplementSystem.cover ⊤).open_ i
      isAffine := fun i ↦ ((curveComplementSystem.cover ⊤).isAffine i).preimage eWtop.inv
      covers := by rw [← Scheme.Hom.preimage_iSup, (curveComplementSystem.cover ⊤).covers, Scheme.Hom.preimage_top] }
  have hρtop : ∀ i, CU_top.open_ i ≤ U_C.ι ⁻¹ᵁ CX_top.open_ (curveSupportInclusion.index i) := by
    intro i y hy
    have hinv_sq : U_C.ι ≫ eXtop.inv = eWtop.inv ≫ ambientXL.homOfLE (curveSupportInclusion.open_le ⊤) := by
      apply (cancel_mono eXtop.hom).mp
      rw [Category.assoc, eXtop.inv_hom_id, Category.comp_id, Category.assoc, ← hsqTop,
          ← Category.assoc, eWtop.inv_hom_id, Category.id_comp]
    have h1 : (eWtop.inv ≫ ambientXL.homOfLE (curveSupportInclusion.open_le ⊤)) y ∈
        (curveChartSystem.cover ⊤).open_ (curveSupportInclusion.index i) :=
      curveSupportInclusion.cover_le ⊤ i hy
    exact (congrArg (fun (φ : U_C.toScheme ⟶ (curveChartSystem.open_ ⊤).toScheme) ↦
      φ y ∈ (curveChartSystem.cover ⊤).open_ (curveSupportInclusion.index i)) hinv_sq).mpr h1
  have hτXtop : ∀ i, (curveChartSystem.cover ⊤).open_ i ≤ eXtop.hom ⁻¹ᵁ CX_top.open_ i := fun i y hy ↦ by
    exact (congrArg (fun (φ : (curveChartSystem.open_ ⊤).toScheme ⟶ (curveChartSystem.open_ ⊤).toScheme) ↦
      φ y ∈ (curveChartSystem.cover ⊤).open_ i) eXtop.hom_inv_id).mpr hy
  have hτUtop : ∀ i, (curveComplementSystem.cover ⊤).open_ i ≤ eWtop.hom ⁻¹ᵁ CU_top.open_ i := fun i y hy ↦ by
    exact (congrArg (fun (φ : (curveComplementSystem.open_ ⊤).toScheme ⟶ (curveComplementSystem.open_ ⊤).toScheme) ↦
      φ y ∈ (curveComplementSystem.cover ⊤).open_ i) eWtop.hom_inv_id).mpr hy
  have hR_X : ∀ i, (curveChartSystem.cover (affineChartLabel curveCover k)).open_ i ≤ fL ⁻¹ᵁ CX_top.open_ i := by
    intro i y hy
    have h1 := hτXtop i (curveChartSystem.cover_restrict_le (le_top : affineChartLabel curveCover k ≤ ⊤) i hy)
    exact (congrArg (fun (φ : (curveChartSystem.open_ (affineChartLabel curveCover k)).toScheme ⟶ ambientXL) ↦
      φ y ∈ CX_top.open_ i) hfR_eq).mp h1
  have hR_U : ∀ i, (curveComplementSystem.cover (affineChartLabel curveCover k)).open_ i ≤ gL ⁻¹ᵁ CU_top.open_ i := by
    intro i y hy
    have h1 := hτUtop i (curveComplementSystem.cover_restrict_le (le_top : affineChartLabel curveCover k ≤ ⊤) i hy)
    exact (congrArg (fun (φ : (curveComplementSystem.open_ (affineChartLabel curveCover k)).toScheme ⟶ U_C.toScheme) ↦
      φ y ∈ CU_top.open_ i) hgR_eq).mp h1
  have hsqR1 : (pullbackChainMap hjTop (curveComplementSystem.cover ⊤)
      (curveChartSystem.cover ⊤) curveSupportInclusion.index (curveSupportInclusion.cover_le ⊤)).comp
        (pullbackChainMap heXtop_s (curveChartSystem.cover ⊤) CX_top id hτXtop) =
      (pullbackChainMap heWtop_s (curveComplementSystem.cover ⊤) CU_top id hτUtop).comp
        (pullbackChainMap (f := U_C.ι) (sY := sAmbientXL) rfl CU_top CX_top curveSupportInclusion.index hρtop) :=
    pullbackChainMap_square heXtop_s rfl hjTop heWtop_s hsqTop.symm CX_top (curveChartSystem.cover ⊤)
      CU_top (curveComplementSystem.cover ⊤) id hτXtop _ hρtop _ (curveSupportInclusion.cover_le ⊤)
      id hτUtop rfl
  have hsqR : (pullbackChainMap hjChart
      (curveComplementSystem.cover (affineChartLabel curveCover k))
      (curveChartSystem.cover (affineChartLabel curveCover k))
      curveSupportInclusion.index (curveSupportInclusion.cover_le (affineChartLabel curveCover k))).comp
        (pullbackChainMap hfL_s (curveChartSystem.cover (affineChartLabel curveCover k)) CX_top id hR_X) =
      (pullbackChainMap hgL_s (curveComplementSystem.cover (affineChartLabel curveCover k)) CU_top id hR_U).comp
        (pullbackChainMap (f := U_C.ι) (sY := sAmbientXL) rfl CU_top CX_top curveSupportInclusion.index hρtop) :=
    pullbackChainMap_square hfL_s rfl hjChart hgL_s hgeomL.symm
      CX_top (curveChartSystem.cover (affineChartLabel curveCover k))
      CU_top (curveComplementSystem.cover (affineChartLabel curveCover k))
      id hR_X _ hρtop _ (curveSupportInclusion.cover_le (affineChartLabel curveCover k)) id hR_U rfl
  have hRHS : finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC n k z =
      supportMapOfCovers (j₁ := U_C.ι)
        (j₂ := ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k)))
        rfl hjChart hAmbient hUC
        ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩
        ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩
        CX_top CU_top
        (curveChartSystem.cover (affineChartLabel curveCover k))
        (curveComplementSystem.cover (affineChartLabel curveCover k))
        curveSupportInclusion.index hρtop
        curveSupportInclusion.index (curveSupportInclusion.cover_le (affineChartLabel curveCover k))
        (pullbackChainMap hfL_s (curveChartSystem.cover (affineChartLabel curveCover k)) CX_top id hR_X)
        (pullbackChainMap hgL_s (curveComplementSystem.cover (affineChartLabel curveCover k)) CU_top id hR_U)
        hsqR n z := by
    change curveSupportInclusion.supportRestrict sAmbientXL le_top n
      (H_dR_support_iso (sX₁ := (curveChartSystem.open_ ⊤).ι ≫ sAmbientXL) (sX₂ := sAmbientXL)
        (sU₁ := (curveComplementSystem.open_ ⊤).ι ≫ sAmbientXL) (sU₂ := U_C.ι ≫ sAmbientXL)
        (j₁ := ambientXL.homOfLE (curveSupportInclusion.open_le ⊤)) (j₂ := U_C.ι)
        hjTop rfl eXtop eWtop heXtop_s heWtop_s hsqTop
        ⟨curveChartSystem.cover ⊤⟩ hAmbient ⟨curveComplementSystem.cover ⊤⟩ hUC n z) = _
    have hr1 := inclusion_supportRestrict_eq curveSupportInclusion sAmbientXL
      (le_top : affineChartLabel curveCover k ≤ ⊤) n
      (H_dR_support_iso (sX₁ := (curveChartSystem.open_ ⊤).ι ≫ sAmbientXL) (sX₂ := sAmbientXL)
        (sU₁ := (curveComplementSystem.open_ ⊤).ι ≫ sAmbientXL) (sU₂ := U_C.ι ≫ sAmbientXL)
        (j₁ := ambientXL.homOfLE (curveSupportInclusion.open_le ⊤)) (j₂ := U_C.ι)
        hjTop rfl eXtop eWtop heXtop_s heWtop_s hsqTop
        ⟨curveChartSystem.cover ⊤⟩ hAmbient ⟨curveComplementSystem.cover ⊤⟩ hUC n z)
    have hr2 := congrArg (supportMapOfCovers hjTop hjChart
      ⟨curveChartSystem.cover ⊤⟩ ⟨curveComplementSystem.cover ⊤⟩
      ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩
      ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩
      (curveChartSystem.cover ⊤) (curveComplementSystem.cover ⊤)
      (curveChartSystem.cover (affineChartLabel curveCover k))
      (curveComplementSystem.cover (affineChartLabel curveCover k))
      curveSupportInclusion.index (curveSupportInclusion.cover_le ⊤)
      curveSupportInclusion.index (curveSupportInclusion.cover_le (affineChartLabel curveCover k))
      (pullbackChainMap hresX_s (curveChartSystem.cover (affineChartLabel curveCover k))
        (curveChartSystem.cover ⊤) id
        (curveChartSystem.cover_restrict_le (le_top : affineChartLabel curveCover k ≤ ⊤)))
      (pullbackChainMap hresU_s (curveComplementSystem.cover (affineChartLabel curveCover k))
        (curveComplementSystem.cover ⊤) id
        (curveComplementSystem.cover_restrict_le (le_top : affineChartLabel curveCover k ≤ ⊤)))
      ((curveSupportInclusion.chainMap sAmbientXL).comm le_top) n)
      (H_dR_support_iso_eq_supportMapOfCovers hjTop rfl
        eXtop eWtop heXtop_s heWtop_s hsqTop
        ⟨curveChartSystem.cover ⊤⟩ hAmbient ⟨curveComplementSystem.cover ⊤⟩ hUC
        CX_top CU_top (curveChartSystem.cover ⊤) (curveComplementSystem.cover ⊤)
        _ hρtop _ (curveSupportInclusion.cover_le ⊤) id hτXtop id hτUtop rfl hsqR1 n z)
    have hr3 := supportMapOfCovers_comp_pullback rfl hjTop hjChart heXtop_s heWtop_s hresX_s hresU_s
      hfL_s hgL_s hfR_eq hgR_eq
      hAmbient hUC ⟨curveChartSystem.cover ⊤⟩ ⟨curveComplementSystem.cover ⊤⟩
      ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩
      ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩
      CX_top CU_top (curveChartSystem.cover ⊤) (curveComplementSystem.cover ⊤)
      (curveChartSystem.cover (affineChartLabel curveCover k))
      (curveComplementSystem.cover (affineChartLabel curveCover k))
      _ hρtop _ (curveSupportInclusion.cover_le ⊤)
      _ (curveSupportInclusion.cover_le (affineChartLabel curveCover k))
      id hτXtop id hτUtop
      id (curveChartSystem.cover_restrict_le (le_top : affineChartLabel curveCover k ≤ ⊤))
      id (curveComplementSystem.cover_restrict_le (le_top : affineChartLabel curveCover k ≤ ⊤))
      hR_X hR_U hsqR1 ((curveSupportInclusion.chainMap sAmbientXL).comm le_top) hsqR n z
    exact hr1.trans (hr2.trans hr3)
  rw [hLHS, hRHS]
  exact supportMapOfCovers_pullback_independent rfl hjChart
    hfL_s hgL_s hgeomL hAmbient hUC
    ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩
    ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩
    curveCover CX_top CU_X CU_top
    CX_L (curveChartSystem.cover (affineChartLabel curveCover k))
    CU_L (curveComplementSystem.cover (affineChartLabel curveCover k))
    ρ (fun i ↦ U_C.ι.preimage_mono (hρ i)) curveSupportInclusion.index hρtop
    ρ hρL curveSupportInclusion.index (curveSupportInclusion.cover_le (affineChartLabel curveCover k))
    id hL_X id hL_U rfl id hR_X id hR_U rfl hsqL hsqR n z

attribute [local semireducible] Sec in
/-- Under `chartSupportEquiv`, the local regular-immersion fundamental class on
`chartOpen k` corresponds precisely to `curveLocalClass k`. -/
theorem chartSupportEquiv_localRegularImmersionClassOn (hk : ¬ curveCover.open_ k ≤ U_C) :
    chartSupportEquiv k 6
        (localRegularImmersionClassOn (j := (chartComplement k).ι) (sX := chartBase k) rfl
          (chartTop_isAffine k) (chartGenerators k (curveDifferentialChart k hk))
          (chartGenerators_opensRange k (curveDifferentialChart k hk))
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩) =
      curveLocalClass k := by
  have hpull : regularImmersionPulledGenerators (f := (chartSupportXIso k).hom)
      (by rw [← Category.assoc, chartSupportXIso_hom_ι])
      (chartGenerators k (curveDifferentialChart k hk)) = curveModelGenerators k := by
    funext i
    have h1 := Scheme.Hom.appLE_comp_appLE (chartSupportXIso k).hom (chartOpen k).ι
      (chartOpen k) ⊤ ⊤ (fun x _ ↦ x.2) (fun _ _ ↦ trivial)
    have haux : ∀ (φ₁ φ₂ : (curveChartSystem.open_ (affineChartLabel curveCover k)).toScheme ⟶ ambientXL)
        (h : φ₁ = φ₂) (h₁ : ⊤ ≤ φ₁ ⁻¹ᵁ chartOpen k) (h₂ : ⊤ ≤ φ₂ ⁻¹ᵁ chartOpen k),
        φ₁.appLE (chartOpen k) ⊤ h₁ = φ₂.appLE (chartOpen k) ⊤ h₂ := by
      intro φ₁ φ₂ h h₁ h₂
      subst h
      rfl
    have h2 : ((chartOpen k).ι.appLE (chartOpen k) ⊤ (fun x _ ↦ x.2) ≫
        (chartSupportXIso k).hom.appLE ⊤ ⊤ (fun _ _ ↦ trivial)).hom
        ((curveDifferentialChart k hk).generators i) =
      ((curveChartSystem.open_ (affineChartLabel curveCover k)).ι.appLE (chartOpen k) ⊤
        (fun x _ ↦ (affineIntersection_open_chart curveCover k).le x.2)).hom
        (curveLocalGenerators k i) :=
      (congrArg (fun ψ ↦ ψ.hom ((curveDifferentialChart k hk).generators i))
        (h1.trans (haux _ _ (chartSupportXIso_hom_ι k) _ _))).trans
        (congrArg (fun a ↦ ((curveChartSystem.open_ (affineChartLabel curveCover k)).ι.appLE
          (chartOpen k) ⊤ (fun x _ ↦ (affineIntersection_open_chart curveCover k).le x.2)).hom a)
          (congrFun (curveLocalGenerators_eq k hk) i).symm)
    exact h2
  have ht' : basicOpenSup ((curveChartSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL)
      (regularImmersionPulledGenerators (f := (chartSupportXIso k).hom)
        (by rw [← Category.assoc, chartSupportXIso_hom_ι])
        (chartGenerators k (curveDifferentialChart k hk))) =
      (ambientXL.homOfLE (curveSupportInclusion.open_le (affineChartLabel curveCover k))).opensRange := by
    rw [hpull]
    exact curveModelGenerators_complement k
  exact (localRegularImmersionClassOn_iso
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
    (chartSupportXIso k) (chartSupportUIso k)
    (by rw [← Category.assoc, chartSupportXIso_hom_ι])
    (chartSupportUIso_hom_base k)
    (chartSupportIso_square k)
    (affineChartLabel_isAffine_top curveCover k) (chartTop_isAffine k)
    (chartGenerators k (curveDifferentialChart k hk))
    (chartGenerators_opensRange k (curveDifferentialChart k hk)) ht'
    ⟨curveChartSystem.cover (affineChartLabel curveCover k)⟩ ⟨chartSingleCover k⟩
    ⟨curveComplementSystem.cover (affineChartLabel curveCover k)⟩ ⟨chartComplementCover k⟩).trans
      (localRegularImmersionClassOn_congr _ (affineChartLabel_isAffine_top curveCover k)
        _ (curveModelGenerators k) ht' (curveModelGenerators_complement k) _ _ hpull)

end ChartSupportIdentification

section GlobalUnitSeal

attribute [local irreducible] globalGysinFromIntersectionData globalUnit
attribute [local irreducible] oneOpenSupportRowEquiv supportPullbackOfFamilies
attribute [local irreducible] QcrGysinBTGlobalOuterSeal.supportCoverRefinement
attribute [local irreducible] finiteAffineSupportRestrict curveLocalClass gammaSupported
attribute [local irreducible] positiveCoherentUnitClass localRegularImmersionClassOn
attribute [local irreducible] chartSupportEquiv chartOneOpenNormalData chartCoverNormalData curveNormalData
attribute [local irreducible] KBicomplex.tot cechObj cechObj.addCommGroup cechObj.module deRhamDiff
attribute [local irreducible] normalTarget sourceSectionsComplex augSections

/-- On every regular incidence-cover chart, the global intersection-data Gysin
image of `1 ∈ H⁰(C)` restricts to `u⁻¹ • curveLocalClass k` whenever the
one-open supported-row equivalence sends the local fundamental class to
`u • positiveCoherentUnitClass`. -/
private theorem curveGlobalGysin_chart_restrict_step12
    (D : IntersectionNormalData sAmbientXL CW.toAmbient iC curveCover.open_)
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C)
    (hDpull : IntersectionPullbackCompatible (f := (chartOpen k).ι) rfl
      CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl) curveCover (chartCover k) id (fun _ ↦ le_rfl)
      (chart_square k) (chartSource_over k) D (chartCoverNormalData k (curveDifferentialChart k hk))) :
    finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k
      (globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
        CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ D
        curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
        (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0 curveGlobalUnit) =
      chartSupportEquiv k 6
        (globalGysinFromIntersectionData (iZ := chartImmersion k) (hZ := chartSourceCoverNonempty k)
          (chartBase k) (chartComplement k) (chartFamily k) (chartFamily_le k)
          (chartFamily_affine k) (chartFamily_covers k) (chartCover k)
          ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i))
          (chartCoverNormalData k (curveDifferentialChart k hk))
          (chartCoverOuterConcentrated k (curveDifferentialChart k hk))
          (chartSource_cover_isAffine k)
          ((chartImmersion k).iSup_preimage_eq_top (chartCover k).covers)
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 0
          (H_dR_pullback (chartSource_over k) (chartSourceCoverNonempty k) hCurve 0 curveGlobalUnit)) := by
  let c := curveDifferentialChart k hk
  let hZ_k := chartSourceCoverNonempty k
  let haffC := chartSource_cover_isAffine k
  let hsrcC : (⨆ i, chartImmersion k ⁻¹ᵁ (chartCover k).open_ i) = ⊤ :=
    (chartImmersion k).iSup_preimage_eq_top (chartCover k).covers
  have hstep1 := (chartSupportEquiv_comp_supportPullbackOfFamilies k ρ hρ 6
    (globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
      CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ D
      curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
      (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0 curveGlobalUnit)).symm
  have hstep2 := congrArg (chartSupportEquiv k 6)
    (globalGysinFromIntersectionData_pullback (f := (chartOpen k).ι) rfl
      CW.toAmbient (chartFamily k) (fun _ ↦ le_rfl) curveCover (chartCover k) id (fun _ ↦ le_rfl)
      (chart_square k) (chartSource_over k) D (chartCoverNormalData k c)
      hCurve hZ_k (fun i ↦ (curveCover.isAffine i).preimage iC)
      (iC.iSup_preimage_eq_top curveCover.covers) haffC hsrcC
      U_C (chartComplement k) CW.toAmbient_isAffine (chartFamily_affine k)
      CW.toAmbient_le (chartFamily_le k) CW.toAmbient_iSup (chartFamily_covers k)
      ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i)) hρ
      hAmbient hUC ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩
      hDpull curveCover_outerConcentrated
      (chartCoverOuterConcentrated k c) 0 curveGlobalUnit)
  exact hstep1.trans hstep2

private theorem curveGlobalGysin_chart_restrict_step34
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C) :
    globalGysinFromIntersectionData (iZ := chartImmersion k) (hZ := chartSourceCoverNonempty k)
        (chartBase k) (chartComplement k) (chartFamily k) (chartFamily_le k)
        (chartFamily_affine k) (chartFamily_covers k) (chartCover k)
        ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i))
        (chartCoverNormalData k (curveDifferentialChart k hk))
        (chartCoverOuterConcentrated k (curveDifferentialChart k hk))
        (chartSource_cover_isAffine k)
        ((chartImmersion k).iSup_preimage_eq_top (chartCover k).covers)
        ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 0
        (H_dR_pullback (chartSource_over k) (chartSourceCoverNonempty k) hCurve 0 curveGlobalUnit) =
      globalGysinFromIntersectionData (iZ := chartImmersion k) (hZ := chartSourceCoverNonempty k)
        (chartBase k) (chartComplement k) (chartFamily k) (chartFamily_le k)
        (chartFamily_affine k) (chartFamily_covers k) (chartSingleCover k)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ le_top)
        (chartOneOpenNormalData k (curveDifferentialChart k hk))
        (chartOneOpenConcentrated k (curveDifferentialChart k hk))
        (chartSource_single_isAffine k) (chartSource_single_covers k)
        ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 0
        (globalUnit (chartBase k) (chartImmersion k) (chartSourceCoverNonempty k)
          (fun _ : Fin 1 ↦ ⊤) (chartSource_single_isAffine k) (chartSource_single_covers k)) := by
  let c := curveDifferentialChart k hk
  let hZ_k := chartSourceCoverNonempty k
  let haffC := chartSource_cover_isAffine k
  let hsrcC : (⨆ i, chartImmersion k ⁻¹ᵁ (chartCover k).open_ i) = ⊤ :=
    (chartImmersion k).iSup_preimage_eq_top (chartCover k).covers
  let haff1 := chartSource_single_isAffine k
  let hsrc1 := chartSource_single_covers k
  have hunit_eq : H_dR_pullback (chartSource_over k) hZ_k hCurve 0 curveGlobalUnit =
      globalUnit (chartBase k) (chartImmersion k) hZ_k (fun _ : Fin 1 ↦ ⊤) haff1 hsrc1 :=
    globalUnit_pullback (f := (chartOpen k).ι) curveCover (chartSingleCover k)
      (fun _ ↦ k) (fun _ ↦ (Scheme.Opens.ι_preimage_self (chartOpen k)).ge)
      (chart_square k) (chartSource_over k) hCurve hZ_k
      (fun i ↦ (curveCover.isAffine i).preimage iC)
      (iC.iSup_preimage_eq_top curveCover.covers) haff1 hsrc1
  have hstep3 := congrArg (fun z ↦
    globalGysinFromIntersectionData (iZ := chartImmersion k) (hZ := hZ_k)
      (chartBase k) (chartComplement k) (chartFamily k) (chartFamily_le k)
      (chartFamily_affine k) (chartFamily_covers k) (chartCover k)
      ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i))
      (chartCoverNormalData k c) (chartCoverOuterConcentrated k c)
      haffC hsrcC ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 0 z) hunit_eq
  have href := globalGysinFromIntersectionData_refinement (chartBase k) (chartComplement k)
    (chartFamily k) (chartFamily_le k) (chartFamily_affine k) (chartFamily_covers k)
    (chartSingleCover k) (chartCover k) (fun _ ↦ (0 : Fin 1)) (fun _ ↦ le_top)
    ρ (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i))
    (iZ := chartImmersion k) (hZ := hZ_k)
    (chartOneOpenNormalData k c) (chartCoverNormalData k c)
    (chartOneOpenNormalData_compatible k c)
    (chartOneOpenConcentrated k c) (chartCoverOuterConcentrated k c)
    haff1 hsrc1 haffC hsrcC ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 0
    (globalUnit (chartBase k) (chartImmersion k) hZ_k (fun _ : Fin 1 ↦ ⊤) haff1 hsrc1)
  have href' := (supportCoverRefinement_eq_id (chartBase k) (chartSingleCover k) (chartCover k)
    (fun _ ↦ (0 : Fin 1)) (fun _ ↦ le_top) (chartComplement k) (chartFamily k) (chartFamily_le k)
    (chartFamily_affine k) (chartFamily_covers k) ρ
    (fun i ↦ (chartOpen k).ι.preimage_mono (hρ i))
    ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6 _).symm.trans href
  exact hstep3.trans href'.symm

private theorem curveGlobalGysin_chart_restrict_step5
    (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C)
    (u : GenericFieldˣ)
    (hlocal :
      oneOpenSupportRowEquiv (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
        (chartOneOpenConcentrated k (curveDifferentialChart k hk))
        ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6
        (localRegularImmersionClassOn (j := (chartComplement k).ι) (sX := chartBase k) rfl
          (chartTop_isAffine k) (chartGenerators k (curveDifferentialChart k hk))
          (chartGenerators_opensRange k (curveDifferentialChart k hk))
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩) =
        (u : GenericField) •
          positiveCoherentUnitClass (chartBase k) (chartFamily k) (chartFamily_affine k)
            (chartTop_isAffine k) (chartFamily_covers k)
            (chartGenerators k (curveDifferentialChart k hk))
            (chartGenerators_complement k (curveDifferentialChart k hk))) :
    chartSupportEquiv k 6
        (globalGysinFromIntersectionData (iZ := chartImmersion k) (hZ := chartSourceCoverNonempty k)
          (chartBase k) (chartComplement k) (chartFamily k) (chartFamily_le k)
          (chartFamily_affine k) (chartFamily_covers k) (chartSingleCover k)
          (fun _ ↦ (0 : Fin 1)) (fun _ ↦ le_top)
          (chartOneOpenNormalData k (curveDifferentialChart k hk))
          (chartOneOpenConcentrated k (curveDifferentialChart k hk))
          (chartSource_single_isAffine k) (chartSource_single_covers k)
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 0
          (globalUnit (chartBase k) (chartImmersion k) (chartSourceCoverNonempty k)
            (fun _ : Fin 1 ↦ ⊤) (chartSource_single_isAffine k) (chartSource_single_covers k))) =
      ((u⁻¹ : GenericFieldˣ) : GenericField) • curveLocalClass k := by
  let c := curveDifferentialChart k hk
  let hZ_k := chartSourceCoverNonempty k
  let haff1 := chartSource_single_isAffine k
  let hsrc1 := chartSource_single_covers k
  have hrow1 := oneOpen_globalGysinFromIntersectionData_unit_row
    (chartBase k) (chartFamily k) (chartFamily_affine k) (chartTop_isAffine k)
    (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
    (chartOneOpenConcentrated k c) ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩
    (iZ := chartImmersion k) (hZ := hZ_k)
    (chartOneOpenNormalData k c) haff1 hsrc1
  have hrow : oneOpenSupportRowEquiv (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
        (chartOneOpenConcentrated k c) ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6
        (globalGysinFromIntersectionData (iZ := chartImmersion k) (hZ := hZ_k)
          (chartBase k) (chartComplement k) (chartFamily k) (chartFamily_le k)
          (chartFamily_affine k) (chartFamily_covers k) (chartSingleCover k)
          (fun _ ↦ (0 : Fin 1)) (fun _ ↦ le_top) (chartOneOpenNormalData k c)
          (chartOneOpenConcentrated k c) haff1 hsrc1
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 0
          (globalUnit (chartBase k) (chartImmersion k) hZ_k (fun _ : Fin 1 ↦ ⊤) haff1 hsrc1)) =
      oneOpenSupportRowEquiv (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
        (chartOneOpenConcentrated k c) ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6
        (((u⁻¹ : GenericFieldˣ) : GenericField) •
          localRegularImmersionClassOn (j := (chartComplement k).ι) (sX := chartBase k) rfl
            (chartTop_isAffine k) (chartGenerators k c) (chartGenerators_opensRange k c)
            ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩) := by
    refine hrow1.trans ((oneOpenIntersectionUnitClass_chartOneOpenNormalData k c).trans ?_)
    rw [map_smul, hlocal, smul_smul, Units.inv_mul, one_smul]
  have hchart_eq := (oneOpenSupportRowEquiv (chartBase k) (chartFamily k) (chartFamily_affine k)
    (chartTop_isAffine k) (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
    (chartOneOpenConcentrated k c) ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6).injective hrow
  exact (congrArg (chartSupportEquiv k 6) hchart_eq).trans
    (by rw [map_smul, chartSupportEquiv_localRegularImmersionClassOn k hk])

theorem curveGlobalGysin_chart_restrict_regular_of_oneOpenLocal
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C)
    (u : GenericFieldˣ)
    (hlocal :
      oneOpenSupportRowEquiv (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
        (chartOneOpenConcentrated k (curveDifferentialChart k hk))
        ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6
        (localRegularImmersionClassOn (j := (chartComplement k).ι) (sX := chartBase k) rfl
          (chartTop_isAffine k) (chartGenerators k (curveDifferentialChart k hk))
          (chartGenerators_opensRange k (curveDifferentialChart k hk))
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩) =
        (u : GenericField) •
          positiveCoherentUnitClass (chartBase k) (chartFamily k) (chartFamily_affine k)
            (chartTop_isAffine k) (chartFamily_covers k)
            (chartGenerators k (curveDifferentialChart k hk))
            (chartGenerators_complement k (curveDifferentialChart k hk))) :
    finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k
      (globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
        CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ curveNormalData
        curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
        (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0 curveGlobalUnit) =
      ((u⁻¹ : GenericFieldˣ) : GenericField) • curveLocalClass k :=
  (curveGlobalGysin_chart_restrict_step12 curveNormalData ρ hρ k hk
      (chartCoverNormalData_pullback k (curveDifferentialChart k hk))).trans
    ((congrArg (chartSupportEquiv k 6)
        (curveGlobalGysin_chart_restrict_step34 ρ hρ k hk)).trans
      (curveGlobalGysin_chart_restrict_step5 k hk u hlocal))

/-- Global unit theorem (parametric in unit scalar `u : GenericFieldˣ`): if the
one-open supported-row equivalence on every regular incidence chart sends the
local fundamental class to `u • positiveCoherentUnitClass`, then the global
intersection-data Gysin image of `1 ∈ H⁰(C)` equals `u⁻¹ • gammaSupported`. -/
theorem curveGlobalGysin_one_eq_gammaSupported_of_oneOpenLocal
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (u : GenericFieldˣ)
    (hlocal : ∀ (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C),
      oneOpenSupportRowEquiv (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
        (chartOneOpenConcentrated k (curveDifferentialChart k hk))
        ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6
        (localRegularImmersionClassOn (j := (chartComplement k).ι) (sX := chartBase k) rfl
          (chartTop_isAffine k) (chartGenerators k (curveDifferentialChart k hk))
          (chartGenerators_opensRange k (curveDifferentialChart k hk))
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩) =
        (u : GenericField) •
          positiveCoherentUnitClass (chartBase k) (chartFamily k) (chartFamily_affine k)
            (chartTop_isAffine k) (chartFamily_covers k)
            (chartGenerators k (curveDifferentialChart k hk))
            (chartGenerators_complement k (curveDifferentialChart k hk))) :
    globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
      CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ curveNormalData
      curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
      (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0 curveGlobalUnit =
      ((u⁻¹ : GenericFieldˣ) : GenericField) • gammaSupported := by
  let G := globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
    CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ curveNormalData
    curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
    (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0 curveGlobalUnit
  have huG : (u : GenericField) • G = gammaSupported := by
    apply QcrGysinBTLocalToGlobalUnit.eq_gammaSupported_of_chart_restrictions
    intro k
    by_cases hk : curveCover.open_ k ≤ U_C
    · rw [map_smul, QcrGysinBTGlobalUnitSeal.curveGlobalGysin_chart_restrict_of_le ρ hρ k hk]
      have h0 := QcrGysinBTLocalToGlobalUnit.chart_restrict_eq_zero_of_le k hk 6 G
      rw [QcrGysinBTGlobalUnitSeal.curveGlobalGysin_chart_restrict_of_le ρ hρ k hk] at h0
      rw [h0, smul_zero]
    · rw [map_smul, curveGlobalGysin_chart_restrict_regular_of_oneOpenLocal ρ hρ k hk u (hlocal k hk),
          smul_smul, Units.mul_inv, one_smul]
  calc
    G = ((u⁻¹ : GenericFieldˣ) : GenericField) • ((u : GenericField) • G) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    _ = ((u⁻¹ : GenericFieldˣ) : GenericField) • gammaSupported := by rw [huG]

/-- Global unit theorem specialized to `u = 1`: under positive one-open local
normalization on every regular chart, the global intersection-data Gysin image
of `1 ∈ H⁰(C)` is literally `gammaSupported`. -/
theorem curveGlobalGysin_one_eq_gammaSupported_of_oneOpenLocal_one
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (hlocal : ∀ (k : Fin curveCover.m) (hk : ¬ curveCover.open_ k ≤ U_C),
      oneOpenSupportRowEquiv (chartBase k) (chartFamily k) (chartFamily_affine k)
        (chartTop_isAffine k) (chartComplement k) (chartFamily_le k) (chartFamily_covers k)
        (chartOneOpenConcentrated k (curveDifferentialChart k hk))
        ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩ 6
        (localRegularImmersionClassOn (j := (chartComplement k).ι) (sX := chartBase k) rfl
          (chartTop_isAffine k) (chartGenerators k (curveDifferentialChart k hk))
          (chartGenerators_opensRange k (curveDifferentialChart k hk))
          ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩) =
        positiveCoherentUnitClass (chartBase k) (chartFamily k) (chartFamily_affine k)
          (chartTop_isAffine k) (chartFamily_covers k)
          (chartGenerators k (curveDifferentialChart k hk))
          (chartGenerators_complement k (curveDifferentialChart k hk))) :
    globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
      CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ curveNormalData
      curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
      (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0 curveGlobalUnit =
      gammaSupported := by
  have h := curveGlobalGysin_one_eq_gammaSupported_of_oneOpenLocal ρ hρ 1
    (fun k hk ↦ by simpa only [Units.val_one, one_smul] using hlocal k hk)
  simpa only [inv_one, Units.val_one, one_smul] using h

end GlobalUnitSeal

end QcrGysinBTGlobalUnitRestrict
