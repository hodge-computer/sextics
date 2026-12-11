import Proposal.QcrGysinBTGluedOverlapClose
import Proposal.QcrGysinBTGlobalOuterUnit

/-!
# The affine overlap Gysin comparison

The glued degree-six coefficient gives a degree-nine one-open cocycle whose
refinement is the frozen degree-three overlap normal map. Explicit smart lifts
compare its inverse outer roof and signed fiber splitting with affine Čech
descent. The one-open inverse-prism support roof then gives the positive
connecting class defining `QcrGysinBTCoherentEnlarge.normalToSupport`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing
open QcrGysinBTCurveCoverMV QcrGysinBTOverlapDivisorBridge
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTHodge QcrGysinBTGlobalOuterNormal QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitEnd QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterPrism
open QcrGysinBTGluedOverlapNormal QcrGysinBTGluedOverlapClose

namespace QcrGysinBTGluedOverlapEnd

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local irreducible] KChainMap.mapH

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem openForms_bijective {K : Type} [CommRing K] {Y : Scheme}
    (s : Y ⟶ Spec (CommRingCat.of K)) (N T : Y.Opens) (hT : T ≤ N) (a : ℕ) :
    Function.Bijective
      (deRhamMap (secPullback (f := N.ι) (sY := s) rfl (le_refl (N.ι ⁻¹ᵁ T))) a) := by
  let φ := secPullback (f := N.ι) (sY := s) rfl (le_refl (N.ι ⁻¹ᵁ T))
  have hφ : Function.Bijective φ := KunnethPullbackAux.bijective_appLE_of_eq N.ι
    (by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hT]) _
  let e := AlgEquiv.ofBijective φ hφ
  change Function.Bijective (deRhamMap e.toAlgHom a)
  constructor
  · intro x y h
    have he := congrArg (deRhamMap e.symm.toAlgHom a) h
    change ((deRhamMap e.symm.toAlgHom a).comp (deRhamMap e.toAlgHom a)) x =
      ((deRhamMap e.symm.toAlgHom a).comp (deRhamMap e.toAlgHom a)) y at he
    rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id] at he
    exact he
  · intro y
    refine ⟨deRhamMap e.symm.toAlgHom a y, ?_⟩
    change ((deRhamMap e.toAlgHom a).comp (deRhamMap e.symm.toAlgHom a)) y = y
    rw [← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]
    rfl

private theorem overlap_seven {T : ambientXL.Opens} (hT : T ≤ X₀₁)
    (hAff : IsAffineOpen T) : Subsingleton (deRhamSec sAmbientXL T 7) := by
  have hz := QcrGysinBTCoherentEnlarge.overlap_seven_subsingleton
    (X₀₁.ι ⁻¹ᵁ T) (hAff.preimage_of_isOpenImmersion X₀₁.ι (by
      simpa only [Scheme.Opens.opensRange_ι] using hT))
  exact (openForms_bijective sAmbientXL X₀₁ T hT 7).injective.subsingleton

private theorem coherentSeven_subsingleton :
    Subsingleton (coherentTwo sAmbientXL CW.toAmbient 7 X₀₁) := by
  let : Subsingleton ((fixedColumn sAmbientXL CW.toAmbient 7 X₀₁).obj 2) :=
    ⟨fun x y ↦ funext fun α ↦
      (overlap_seven ((opensInter_le _ α 0).trans inf_le_left)
        (IsAffineOpen.iInf fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine (α i)))).elim
          (x α) (y α)⟩
  exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)

/-- The degree-six normal coefficient in supported total degree nine. -/
def overlapLocalRow (x : OverlapNormalRow) :
    (cohomologyRow (augFixedBicomplex sAmbientXL CW.toAmbient X₀₁) 3).totObj 9 :=
  coherentRowSlot sAmbientXL CW.toAmbient X₀₁ 3 x

theorem overlapLocalRow_closed (x : OverlapNormalRow) :
    (cohomologyRow (augFixedBicomplex sAmbientXL CW.toAmbient X₀₁) 3).totD 9
      (overlapLocalRow x) = 0 := by
  have hd := rowInsert_diff (augFixedBicomplex sAmbientXL CW.toAmbient X₀₁) 6 9 rfl
    ((augCoherentEquiv sAmbientXL CW.toAmbient 6 X₀₁).symm x)
  have hz : rowD (augFixedBicomplex sAmbientXL CW.toAmbient X₀₁) 3 6
      ((augCoherentEquiv sAmbientXL CW.toAmbient 6 X₀₁).symm x) = 0 :=
    coherentSeven_subsingleton.elim _ _
  exact hd.trans ((congrArg
    (rowInsert (augFixedBicomplex sAmbientXL CW.toAmbient X₀₁) 7 10 rfl) hz).trans
      (map_zero _))

section Augmentation

variable {K : Type} [CommRing K] {Y : Scheme}
variable (A : SectionsComplex K Y) {k : ℕ} (W : Fin k → Y.Opens)
variable (N : Y.Opens) (hWN : ∀ i, W i ≤ N)

private def familyAugmentationCoefficient (p : ℕ) :
    (A.sections p).obj N →ₗ[K] (A.outer W).obj p 0 where
  toFun x α := (A.sections p).res ((opensInter_le W α 0).trans (hWN (α 0))) x
  map_add' x y := funext fun _ ↦ map_add _ x y
  map_smul' r x := funext fun _ ↦ map_smul _ r x

private theorem familyAugmentation_horizontal (p : ℕ) :
    ((A.outer W).dH p 0).comp (familyAugmentationCoefficient A W N hWN p) =
      (familyAugmentationCoefficient A W N hWN (p + 1)).comp (A.d p N) := by
  exact LinearMap.ext fun x ↦ funext fun α ↦ (A.natural p _ x).symm

private theorem familyAugmentation_vertical (p : ℕ) :
    ((A.outer W).dV p 0).comp (familyAugmentationCoefficient A W N hWN p) = 0 := by
  apply LinearMap.ext
  intro x
  funext α
  have hs : (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      (A.sections p).res (opensInter_le_face W α i)
        ((A.sections p).res
          ((opensInter_le W (α ∘ i.succAbove) 0).trans (hWN ((α ∘ i.succAbove) 0))) x)) = 0 := by
    simp only [(A.sections p).res_comp, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_zsmul, neg_one_zsmul, add_neg_cancel]
  dsimp only [familyAugmentationCoefficient, SectionsComplex.outer, LinearSections.delta,
    LinearMap.comp, DFunLike.coe, LinearMap.instFunLike]
  exact hs.trans (by rfl)

/-- Augmentation from sections on the union into its indexed outer cover. -/
def familyAugmentation : KChainMap (A.localComplex N) (A.outer W).tot :=
  (A.outer W).augToTot (fun p ↦ (A.sections p).obj N) (fun p ↦ A.d p N)
    (fun p ↦ LinearMap.ext fun x ↦ A.dd p N x)
    (familyAugmentationCoefficient A W N hWN)
    (familyAugmentation_horizontal A W N hWN)
    (familyAugmentation_vertical A W N hWN)

end Augmentation

/-- The glued class, augmented into the retained outer cover. -/
def overlapRowCochain (x : OverlapNormalRow) :
    (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).obj 9 :=
  (familyAugmentation ((augSections sAmbientXL CW.toAmbient).row 3).total
    (restrictedFamily .overlap) X₀₁ (fun _ ↦ inf_le_left)).f 9 (overlapLocalRow x)

theorem overlapRowCochain_closed (x : OverlapNormalRow) :
    (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).d 9
      (overlapRowCochain x) = 0 := by
  exact ((familyAugmentation ((augSections sAmbientXL CW.toAmbient).row 3).total
    (restrictedFamily .overlap) X₀₁ (fun _ ↦ inf_le_left)).comm_apply 9
      (overlapLocalRow x)).trans ((congrArg
        ((familyAugmentation ((augSections sAmbientXL CW.toAmbient).row 3).total
          (restrictedFamily .overlap) X₀₁ (fun _ ↦ inf_le_left)).f 10)
            (overlapLocalRow_closed x)).trans (map_zero _))

/-- Structure morphism of the affine overlap. -/
abbrev overlapStructure := X₀₁.ι ≫ sAmbientXL

/-- The fixed complement family on the actual overlap scheme. -/
def overlapComplementFamily : Fin CW.m → X₀₁.toScheme.Opens :=
  fun i ↦ X₀₁.ι ⁻¹ᵁ CW.toAmbient i

/-- The retained cover, viewed as a cover of the actual overlap scheme. -/
def overlapCover : FinAffineCover X₀₁.toScheme :=
  FinAffineCover.ofOpensFamily (restrictedFamily .overlap) (fun _ ↦ inf_le_left)
    (restrictedFamily_isAffine .overlap) (restrictedFamily_covers .overlap)

private def overlapLocalPullback :=
  augFixedPullback (f := X₀₁.ι) (sX := sAmbientXL) (sY := overlapStructure) rfl
    CW.toAmbient overlapComplementFamily (fun _ ↦ le_rfl)
    (show (⊤ : X₀₁.toScheme.Opens) ≤ X₀₁.ι ⁻¹ᵁ X₀₁ from fun x _ ↦ x.property)

/-- The degree-nine row on the one-open overlap model. -/
def overlapOneOpenLocalRow (x : OverlapNormalRow) :
    (cohomologyRow (augFixedBicomplex overlapStructure overlapComplementFamily ⊤) 3).tot.obj 9 :=
  (cohomologyRowMap overlapLocalPullback 3).totMap.f 9 (overlapLocalRow x)

theorem overlapOneOpenLocalRow_closed (x : OverlapNormalRow) :
    (cohomologyRow (augFixedBicomplex overlapStructure overlapComplementFamily ⊤) 3).tot.d 9
      (overlapOneOpenLocalRow x) = 0 := by
  exact ((cohomologyRowMap overlapLocalPullback 3).totMap.comm_apply 9
    (overlapLocalRow x)).trans
      ((congrArg ((cohomologyRowMap overlapLocalPullback 3).totMap.f 10)
        (overlapLocalRow_closed x)).trans (map_zero _))

/-- The glued normal image as an actual degree-nine one-open cocycle. -/
def overlapOneOpenCocycle (θ : OverlapSource) :
    (outerSupportedRow overlapStructure overlapComplementFamily (fun _ : Fin 1 ↦ ⊤)).cycles 9 :=
  ⟨(oneOpenAugmentation ((augSections overlapStructure overlapComplementFamily).row 3).total).f 9
      (overlapOneOpenLocalRow (gluedOverlapNormalImage θ)),
    ((oneOpenAugmentation ((augSections overlapStructure overlapComplementFamily).row 3).total).comm_apply
      9 (overlapOneOpenLocalRow (gluedOverlapNormalImage θ))).trans
        ((congrArg
          ((oneOpenAugmentation ((augSections overlapStructure overlapComplementFamily).row 3).total).f 10)
            (overlapOneOpenLocalRow_closed (gluedOverlapNormalImage θ))).trans (map_zero _))⟩

private theorem overlapLocalRow_res {T : ambientXL.Opens} (h : T ≤ X₀₁)
    (x : OverlapNormalRow) :
    (cohomologyRowMap (augFixedBicomplexRes sAmbientXL CW.toAmbient h) 3).totMap.f 9
      (overlapLocalRow x) =
      coherentRowSlot sAmbientXL CW.toAmbient T 3 (coherentRes sAmbientXL CW.toAmbient 6 h x) := by
  have hr := LinearMap.congr_fun (augCoherentEquiv_restrict sAmbientXL CW.toAmbient 6 h)
    ((augCoherentEquiv sAmbientXL CW.toAmbient 6 X₀₁).symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hr
  erw [LinearMap.comp_apply] at hr
  unfold overlapLocalRow coherentRowSlot
  erw [LinearMap.comp_apply, LinearMap.comp_apply, rowInsert_natural]
  apply congrArg (rowInsert (augFixedBicomplex sAmbientXL CW.toAmbient T) 6 9 rfl)
  exact (congrArg (augCoherentEquiv sAmbientXL CW.toAmbient 6 T).symm hr.symm).trans
    ((augCoherentEquiv sAmbientXL CW.toAmbient 6 T).symm_apply_apply _)

attribute [local irreducible] positiveCoherentNormalMap overlapSourceRestrict coherentRowSlot

def overlapNormalSlotCochain (θ : OverlapSource) :
    (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).obj 9 :=
  ((((augSections sAmbientXL CW.toAmbient).row 3).total).outer
    (restrictedFamily .overlap)).totSingle rfl
      (fun α ↦ (QcrGysinBTGlobalNormalInst.mvNormalData .overlap).rowSlot 3 0 α
        (overlapSourceRestrict (overlapInter_le α) θ))

theorem overlapRowCochain_eq_normalSlot (θ : OverlapSource) :
    overlapRowCochain (gluedOverlapNormalImage θ) = overlapNormalSlotCochain θ := by
  funext r b e α
  cases b with
  | zero =>
    have hr : r = 9 := by have := e.down; omega
    subst r
    change (cohomologyRowMap (augFixedBicomplexRes sAmbientXL CW.toAmbient (overlapInter_le α)) 3).totMap.f 9
      (overlapLocalRow (gluedOverlapNormalImage θ)) =
      coherentRowSlot sAmbientXL CW.toAmbient (opensInter (restrictedFamily .overlap) α) 3
        (positiveCoherentNormalMap (opensInter (restrictedFamily .overlap) α) 3
          (overlapSourceRestrict (overlapInter_le α) θ))
    exact (overlapLocalRow_res (overlapInter_le α) (gluedOverlapNormalImage θ)).trans
      (congrArg (coherentRowSlot sAmbientXL CW.toAmbient (opensInter (restrictedFamily .overlap) α) 3)
        (gluedOverlapNormalImage_restrict_cochain θ α))
  | succ b =>
    have hr : r ≠ 9 := by
      have he : r + (b + 1) = 9 := e.down
      omega
    change 0 = _
    simp only [overlapNormalSlotCochain, KBicomplex.totSingle, hr, ↓reduceDIte]
    rfl

section
variable {K : Type} [CommRing K] {Y Z : Scheme} {f : Z ⟶ Y}
variable {A : SectionsComplex K Y} {B : SectionsComplex K Z}
variable (F : SectionsPullback (f := f) A B)
variable {k : ℕ} (W : Fin k → Y.Opens) (T : Fin k → Z.Opens)
variable (hWT : ∀ i, T i ≤ f ⁻¹ᵁ W i)
variable (N : Y.Opens) (M : Z.Opens) (hNM : M ≤ f ⁻¹ᵁ N)
variable (hWN : ∀ i, W i ≤ N) (hTM : ∀ i, T i ≤ M)
private theorem familyAugmentation_pullback (n : ℕ) (x : (A.sections n).obj N) :
    (F.outer W T id hWT).totMap.f n ((familyAugmentation A W N hWN).f n x) =
      (familyAugmentation B T M hTM).f n (F.app n hNM x) := by
  funext p q e α
  cases q with
  | zero =>
    have hp : p = n := by have := e.down; omega
    subst p
    exact (F.natural n ((opensInter_le W α 0).trans (hWN (α 0)))
      ((opensInter_le T α 0).trans (hTM (α 0))) hNM
      (familyPullbackInter W T id hWT α) x).symm
  | succ q =>
    exact map_zero (F.app p (familyPullbackInter W T id hWT α))
end

private theorem oneOpenAugmentation_refine {K : Type} [CommRing K] {Y : Scheme}
    (A : SectionsComplex K Y) {k : ℕ} (W : Fin k → Y.Opens) (n : ℕ)
    (x : (A.sections n).obj ⊤) :
    (A.outerRefinement (fun _ : Fin 1 ↦ ⊤) W (fun _ ↦ 0) (fun _ ↦ le_top)).totMap.f n
      ((oneOpenAugmentation A).f n x) =
      (familyAugmentation A W ⊤ (fun _ ↦ le_top)).f n x := by
  funext p q e α
  cases q with
  | zero =>
    have hp : p = n := by have := e.down; omega
    subst p
    exact (A.sections n).res_comp _ _ x
  | succ q =>
    exact map_zero ((A.sections p).res (refinementInter (fun _ : Fin 1 ↦ ⊤) W
      (fun _ ↦ 0) (fun _ ↦ le_top) α))

def overlapSourceCochain (θ : OverlapSource) :
    (familyBicomplex (iC ≫ normalBase) (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i)).tot.obj 3 :=
  (familyAugmentation (ambientSections (iC ≫ normalBase))
    (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i) (iC ⁻¹ᵁ X₀₁)
      (fun _ ↦ iC.preimage_mono inf_le_left)).f 3 (overlapSourceRestrict le_rfl θ)

theorem overlapSourceCochain_closed (θ : OverlapSource) :
    (familyBicomplex (iC ≫ normalBase) (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i)).tot.d 3
      (overlapSourceCochain θ) = 0 := by
  have hz : ∀ ω : deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 4, ω = 0 := by
    rw [show iC ≫ normalBase = QcrTraceForm.curveToK from QcrGysinBT.iC_comp_sAmbientXL]
    exact fun ω ↦ QcrGysinBinding.curveAffine_deRham_four_eq_zero (X₀₁_isAffine.preimage iC) ω
  have hd : deRhamDiff GenericField (Sec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁)) 3
      (overlapSourceRestrict le_rfl θ) = 0 :=
    hz _
  exact ((familyAugmentation (ambientSections (iC ≫ normalBase))
    (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i) (iC ⁻¹ᵁ X₀₁)
      (fun _ ↦ iC.preimage_mono inf_le_left)).comm_apply 3 (overlapSourceRestrict le_rfl θ)).trans
        ((congrArg ((familyAugmentation (ambientSections (iC ≫ normalBase))
          (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i) (iC ⁻¹ᵁ X₀₁)
            (fun _ ↦ iC.preimage_mono inf_le_left)).f 4) hd).trans (map_zero _))

theorem overlapNormalMap_cochain (θ : OverlapSource) :
    (QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap).f 3 (overlapSourceCochain θ) =
      overlapNormalSlotCochain θ := by
  funext r b e α
  by_cases hr : 6 ≤ r
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
    change shiftRowInclFun
      (((augSections sAmbientXL CW.toAmbient).row 3).total.outer (restrictedFamily .overlap))
        6 3 _ (6 + a) b e α = _
    erw [shiftRowInclFun_add]
    cases b with
    | zero =>
      have ha : a = 3 := by
        have he : 6 + a + 0 = 9 := e.down
        omega
      subst a
      change (QcrGysinBTGlobalNormalInst.mvNormalData .overlap).rowSlot 3 0 α _ =
        (QcrGysinBTGlobalNormalInst.mvNormalData .overlap).rowSlot 3 0 α _
      apply congrArg ((QcrGysinBTGlobalNormalInst.mvNormalData .overlap).rowSlot 3 0 α)
      exact (deRhamSecRes_comp_apply (iC ≫ normalBase) _ _ 3
        (overlapSourceRestrict le_rfl θ)).trans
          (overlapSourceRestrict_comp le_rfl (overlapInter_le α) θ)
    | succ b =>
      have hne : 6 + a ≠ 9 := by
        have he : 6 + a + (b + 1) = 9 := e.down
        omega
      change ((QcrGysinBTGlobalNormalInst.mvNormalData .overlap).rowSlot a (b + 1) α)
        (deRhamSecRes (iC ≫ normalBase) _ a 0) = _
      erw [map_zero, map_zero]
      simp only [overlapNormalSlotCochain, KBicomplex.totSingle, hne, ↓reduceDIte]
      rfl
  · change shiftRowInclFun
      (((augSections sAmbientXL CW.toAmbient).row 3).total.outer (restrictedFamily .overlap))
        6 3 _ r b e α = _
    erw [shiftRowInclFun_of_lt _ _ _ _ _ _ _ hr]
    have hne : r ≠ 9 := by omega
    simp only [overlapNormalSlotCochain, KBicomplex.totSingle, hne, ↓reduceDIte]

def overlapRowPullback :
    KChainMap (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap))
      (outerSupportedRow overlapStructure overlapComplementFamily overlapCover.open_) :=
  (((augSectionsPullback (f := X₀₁.ι) (sX := sAmbientXL) (sY := overlapStructure) rfl
    CW.toAmbient overlapComplementFamily (fun _ ↦ le_rfl)).row 3).total.outer
      (restrictedFamily .overlap) overlapCover.open_ id (fun _ ↦ le_rfl)).totMap

theorem overlapOneOpenCocycle_refines (θ : OverlapSource) :
    ((((augSections overlapStructure overlapComplementFamily).row 3).total.outerRefinement
      (fun _ : Fin 1 ↦ ⊤) overlapCover.open_ (fun _ ↦ 0) (fun _ ↦ le_top)).totMap.f 9)
        (overlapOneOpenCocycle θ).val =
      overlapRowPullback.f 9 (overlapNormalSlotCochain θ) := by
  rw [show (overlapOneOpenCocycle θ).val =
    (oneOpenAugmentation ((augSections overlapStructure overlapComplementFamily).row 3).total).f 9
      (overlapOneOpenLocalRow (gluedOverlapNormalImage θ)) from rfl]
  erw [oneOpenAugmentation_refine]
  let F := ((augSectionsPullback (f := X₀₁.ι) (sX := sAmbientXL) (sY := overlapStructure) rfl
    CW.toAmbient overlapComplementFamily (fun _ ↦ le_rfl)).row 3).total
  have hn := familyAugmentation_pullback F (restrictedFamily .overlap) overlapCover.open_
    (fun _ ↦ le_rfl) X₀₁ ⊤
      (show (⊤ : X₀₁.toScheme.Opens) ≤ X₀₁.ι ⁻¹ᵁ X₀₁ from fun x _ ↦ x.property)
      (fun _ ↦ inf_le_left) (fun _ ↦ le_top) 9 (overlapLocalRow (gluedOverlapNormalImage θ))
  exact hn.symm.trans (congrArg (overlapRowPullback.f 9) (overlapRowCochain_eq_normalSlot θ))

/-- Refinement of the one-open cocycle is the actual frozen degree-three normal map. -/
theorem overlapOneOpenCocycle_refines_normalMap (θ : OverlapSource) :
    ((((augSections overlapStructure overlapComplementFamily).row 3).total.outerRefinement
      (fun _ : Fin 1 ↦ ⊤) overlapCover.open_ (fun _ ↦ 0) (fun _ ↦ le_top)).totMap.f 9)
        (overlapOneOpenCocycle θ).val =
      overlapRowPullback.f 9
        ((QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap).f 3 (overlapSourceCochain θ)) :=
  (overlapOneOpenCocycle_refines θ).trans
    (congrArg (overlapRowPullback.f 9) (overlapNormalMap_cochain θ).symm)

section
variable {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated] [IsAffine Y]
variable (s : Y ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Y)
omit [Y.IsSeparated] in
private theorem ambient_familyAugmentation_isQuasiIso :
    (familyAugmentation (ambientSections s) W.open_ ⊤ (fun _ ↦ le_top)).IsQuasiIso := by
  have he : (ambientCoverComparison s W).totMap.comp
      (familyAugmentation (ambientSections s) W.open_ ⊤ (fun _ ↦ le_top)) =
      cechDeRhamAug s W := by
    apply KChainMap.ext
    intro n
    cases n with
    | negSucc _ => rfl
    | ofNat n => rfl
  exact KChainMap.isQuasiIso_of_comp_left (he.symm ▸ cechDeRhamAug_isQuasiIso s W)
    (ambientCoverComparison_isQuasiIso s W)
end
section
variable {K : Type} [CommRing K] {Y : Scheme}
variable (s : Y ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → Y.Opens)
private def unfixTop :
    KChainMap (familyBicomplex s (fixedFamily V ⊤)).tot (familyBicomplex s V).tot :=
  (familyRestriction s (fixedFamily V ⊤) V id (fun _ ↦ le_inf le_top le_rfl)).totMap
private def fixTop :
    KChainMap (familyBicomplex s V).tot (familyBicomplex s (fixedFamily V ⊤)).tot :=
  (familyRestriction s V (fixedFamily V ⊤) id (fun _ ↦ inf_le_right)).totMap
private theorem unfixTop_isQuasiIso : (unfixTop s V).IsQuasiIso := by
  apply isQuasiIso_of_degreewise_bijective
  intro n
  have hL : Function.LeftInverse ((fixTop s V).f n) ((unfixTop s V).f n) := by
    intro x
    cases n with
    | negSucc _ => exact Subsingleton.elim (α := PUnit) _ _
    | ofNat n =>
      funext p q e α
      exact (deRhamSecRes_comp_apply s _ _ p (x p q e α)).trans
        (LinearMap.congr_fun (deRhamSecRes_id s _ p) (x p q e α))
  have hR : Function.RightInverse ((fixTop s V).f n) ((unfixTop s V).f n) := by
    intro x
    cases n with
    | negSucc _ => exact Subsingleton.elim (α := PUnit) _ _
    | ofNat n =>
      funext p q e α
      exact (deRhamSecRes_comp_apply s _ _ p (x p q e α)).trans
        (LinearMap.congr_fun (deRhamSecRes_id s _ p) (x p q e α))
  exact ⟨hL.injective, hR.surjective⟩

variable (W : FinAffineCover Y)
private theorem tail_familyAugmentation_eq :
    familyAugmentation (tailSections s V).total W.open_ ⊤ (fun _ ↦ le_top) =
      (verticalAugmentation s V W.open_).comp (unfixTop s V) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r b h α p q e β
    cases b with
    | zero =>
      have hr : r = n := by have := h.down; omega
      subst r
      exact (deRhamSecRes_comp_apply s _ _ p (x p q e β)).symm
    | succ b => rfl

private theorem tail_familyAugmentation_isQuasiIso [Y.IsSeparated]
    (hV : ∀ i, IsAffineOpen (V i)) :
    (familyAugmentation (tailSections s V).total W.open_ ⊤ (fun _ ↦ le_top)).IsQuasiIso :=
  (tail_familyAugmentation_eq s V W).symm ▸
    (verticalAugmentation_isQuasiIso s V hV W).comp (unfixTop_isQuasiIso s V)
end

section
variable {K : Type} [CommRing K] {Y : Scheme} {A B : SectionsComplex K Y}
variable (f : SectionsComplex.Map A B) {k : ℕ} (W : Fin k → Y.Opens)
private theorem familyAugmentation_map_natural :
    (f.outer W).totMap.comp (familyAugmentation A W ⊤ (fun _ ↦ le_top)) =
      (familyAugmentation B W ⊤ (fun _ ↦ le_top)).comp (f.localMap ⊤) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e α
    cases q with
    | zero =>
      have hp : p = n := by have := e.down; omega
      subst p
      exact f.natural n _ x
    | succ q => exact map_zero (f.app p (opensInter W α))
end

section
variable {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated] [IsAffine Y]
variable (s : Y ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → Y.Opens)
variable (W : FinAffineCover Y)
private def familyFiberAugmentation :
    KChainMap (KComplex.fib ((augmentation s V).localMap ⊤))
      (KComplex.fib (outerAugmentation s V W.open_)) :=
  KComplex.fibMap (familyAugmentation (ambientSections s) W.open_ ⊤ (fun _ ↦ le_top))
    (familyAugmentation (tailSections s V).total W.open_ ⊤ (fun _ ↦ le_top))
    (familyAugmentation_map_natural (augmentation s V) W.open_)
private theorem familyFiberAugmentation_isQuasiIso (hV : ∀ i, IsAffineOpen (V i)) :
    (familyFiberAugmentation s V W).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso _ _ _ (ambient_familyAugmentation_isQuasiIso s W)
    (tail_familyAugmentation_isQuasiIso s V W hV)
end

private theorem openForms_bijective_of_eq {K : Type} [CommRing K] {Y : Scheme}
    (s : Y ⟶ Spec (CommRingCat.of K)) (N T : Y.Opens) (hT : T ≤ N)
    {T' : N.toScheme.Opens} (he : T' = N.ι ⁻¹ᵁ T) (h : T' ≤ N.ι ⁻¹ᵁ T) (a : ℕ) :
    Function.Bijective (deRhamMap (secPullback (f := N.ι) (sY := s) rfl h) a) := by
  subst T'
  exact openForms_bijective s N T hT a
section
variable {K : Type} [CommRing K] {Y : Scheme}
variable (s : Y ⟶ Spec (CommRingCat.of K)) (N T : Y.Opens) (hT : T ≤ N)
variable {m : ℕ} (V : Fin m → Y.Opens)
include hT in
private theorem openAugColumn_isQuasiIso (a : ℕ) :
    ((augFixedPullback (f := N.ι) (sX := s) (sY := N.ι ≫ s) rfl V (fun i ↦ N.ι ⁻¹ᵁ V i)
      (fun _ ↦ le_rfl) (le_refl (N.ι ⁻¹ᵁ T))).colMap a).IsQuasiIso := by
  apply isQuasiIso_of_degreewise_bijective
  intro q
  cases q with
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat q =>
    cases q with
    | zero => exact openForms_bijective s N T hT a
    | succ q =>
      let V' := fixedFamily (fun i ↦ N.ι ⁻¹ᵁ V i) (N.ι ⁻¹ᵁ T)
      have hV' (i : Fin m) : V' i ≤ N.ι ⁻¹ᵁ fixedFamily V T i := le_rfl
      change Function.Bijective (Pi.map fun β ↦
        deRhamMap (secPullback (f := N.ι) (sY := s) rfl
          (familyPullbackInter (fixedFamily V T) V' id hV' β)) a)
      apply Function.Bijective.piMap
      intro β
      exact openForms_bijective_of_eq s N
        (opensInter (fixedFamily V T) β) ((opensInter_le _ β 0).trans (inf_le_left.trans hT))
        (show opensInter (fixedFamily (fun i ↦ N.ι ⁻¹ᵁ V i) (N.ι ⁻¹ᵁ T)) β =
          N.ι ⁻¹ᵁ opensInter (fixedFamily V T) β from
            (congrArg (fun F : Fin m → N.toScheme.Opens ↦ opensInter F β)
              (funext fun i ↦ (Scheme.Hom.preimage_inf N.ι).symm)).trans
                (preimageInter N.ι (fixedFamily V T) β)) _ a
end

theorem overlap_outerConcentrated :
    OuterConcentrated overlapStructure overlapComplementFamily overlapCover.open_ := by
  intro b α a c hc
  change Subsingleton ((augFixedColumn overlapStructure overlapComplementFamily a
    (opensInter (fun i ↦ X₀₁.ι ⁻¹ᵁ restrictedFamily .overlap i) α)).H c)
  erw [preimageInter]
  have he := openAugColumn_isQuasiIso sAmbientXL X₀₁
    (opensInter (restrictedFamily .overlap) α) (overlapInter_le α) CW.toAmbient a
  have hC := QcrGysinBTGlobalOuterConcentrated.mv_outerConcentrated .overlap b α a c hc
  exact ⟨fun x y ↦ (he.equiv c).symm.injective (hC.elim _ _)⟩

theorem overlapComplementFamily_isAffine (i : Fin CW.m) :
    IsAffineOpen (overlapComplementFamily i) := by
  have h := (X₀₁_isAffine.inf (CW.toAmbient_isAffine i)).preimage_of_isOpenImmersion X₀₁.ι
    (by simpa only [Scheme.Opens.opensRange_ι] using (inf_le_left : X₀₁ ⊓ CW.toAmbient i ≤ X₀₁))
  have he : X₀₁.ι ⁻¹ᵁ (X₀₁ ⊓ CW.toAmbient i) = overlapComplementFamily i := by
    ext x
    exact and_iff_right x.property
  exact he ▸ h

theorem overlapComplementFamily_le (i : Fin CW.m) :
    overlapComplementFamily i ≤ curveOverlapOff :=
  X₀₁.ι.preimage_mono (CW.toAmbient_le i)

theorem overlapComplementFamily_covers : ⨆ i, overlapComplementFamily i = curveOverlapOff := by
  exact (Scheme.Hom.preimage_iSup _ _).symm.trans (congrArg (X₀₁.ι ⁻¹ᵁ ·) CW.toAmbient_iSup)

private theorem overlap_top_isAffine : IsAffineOpen (⊤ : X₀₁.toScheme.Opens) := by
  let : IsAffine X₀₁.toScheme := X₀₁_isAffine
  exact isAffineOpen_top _

private theorem overlapNormalMap_closed (θ : OverlapSource) :
    (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).d 9
      ((QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap).f 3 (overlapSourceCochain θ)) = 0 := by
  exact ((QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap).comm_apply 3 (overlapSourceCochain θ)).trans
    ((congrArg ((QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap).f 4)
      (overlapSourceCochain_closed θ)).trans (map_zero _))

def overlapRetainedNormalClass (θ : OverlapSource) :
    (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).H 9 :=
  (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).mkH 9
    ((QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap).f 3 (overlapSourceCochain θ))
      (overlapNormalMap_closed θ)

/-- The frozen global normal-map class on the affine overlap, followed by its
inverse smart roof, fiber comparison, affine outer descent, and one-open support roof. -/
def overlapSupportedRowToSupport
    (x : (outerSupportedRow overlapStructure overlapComplementFamily overlapCover.open_).H 9) :
    CurveOverlapSupport QcrGysinBTCoherentEnlarge.hOff := by
  letI : IsAffine X₀₁.toScheme := X₀₁_isAffine
  exact augmentationFiberToSupportEquiv overlapStructure curveOverlapOff overlapComplementFamily
    overlapComplementFamily_le overlapComplementFamily_isAffine overlapComplementFamily_covers
    (singleOpenCover overlap_top_isAffine) (fun _ ↦ 0) (fun _ ↦ le_top)
    overlapAmbientCover QcrGysinBTCoherentEnlarge.hOff 9
      ((oneOpenFiberAugmentation overlapStructure overlapComplementFamily).mapH 9
        (((familyFiberAugmentation_isQuasiIso overlapStructure overlapComplementFamily overlapCover
          overlapComplementFamily_isAffine).equiv 9).symm
            (supportedRowFiberEquiv overlapStructure overlapComplementFamily overlapCover.open_
              overlap_outerConcentrated 9
                x)))

/-- The supported degree-three global Gysin at the frozen overlap normal data. -/
def overlapGlobalGysin (θ : OverlapSource) : CurveOverlapSupport QcrGysinBTCoherentEnlarge.hOff :=
  overlapSupportedRowToSupport (overlapRowPullback.mapH 9 (overlapRetainedNormalClass θ))

section
variable {K : Type} [CommRing K] {B C : KBicomplex K}
private theorem totMap_single (f : KBicomplexHom B C) {p q n : ℕ} (hn : p + q = n) (x : B.obj p q) :
    f.totMap.f n (B.totSingle hn x) = C.totSingle hn (f.map p q x) := by
  funext a b e
  by_cases ha : a = p
  · subst a
    have hb : b = q := by have he := e.down; omega
    subst b
    change f.map p q (B.totSingle hn x p q e) = _
    erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
  · change f.map a b (B.totSingle hn x a b e) = _
    simp only [KBicomplex.totSingle, ha, ↓reduceDIte]
    exact map_zero (f.map a b)
end
section
variable {K : Type} [CommRing K] (B : KBicomplex K)
variable (z : (KBicomplexHom.colComplex B 6).cycles 3) (hDH : B.dH 6 3 z.val = 0)
private def topSmartSlot : (smartTrunc B 3).obj 6 3 :=
  ⟨z.val, ⟨fun _ ↦ z.property, fun h ↦ (Nat.lt_irrefl 3 h).elim⟩⟩
private def topSmartCycle : (smartTrunc B 3).tot.cycles 9 :=
  ⟨(smartTrunc B 3).totSingle rfl (topSmartSlot B z),
    (smartTrunc B 3).totSingle_closed rfl (topSmartSlot B z)
      (Subtype.ext hDH) (Subtype.ext z.property)⟩
private theorem topSmart_projection :
    (smartProjection B 3).totMap.f 9 (topSmartCycle B z hDH).val =
      rowInsert B 6 9 rfl ((KBicomplexHom.colComplex B 6).mkH 3 z.val z.property) := by
  funext p q e h
  obtain ⟨rfl⟩ := h
  have hp : p = 6 := by have he : p + 3 = 9 := e.down; omega
  subst p
  rfl
private theorem topSmart_inclusion :
    (smartTruncIncl B 3).totMap.f 9 (topSmartCycle B z hDH).val = B.totSingle rfl z.val :=
  totMap_single (smartTruncIncl B 3) rfl (topSmartSlot B z)
end

section
variable {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated] [IsAffine Y]
variable (s : Y ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → Y.Opens)
variable (W : FinAffineCover Y)
omit [Y.IsSeparated] [IsAffine Y] in
private theorem fiber_familyAugmentation_top_cochain
    (x : (augFixedBicomplex s V ⊤).obj 6 3) :
    (outerFiberComparison s V W.open_).f 9
      ((familyAugmentation (augSections s V).total W.open_ ⊤ (fun _ ↦ le_top)).f 9
        ((augFixedBicomplex s V ⊤).totSingle rfl x)) =
      (familyFiberAugmentation s V W).f 9
        (0, (familyBicomplex s (fixedFamily V ⊤)).totSingle rfl x) := by
  apply Prod.ext
  · change _ = (familyAugmentation (ambientSections s) W.open_ ⊤ (fun _ ↦ le_top)).f 9 0
    rw [map_zero]
    funext r b e α
    cases b with
    | zero =>
      have hr : r = 9 := by have he : r + 0 = 9 := e.down; omega
      subst r
      change deRhamSecRes s _ 9 ((augFixedBicomplex s V ⊤).totSingle rfl x 9 0 _) = 0
      simp only [KBicomplex.totSingle, show (9 : ℕ) ≠ 6 from by decide, ↓reduceDIte]
      exact map_zero _
    | succ b => rfl
  · funext r b h α p q e β
    cases b with
    | zero =>
      have hr : r = 8 := by have he : r + 0 = 8 := h.down; omega
      subst r
      change (-1 : ℤ) ^ 8 • deRhamSecRes s _ p
        ((augFixedBicomplex s V ⊤).totSingle rfl x p (q + 1) _ β) =
        deRhamSecRes s _ p ((familyBicomplex s (fixedFamily V ⊤)).totSingle rfl x p q e β)
      simp only [show (-1 : ℤ) ^ 8 = 1 from rfl, one_zsmul]
      by_cases hp : p = 6
      · subst p
        have hq : q = 2 := by have he : 6 + q = 8 := e.down; omega
        subst q
        erw [KBicomplex.totSingle_self]
      · simp only [KBicomplex.totSingle, hp, ↓reduceDIte]
        rfl
    | succ b =>
      change (-1 : ℤ) ^ r • (0 : deRhamSec s _ p) = 0
      exact smul_zero _
end

section
variable {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated]
variable (s : Y ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → Y.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : Y.Opens))
variable (U : Y.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
variable (hY : Nonempty (FinAffineCover Y)) (hU : Nonempty (FinAffineCover U.toScheme))
attribute [local semireducible] KChainMap.mapH in
private theorem localFiberToSupport_connecting
    (b : (familyBicomplex s (fixedFamily V ⊤)).tot.H 8) :
    QcrGysinBTGlobalOuterUnitClose.oneOpenLocalFiberToSupport s V hV hTop U hVle hcov hY hU 9
      (KComplex.fibConnecting ((augmentation s V).localMap ⊤) 9 b) =
      H_dR_support_connecting (j := U.ι) (sX := s) rfl hY hU 9
        (H_dR_equiv (U.ι ≫ s) hU (complementCover U V hVle hV hcov) 8
          ((familyComplementPullback s U V hVle hV hcov).totMap.mapH 8
            ((unfixTop s V).mapH 8 b))) := by
  have hc :
      (complementFiberComparison s U V hVle hV hcov (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top)).mapH 9
        ((QcrGysinBTGlobalOuterUnitFinal.oneOpenLocalFamilyFiberAugmentation s V hTop).mapH 9
          (KComplex.fibConnecting ((augmentation s V).localMap ⊤) 9 b)) =
      KComplex.fibConnecting
        (pullbackChainMap (f := U.ι) (sY := s) rfl
          (complementCover U V hVle hV hcov) (singleOpenCover hTop)
          (fun _ ↦ 0) (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤))) 9
        ((familyComplementPullback s U V hVle hV hcov).totMap.mapH 8
          ((unfixTop s V).mapH 8 b)) := by
    induction b using Submodule.Quotient.induction_on with
    | H b =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      apply Prod.ext
      · change (ambientCoverComparison s (singleOpenCover hTop)).totMap.f 9
          ((oneOpenAugmentation (ambientSections s)).f 9 0) = 0
        rw [map_zero, map_zero]
      · rfl
  exact (congrArg
    (H_dR_support_equiv (j := U.ι) (sX := s) rfl hY hU
      (singleOpenCover hTop) (complementCover U V hVle hV hcov)
      (fun _ ↦ 0) (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) 9) hc).trans
        (H_dR_support_connecting_equiv rfl hY hU _ _ _ _ 9 _)
end

open QcrGysinBTCoherentEnlarge QcrGysinBTGlobalEnlargeDet QcrGysinBTDivisorNorm

section
variable {K : Type} [CommRing K] {Y : Scheme}
variable (s : Y ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → Y.Opens)
variable (W : FinAffineCover Y) (hW : OuterConcentrated s V W.open_)
attribute [local semireducible] KChainMap.mapH in
private theorem roof_lift_cycle
    (x : (outerAugComplex s V W.open_).cycles 9)
    (y : (outerSmartTrunc s V W.open_).cycles 9)
    (h : (smartIncl s V W.open_).f 9 y.val = x.val) :
    outerRoofEquiv s V W.open_ hW 9
      ((outerAugComplex s V W.open_).mkH 9 x.val x.property) =
      (smartProj s V W.open_).mapH 9
        ((outerSmartTrunc s V W.open_).mkH 9 y.val y.property) := by
  have he : (smartIncl s V W.open_).mapH 9
      ((outerSmartTrunc s V W.open_).mkH 9 y.val y.property) =
      (outerAugComplex s V W.open_).mkH 9 x.val x.property :=
    congrArg Submodule.Quotient.mk (Subtype.ext h)
  exact (congrArg (outerRoofEquiv s V W.open_ hW 9) he.symm).trans
    (outerRoofEquiv_incl s V W.open_ hW 9
      ((outerSmartTrunc s V W.open_).mkH 9 y.val y.property))
end

private theorem overlapOff_image : X₀₁.ι ''ᵁ curveOverlapOff = X₀₁ ⊓ U_C :=
  (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).trans
    (congrArg (· ⊓ U_C) (Scheme.Opens.opensRange_ι X₀₁))
private def overlapOffAmbientCover : FinAffineCover (X₀₁ ⊓ U_C).toScheme :=
  FinAffineCover.ofOpensFamily (fun k ↦ X₀₁ ⊓ CW.toAmbient k)
    (fun k ↦ le_inf inf_le_left (inf_le_right.trans (CW.toAmbient_le k)))
    (fun k ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine k))
    (by rw [← inf_iSup_eq, CW.toAmbient_iSup])
private abbrev overlapOffIso :=
  regularImmersionNestedOpenIso X₀₁ (X₀₁ ⊓ U_C) curveOverlapOff overlapOff_image
private def overlapOffCover : FinAffineCover curveOverlapOff.toScheme :=
  regularImmersionCoverPullbackIso overlapOffIso overlapOffAmbientCover
private abbrev overlapOffMap := curveOverlapOff.ι ≫ X₀₁.ι
private abbrev overlapOffStructure := curveOverlapOff.ι ≫ overlapStructure
private theorem overlapOffCover_le (i : Fin overlapOffCover.m) :
    overlapOffCover.open_ i ≤ overlapOffMap ⁻¹ᵁ (X₀₁ ⊓ CW.toAmbient i) := by
  change overlapOffIso.hom ⁻¹ᵁ
    ((X₀₁ ⊓ U_C).ι ⁻¹ᵁ (X₀₁ ⊓ CW.toAmbient i)) ≤ _
  rw [← Scheme.Hom.comp_preimage, regularImmersionNestedOpenIso_fac]
private def overlapNormalColumnToOff :
    KChainMap (fixedColumn sAmbientXL CW.toAmbient 6 X₀₁)
      (cechFormComplex overlapOffStructure overlapOffCover 6) where
  f n := match n with
    | Int.ofNat q => familyCechPullback (Category.assoc _ _ _)
        (fixedFamily CW.toAmbient X₀₁) overlapOffCover.open_ id overlapOffCover_le 6 q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun x ↦
        familyCechPullback_diff (Category.assoc _ _ _)
          (fixedFamily CW.toAmbient X₀₁) overlapOffCover.open_ id overlapOffCover_le 6 q x
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl
private theorem normalToSupport_formula (x : OverlapNormalRow) :
    normalToSupport x = positiveConnecting rfl overlapAmbientCover hOff 8
      (H_dR_equiv overlapOffStructure hOff overlapOffCover 8
        (topCechToDeRham overlapOffStructure overlapOffCover
          (openPullback_topZero curveOverlapOff.ι rfl 7 overlap_seven_subsingleton)
            (overlapNormalColumnToOff.mapH 2 x))) := rfl

private theorem overlapOffCover_refines_complement (i : Fin overlapOffCover.m) :
    overlapOffCover.open_ i ≤
      (complementCover curveOverlapOff overlapComplementFamily overlapComplementFamily_le
        overlapComplementFamily_isAffine overlapComplementFamily_covers).open_ i := by
  intro x hx
  exact (overlapOffCover_le i hx).2

private def pushCycle {K : Type} [CommRing K] {A B : KComplex K}
    (f : KChainMap A B) {n : ℤ} (z : A.cycles n) : B.cycles n :=
  ⟨f.f n z.val, (f.comm_apply n z.val).trans ((congrArg (f.f (n + 1)) z.property).trans (map_zero _))⟩
private abbrev baseB := augFixedBicomplex overlapStructure overlapComplementFamily ⊤
private abbrev ambientB := augFixedBicomplex sAmbientXL CW.toAmbient X₀₁
private def baseNormalCycle (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (KBicomplexHom.colComplex baseB 6).cycles 3 :=
  pushCycle (overlapLocalPullback.colMap 6) z
private theorem baseNormalCycle_dH (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    baseB.dH 6 3 (baseNormalCycle z).val = 0 := by
  funext β
  exact (overlap_seven_subsingleton _
    (IsAffineOpen.iInf fun j ↦
      (show IsAffineOpen (⊤ : X₀₁.toScheme.Opens) from by
        let : IsAffine X₀₁.toScheme := X₀₁_isAffine
        exact isAffineOpen_top _).inf (overlapComplementFamily_isAffine (β j)))).elim _ _

private theorem baseNormalRow_projection (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (smartProjection baseB 3).totMap.f 9
      (topSmartCycle baseB (baseNormalCycle z) (baseNormalCycle_dH z)).val =
      overlapOneOpenLocalRow
        ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property) := by
  have hp := topSmart_projection baseB (baseNormalCycle z) (baseNormalCycle_dH z)
  have hn := rowInsert_natural overlapLocalPullback 6 9 rfl
    ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property)
  erw [KChainMap.mapH_mkH] at hn
  unfold overlapOneOpenLocalRow overlapLocalRow coherentRowSlot
  erw [LinearMap.comp_apply]
  exact hp.trans hn.symm

private def baseSmartCycle (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :=
  topSmartCycle baseB (baseNormalCycle z) (baseNormalCycle_dH z)
private def outerSmartCycle (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (outerSmartTrunc overlapStructure overlapComplementFamily overlapCover.open_).cycles 9 :=
  pushCycle (familyAugmentation ((augSections overlapStructure overlapComplementFamily).trunc 3).total
    overlapCover.open_ ⊤ (fun _ ↦ le_top)) (baseSmartCycle z)
private def outerAugCycle (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (outerAugComplex overlapStructure overlapComplementFamily overlapCover.open_).cycles 9 :=
  pushCycle (familyAugmentation (augSections overlapStructure overlapComplementFamily).total
    overlapCover.open_ ⊤ (fun _ ↦ le_top))
      (pushCycle (smartTruncIncl baseB 3).totMap (baseSmartCycle z))
private theorem outerSmart_inclusion (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (smartIncl overlapStructure overlapComplementFamily overlapCover.open_).f 9 (outerSmartCycle z).val =
      (outerAugCycle z).val := by
  have hi := LinearMap.congr_fun (congrArg (fun f ↦ f.f 9)
    (familyAugmentation_map_natural ((augSections overlapStructure overlapComplementFamily).incl 3).total
      overlapCover.open_)) (baseSmartCycle z).val
  exact hi
private theorem overlapRowPullback_aug (x : OverlapNormalRow) :
    overlapRowPullback.f 9 (overlapRowCochain x) =
      (familyAugmentation ((augSections overlapStructure overlapComplementFamily).row 3).total
        overlapCover.open_ ⊤ (fun _ ↦ le_top)).f 9 (overlapOneOpenLocalRow x) := by
  let F := ((augSectionsPullback (f := X₀₁.ι) (sX := sAmbientXL) (sY := overlapStructure) rfl
    CW.toAmbient overlapComplementFamily (fun _ ↦ le_rfl)).row 3).total
  exact familyAugmentation_pullback F (restrictedFamily .overlap) overlapCover.open_
    (fun _ ↦ le_rfl) X₀₁ ⊤
      (show (⊤ : X₀₁.toScheme.Opens) ≤ X₀₁.ι ⁻¹ᵁ X₀₁ from fun x _ ↦ x.property)
      (fun _ ↦ inf_le_left) (fun _ ↦ le_top) 9 (overlapLocalRow x)
private theorem outerSmart_projection (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (smartProj overlapStructure overlapComplementFamily overlapCover.open_).f 9 (outerSmartCycle z).val =
      overlapRowPullback.f 9 (overlapRowCochain
        ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property)) := by
  have hp := LinearMap.congr_fun (congrArg (fun f ↦ f.f 9)
    (familyAugmentation_map_natural ((augSections overlapStructure overlapComplementFamily).projection 3).total
      overlapCover.open_)) (baseSmartCycle z).val
  exact hp.trans ((congrArg
    ((familyAugmentation ((augSections overlapStructure overlapComplementFamily).row 3).total
      overlapCover.open_ ⊤ (fun _ ↦ le_top)).f 9) (baseNormalRow_projection z)).trans
        (overlapRowPullback_aug _).symm)

private def cycleClass {K : Type} [CommRing K] {C : KComplex K} {n : ℤ} (z : C.cycles n) : C.H n :=
  C.mkH n z.val z.property
private def coefficientRowClass (x : OverlapNormalRow) :
    (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).H 9 :=
  (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)).mkH 9
    (overlapRowCochain x) (overlapRowCochain_closed x)
private theorem inverseRoof_coefficient (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (outerRoofEquiv overlapStructure overlapComplementFamily overlapCover.open_ overlap_outerConcentrated 9).symm
      (overlapRowPullback.mapH 9 (coefficientRowClass
        ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property))) =
      cycleClass (outerAugCycle z) := by
  have hp : (smartProj overlapStructure overlapComplementFamily overlapCover.open_).mapH 9
      (cycleClass (outerSmartCycle z)) =
      overlapRowPullback.mapH 9 (coefficientRowClass
        ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property)) := by
    unfold cycleClass coefficientRowClass
    erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (outerSmart_projection z))
  have hr := roof_lift_cycle overlapStructure overlapComplementFamily overlapCover overlap_outerConcentrated
    (outerAugCycle z) (outerSmartCycle z) (outerSmart_inclusion z)
  exact (congrArg
    (outerRoofEquiv overlapStructure overlapComplementFamily overlapCover.open_ overlap_outerConcentrated 9).symm
      (hr.trans hp).symm).trans
        ((outerRoofEquiv overlapStructure overlapComplementFamily overlapCover.open_ overlap_outerConcentrated 9).symm_apply_apply (cycleClass (outerAugCycle z)))

section
variable {K : Type} [CommRing K] {A B C : Scheme}
variable {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
variable {sC : C ⟶ Spec (CommRingCat.of K)} {f : B ⟶ A} {g : C ⟶ B}
variable (hf : f ≫ sA = sB) (hg : g ≫ sB = sC)
attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem forms_comp {U : A.Opens} {V : B.Opens} {T : C.Opens}
    (hF : V ≤ f ⁻¹ᵁ U) (hG : T ≤ g ⁻¹ᵁ V) (h : T ≤ (g ≫ f) ⁻¹ᵁ U)
    (p : ℕ) (x : deRhamSec sA U p) :
    deRhamMap (secPullback hg hG) p (deRhamMap (secPullback hf hF) p x) =
      deRhamMap (secPullback (f := g ≫ f) (by rw [Category.assoc, hf, hg]) h) p x := by
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p x)
  apply AlgHom.ext
  intro a
  change (f.appLE _ _ _ ≫ g.appLE _ _ _).hom a = ((g ≫ f).appLE _ _ _).hom a
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem forms_res_pullback {U : A.Opens} {T T' : B.Opens}
    (hT : T ≤ T') (h : T' ≤ f ⁻¹ᵁ U) (p : ℕ) (x : deRhamSec sA U p) :
    deRhamSecRes sB hT p (deRhamMap (secPullback hf h) p x) =
      deRhamMap (secPullback hf (hT.trans h)) p x := by
  have he := deRhamSecRes_secPullback hf (le_refl U) hT (hT.trans h) h p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he
private theorem forms_pullback_res {U U' : A.Opens} {T : B.Opens}
    (hU : U' ≤ U) (h : T ≤ f ⁻¹ᵁ U') (p : ℕ) (x : deRhamSec sA U p) :
    deRhamMap (secPullback hf h) p (deRhamSecRes sA hU p x) =
      deRhamMap (secPullback hf (h.trans (f.preimage_mono hU))) p x := by
  have he := deRhamSecRes_secPullback hf hU (le_refl T) h
    (h.trans (f.preimage_mono hU)) p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he.symm
end

/-- The degree-three source class of the original overlap form. -/
def overlapSourceClass (θ : OverlapSource) :
    (familyBicomplex (iC ≫ normalBase) (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i)).tot.H 3 :=
  (familyBicomplex (iC ≫ normalBase) (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i)).tot.mkH 3
    (overlapSourceCochain θ) (overlapSourceCochain_closed θ)

attribute [local semireducible] KChainMap.mapH in
/-- The retained class is precisely the frozen global normal map in degree three. -/
theorem overlapRetainedNormalClass_eq (θ : OverlapSource) :
    overlapRetainedNormalClass θ =
      QcrGysinBTGlobalOuterSupport.shiftCohomologyEquiv
        (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)) 6 3
          ((QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap).mapH 3 (overlapSourceClass θ)) := rfl

private theorem overlapRetainedNormalClass_eq_coefficient (θ : OverlapSource) :
    overlapRetainedNormalClass θ = coefficientRowClass (gluedOverlapNormalImage θ) :=
  congrArg Submodule.Quotient.mk (Subtype.ext
    ((overlapNormalMap_cochain θ).trans (overlapRowCochain_eq_normalSlot θ).symm))

private def baseTailCycle (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (familyBicomplex overlapStructure (fixedFamily overlapComplementFamily ⊤)).tot.cycles 8 :=
  ⟨(familyBicomplex overlapStructure (fixedFamily overlapComplementFamily ⊤)).totSingle rfl (baseNormalCycle z).val,
    (familyBicomplex overlapStructure (fixedFamily overlapComplementFamily ⊤)).totSingle_closed rfl
      (baseNormalCycle z).val (baseNormalCycle_dH z) (baseNormalCycle z).property⟩

private def unfixOverlapTop :
    KChainMap (familyBicomplex overlapStructure (fixedFamily overlapComplementFamily ⊤)).tot
      (familyBicomplex overlapStructure overlapComplementFamily).tot :=
  (familyRestriction overlapStructure (fixedFamily overlapComplementFamily ⊤) overlapComplementFamily id
    (fun _ ↦ le_inf le_top le_rfl)).totMap
private abbrev overlapOffComplementCover :=
  complementCover curveOverlapOff overlapComplementFamily overlapComplementFamily_le
    overlapComplementFamily_isAffine overlapComplementFamily_covers
private theorem off_top_comparison
    (x : (fixedColumn sAmbientXL CW.toAmbient 6 X₀₁).obj 2) :
    (refinementMap overlapOffStructure overlapOffComplementCover overlapOffCover id
      overlapOffCover_refines_complement).f 8
      ((familyComplementPullback overlapStructure curveOverlapOff overlapComplementFamily
        overlapComplementFamily_le overlapComplementFamily_isAffine overlapComplementFamily_covers).totMap.f 8
        (unfixOverlapTop.f 8
          ((familyBicomplex overlapStructure (fixedFamily overlapComplementFamily ⊤)).totSingle rfl
            (overlapLocalPullback.map 6 3 x)))) =
      (cechDeRhamBicomplex overlapOffStructure overlapOffCover).totSingle rfl
        (overlapNormalColumnToOff.f 2 x) := by
  funext p q h β
  erw [refinementMap_apply]
  by_cases hp : p = 6
  · subst p
    have hq : q = 2 := by have he : 6 + q = 8 := h.down; omega
    subst q
    change deRhamSecRes overlapOffStructure _ 6
      (deRhamMap (secPullback (f := curveOverlapOff.ι) (sY := overlapStructure) rfl _) 6
        (deRhamSecRes overlapStructure _ 6
          (deRhamMap (secPullback (f := X₀₁.ι) (sY := sAmbientXL) rfl _) 6 (x β)))) =
      deRhamMap (secPullback (f := overlapOffMap) (sY := sAmbientXL) (Category.assoc _ _ _) _) 6 (x β)
    erw [forms_res_pullback, forms_pullback_res]
    exact forms_comp (f := X₀₁.ι) (g := curveOverlapOff.ι) rfl rfl _ _ _ 6 (x β)
  · change deRhamSecRes overlapOffStructure _ p
      (deRhamMap (secPullback (f := curveOverlapOff.ι) (sY := overlapStructure) rfl _) p
        (deRhamSecRes overlapStructure _ p
          ((familyBicomplex overlapStructure (fixedFamily overlapComplementFamily ⊤)).totSingle rfl
            (overlapLocalPullback.map 6 3 x) p q h β))) = _
    simp only [KBicomplex.totSingle, hp, ↓reduceDIte]
    change deRhamSecRes overlapOffStructure _ p
      (deRhamMap (secPullback (f := curveOverlapOff.ι) (sY := overlapStructure) rfl _) p
        (deRhamSecRes overlapStructure _ p 0)) = 0
    simp only [map_zero]

private def complementTopClass (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (cechDeRhamComplex overlapOffStructure overlapOffComplementCover).H 8 :=
  (familyComplementPullback overlapStructure curveOverlapOff overlapComplementFamily overlapComplementFamily_le
    overlapComplementFamily_isAffine overlapComplementFamily_covers).totMap.mapH 8
      (unfixOverlapTop.mapH 8 (cycleClass (baseTailCycle z)))
private def normalTopClass (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (cechDeRhamComplex overlapOffStructure overlapOffCover).H 8 :=
  topCechToDeRham overlapOffStructure overlapOffCover
    (openPullback_topZero curveOverlapOff.ι rfl 7 overlap_seven_subsingleton)
      (overlapNormalColumnToOff.mapH 2
        ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property))
attribute [local semireducible] KChainMap.mapH in
private theorem off_top_class_comparison (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (refinementMap overlapOffStructure overlapOffComplementCover overlapOffCover id
      overlapOffCover_refines_complement).mapH 8 (complementTopClass z) = normalTopClass z := by
  exact congrArg Submodule.Quotient.mk (Subtype.ext (off_top_comparison z.val))

private theorem off_top_canonical_comparison (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    H_dR_equiv overlapOffStructure hOff overlapOffComplementCover 8 (complementTopClass z) =
      H_dR_equiv overlapOffStructure hOff overlapOffCover 8 (normalTopClass z) := by
  have hr := LinearMap.congr_fun
    (refinementMap_mapH_eq_coverIso overlapOffStructure overlapOffComplementCover overlapOffCover id
      overlapOffCover_refines_complement 8) (complementTopClass z)
  have he := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso overlapOffStructure hOff overlapOffComplementCover overlapOffCover 8)
      (complementTopClass z)
  exact he.symm.trans (congrArg (H_dR_equiv overlapOffStructure hOff overlapOffCover 8)
    (hr.symm.trans (off_top_class_comparison z)))

attribute [local semireducible] KChainMap.mapH in
private theorem fiber_coefficient (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    (outerFiberComparison overlapStructure overlapComplementFamily overlapCover.open_).mapH 9
      (cycleClass (outerAugCycle z)) =
      (familyFiberAugmentation overlapStructure overlapComplementFamily overlapCover).mapH 9
        (KComplex.fibConnecting ((augmentation overlapStructure overlapComplementFamily).localMap ⊤) 9
          (cycleClass (baseTailCycle z))) := by
  have hi : (outerAugCycle z).val =
      (familyAugmentation (augSections overlapStructure overlapComplementFamily).total overlapCover.open_ ⊤
        (fun _ ↦ le_top)).f 9 (baseB.totSingle (show 6 + 3 = 9 from rfl) (baseNormalCycle z).val) :=
    congrArg ((familyAugmentation (augSections overlapStructure overlapComplementFamily).total overlapCover.open_ ⊤
      (fun _ ↦ le_top)).f 9) (topSmart_inclusion baseB (baseNormalCycle z) (baseNormalCycle_dH z))
  have hc := (congrArg ((outerFiberComparison overlapStructure overlapComplementFamily overlapCover.open_).f 9) hi).trans
    (fiber_familyAugmentation_top_cochain overlapStructure overlapComplementFamily overlapCover (baseNormalCycle z).val)
  exact congrArg Submodule.Quotient.mk (Subtype.ext hc)
private theorem supportedRow_coefficient (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    supportedRowFiberEquiv overlapStructure overlapComplementFamily overlapCover.open_ overlap_outerConcentrated 9
      (overlapRowPullback.mapH 9 (coefficientRowClass
        ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property))) =
      (familyFiberAugmentation overlapStructure overlapComplementFamily overlapCover).mapH 9
        (KComplex.fibConnecting ((augmentation overlapStructure overlapComplementFamily).localMap ⊤) 9
          (cycleClass (baseTailCycle z))) := by
  exact (congrArg ((outerFiberComparison overlapStructure overlapComplementFamily overlapCover.open_).mapH 9)
    (inverseRoof_coefficient z)).trans (fiber_coefficient z)

private theorem localFiberToSupport_eq_normalToSupport
    (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    QcrGysinBTGlobalOuterUnitClose.oneOpenLocalFiberToSupport overlapStructure overlapComplementFamily
      overlapComplementFamily_isAffine overlap_top_isAffine curveOverlapOff overlapComplementFamily_le
      overlapComplementFamily_covers overlapAmbientCover hOff 9
        (KComplex.fibConnecting ((augmentation overlapStructure overlapComplementFamily).localMap ⊤) 9
          (cycleClass (baseTailCycle z))) =
      normalToSupport ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property) := by
  have hc := localFiberToSupport_connecting overlapStructure overlapComplementFamily
    overlapComplementFamily_isAffine overlap_top_isAffine curveOverlapOff overlapComplementFamily_le
    overlapComplementFamily_covers overlapAmbientCover hOff (cycleClass (baseTailCycle z))
  have hn := normalToSupport_formula ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property)
  exact hc.trans ((congrArg (H_dR_support_connecting (j := curveOverlapOff.ι) (sX := overlapStructure)
    rfl overlapAmbientCover hOff 9) (off_top_canonical_comparison z)).trans hn.symm)

private theorem supported_coefficient (z : (KBicomplexHom.colComplex ambientB 6).cycles 3) :
    overlapSupportedRowToSupport (overlapRowPullback.mapH 9 (coefficientRowClass
      ((KBicomplexHom.colComplex ambientB 6).mkH 3 z.val z.property))) =
      QcrGysinBTGlobalOuterUnitClose.oneOpenLocalFiberToSupport overlapStructure overlapComplementFamily
        overlapComplementFamily_isAffine overlap_top_isAffine curveOverlapOff overlapComplementFamily_le
        overlapComplementFamily_covers overlapAmbientCover QcrGysinBTCoherentEnlarge.hOff 9
          (KComplex.fibConnecting ((augmentation overlapStructure overlapComplementFamily).localMap ⊤) 9
            (cycleClass (baseTailCycle z))) := by
  let : IsAffine X₀₁.toScheme := X₀₁_isAffine
  unfold overlapSupportedRowToSupport
  erw [supportedRow_coefficient]
  erw [LinearEquiv.symm_apply_apply]
  exact QcrGysinBTGlobalOuterUnitClose.oneOpen_augmentationFiberToSupport_localFiber
    overlapStructure overlapComplementFamily overlapComplementFamily_isAffine overlap_top_isAffine
    curveOverlapOff overlapComplementFamily_le overlapComplementFamily_covers
    overlapAmbientCover QcrGysinBTCoherentEnlarge.hOff 9
      (KComplex.fibConnecting ((augmentation overlapStructure overlapComplementFamily).localMap ⊤) 9
        (cycleClass (baseTailCycle z)))

private theorem coefficient_support_eq_normalToSupport (x : OverlapNormalRow) :
    overlapSupportedRowToSupport (overlapRowPullback.mapH 9 (coefficientRowClass x)) =
      normalToSupport x := by
  induction x using Submodule.Quotient.induction_on with
  | H z => exact (supported_coefficient z).trans (localFiberToSupport_eq_normalToSupport z)

/-- The frozen global degree-three overlap Gysin has the glued coherent representative. -/
theorem overlapGlobalGysin_eq_normalToSupport (θ : OverlapSource) :
    overlapGlobalGysin θ =
      QcrGysinBTCoherentEnlarge.normalToSupport (QcrGysinBTGluedOverlapClose.gluedOverlapNormalImage θ) :=
  (congrArg (fun x ↦ overlapSupportedRowToSupport (overlapRowPullback.mapH 9 x))
    (overlapRetainedNormalClass_eq_coefficient θ)).trans
      (coefficient_support_eq_normalToSupport (gluedOverlapNormalImage θ))

/-- Comparison with the frozen coherent overlap curve Gysin, in supported degree nine. -/
theorem overlapGlobalGysin_eq_curveOverlapGysin3 (θ : OverlapSource) :
    overlapGlobalGysin θ =
      QcrGysinBTCoherentEnlarge.curveOverlapGysin3
        QcrGysinBTGluedOverlapClose.gluedOverlapNormalImage θ :=
  (overlapGlobalGysin_eq_normalToSupport θ).trans
    (QcrGysinBTCoherentEnlarge.curve_representative gluedOverlapNormalImage θ).symm

end QcrGysinBTGluedOverlapEnd
