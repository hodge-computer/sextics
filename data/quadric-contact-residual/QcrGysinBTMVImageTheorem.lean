import Proposal.QcrGysinBTMVImageComplete

/-!
# Concrete Čech primitives for the monic Mayer–Vietoris image

Both ordinary Čech suspensions and the inverse coordinate pullback are proved
below. The first overlap representative still needs to be identified with the
frozen supported fraction, including the coherent-cover transports in `δ_MV`.
Consequently the two final `δ_MV` image theorems are not declared here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrHypersurfaceResidue
open QcrGysinBTProductEval hiding alternatingTop alternatingTop_closed alternatingTop_eval
open QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTrace QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceComplete
open QcrGysinBTMVImage QcrGysinBTMVImageClose QcrGysinBTMVImageSeal
open QcrGysinBTMVImageEnd QcrGysinBTMVImageFinal QcrGysinBTMVImageComplete

namespace QcrGysinBTMVImageTheorem

attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] overlapChartPolynomial overlapFieldHom
attribute [local irreducible] sAmbientP5L ambientToProjective

/-- Candidate image unit from boundary interchange and the two suspension signs.
Its identification with the image of the frozen supported fraction remains open. -/
def mvImageUnit : GenericFieldˣ := -1

theorem mvImageUnit_value : (mvImageUnit : GenericField) = -1 := rfl

/-- The stage-zero coefficient and chart volume have the same overlap
normalization, on every subopen of the actual projection overlap. -/
theorem overlap_stage_fraction_form (u : B)
    (U : monicOverlapOpen.toScheme.Opens)
    (h₀ : (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (0 : Fin 6)) :
    let s := monicOverlapOpen.ι ≫ sAmbientP5L
    let h := boundedNumeratorOfB u
    let b := coordinatePole h
    let φ := secRes s (show U ≤ ⊤ from le_top)
    (φ (overlapChartPolynomial (dehomogPoly PfaffianField 5 0
        (homogeneousNumerator h b b))) *
      Ring.inverse (φ (overlapChartPolynomial (dehomogPoly PfaffianField 5 0
        (stageDenominator monicHomogPoly concreteMonicData 0 b b))))) •
      deRhamSecRes s (show U ≤ ⊤ from le_top) 7
        (deRhamMap (secPullback overlapChartMorphism_comp_structure h₀) 7
          (deRhamWedge GenericField _ 2 5
            (deRhamMap
              ((productChartPolynomialEquiv 0).toAlgHom.comp
                (IsScalarTower.toAlgHom GenericField PfaffianField
                  (MvPolynomial (Fin 5) PfaffianField)))
              2 canonicalPfaffianTwoForm)
            (exteriorPower.ιMulti _ 5 (fun i ↦ KaehlerDifferential.D GenericField _
              (productChartPolynomialEquiv 0 (MvPolynomial.X i)))))) =
    (φ (overlapRingHom (regularNormalForm u)) *
      ∏ k, Ring.inverse (φ (mappedOverlapMonics s overlapRingHom k))) •
      deRhamSecRes s (show U ≤ ⊤ from le_top) 7 overlapBaseVolume := by
  exact congrArg₂ (fun a b ↦ a •
    deRhamSecRes (monicOverlapOpen.ι ≫ sAmbientP5L) (show U ≤ ⊤ from le_top) 7 b)
    (overlap_stage_fraction_coefficient u
      (secRes (monicOverlapOpen.ι ≫ sAmbientP5L) (show U ≤ ⊤ from le_top)).toRingHom)
    (overlapBaseVolume_eq_chart_pullback h₀)

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] KChainMap.mapH pullbackChainMap

/-- The ordered original-coordinate affine cover. -/
def originalSixCover : FinAffineCover ambientP5L :=
  ⟨6, originalSixOpen, originalSixOpen_isAffine, originalSixOpen_covers⟩

/-- The alternating stage-zero fraction, with its prescribed ordered value. -/
def stageAlt (u : B) :
    cechAltSubmodule sAmbientP5L
      (productStageCover monicHomogPoly concreteMonicData 0).open_ 7 5 :=
  alternatingTop sAmbientP5L 7
    (productStageCover monicHomogPoly concreteMonicData 0).open_ id
    (stageTopForm monicHomogPoly concreteMonicData 0
      (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u))
      (homogeneousNumerator (boundedNumeratorOfB u)
        (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u)))
      canonicalPfaffianTwoForm)

/-- The stage-zero top fraction as a closed ordinary Čech cochain. -/
def stageClosed (u : B) :
    ClosedCech sAmbientP5L (productStageCover monicHomogPoly concreteMonicData 0) 7 5 where
  val := (stageAlt u).val
  cech_closed := congrArg Subtype.val
    ((cechAltSubmodule_subsingleton_of_ge sAmbientP5L
      (productStageCover monicHomogPoly concreteMonicData 0).open_ 7 6 (by decide)).elim
      ((cechAltBicomplex sAmbientP5L
        (productStageCover monicHomogPoly concreteMonicData 0)).dV 7 5
        (alternatingTop sAmbientP5L 7
          (productStageCover monicHomogPoly concreteMonicData 0).open_ id
          (stageTopForm monicHomogPoly concreteMonicData 0
            (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u))
            (homogeneousNumerator (boundedNumeratorOfB u)
              (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u)))
            canonicalPfaffianTwoForm))) 0)
  deRham_closed := funext (alternatingTop_closed sAmbientP5L 7
    (productStageCover monicHomogPoly concreteMonicData 0).open_ id
    (stageTopForm monicHomogPoly concreteMonicData 0
      (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u))
      (homogeneousNumerator (boundedNumeratorOfB u)
        (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u)))
      canonicalPfaffianTwoForm)
    (stageTopForm_closed monicHomogPoly concreteMonicData 0 _ _ _ canonicalPfaffianTwoForm))

/-- The six-open fraction transported to the original coordinates. -/
def originalSixClosed (u : B) : ClosedCech sAmbientP5L originalSixCover 7 5 :=
  familyClosedCechPullback productForwardChange_comp_structure
    (productStageCover monicHomogPoly concreteMonicData 0).open_ originalSixCover
    id (fun _ ↦ le_rfl) (stageClosed u).val (stageClosed u).cech_closed
    (fun α ↦ congrFun (stageClosed u).deRham_closed α)

theorem stageClosed_class (u : B) :
    H_dR_equiv sAmbientP5L hAmbientP5L
      (productStageCover monicHomogPoly concreteMonicData 0) 12
      (stageClosed u).toTotalClass =
    monicFractionClass monicHomogPoly concreteMonicData canonicalPfaffianTwoForm
      (boundedNumeratorOfB u) := by
  unfold monicFractionClass stageTopClass sixOpenChartTopClass
  dsimp only
  erw [KChainMap.mapH_mkH]
  congr 1
  unfold ClosedCech.toTotalClass
  congr 1
  funext i j h α
  change ((cechDeRhamBicomplex sAmbientP5L
      (productStageCover monicHomogPoly concreteMonicData 0)).totSingle rfl (stageAlt u).val
      i j h) α =
    (((cechAltBicomplex sAmbientP5L
      (productStageCover monicHomogPoly concreteMonicData 0)).totSingle rfl (stageAlt u)
      i j h).val) α
  by_cases hi : i = 7
  · subst i
    have hj : j = 5 := by have := h.down; omega
    subst j
    rfl
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ hi, KBicomplex.totSingle_ne_p _ _ _ _ hi]
    rfl

theorem originalSixClosed_class (u : B) :
    H_dR_equiv sAmbientP5L hAmbientP5L originalSixCover 12
      (originalSixClosed u).toTotalClass =
    H_dR_pullback productForwardChange_comp_structure hAmbientP5L hAmbientP5L 12
      (monicFractionClass monicHomogPoly concreteMonicData canonicalPfaffianTwoForm
        (boundedNumeratorOfB u)) := by
  erw [← stageClosed_class u]
  rw [H_dR_pullback_eq_pullbackChainMap productForwardChange_comp_structure
    hAmbientP5L hAmbientP5L originalSixCover
    (productStageCover monicHomogPoly concreteMonicData 0) id (fun _ ↦ le_rfl) 12]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact congrArg (H_dR_equiv sAmbientP5L hAmbientP5L originalSixCover 12)
    (closedCech_toTotalClass_pullback productForwardChange_comp_structure originalSixCover
      (productStageCover monicHomogPoly concreteMonicData 0) id (fun _ ↦ le_rfl)
      (stageClosed u) (originalSixClosed u) rfl).symm

/-- Inverse coordinate change sends the six-open representative back to the
frozen monic fraction, with sign `+1`. -/
theorem originalSixClosed_pullback (u : B) :
    H_dR_pullback productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
      (H_dR_equiv sAmbientP5L hAmbientP5L originalSixCover 12
        (originalSixClosed u).toTotalClass) =
    monicFractionClass monicHomogPoly concreteMonicData canonicalPfaffianTwoForm
      (boundedNumeratorOfB u) := by
  rw [originalSixClosed_class]
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  simp only [productInverseChange_comp_forward, H_dR_pullback_id, LinearMap.id_apply]

section Prism

variable {I J M : Type*} [AddCommGroup M]

/-- The mixed simplex in the Čech refinement homotopy. -/
def prismIndex {q : ℕ} (r t : I → J) (α : Fin (q + 1) → I)
    (j : Fin (q + 1)) (k : Fin (q + 2)) : J :=
  if h : k.val ≤ j.val then r (α ⟨k.val, lt_of_le_of_lt h j.isLt⟩)
  else t (α ⟨k.val - 1, by omega⟩)

def simplexD {q : ℕ} (f : (Fin (q + 1) → I) → M) (α : Fin (q + 2) → I) : M :=
  ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • f (α ∘ i.succAbove)

def simplexH {q : ℕ} (f : (Fin (q + 2) → J) → M) (r t : I → J)
    (α : Fin (q + 1) → I) : M :=
  ∑ j : Fin (q + 1), (-1 : ℤ) ^ j.val • f (prismIndex r t α j)

theorem simplexPrism_four (f : (Fin 6 → J) → M) (r t : I → J) (α : Fin 6 → I) :
    simplexD (simplexH f r t) α + simplexH (simplexD f) r t α =
      f (t ∘ α) - f (r ∘ α) := by
  have hf (β : Fin 6 → J) : f β = f ![β 0, β 1, β 2, β 3, β 4, β 5] :=
    congrArg f (by ext i; fin_cases i <;> rfl)
  simp only [simplexD, simplexH, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp_rw +singlePass [hf]
  dsimp [prismIndex, Function.comp_def, Fin.succAbove]
  abel

theorem simplexPrism_three (f : (Fin 5 → J) → M) (r t : I → J) (α : Fin 5 → I) :
    simplexD (simplexH f r t) α + simplexH (simplexD f) r t α =
      f (t ∘ α) - f (r ∘ α) := by
  have hf (β : Fin 5 → J) : f β = f ![β 0, β 1, β 2, β 3, β 4] :=
    congrArg f (by ext i; fin_cases i <;> rfl)
  simp only [simplexD, simplexH, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp_rw +singlePass [hf]
  dsimp [prismIndex, Function.comp_def, Fin.succAbove]
  abel

end Prism

theorem simplexPrism {I J M : Type*} [AddCommGroup M] {q : ℕ} (hq : q = 3 ∨ q = 4)
    (f : (Fin (q + 2) → J) → M) (r t : I → J) (α : Fin (q + 2) → I) :
    simplexD (simplexH f r t) α + simplexH (simplexD f) r t α =
      f (t ∘ α) - f (r ∘ α) := by
  rcases hq with rfl | rfl <;> first
    | exact simplexPrism_three f r t α
    | exact simplexPrism_four f r t α

section FamilyPrism

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))

def familyValue {a p q : ℕ} (V : Fin a → X.Opens) (U : X.Opens)
    (c : cechObj s V p q) (β : Fin (q + 1) → Fin a) : deRhamSec s U p := by
  classical
  exact if h : U ≤ opensInter V β then deRhamSecRes s h p (c β) else 0

theorem familyValue_diff {a p q : ℕ} (V : Fin a → X.Opens) (U : X.Opens)
    (c : cechObj s V p q) (β : Fin (q + 2) → Fin a) (h : U ≤ opensInter V β) :
    simplexD (familyValue s V U c) β =
      deRhamSecRes s h p (cechDiff s V p q c β) := by
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    familyValue s V U c (β ∘ i.succAbove)) =
      deRhamSecRes s h p (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
        deRhamSecRes s (opensInter_le_face V β i) p (c (β ∘ i.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [familyValue, dite_eq_left (h.trans (opensInter_le_face V β i)), map_zsmul,
    deRhamSecRes_comp_apply]

theorem familyValue_res {a p q : ℕ} (V : Fin a → X.Opens) {U T : X.Opens}
    (h : U ≤ T) (c : cechObj s V p q) (β : Fin (q + 1) → Fin a)
    (hβ : T ≤ opensInter V β) :
    deRhamSecRes s h p (familyValue s V T c β) = familyValue s V U c β := by
  simp only [familyValue, dite_eq_left hβ, dite_eq_left (h.trans hβ),
    deRhamSecRes_comp_apply]

variable {a b : ℕ} (V : Fin a → X.Opens) (W : Fin b → X.Opens)
variable (r t : Fin b → Fin a)
variable (hr : ∀ i, W i ≤ V (r i)) (ht : ∀ i, W i ≤ V (t i))

include hr ht in
theorem prism_inter_le {q : ℕ} (α : Fin (q + 1) → Fin b) (j : Fin (q + 1)) :
    opensInter W α ≤ opensInter V (prismIndex r t α j) := by
  refine le_iInf fun k ↦ ?_
  unfold prismIndex
  split_ifs
  · exact (opensInter_le W α _).trans (hr _)
  · exact (opensInter_le W α _).trans (ht _)

def familyH {p q : ℕ} (c : cechObj s V p (q + 1)) : cechObj s W p q :=
  fun α ↦ simplexH (familyValue s V (opensInter W α) c) r t α

include hr ht in
theorem familyH_res {p q : ℕ} {U : X.Opens} (α : Fin (q + 1) → Fin b)
    (h : U ≤ opensInter W α) (c : cechObj s V p (q + 1)) :
    deRhamSecRes s h p (familyH s V W r t c α) =
      simplexH (familyValue s V U c) r t α := by
  simp only [familyH, simplexH, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ j.val • ·)
    (familyValue_res s V h c (prismIndex r t α j) (prism_inter_le V W r t hr ht α j))

include hr ht in
theorem familyH_restrict {d p q : ℕ} (Z : Fin d → X.Opens)
    (κ : Fin d → Fin b) (hκ : ∀ i, Z i ≤ W (κ i)) (c : cechObj s V p (q + 1)) :
    familyCechRestriction s W Z κ hκ p q (familyH s V W r t c) =
      familyH s V Z (r ∘ κ) (t ∘ κ) c := by
  funext α
  exact familyH_res s V W r t hr ht (κ ∘ α)
    (le_iInf fun k ↦ (opensInter_le Z α k).trans (hκ (α k))) c

include hr ht in
theorem familyH_diff {p q : ℕ} (hq : q = 3 ∨ q = 4) (c : cechObj s V p (q + 1))
    (hc : cechDiff s V p (q + 1) c = 0) :
    cechDiff s W p q (familyH s V W r t c) =
      familyCechRestriction s V W t ht p (q + 1) c -
        familyCechRestriction s V W r hr p (q + 1) c := by
  funext α
  let F := familyValue s V (opensInter W α) c
  have hprism := simplexPrism hq F r t α
  have hF (j : Fin (q + 2)) : simplexD F (prismIndex r t α j) = 0 := by
    exact (familyValue_diff s V (opensInter W α) c (prismIndex r t α j)
      (prism_inter_le V W r t hr ht α j)).trans
      ((congrArg (deRhamSecRes s (prism_inter_le V W r t hr ht α j) p)
        (show cechDiff s V p (q + 1) c (prismIndex r t α j) = 0 from
          congrFun hc (prismIndex r t α j))).trans (map_zero _))
  have hz : simplexH (simplexD F) r t α = 0 := by
    simp only [simplexH, hF, smul_zero, Finset.sum_const_zero]
  have hd : cechDiff s W p q (familyH s V W r t c) α =
      simplexD (simplexH F r t) α := by
    change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s (opensInter_le_face W α i) p
        (familyH s V W r t c (α ∘ i.succAbove))) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • simplexH F r t (α ∘ i.succAbove)
    exact Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : ℤ) ^ i.val • ·)
      (familyH_res s V W r t hr ht (α ∘ i.succAbove) (opensInter_le_face W α i) c)
  rw [hd, show simplexD (simplexH F r t) α = F (t ∘ α) - F (r ∘ α) from
    by simpa only [hz, add_zero] using hprism]
  change F (t ∘ α) - F (r ∘ α) =
    deRhamSecRes s (le_iInf fun k ↦ (opensInter_le W α k).trans (ht (α k))) p
      (c (t ∘ α)) -
    deRhamSecRes s (le_iInf fun k ↦ (opensInter_le W α k).trans (hr (α k))) p
      (c (r ∘ α))
  have htα : opensInter W α ≤ opensInter V (t ∘ α) :=
    le_iInf fun k ↦ (opensInter_le W α k).trans (ht (α k))
  have hrα : opensInter W α ≤ opensInter V (r ∘ α) :=
    le_iInf fun k ↦ (opensInter_le W α k).trans (hr (α k))
  simp only [F, familyValue, dite_eq_left htα, dite_eq_left hrα]
  rfl

end FamilyPrism

section SplitQuad

variable {X : Scheme} [X.IsSeparated] {U V : X.Opens}

def splitVFamily (CU : FinAffineCover U.toScheme) (CV : FinAffineCover V.toScheme) :
    Fin (CU.m * CV.m + CV.m) → X.Opens :=
  Fin.append (CU.interOpens CV).toAmbient CV.toAmbient

def splitVSecond (CU : FinAffineCover U.toScheme) (CV : FinAffineCover V.toScheme) :
    Fin (CU.m * CV.m + CV.m) → Fin CV.m :=
  Fin.addCases (fun i ↦ (finProdFinEquiv.symm i).2) id

theorem interOpens_toAmbient (CU : FinAffineCover U.toScheme)
    (CV : FinAffineCover V.toScheme) (i : Fin (CU.m * CV.m)) :
    (CU.interOpens CV).toAmbient i =
      CU.toAmbient (finProdFinEquiv.symm i).1 ⊓
        CV.toAmbient (finProdFinEquiv.symm i).2 := by
  change (U ⊓ V).ι ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ
    (CU.toAmbient (finProdFinEquiv.symm i).1 ⊓ CV.toAmbient (finProdFinEquiv.symm i).2)) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (inf_le_inf (CU.toAmbient_le _) (CV.toAmbient_le _))]

theorem splitVFamily_second (CU : FinAffineCover U.toScheme)
    (CV : FinAffineCover V.toScheme) (i : Fin (CU.m * CV.m + CV.m)) :
    splitVFamily CU CV i ≤ CV.toAmbient (splitVSecond CU CV i) := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · unfold splitVFamily splitVSecond
    erw [Fin.append_left, Fin.addCases_left, interOpens_toAmbient]
    exact inf_le_right
  · unfold splitVFamily splitVSecond
    erw [Fin.append_right, Fin.addCases_right]
    exact le_rfl

def splitQuad (hUV : U ⊔ V = ⊤) (CX : FinAffineCover X)
    (CU : FinAffineCover U.toScheme) (CV : FinAffineCover V.toScheme)
    (ιU : Fin CU.m → Fin CX.m) (ιV : Fin CV.m → Fin CX.m)
    (hU : ∀ i, CU.toAmbient i ≤ CX.open_ (ιU i))
    (hV : ∀ i, CV.toAmbient i ≤ CX.open_ (ιV i)) : ExcisionCoverQuad U V where
  CovX := CX
  CovU := CU
  CovV := (ExcisionCoverQuad.ofCovers hUV CU CV).CovV
  CovUV := CU.interOpens CV
  ρX := ιU
  hρX := fun i x hx ↦ hU i ⟨x, hx, rfl⟩
  ρV := Fin.castAdd CV.m
  hρV := (ExcisionCoverQuad.ofCovers hUV CU CV).hρV
  πV := Fin.addCases (fun i ↦ ιU (finProdFinEquiv.symm i).1) ιV
  hπV := by
    intro i x hx
    change V.ι x ∈ Fin.append (CU.interOpens CV).toAmbient CV.toAmbient i at hx
    revert hx
    refine Fin.addCases (m := CU.m * CV.m) (n := CV.m) (fun j hj ↦ ?_) (fun j hj ↦ ?_) i
    · erw [Fin.addCases_left]
      erw [Fin.append_left, interOpens_toAmbient] at hj
      exact hU _ hj.1
    · erw [Fin.addCases_right]
      erw [Fin.append_right] at hj
      exact hV _ hj
  πUV := fun i ↦ (finProdFinEquiv.symm i).1
  hπUV := by
    intro i x hx
    change (U ⊓ V).ι x ∈
      CU.toAmbient (finProdFinEquiv.symm i).1 ⊓ CV.toAmbient (finProdFinEquiv.symm i).2 at hx
    have h1 : U.ι (X.homOfLE (inf_le_left : U ⊓ V ≤ U) x) ∈
        CU.toAmbient (finProdFinEquiv.symm i).1 := by
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      exact hx.1
    exact (Scheme.Opens.mem_ι_image_iff U).mp h1
  hidx := by
    funext i
    change Fin.addCases (fun j : Fin (CU.m * CV.m) ↦ ιU (finProdFinEquiv.symm j).1) ιV
      (Fin.castAdd CV.m i) = ιU (finProdFinEquiv.symm i).1
    exact Fin.addCases_left i

end SplitQuad

theorem monicFour_toAmbient (k : Fin 4) :
    monicComplementFourCover.toAmbient k = originalSixOpen (Fin.natAdd 2 k) := by
  rw [originalSixOpen_monic]
  change monicComplementUnion.ι ''ᵁ (monicComplementUnion.ι ⁻¹ᵁ monicComplementOpen k) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (show monicComplementOpen k ≤ monicComplementUnion from
      le_iSup monicComplementOpen k)]

theorem projectionTwo_toAmbient (a : Fin 2) :
    projectiveProjectionCover.toAmbient a = originalSixOpen (Fin.castAdd 4 a) := by
  rw [originalSixOpen_first]
  change projectiveProjectionNeighbourhood.ι ''ᵁ
    (projectiveProjectionNeighbourhood.ι ⁻¹ᵁ
      (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a)) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (show projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a ≤
      projectiveProjectionNeighbourhood from
        le_iSup (fun b : Fin 2 ↦ projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen b) a)]

/-- The concrete six/four/ten/eight excision quadruple. -/
def monicQuad : ExcisionCoverQuad monicComplementUnion projectiveProjectionNeighbourhood :=
  splitQuad monicComplement_sup_projectionNeighbourhood originalSixCover
    monicComplementFourCover projectiveProjectionCover (Fin.natAdd 2) (Fin.castAdd 4)
    (fun k ↦ le_of_eq (monicFour_toAmbient k))
    (fun a ↦ le_of_eq (projectionTwo_toAmbient a))

def monicVFamily : Fin 10 → ambientP5L.Opens :=
  splitVFamily monicComplementFourCover projectiveProjectionCover

def monicVSecond : Fin 10 → Fin 6 :=
  (Fin.castAdd 4) ∘ splitVSecond monicComplementFourCover projectiveProjectionCover

theorem monicVSecond_le (i : Fin 10) :
    monicVFamily i ≤ originalSixOpen (monicVSecond i) :=
  (splitVFamily_second monicComplementFourCover projectiveProjectionCover i).trans
    (le_of_eq (projectionTwo_toAmbient _))

theorem monicVFirst_le (i : Fin 10) :
    monicVFamily i ≤ originalSixOpen (monicQuad.πV i) := by
  intro x hx
  have hxV : x ∈ projectiveProjectionNeighbourhood :=
    projectiveProjectionCover.toAmbient_le _
      (splitVFamily_second monicComplementFourCover projectiveProjectionCover i hx)
  exact monicQuad.hπV i
    (show (⟨x, hxV⟩ : projectiveProjectionNeighbourhood.toScheme) ∈ monicQuad.CovV.open_ i from hx)

theorem originalSixClosed_noninjective (u : B) (α : Fin 6 → Fin 6)
    (hα : ¬Function.Injective α) : (originalSixClosed u).val α = 0 := by
  change deRhamMap _ 7 ((stageAlt u).val α) = 0
  rw [(stageAlt u).property.1 α hα, map_zero]

theorem small_factor_noninjective {I : Type*} {q r : ℕ} (hr : r ≤ q)
    (ι : Fin r → I) (κ : Fin (q + 1) → Fin r) : ¬Function.Injective (ι ∘ κ) :=
  fun h ↦ Fintype.not_injective_of_card_lt κ
    (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hr) h.of_comp

theorem familyRestriction_zero_of_small_image {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {a b r p q : ℕ}
    (V : Fin a → X.Opens) (W : Fin b → X.Opens)
    (ι : Fin r → Fin a) (κ : Fin b → Fin r)
    (hρ : ∀ i, W i ≤ V ((ι ∘ κ) i)) (hr : r ≤ q) (c : cechObj s V p q)
    (hc : ∀ α, ¬Function.Injective α → c α = 0) :
    familyCechRestriction s V W (ι ∘ κ) hρ p q c = 0 := by
  funext α
  change deRhamSecRes s _ p (c (ι ∘ (κ ∘ α))) = 0
  rw [hc _ (small_factor_noninjective hr ι (κ ∘ α)), map_zero]

def monicSecondPrimitive (u : B) : cechObj sAmbientP5L monicVFamily 7 4 :=
  familyH sAmbientP5L originalSixOpen monicVFamily monicQuad.πV monicVSecond
    (originalSixClosed u).val

theorem monicSecondPrimitive_diff (u : B) :
    cechDiff sAmbientP5L monicVFamily 7 4 (monicSecondPrimitive u) =
      -familyCechRestriction sAmbientP5L originalSixOpen monicVFamily
        monicQuad.πV monicVFirst_le 7 5 (originalSixClosed u).val := by
  have hz : familyCechRestriction sAmbientP5L originalSixOpen monicVFamily
      monicVSecond monicVSecond_le 7 5 (originalSixClosed u).val = 0 :=
    familyRestriction_zero_of_small_image sAmbientP5L originalSixOpen monicVFamily
      (Fin.castAdd 4) (splitVSecond monicComplementFourCover projectiveProjectionCover)
      monicVSecond_le (by decide) (originalSixClosed u).val
      (originalSixClosed_noninjective u)
  simpa only [monicSecondPrimitive, hz, zero_sub] using
    familyH_diff sAmbientP5L originalSixOpen monicVFamily monicQuad.πV monicVSecond
      monicVFirst_le monicVSecond_le (Or.inr rfl) (originalSixClosed u).val
      (originalSixClosed u).cech_closed

theorem monicQuad_left_zero (u : B) :
    familyCechPullback (g := monicComplementUnion.ι) rfl
      originalSixCover.open_ monicQuad.CovU.open_ monicQuad.ρX monicQuad.hρX 7 5
      (originalSixClosed u).val = 0 :=
  familyCechPullback_zero_of_small_image rfl originalSixCover.open_ monicQuad.CovU.open_
    monicQuad.ρX monicQuad.hρX (Fin.natAdd 2) id rfl (by decide)
    (originalSixClosed u).val (originalSixClosed_noninjective u)

def monicIPair (i : Fin 8) : Fin 4 × Fin 2 := finProdFinEquiv.symm i

def monicIFirst (i : Fin 8) : Fin 6 := Fin.natAdd 2 (monicIPair i).1

def monicISecond (i : Fin 8) : Fin 6 := Fin.castAdd 4 (monicIPair i).2

theorem monicI_open (i : Fin 8) :
    monicQuad.CovUV.toAmbient i =
      originalSixOpen (monicIFirst i) ⊓ originalSixOpen (monicISecond i) :=
  (interOpens_toAmbient monicComplementFourCover projectiveProjectionCover i).trans
    (congrArg₂ (· ⊓ ·) (monicFour_toAmbient (monicIPair i).1)
      (projectionTwo_toAmbient (monicIPair i).2))

theorem monicIFirst_le (i : Fin 8) :
    monicQuad.CovUV.toAmbient i ≤ originalSixOpen (monicIFirst i) :=
  (le_of_eq (monicI_open i)).trans inf_le_left

theorem monicISecond_le (i : Fin 8) :
    monicQuad.CovUV.toAmbient i ≤ originalSixOpen (monicISecond i) :=
  (le_of_eq (monicI_open i)).trans inf_le_right

def monicIntermediate (u : B) : cechObj sAmbientP5L monicQuad.CovUV.toAmbient 7 4 :=
  familyH sAmbientP5L originalSixOpen monicQuad.CovUV.toAmbient monicIFirst monicISecond
    (originalSixClosed u).val

theorem monicIntermediate_closed (u : B) :
    cechDiff sAmbientP5L monicQuad.CovUV.toAmbient 7 4 (monicIntermediate u) = 0 := by
  have hr : familyCechRestriction sAmbientP5L originalSixOpen monicQuad.CovUV.toAmbient
      monicIFirst monicIFirst_le 7 5 (originalSixClosed u).val = 0 :=
    familyRestriction_zero_of_small_image (r := 4) (p := 7) (q := 5)
      sAmbientP5L originalSixOpen monicQuad.CovUV.toAmbient
      (Fin.natAdd 2) (fun i ↦ (monicIPair i).1) monicIFirst_le (by decide)
      (originalSixClosed u).val (originalSixClosed_noninjective u)
  have ht : familyCechRestriction sAmbientP5L originalSixOpen monicQuad.CovUV.toAmbient
      monicISecond monicISecond_le 7 5 (originalSixClosed u).val = 0 :=
    familyRestriction_zero_of_small_image (r := 2) (p := 7) (q := 5)
      sAmbientP5L originalSixOpen monicQuad.CovUV.toAmbient
      (Fin.castAdd 4) (fun i ↦ (monicIPair i).2) monicISecond_le (by decide)
      (originalSixClosed u).val (originalSixClosed_noninjective u)
  simpa only [monicIntermediate, hr, ht, sub_self] using
    familyH_diff sAmbientP5L originalSixOpen monicQuad.CovUV.toAmbient monicIFirst monicISecond
      monicIFirst_le monicISecond_le (Or.inr rfl) (originalSixClosed u).val
      (originalSixClosed u).cech_closed

theorem firstFive_noninjective (β : Fin 6 → Fin 6) (κ : Fin 5 → Fin 4)
    (hβ : β ∘ Fin.castSucc = (Fin.natAdd 2) ∘ κ) : ¬Function.Injective β :=
  fun h ↦ small_factor_noninjective (le_refl 4) (Fin.natAdd 2) κ
    (hβ ▸ h.comp (Fin.castSucc_injective 5))

theorem doublePrism_fraction {M : Type*} [AddCommGroup M]
    (f : (Fin 6 → Fin 6) → M)
    (hf : ∀ β, ¬Function.Injective β → f β = 0) (k l : Fin 4 → Fin 4) :
    simplexH (simplexH f monicIFirst monicISecond)
      (fun i ↦ finProdFinEquiv (k i, (0 : Fin 2)))
      (fun i ↦ finProdFinEquiv (l i, (1 : Fin 2))) id =
      f ![Fin.natAdd 2 (k 0), Fin.natAdd 2 (k 1), Fin.natAdd 2 (k 2), Fin.natAdd 2 (k 3), 0, 1] := by
  have he (β : Fin 6 → Fin 6) : f β = f ![β 0, β 1, β 2, β 3, β 4, β 5] :=
    congrArg f (by ext i; fin_cases i <;> rfl)
  have hm (a b c d e : Fin 4) (v : Fin 6) :
      f ![Fin.natAdd 2 a, Fin.natAdd 2 b, Fin.natAdd 2 c, Fin.natAdd 2 d, Fin.natAdd 2 e, v] = 0 :=
    hf _ (firstFive_noninjective _ ![a, b, c, d, e] (by ext i; fin_cases i <;> rfl))
  have hz (β : Fin 6 → Fin 6) (i j : Fin 6) (hij : i ≠ j) (hβ : β i = β j) :
      f β = 0 := hf β (fun h ↦ hij (h hβ))
  have h45 (a b c d : Fin 6) : f ![a, b, c, d, 1, 1] = 0 :=
    hz _ 4 5 (by decide) rfl
  have h12 (a b c d : Fin 6) : f ![a, 0, 0, b, c, d] = 0 :=
    hz _ 1 2 (by decide) rfl
  have h23 (a b c d : Fin 6) : f ![a, b, 0, 0, c, d] = 0 :=
    hz _ 2 3 (by decide) rfl
  have h34 (a b c d : Fin 6) : f ![a, b, c, 0, 0, d] = 0 :=
    hz _ 3 4 (by decide) rfl
  simp only [simplexH, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp_rw +singlePass [he]
  dsimp [prismIndex, Function.comp_def]
  simp only [monicIFirst, monicISecond, monicIPair, Equiv.symm_apply_apply,
    one_zsmul, neg_one_zsmul]
  simp only [show (Fin.castAdd 4 (0 : Fin 2) : Fin 6) = 0 from rfl,
    show (Fin.castAdd 4 (1 : Fin 2) : Fin 6) = 1 from rfl,
    hm, h45, h12, h23, h34, neg_zero, zero_add, add_zero, neg_neg]

theorem simplexH_singleSecond_zero {M : Type*} [AddCommGroup M]
    (f : (Fin 6 → Fin 6) → M) (hf : ∀ β, ¬Function.Injective β → f β = 0)
    (k : Fin 5 → Fin 4) (v : Fin 6) :
    simplexH f (fun i ↦ Fin.natAdd 2 (k i)) (fun _ ↦ v) id = 0 := by
  have hz (j : Fin 5) :
      f (prismIndex (fun i ↦ Fin.natAdd 2 (k i)) (fun _ ↦ v) id j) = 0 := by
    fin_cases j <;> first
      | exact hf _ (fun h ↦ (by decide : (4 : Fin 6) ≠ 5) (h (a₁ := 4) (a₂ := 5) rfl))
      | exact hf _ (firstFive_noninjective _ k (by ext i; fin_cases i <;> rfl))
  simp only [simplexH, hz, smul_zero, Finset.sum_const_zero]

theorem familyCechPullback_restrict {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) {a b d p q : ℕ}
    (A : Fin a → Y.Opens) (B : Fin b → Y.Opens) (C : Fin d → X.Opens)
    (τ : Fin b → Fin a) (hτ : ∀ i, B i ≤ A (τ i))
    (ρ : Fin d → Fin b) (hρ : ∀ i, C i ≤ f ⁻¹ᵁ B (ρ i)) (c : cechObj sY A p q) :
    familyCechPullback hf B C ρ hρ p q (familyCechRestriction sY A B τ hτ p q c) =
      familyCechPullback hf A C (τ ∘ ρ)
        (fun i _x hx ↦ hτ (ρ i) (hρ i hx)) p q c := by
  funext α
  change deRhamMap _ p (deRhamMap _ p (c ((τ ∘ ρ) ∘ α))) =
    deRhamMap _ p (c ((τ ∘ ρ) ∘ α))
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p (c ((τ ∘ ρ) ∘ α)))
  ext x
  change (Y.presheaf.map _ ≫ f.appLE _ _ _).hom x = (f.appLE _ _ _).hom x
  rw [Scheme.Hom.map_appLE]
  rfl

def monicSecondPrimitiveOn (u : B) :
    cechObj (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L) monicQuad.CovV.open_ 7 4 :=
  familyCechPullback (g := projectiveProjectionNeighbourhood.ι) rfl monicVFamily
    monicQuad.CovV.open_ id (fun _ ↦ le_rfl) 7 4 (monicSecondPrimitive u)

theorem monicSecondPrimitiveOn_diff (u : B) :
    cechDiff (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      monicQuad.CovV.open_ 7 4 (monicSecondPrimitiveOn u) =
      -familyCechPullback (g := projectiveProjectionNeighbourhood.ι) rfl
        originalSixCover.open_ monicQuad.CovV.open_ monicQuad.πV monicQuad.hπV 7 5
        (originalSixClosed u).val := by
  unfold monicSecondPrimitiveOn
  erw [familyCechPullback_diff, monicSecondPrimitive_diff, map_neg]
  exact congrArg Neg.neg
    (familyCechPullback_restrict (f := projectiveProjectionNeighbourhood.ι) rfl originalSixOpen
      monicVFamily monicQuad.CovV.open_ monicQuad.πV monicVFirst_le id (fun _ ↦ le_rfl)
      (originalSixClosed u).val)

theorem monicSecondPrimitiveOn_closed (u : B) :
    cechDeRhamDH (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      monicQuad.CovV 7 4 (monicSecondPrimitiveOn u) = 0 :=
  funext (affineFamily_deRham_closed (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (ambientChart_topZero projectiveProjectionNeighbourhood) monicQuad.CovV.open_
    monicQuad.CovV.isAffine (monicSecondPrimitiveOn u))

theorem familyCechPullback_comp {K : Type} [CommRing K] {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) {a b d p q : ℕ}
    (A : Fin a → Z.Opens) (B : Fin b → Y.Opens) (C : Fin d → X.Opens)
    (τ : Fin b → Fin a) (hτ : ∀ i, B i ≤ g ⁻¹ᵁ A (τ i))
    (ρ : Fin d → Fin b) (hρ : ∀ i, C i ≤ f ⁻¹ᵁ B (ρ i)) (c : cechObj sZ A p q) :
    familyCechPullback hf B C ρ hρ p q (familyCechPullback hg A B τ hτ p q c) =
      familyCechPullback (g := f ≫ g) (by rw [Category.assoc, hg, hf]) A C (τ ∘ ρ)
        (fun i _x hx ↦ hτ (ρ i) (hρ i hx)) p q c := by
  funext α
  change deRhamMap _ p (deRhamMap _ p (c ((τ ∘ ρ) ∘ α))) =
    deRhamMap _ p (c ((τ ∘ ρ) ∘ α))
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p (c ((τ ∘ ρ) ∘ α)))
  ext x
  change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom x = ((f ≫ g).appLE _ _ _).hom x
  rw [Scheme.Hom.appLE_comp_appLE]

theorem monicVFamily_overlap (i : Fin 8) :
    monicVFamily (monicQuad.ρV i) = monicQuad.CovUV.toAmbient i :=
  Fin.append_left (monicComplementFourCover.interOpens projectiveProjectionCover).toAmbient
    projectiveProjectionCover.toAmbient i

theorem monicVFirst_overlap : monicQuad.πV ∘ monicQuad.ρV = monicIFirst := by
  funext i
  change Fin.addCases (fun j : Fin 8 ↦ Fin.natAdd 2 (monicIPair j).1)
    (Fin.castAdd 4) (Fin.castAdd 2 i) = Fin.natAdd 2 (monicIPair i).1
  exact Fin.addCases_left i

theorem monicVSecond_overlap : monicVSecond ∘ monicQuad.ρV = monicISecond := by
  funext i
  change Fin.castAdd 4 (Fin.addCases (fun j : Fin 8 ↦ (monicIPair j).2) id
    (Fin.castAdd 2 i)) = Fin.castAdd 4 (monicIPair i).2
  exact congrArg (Fin.castAdd 4) (Fin.addCases_left i)

theorem monicSecondPrimitive_overlap (u : B) :
    familyCechRestriction sAmbientP5L monicVFamily monicQuad.CovUV.toAmbient monicQuad.ρV
      (fun i ↦ le_of_eq (monicVFamily_overlap i).symm) 7 4 (monicSecondPrimitive u) =
      monicIntermediate u := by
  have h := familyH_restrict (p := 7) (q := 4) sAmbientP5L originalSixOpen monicVFamily
      monicQuad.πV monicVSecond monicVFirst_le monicVSecond_le monicQuad.CovUV.toAmbient
      monicQuad.ρV (fun i ↦ le_of_eq (monicVFamily_overlap i).symm) (originalSixClosed u).val
  erw [monicVFirst_overlap, monicVSecond_overlap] at h
  exact h

def ambientTopClosedPullback {a q : ℕ} (W : ambientP5L.Opens)
    (C : FinAffineCover W.toScheme) (A : Fin a → ambientP5L.Opens)
    (ρ : Fin C.m → Fin a) (hρ : ∀ i, C.open_ i ≤ W.ι ⁻¹ᵁ A (ρ i))
    (c : cechObj sAmbientP5L A 7 q) (hc : cechDiff sAmbientP5L A 7 q c = 0) :
    ClosedCech (W.ι ≫ sAmbientP5L) C 7 q where
  val := familyCechPullback (g := W.ι) rfl A C.open_ ρ hρ 7 q c
  cech_closed := (familyCechPullback_diff (g := W.ι) rfl A C.open_ ρ hρ 7 q c).trans
    ((congrArg (familyCechPullback (g := W.ι) rfl A C.open_ ρ hρ 7 (q + 1)) hc).trans
      (map_zero _))
  deRham_closed := funext (affineFamily_deRham_closed (W.ι ≫ sAmbientP5L)
    (ambientChart_topZero W) C.open_ C.isAffine
    (familyCechPullback (g := W.ι) rfl A C.open_ ρ hρ 7 q c))

def monicIntermediateOn (u : B) :
    ClosedCech ((monicComplementUnion ⊓ projectiveProjectionNeighbourhood).ι ≫ sAmbientP5L)
      monicQuad.CovUV 7 4 :=
  ambientTopClosedPullback (monicComplementUnion ⊓ projectiveProjectionNeighbourhood)
    monicQuad.CovUV monicQuad.CovUV.toAmbient id (fun _ x hx ↦ ⟨x, hx, rfl⟩)
    (monicIntermediate u) (monicIntermediate_closed u)

theorem familyCechPullback_hom_congr {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    {a b p q : ℕ} (A : Fin a → Y.Opens) (C : Fin b → X.Opens)
    (ρ : Fin b → Fin a) (hρf : ∀ i, C i ≤ f ⁻¹ᵁ A (ρ i))
    (hρg : ∀ i, C i ≤ g ⁻¹ᵁ A (ρ i)) (c : cechObj sY A p q) :
    familyCechPullback hf A C ρ hρf p q c = familyCechPullback hg A C ρ hρg p q c := by
  cases hfg
  rfl

theorem monicSecondPrimitiveOn_overlap (u : B) :
    familyCechPullback
      (g := ambientP5L.homOfLE
        (inf_le_right : monicComplementUnion ⊓ projectiveProjectionNeighbourhood ≤
          projectiveProjectionNeighbourhood))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      monicQuad.CovV.open_ monicQuad.CovUV.open_ monicQuad.ρV monicQuad.hρV 7 4
      (monicSecondPrimitiveOn u) = (monicIntermediateOn u).val := by
  unfold monicSecondPrimitiveOn
  erw [familyCechPullback_comp]
  refine (familyCechPullback_hom_congr
    (ambientP5L.homOfLE_ι
      (inf_le_right : monicComplementUnion ⊓ projectiveProjectionNeighbourhood ≤
        projectiveProjectionNeighbourhood))
    (by rw [Scheme.homOfLE_ι]) rfl monicVFamily monicQuad.CovUV.open_ monicQuad.ρV
    (fun i _x hx ↦ monicQuad.hρV i hx)
    (fun i x hx ↦ (le_of_eq (monicVFamily_overlap i).symm) ⟨x, hx, rfl⟩)
    (monicSecondPrimitive u)).trans ?_
  have h := familyCechPullback_restrict
    (f := (monicComplementUnion ⊓ projectiveProjectionNeighbourhood).ι) rfl
    monicVFamily monicQuad.CovUV.toAmbient monicQuad.CovUV.open_ monicQuad.ρV
    (fun i ↦ le_of_eq (monicVFamily_overlap i).symm) id (fun _ x hx ↦ ⟨x, hx, rfl⟩)
    (monicSecondPrimitive u)
  exact h.symm.trans (congrArg
    (familyCechPullback (g := (monicComplementUnion ⊓ projectiveProjectionNeighbourhood).ι)
      rfl monicQuad.CovUV.toAmbient monicQuad.CovUV.open_ id (fun _ x hx ↦ ⟨x, hx, rfl⟩) 7 4)
    (monicSecondPrimitive_overlap u))

theorem monicSecond_suspension (u : B) :
    mayerVietorisConnecting (monicQuad.toChainSquare sAmbientP5L)
      (monicQuad.comparison_isQuasiIso sAmbientP5L monicComplement_sup_projectionNeighbourhood)
      11 (monicIntermediateOn u).toTotalClass = -(originalSixClosed u).toTotalClass :=
  cech_mv_suspension sAmbientP5L monicQuad monicComplement_sup_projectionNeighbourhood
    (monicIntermediateOn u) (originalSixClosed u) (monicQuad_left_zero u)
    (monicSecondPrimitiveOn u) (monicSecondPrimitiveOn_closed u)
    ((monicSecondPrimitiveOn_diff u).trans (neg_one_zsmul _).symm)
    (monicSecondPrimitiveOn_overlap u)

abbrev monicIntersectionOpen : ambientP5L.Opens :=
  monicComplementUnion ⊓ projectiveProjectionNeighbourhood

def firstOpen (a : Fin 2) : monicIntersectionOpen.toScheme.Opens :=
  ⨆ k : Fin 4, monicQuad.CovUV.open_ (finProdFinEquiv (k, a))

def firstCover (a : Fin 2) : FinAffineCover (firstOpen a).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun k : Fin 4 ↦ monicQuad.CovUV.open_ (finProdFinEquiv (k, a)))
    (fun k ↦ le_iSup (fun l : Fin 4 ↦ monicQuad.CovUV.open_ (finProdFinEquiv (l, a))) k)
    (fun k ↦ monicQuad.CovUV.isAffine (finProdFinEquiv (k, a))) rfl

theorem firstOpen_covers : firstOpen 0 ⊔ firstOpen 1 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ ⨆ i, monicQuad.CovUV.open_ i from monicQuad.CovUV.covers.symm ▸ trivial)
  obtain ⟨⟨k, a⟩, rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).surjective i
  fin_cases a
  · exact Or.inl (le_iSup (fun l : Fin 4 ↦ monicQuad.CovUV.open_ (finProdFinEquiv (l, (0 : Fin 2)))) k hi)
  · exact Or.inr (le_iSup (fun l : Fin 4 ↦ monicQuad.CovUV.open_ (finProdFinEquiv (l, (1 : Fin 2)))) k hi)

theorem firstCover_toAmbient (a : Fin 2) (k : Fin 4) :
    (firstCover a).toAmbient k = monicQuad.CovUV.open_ (finProdFinEquiv (k, a)) := by
  change (firstOpen a).ι ''ᵁ ((firstOpen a).ι ⁻¹ᵁ
    monicQuad.CovUV.open_ (finProdFinEquiv (k, a))) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (show monicQuad.CovUV.open_ (finProdFinEquiv (k, a)) ≤ firstOpen a from
      le_iSup (fun l : Fin 4 ↦ monicQuad.CovUV.open_ (finProdFinEquiv (l, a))) k)]

def firstQuad : ExcisionCoverQuad (firstOpen 0) (firstOpen 1) :=
  splitQuad firstOpen_covers monicQuad.CovUV (firstCover 0) (firstCover 1)
    (fun k : Fin 4 ↦ finProdFinEquiv (k, (0 : Fin 2)))
    (fun k : Fin 4 ↦ finProdFinEquiv (k, (1 : Fin 2)))
    (fun k ↦ le_of_eq (firstCover_toAmbient 0 k))
    (fun k ↦ le_of_eq (firstCover_toAmbient 1 k))

theorem familyValue_noninjective {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {a p q : ℕ}
    (A : Fin a → X.Opens) (U : X.Opens) (c : cechObj s A p q)
    (hc : ∀ β, ¬Function.Injective β → c β = 0)
    (β : Fin (q + 1) → Fin a) (hβ : ¬Function.Injective β) : familyValue s A U c β = 0 := by
  unfold familyValue
  split_ifs
  · rw [hc β hβ, map_zero]
  · rfl

theorem monicIntermediate_single_value (u : B) (k : Fin 5 → Fin 4) (a : Fin 2) :
    monicIntermediate u (fun i ↦ finProdFinEquiv (k i, a)) = 0 := by
  let γ : Fin 5 → Fin 8 := fun i ↦ finProdFinEquiv (k i, a)
  let F := familyValue sAmbientP5L originalSixOpen (opensInter monicQuad.CovUV.toAmbient γ)
    (originalSixClosed u).val
  change simplexH F (fun i ↦ monicIFirst (γ i)) (fun i ↦ monicISecond (γ i)) id = 0
  have hF : ∀ β, ¬Function.Injective β → F β = 0 :=
    familyValue_noninjective sAmbientP5L originalSixOpen _ (originalSixClosed u).val
      (originalSixClosed_noninjective u)
  simpa only [γ, monicIFirst, monicISecond, monicIPair, Equiv.symm_apply_apply] using
    simplexH_singleSecond_zero F hF k (Fin.castAdd 4 a)

theorem firstQuad_left_zero (u : B) :
    familyCechPullback (g := (firstOpen 0).ι) rfl firstQuad.CovX.open_ firstQuad.CovU.open_
      firstQuad.ρX firstQuad.hρX 7 4 (monicIntermediateOn u).val = 0 := by
  funext α
  change deRhamMap _ 7 (deRhamMap _ 7
    (monicIntermediate u (fun i ↦ finProdFinEquiv (α i, (0 : Fin 2))))) = 0
  erw [monicIntermediate_single_value, map_zero, map_zero]

theorem familyH_deRham_closed {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {a b p q : ℕ}
    (A : Fin a → X.Opens) (D : Fin b → X.Opens) (r t : Fin b → Fin a)
    (c : cechObj s A p (q + 1))
    (hc : ∀ α, deRhamDiff K (Sec s (opensInter A α)) p (c α) = 0)
    (α : Fin (q + 1) → Fin b) :
    deRhamDiff K (Sec s (opensInter D α)) p (familyH s A D r t c α) = 0 := by
  classical
  unfold familyH simplexH
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  unfold familyValue
  split_ifs
  · change (-1 : ℤ) ^ j.val • deRhamDiff K _ p (deRhamMap _ p _) = 0
    rw [← deRhamMap_diff, hc, map_zero, smul_zero]
  · rw [map_zero, smul_zero]

abbrev firstStructure := monicIntersectionOpen.ι ≫ sAmbientP5L

def firstVFamily : Fin firstQuad.CovV.m → monicIntersectionOpen.toScheme.Opens :=
  splitVFamily (firstCover 0) (firstCover 1)

def firstVSecond : Fin firstQuad.CovV.m → Fin monicQuad.CovUV.m :=
  fun i ↦ finProdFinEquiv (splitVSecond (firstCover 0) (firstCover 1) i, (1 : Fin 2))

theorem firstVSecond_le (i : Fin firstQuad.CovV.m) :
    firstVFamily i ≤ monicQuad.CovUV.open_ (firstVSecond i) :=
  (splitVFamily_second (firstCover 0) (firstCover 1) i).trans
    (le_of_eq (firstCover_toAmbient 1 _))

theorem firstVFirst_le (i : Fin firstQuad.CovV.m) :
    firstVFamily i ≤ monicQuad.CovUV.open_ (firstQuad.πV i) := by
  intro x hx
  have hxV : x ∈ firstOpen 1 :=
    (firstCover 1).toAmbient_le _
      (splitVFamily_second (firstCover 0) (firstCover 1) i hx)
  exact firstQuad.hπV i
    (show (⟨x, hxV⟩ : (firstOpen 1).toScheme) ∈ firstQuad.CovV.open_ i from hx)

theorem monicIntermediateOn_single_value (u : B) (k : Fin 5 → Fin 4) (a : Fin 2) :
    (monicIntermediateOn u).val (fun i ↦ finProdFinEquiv (k i, a)) = 0 := by
  change deRhamMap _ 7 (monicIntermediate u (fun i ↦ finProdFinEquiv (k i, a))) = 0
  erw [monicIntermediate_single_value, map_zero]

def monicFirstPrimitive (u : B) : cechObj firstStructure firstVFamily 7 3 :=
  familyH firstStructure monicQuad.CovUV.open_ firstVFamily firstQuad.πV firstVSecond
    (monicIntermediateOn u).val

theorem monicFirstPrimitive_diff (u : B) :
    cechDiff firstStructure firstVFamily 7 3 (monicFirstPrimitive u) =
      -familyCechRestriction firstStructure monicQuad.CovUV.open_ firstVFamily
        firstQuad.πV firstVFirst_le 7 4 (monicIntermediateOn u).val := by
  have hz : familyCechRestriction firstStructure monicQuad.CovUV.open_ firstVFamily
      firstVSecond firstVSecond_le 7 4 (monicIntermediateOn u).val = 0 := by
    funext α
    change deRhamSecRes _ _ 7
      ((monicIntermediateOn u).val (fun i ↦ finProdFinEquiv
        (splitVSecond (firstCover 0) (firstCover 1) (α i), (1 : Fin 2)))) = 0
    erw [monicIntermediateOn_single_value, map_zero]
  simpa only [monicFirstPrimitive, hz, zero_sub] using
    familyH_diff firstStructure monicQuad.CovUV.open_ firstVFamily firstQuad.πV firstVSecond
      firstVFirst_le firstVSecond_le (Or.inl rfl) (monicIntermediateOn u).val
      (monicIntermediateOn u).cech_closed

def firstIPair (i : Fin firstQuad.CovUV.m) : Fin 4 × Fin 4 := finProdFinEquiv.symm i

def firstIFirst (i : Fin firstQuad.CovUV.m) : Fin monicQuad.CovUV.m :=
  finProdFinEquiv ((firstIPair i).1, (0 : Fin 2))

def firstISecond (i : Fin firstQuad.CovUV.m) : Fin monicQuad.CovUV.m :=
  finProdFinEquiv ((firstIPair i).2, (1 : Fin 2))

theorem firstI_open (i : Fin firstQuad.CovUV.m) :
    firstQuad.CovUV.toAmbient i =
      monicQuad.CovUV.open_ (firstIFirst i) ⊓ monicQuad.CovUV.open_ (firstISecond i) :=
  (interOpens_toAmbient (firstCover 0) (firstCover 1) i).trans
    (congrArg₂ (· ⊓ ·) (firstCover_toAmbient 0 (firstIPair i).1)
      (firstCover_toAmbient 1 (firstIPair i).2))

theorem firstIFirst_le (i : Fin firstQuad.CovUV.m) :
    firstQuad.CovUV.toAmbient i ≤ monicQuad.CovUV.open_ (firstIFirst i) :=
  (le_of_eq (firstI_open i)).trans inf_le_left

theorem firstISecond_le (i : Fin firstQuad.CovUV.m) :
    firstQuad.CovUV.toAmbient i ≤ monicQuad.CovUV.open_ (firstISecond i) :=
  (le_of_eq (firstI_open i)).trans inf_le_right

def monicFirstOverlap (u : B) : cechObj firstStructure firstQuad.CovUV.toAmbient 7 3 :=
  familyH firstStructure monicQuad.CovUV.open_ firstQuad.CovUV.toAmbient
    firstIFirst firstISecond (monicIntermediateOn u).val

theorem monicFirstOverlap_closed (u : B) :
    cechDiff firstStructure firstQuad.CovUV.toAmbient 7 3 (monicFirstOverlap u) = 0 := by
  have hz (a : Fin 2) (k : Fin firstQuad.CovUV.m → Fin 4)
      (hk : ∀ i, firstQuad.CovUV.toAmbient i ≤ monicQuad.CovUV.open_ (finProdFinEquiv (k i, a))) :
      familyCechRestriction firstStructure monicQuad.CovUV.open_ firstQuad.CovUV.toAmbient
        (fun i ↦ finProdFinEquiv (k i, a)) hk 7 4 (monicIntermediateOn u).val = 0 := by
    funext α
    change deRhamSecRes _ _ 7
      ((monicIntermediateOn u).val (fun i ↦ finProdFinEquiv (k (α i), a))) = 0
    erw [monicIntermediateOn_single_value, map_zero]
  have hr := hz 0 (fun i ↦ (firstIPair i).1) firstIFirst_le
  have ht := hz 1 (fun i ↦ (firstIPair i).2) firstISecond_le
  exact (familyH_diff firstStructure monicQuad.CovUV.open_ firstQuad.CovUV.toAmbient
    firstIFirst firstISecond firstIFirst_le firstISecond_le (Or.inl rfl)
    (monicIntermediateOn u).val (monicIntermediateOn u).cech_closed).trans
      ((congrArg₂ (· - ·) ht hr).trans (sub_self 0))

def monicFirstOverlapOn (u : B) :
    ClosedCech (((firstOpen 0) ⊓ (firstOpen 1)).ι ≫ firstStructure) firstQuad.CovUV 7 3 :=
  familyClosedCechPullback (g := ((firstOpen 0) ⊓ (firstOpen 1)).ι) rfl
    firstQuad.CovUV.toAmbient firstQuad.CovUV id (fun _ x hx ↦ ⟨x, hx, rfl⟩)
    (monicFirstOverlap u) (monicFirstOverlap_closed u)
    (familyH_deRham_closed firstStructure monicQuad.CovUV.open_ firstQuad.CovUV.toAmbient
      firstIFirst firstISecond (monicIntermediateOn u).val
      (congrFun (monicIntermediateOn u).deRham_closed))

def monicFirstPrimitiveOn (u : B) :
    cechObj ((firstOpen 1).ι ≫ firstStructure) firstQuad.CovV.open_ 7 3 :=
  familyCechPullback (g := (firstOpen 1).ι) rfl firstVFamily
    firstQuad.CovV.open_ id (fun _ ↦ le_rfl) 7 3 (monicFirstPrimitive u)

theorem monicFirstPrimitiveOn_diff (u : B) :
    cechDiff ((firstOpen 1).ι ≫ firstStructure) firstQuad.CovV.open_ 7 3
      (monicFirstPrimitiveOn u) =
      -familyCechPullback (g := (firstOpen 1).ι) rfl
        firstQuad.CovX.open_ firstQuad.CovV.open_ firstQuad.πV firstQuad.hπV 7 4
        (monicIntermediateOn u).val := by
  unfold monicFirstPrimitiveOn
  erw [familyCechPullback_diff, monicFirstPrimitive_diff, map_neg]
  exact congrArg Neg.neg
    (familyCechPullback_restrict (f := (firstOpen 1).ι) rfl monicQuad.CovUV.open_
      firstVFamily firstQuad.CovV.open_ firstQuad.πV firstVFirst_le id (fun _ ↦ le_rfl)
      (monicIntermediateOn u).val)

theorem monicFirstPrimitiveOn_closed (u : B) :
    cechDeRhamDH ((firstOpen 1).ι ≫ firstStructure) firstQuad.CovV 7 3
      (monicFirstPrimitiveOn u) = 0 := by
  funext α
  change deRhamDiff GenericField _ 7 (deRhamMap _ 7 _) = 0
  rw [← deRhamMap_diff]
  have h := familyH_deRham_closed firstStructure monicQuad.CovUV.open_ firstVFamily
    firstQuad.πV firstVSecond (monicIntermediateOn u).val
    (congrFun (monicIntermediateOn u).deRham_closed) α
  exact (congrArg (deRhamMap _ 8) h).trans (map_zero _)

theorem firstVFamily_overlap (i : Fin firstQuad.CovUV.m) :
    firstVFamily (firstQuad.ρV i) = firstQuad.CovUV.toAmbient i :=
  Fin.append_left ((firstCover 0).interOpens (firstCover 1)).toAmbient
    (firstCover 1).toAmbient i

theorem firstVFirst_overlap : firstQuad.πV ∘ firstQuad.ρV = firstIFirst := by
  funext i
  change Fin.addCases
    (fun j : Fin 16 ↦ (finProdFinEquiv ((firstIPair j).1, (0 : Fin 2)) : Fin 8))
    (fun k : Fin 4 ↦ (finProdFinEquiv (k, (1 : Fin 2)) : Fin 8)) (Fin.castAdd 4 i) =
      firstIFirst i
  exact Fin.addCases_left i

theorem firstVSecond_overlap : firstVSecond ∘ firstQuad.ρV = firstISecond := by
  funext i
  change finProdFinEquiv (Fin.addCases (fun j : Fin 16 ↦ (firstIPair j).2) id
    (Fin.castAdd 4 i), (1 : Fin 2)) = finProdFinEquiv ((firstIPair i).2, (1 : Fin 2))
  exact congrArg (fun k : Fin 4 ↦ finProdFinEquiv (k, (1 : Fin 2))) (Fin.addCases_left i)

theorem monicFirstPrimitive_overlap (u : B) :
    familyCechRestriction firstStructure firstVFamily firstQuad.CovUV.toAmbient firstQuad.ρV
      (fun i ↦ le_of_eq (firstVFamily_overlap i).symm) 7 3 (monicFirstPrimitive u) =
      monicFirstOverlap u := by
  have h := familyH_restrict (p := 7) (q := 3) firstStructure monicQuad.CovUV.open_
    firstVFamily firstQuad.πV firstVSecond firstVFirst_le firstVSecond_le
    firstQuad.CovUV.toAmbient firstQuad.ρV
    (fun i ↦ le_of_eq (firstVFamily_overlap i).symm) (monicIntermediateOn u).val
  erw [firstVFirst_overlap, firstVSecond_overlap] at h
  exact h

theorem monicFirstPrimitiveOn_overlap (u : B) :
    familyCechPullback
      (g := monicIntersectionOpen.toScheme.homOfLE
        (inf_le_right : firstOpen 0 ⊓ firstOpen 1 ≤ firstOpen 1))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      firstQuad.CovV.open_ firstQuad.CovUV.open_ firstQuad.ρV firstQuad.hρV 7 3
      (monicFirstPrimitiveOn u) = (monicFirstOverlapOn u).val := by
  unfold monicFirstPrimitiveOn
  erw [familyCechPullback_comp]
  refine (familyCechPullback_hom_congr
    (monicIntersectionOpen.toScheme.homOfLE_ι
      (inf_le_right : firstOpen 0 ⊓ firstOpen 1 ≤ firstOpen 1))
    (by rw [Scheme.homOfLE_ι]) rfl firstVFamily firstQuad.CovUV.open_ firstQuad.ρV
    (fun i _x hx ↦ firstQuad.hρV i hx)
    (fun i x hx ↦ (le_of_eq (firstVFamily_overlap i).symm) ⟨x, hx, rfl⟩)
    (monicFirstPrimitive u)).trans ?_
  have h := familyCechPullback_restrict
    (f := (firstOpen 0 ⊓ firstOpen 1).ι) rfl firstVFamily firstQuad.CovUV.toAmbient
    firstQuad.CovUV.open_ firstQuad.ρV (fun i ↦ le_of_eq (firstVFamily_overlap i).symm)
    id (fun _ x hx ↦ ⟨x, hx, rfl⟩) (monicFirstPrimitive u)
  exact h.symm.trans (congrArg
    (familyCechPullback (g := (firstOpen 0 ⊓ firstOpen 1).ι) rfl
      firstQuad.CovUV.toAmbient firstQuad.CovUV.open_ id (fun _ x hx ↦ ⟨x, hx, rfl⟩) 7 3)
    (monicFirstPrimitive_overlap u))

theorem monicFirst_suspension (u : B) :
    mayerVietorisConnecting (firstQuad.toChainSquare firstStructure)
      (firstQuad.comparison_isQuasiIso firstStructure firstOpen_covers)
      10 (monicFirstOverlapOn u).toTotalClass = -(monicIntermediateOn u).toTotalClass :=
  cech_mv_suspension firstStructure firstQuad firstOpen_covers
    (monicFirstOverlapOn u) (monicIntermediateOn u) (firstQuad_left_zero u)
    (monicFirstPrimitiveOn u) (monicFirstPrimitiveOn_closed u)
    ((monicFirstPrimitiveOn_diff u).trans (neg_one_zsmul _).symm)
    (monicFirstPrimitiveOn_overlap u)

theorem monicDouble_suspension (u : B) :
    mayerVietorisConnecting (monicQuad.toChainSquare sAmbientP5L)
      (monicQuad.comparison_isQuasiIso sAmbientP5L monicComplement_sup_projectionNeighbourhood)
      11 (mayerVietorisConnecting (firstQuad.toChainSquare firstStructure)
        (firstQuad.comparison_isQuasiIso firstStructure firstOpen_covers)
        10 (monicFirstOverlapOn u).toTotalClass) = (originalSixClosed u).toTotalClass := by
  erw [monicFirst_suspension, map_neg, monicSecond_suspension, neg_neg]

theorem monicDouble_suspension_pullback (u : B) :
    H_dR_pullback productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
      (H_dR_equiv sAmbientP5L hAmbientP5L originalSixCover 12
        (mayerVietorisConnecting (monicQuad.toChainSquare sAmbientP5L)
          (monicQuad.comparison_isQuasiIso sAmbientP5L monicComplement_sup_projectionNeighbourhood)
          11 (mayerVietorisConnecting (firstQuad.toChainSquare firstStructure)
            (firstQuad.comparison_isQuasiIso firstStructure firstOpen_covers)
            10 (monicFirstOverlapOn u).toTotalClass))) =
      monicFractionClass monicHomogPoly concreteMonicData canonicalPfaffianTwoForm
        (boundedNumeratorOfB u) := by
  erw [monicDouble_suspension]
  exact originalSixClosed_pullback u

end QcrGysinBTMVImageTheorem
