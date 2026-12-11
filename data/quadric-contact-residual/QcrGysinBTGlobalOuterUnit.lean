import Proposal.QcrGysinBTGlobalOuterMV
import Proposal.QcrGysinBTGlobalOuterNormal

/-!
# One-open outer unit comparisons and inverse-prism reductions

Consolidates the one-open outer augmentation, mixed-prism vanishing,
local-fiber comparison, canonical source unit (`globalUnit`, `curveGlobalUnit`),
supported-row reduction (`oneOpenSupportRowEquiv`), and intersection normal-data
unit cochain (`oneOpenIntersectionUnitClass`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

/-! ## Part 1: One-open augmentation and normal-unit collapse -/

namespace QcrGysinBTGlobalOuterUnitDone

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTLocalToGlobalUnit
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowCompat
open scoped BigOperators

attribute [local irreducible] Sec Sec.commRing Sec.algebra

section OneOpen

variable {K : Type} [CommRing K] {X : Scheme}

private theorem topInter (q : ℕ) (α : Fin (q + 1) → Fin 1) :
    opensInter (fun _ : Fin 1 ↦ (⊤ : X.Opens)) α = ⊤ := by
  simp [opensInter]

variable (A : SectionsComplex K X)

/-- Every tuple in a one-open cover has the same section space. -/
def oneOpenCoefficientEquiv (p q : ℕ) :
    (A.sections p).obj ⊤ ≃ₗ[K]
      (A.outer (fun _ : Fin 1 ↦ ⊤)).obj p q where
  toFun x α := (A.sections p).res (le_of_eq (topInter q α)) x
  invFun x := (A.sections p).res (le_of_eq (topInter q (fun _ ↦ 0)).symm)
    (x (fun _ ↦ 0))
  left_inv x := by
    exact ((A.sections p).res_comp _ _ x).trans ((A.sections p).res_id ⊤ x)
  right_inv x := by
    funext α
    have he : α = fun _ ↦ 0 := Subsingleton.elim _ _
    subst α
    exact ((A.sections p).res_comp _ _ _).trans ((A.sections p).res_id _ _)
  map_add' x y := funext fun _ ↦ map_add _ x y
  map_smul' r x := funext fun _ ↦ map_smul _ r x

/-- Augmentation of the one-open outer complex by its local sections. -/
def oneOpenAugmentationCoefficient (p : ℕ) :
    (A.sections p).obj ⊤ →ₗ[K]
      (A.outer (fun _ : Fin 1 ↦ ⊤)).obj p 0 where
  toFun x α := (A.sections p).res (le_of_eq (topInter 0 α)) x
  map_add' x y := funext fun _ ↦ map_add _ x y
  map_smul' r x := funext fun _ ↦ map_smul _ r x

private theorem oneOpen_delta (p q : ℕ) (x : (A.sections p).obj ⊤) :
    (A.outer (fun _ : Fin 1 ↦ ⊤)).dV p q (oneOpenCoefficientEquiv A p q x) =
      (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val) •
        oneOpenCoefficientEquiv A p (q + 1) x := by
  funext α
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    (A.sections p).res _ ((A.sections p).res _ x)) =
      (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val) • (A.sections p).res _ x
  simp only [(A.sections p).res_comp, Finset.sum_smul]

private theorem oneOpenAugmentation_horizontal (p : ℕ) :
    ((A.outer (fun _ : Fin 1 ↦ ⊤)).dH p 0).comp
        (oneOpenAugmentationCoefficient A p) =
      (oneOpenAugmentationCoefficient A (p + 1)).comp (A.d p ⊤) := by
  exact LinearMap.ext fun x ↦ funext fun _ ↦ (A.natural p _ x).symm

private theorem oneOpenAugmentation_vertical (p : ℕ) :
    ((A.outer (fun _ : Fin 1 ↦ ⊤)).dV p 0).comp
        (oneOpenAugmentationCoefficient A p) = 0 := by
  apply LinearMap.ext
  intro x
  exact (oneOpen_delta A p 0 x).trans (by simp)

/-- The chain-level augmentation into the full, unnormalized one-open outer complex. -/
def oneOpenAugmentation :
    KChainMap (A.localComplex ⊤) (A.outer (fun _ : Fin 1 ↦ ⊤)).tot :=
  (A.outer (fun _ : Fin 1 ↦ ⊤)).augToTot
    (fun p ↦ (A.sections p).obj ⊤) (fun p ↦ A.d p ⊤)
    (fun p ↦ LinearMap.ext fun x ↦ A.dd p ⊤ x)
    (oneOpenAugmentationCoefficient A)
    (oneOpenAugmentation_horizontal A) (oneOpenAugmentation_vertical A)

/-- A repeated-index one-open cover computes the local sections complex. -/
theorem oneOpenAugmentation_isQuasiIso : (oneOpenAugmentation A).IsQuasiIso := by
  apply (A.outer (fun _ : Fin 1 ↦ ⊤)).augToTot_isQuasiIso
  · exact fun p ↦ (oneOpenCoefficientEquiv A p 0).injective
  · exact fun p y _ ↦ (oneOpenCoefficientEquiv A p 0).surjective y
  · intro p q y hy
    obtain ⟨x, rfl⟩ := (oneOpenCoefficientEquiv A p (q + 1)).surjective y
    refine ⟨oneOpenCoefficientEquiv A p q x, ?_⟩
    simp only [oneOpen_delta, Fin.sum_neg_one_pow, Nat.even_add_one] at hy ⊢
    by_cases h : Even q <;> simp only [h, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, zero_smul, one_smul] at hy ⊢
    have hx : x = 0 := (oneOpenCoefficientEquiv A p (q + 1 + 1)).injective
      (hy.trans (map_zero _).symm)
    simp only [hx, map_zero]

/-- Collapse of the one-open outer cohomology to local cohomology. -/
def oneOpenOuterEquiv (n : ℤ) :
    (A.outer (fun _ : Fin 1 ↦ ⊤)).tot.H n ≃ₗ[K] (A.localComplex ⊤).H n :=
  ((oneOpenAugmentation_isQuasiIso A).equiv n).symm

/-- The collapse is compatible with morphisms of sections complexes. -/
theorem oneOpenAugmentation_natural {B : SectionsComplex K X}
    (f : SectionsComplex.Map A B) :
    (f.outer (fun _ : Fin 1 ↦ ⊤)).totMap.comp (oneOpenAugmentation A) =
      (oneOpenAugmentation B).comp (f.localMap ⊤) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q h α
    cases q with
    | zero =>
      have hp : p = n := by have := h.down; omega
      subst p
      exact f.natural n _ x
    | succ q =>
      exact map_zero (f.app p _)

end OneOpen

section LocalRows

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

/-- Collapse of the one-open supported row, including repeated outer indices. -/
def outerSupportedRow_oneOpenEquiv (n : ℤ) :
    (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)).H n ≃ₗ[K]
      (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.H n :=
  oneOpenOuterEquiv ((augSections s V).row 3).total n

/-- Collapse of the one-open augmented outer complex. -/
def outerAugComplex_oneOpenEquiv (n : ℤ) :
    (outerAugComplex s V (fun _ : Fin 1 ↦ ⊤)).H n ≃ₗ[K]
      (augFixedBicomplex s V ⊤).tot.H n :=
  oneOpenOuterEquiv (augSections s V).total n

end LocalRows

section NormalUnit

variable {K : Type} [Field K] {X Z : Scheme}
variable {s : X ⟶ Spec (CommRingCat.of K)} {m : ℕ} {V : Fin m → X.Opens}
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable (D : CoherentNormalData s V iZ hZ (fun _ : Fin 1 ↦ ⊤))

/-- The cohomology class of the constant unit on an indexed family. -/
def familyUnitClass (s : X ⟶ Spec (CommRingCat.of K)) {k : ℕ}
    (W : Fin k → X.Opens) : (familyBicomplex s W).tot.H 0 :=
  (familyBicomplex s W).tot.mkH 0 (familyUnit s W) (familyUnit_closed s W)

/-- The one-open normal map on the source unit is the augmentation of its
local normal-row representative. -/
theorem outerNormalChainMap_oneOpen :
    (outerNormalChainMap D).f 0
        (familyUnit (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤)) =
      (oneOpenAugmentation ((augSections s V).row 3).total).f 6
        (D.rowSlot 0 ⊤ (deRhamOne (K := K))) := by
  funext p q h α
  cases q with
  | zero =>
    have hp : p = 6 := by have := h.down; omega
    subst p
    rw [outerNormalChainMap_one]
    change D.rowSlot 0 _ (deRhamOne (K := K)) =
      (cohomologyRowMap (augFixedBicomplexRes s V (le_of_eq (topInter 0 α))) 3).totMap.f 6
        (D.rowSlot 0 ⊤ (deRhamOne (K := K)))
    convert! (D.rowSlot_natural 0 (le_of_eq (topInter 0 α))
      (deRhamOne (K := K))).symm using 1
    simp only [deRhamSecRes, deRhamMap_one]
    rfl
  | succ q =>
    change shiftRowInclFun
      (((augSections s V).row 3).total.outer (fun _ : Fin 1 ↦ ⊤)) 6 0 _
      p (q + 1) h α = 0
    have hp : ¬ 6 ≤ p := by
      have he : p + (q + 1) = 6 := h.down
      omega
    exact congrFun (shiftRowInclFun_of_lt
      (((augSections s V).row 3).total.outer (fun _ : Fin 1 ↦ ⊤))
      6 0 _ p (q + 1) h hp) α

/-- On cohomology the one-open collapse sends the normal image of the unit
to the frozen local normal-unit row class. -/
theorem outerSupportedRow_oneOpenEquiv_unit :
    outerSupportedRow_oneOpenEquiv s V 6
      (shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0
        ((outerNormalChainMap D).mapH 0
          (familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤)))) =
      normalUnitRowClass D ⊤ := by
  have he :
      shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0
        ((outerNormalChainMap D).mapH 0
          (familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤))) =
        (oneOpenAugmentation ((augSections s V).row 3).total).mapH 6
          (normalUnitRowClass D ⊤) :=
    congrArg Submodule.Quotient.mk (Subtype.ext (outerNormalChainMap_oneOpen D))
  exact (congrArg (outerSupportedRow_oneOpenEquiv s V 6) he).trans
    (LinearEquiv.symm_apply_apply
      ((oneOpenAugmentation_isQuasiIso ((augSections s V).row 3).total).equiv 6)
      (normalUnitRowClass D ⊤))

end NormalUnit

section ComplementCharts

open QcrGysinClass QcrGysinClassClosing QcrGysinBT

attribute [local irreducible] H_dR_support
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

/-- On complement charts every global supported class has the required
restriction, including the image of the global normal unit. -/
theorem chart_restrict_eq_curveLocalClass_of_le (k : Fin curveCover.m)
    (hk : curveCover.open_ k ≤ U_C)
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6) :
    finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k z =
      curveLocalClass k :=
  (chart_restrict_eq_zero_of_le k hk 6 z).trans
    ((chart_restrict_eq_zero_of_le k hk 6 gammaSupported).symm.trans
      (gammaSupported_restrict k))

end ComplementCharts

end QcrGysinBTGlobalOuterUnitDone

/-! ## Part 2: Naturality, roofs, fibers, and mixed-prism vanishing -/

namespace QcrGysinBTGlobalOuterUnitSeal

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterUnitDone

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH
attribute [local irreducible] KComplex.boundariesInCycles

variable {K : Type} [CommRing K] {X : Scheme}

/-- The one-open collapse is natural on cohomology. -/
theorem oneOpenOuterEquiv_natural {A B : SectionsComplex K X}
    (f : SectionsComplex.Map A B) (n : ℤ)
    (x : (A.outer (fun _ : Fin 1 ↦ ⊤)).tot.H n) :
    oneOpenOuterEquiv B n ((f.outer (fun _ : Fin 1 ↦ ⊤)).totMap.mapH n x) =
      (f.localMap ⊤).mapH n (oneOpenOuterEquiv A n x) := by
  apply ((oneOpenAugmentation_isQuasiIso B).equiv n).injective
  rw [oneOpenOuterEquiv, LinearEquiv.apply_symm_apply]
  have hn := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n)
    (oneOpenAugmentation_natural A f)) (oneOpenOuterEquiv A n x)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hn
  exact (congrArg ((f.outer (fun _ : Fin 1 ↦ ⊤)).totMap.mapH n)
    (((oneOpenAugmentation_isQuasiIso A).equiv n).apply_symm_apply x)).symm.trans hn

variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

/-- One-open concentration gives concentration of the local columns. -/
theorem oneOpen_columnConcentrated
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤)) (p q : ℕ) (hq : q ≠ 3) :
    Subsingleton ((augFixedColumn s V p ⊤).H q) := by
  simpa [opensInter] using h 0 (fun _ ↦ 0) p q hq

private theorem roof_square {A B C A' B' C' : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup A'] [Module K A']
    [AddCommGroup B'] [Module K B'] [AddCommGroup C'] [Module K C']
    (i : A ≃ₗ[K] B) (p : A ≃ₗ[K] C) (i' : A' ≃ₗ[K] B') (p' : A' ≃ₗ[K] C')
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (eC : C ≃ₗ[K] C')
    (hi : ∀ y, eB (i y) = i' (eA y)) (hp : ∀ y, eC (p y) = p' (eA y)) (x : B) :
    eC (p (i.symm x)) = p' (i'.symm (eB x)) := by
  obtain ⟨y, rfl⟩ := i.surjective x
  rw [LinearEquiv.symm_apply_apply, hi, LinearEquiv.symm_apply_apply, hp]

/-- Collapse intertwines any one-open roof with its local roof. -/
theorem oneOpen_roof_natural {A B C : SectionsComplex K X}
    (i : SectionsComplex.Map A B) (p : SectionsComplex.Map A C)
    (hi : (i.outer (fun _ : Fin 1 ↦ ⊤)).totMap.IsQuasiIso)
    (hp : (p.outer (fun _ : Fin 1 ↦ ⊤)).totMap.IsQuasiIso)
    (hi' : (i.localMap ⊤).IsQuasiIso) (hp' : (p.localMap ⊤).IsQuasiIso)
    (n : ℤ) (x : (B.outer (fun _ : Fin 1 ↦ ⊤)).tot.H n) :
    oneOpenOuterEquiv C n ((hp.equiv n) ((hi.equiv n).symm x)) =
      (hp'.equiv n) ((hi'.equiv n).symm (oneOpenOuterEquiv B n x)) :=
  roof_square (hi.equiv n) (hp.equiv n) (hi'.equiv n) (hp'.equiv n)
    (oneOpenOuterEquiv A n) (oneOpenOuterEquiv B n) (oneOpenOuterEquiv C n)
    (oneOpenOuterEquiv_natural i n) (oneOpenOuterEquiv_natural p n) x

private theorem oneOpen_localSmartIncl_isQuasiIso
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤)) :
    (((augSections s V).incl 3).total.localMap ⊤).IsQuasiIso := by
  change (smartTruncIncl (augFixedBicomplex s V ⊤) 3).totMap.IsQuasiIso
  exact KBicomplexHom.totMap_isQuasiIso_of_col _ fun p ↦
    smartTruncIncl_col_isQuasiIso _ 3 p
      (fun q hq ↦ oneOpen_columnConcentrated s V h p q (by omega))

private theorem oneOpen_localSmartProj_isQuasiIso
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤)) :
    (((augSections s V).projection 3).total.localMap ⊤).IsQuasiIso := by
  change (smartProjection (augFixedBicomplex s V ⊤) 3).totMap.IsQuasiIso
  exact KBicomplexHom.totMap_isQuasiIso_of_col _ fun p ↦
    smartProjection_col_isQuasiIso _ 3 p (oneOpen_columnConcentrated s V h p)

/-- The outer roof collapses to the local smart-truncation roof. -/
theorem outerRoofEquiv_oneOpen
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤)) (n : ℤ)
    (x : (outerAugComplex s V (fun _ : Fin 1 ↦ ⊤)).H n) :
    outerSupportedRow_oneOpenEquiv s V n
        (outerRoofEquiv s V (fun _ : Fin 1 ↦ ⊤) h n x) =
      concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
        (oneOpen_columnConcentrated s V h) n (outerAugComplex_oneOpenEquiv s V n x) :=
  oneOpen_roof_natural ((augSections s V).incl 3).total
    ((augSections s V).projection 3).total
    (smartIncl_isQuasiIso s V (fun _ : Fin 1 ↦ ⊤) h)
    (smartProj_isQuasiIso s V (fun _ : Fin 1 ↦ ⊤) h)
    (oneOpen_localSmartIncl_isQuasiIso s V h) (oneOpen_localSmartProj_isQuasiIso s V h) n x

/-- Augmentation on the two entries of the local mapping fiber. -/
def oneOpenFiberAugmentation :
    KChainMap (KComplex.fib ((augmentation s V).localMap ⊤))
      (KComplex.fib (outerAugmentation s V (fun _ : Fin 1 ↦ ⊤))) :=
  KComplex.fibMap (oneOpenAugmentation (ambientSections s))
    (oneOpenAugmentation (tailSections s V).total)
    (oneOpenAugmentation_natural (ambientSections s) (augmentation s V))

/-- The full repeated-index one-open fiber computes the local fiber. -/
theorem oneOpenFiberAugmentation_isQuasiIso :
    (oneOpenFiberAugmentation s V).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso _ _ _
    (oneOpenAugmentation_isQuasiIso (ambientSections s))
    (oneOpenAugmentation_isQuasiIso (tailSections s V).total)

private theorem oneOpen_refinementHomotopyLin_augmentation_eq_zero
    (hTop : IsAffineOpen (⊤ : X.Opens)) (n : ℕ)
    (x : (deRhamComplex K (Sec s ⊤)).obj (n + 1)) :
    refinementHomotopyLin s (singleOpenCover hTop) (singleOpenCover hTop) id
      (fun _ ↦ le_refl _) n
      ((ambientCoverComparison s (singleOpenCover hTop)).totMap.f (n + 1)
        ((oneOpenAugmentation (ambientSections s)).f (n + 1) x)) = 0 := by
  funext r b h p a e β α
  change (-1 : ℤ) ^ (p + b * a + b) • deRhamSecRes s _ p 0 = 0
  simp only [map_zero, smul_zero]

/-- The mixed prism has no contribution on augmented global forms. -/
theorem oneOpen_doubleCechPrismHomotopy_augmentation_eq_zero
    (hTop : IsAffineOpen (⊤ : X.Opens)) (n : ℤ)
    (x : (deRhamComplex K (Sec s ⊤)).obj n) :
    (doubleCechPrismHomotopy s V (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top)).h n
      ((oneOpenAugmentation (ambientSections s)).f n x) = 0 := by
  cases n with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      dsimp only [doubleCechPrismHomotopy, LinearMap.comp_apply]
      simp only [refinementHomotopy]
      erw [KComplex.chainMap_objEq]
      erw [oneOpen_refinementHomotopyLin_augmentation_eq_zero, map_zero, map_zero]

/-- The prism correction disappears when the head is an augmented global form. -/
theorem oneOpen_augmentationPrismComparison_apply
    (hTop : IsAffineOpen (⊤ : X.Opens)) (n : ℤ)
    (x : (deRhamComplex K (Sec s ⊤)).obj n)
    (y : (familyBicomplex s V).tot.obj (n - 1)) :
    (augmentationPrismComparison s V (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top)).f n
      ((oneOpenAugmentation (ambientSections s)).f n x, y) =
      ((oneOpenAugmentation (ambientSections s)).f n x,
        (verticalAugmentation s V (fun _ : Fin 1 ↦ ⊤)).f (n - 1) y) := by
  rw [augmentationPrismComparison_apply,
    oneOpen_doubleCechPrismHomotopy_augmentation_eq_zero, sub_zero]

end QcrGysinBTGlobalOuterUnitSeal

/-! ## Part 3: One-open inverse-prism and inverse-roof formulas -/

namespace QcrGysinBTGlobalOuterUnitFinal

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterUnitDone
open QcrGysinBTGlobalOuterUnitSeal QcrGysinBTLocalToGlobalUnit

attribute [local irreducible] Sec Sec.commRing Sec.algebra

section Fiber

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

private def unfixTop :
    KChainMap (familyBicomplex s (fixedFamily V ⊤)).tot (familyBicomplex s V).tot :=
  (familyRestriction s (fixedFamily V ⊤) V id (fun _ ↦ le_inf le_top le_rfl)).totMap

private theorem oneOpen_localFamily_square (hTop : IsAffineOpen (⊤ : X.Opens)) :
    (ambientToComplement s V (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ le_top)).comp
        (oneOpenAugmentation (ambientSections s)) =
      (unfixTop s V).comp ((augmentation s V).localMap ⊤) := by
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
      change deRhamSecRes s _ n (deRhamSecRes s _ n x) =
        deRhamSecRes s _ n (deRhamSecRes s _ n x)
      exact (deRhamSecRes_comp_apply s _ _ n x).trans
        (deRhamSecRes_comp_apply s _ _ n x).symm
    | succ q =>
      change deRhamSecRes s _ p 0 = deRhamSecRes s _ p 0
      simp only [map_zero]

/-- Augment the ambient entry and remove the redundant top intersection in the tail. -/
def oneOpenLocalFamilyFiberAugmentation (hTop : IsAffineOpen (⊤ : X.Opens)) :
    KChainMap (KComplex.fib ((augmentation s V).localMap ⊤))
      (KComplex.fib (ambientToComplement s V (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top))) :=
  KComplex.fibMap (oneOpenAugmentation (ambientSections s)) (unfixTop s V)
    (oneOpen_localFamily_square s V hTop)

private theorem verticalAugmentation_unfixTop :
    (verticalAugmentation s V (fun _ : Fin 1 ↦ ⊤)).comp (unfixTop s V) =
      oneOpenAugmentation (tailSections s V).total := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r b h α
    cases b with
    | zero =>
      have hr : r = n := by have := h.down; omega
      subst r
      funext p q e β
      change deRhamSecRes s _ p (deRhamSecRes s _ p (x p q e β)) =
        deRhamSecRes s _ p (x p q e β)
      exact deRhamSecRes_comp_apply s _ _ p (x p q e β)
    | succ b =>
      change 0 = 0
      rfl

end Fiber

section Prism

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

omit [X.IsSeparated] in
/-- The one-open prism comparison agrees with augmentation of the local fiber. -/
theorem oneOpen_prismComparison_localFiber (hTop : IsAffineOpen (⊤ : X.Opens)) :
    (augmentationPrismComparison s V (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top)).comp (oneOpenLocalFamilyFiberAugmentation s V hTop) =
      oneOpenFiberAugmentation s V := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  change (deRhamComplex K (Sec s ⊤)).obj n ×
    (familyBicomplex s (fixedFamily V ⊤)).tot.obj (n - 1) at x
  change (augmentationPrismComparison s V (singleOpenCover hTop)
    (fun _ ↦ 0) (fun _ ↦ le_top)).f n
      ((oneOpenAugmentation (ambientSections s)).f n x.1,
        (unfixTop s V).f (n - 1) x.2) =
    ((oneOpenAugmentation (ambientSections s)).f n x.1,
      (oneOpenAugmentation (tailSections s V).total).f (n - 1) x.2)
  rw [oneOpen_augmentationPrismComparison_apply]
  exact Prod.ext rfl (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (n - 1))
    (verticalAugmentation_unfixTop s V)) x.2)

/-- The local fiber computes the full one-open family fiber. -/
theorem oneOpenLocalFamilyFiberAugmentation_isQuasiIso
    (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens)) :
    (oneOpenLocalFamilyFiberAugmentation s V hTop).IsQuasiIso := by
  intro n
  apply (Function.Bijective.of_comp_iff'
    ((augmentationPrismComparison_isQuasiIso s V hV (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top)) n) _).mp
  change Function.Bijective
    (((augmentationPrismComparison s V (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top)).mapH n).comp
        ((oneOpenLocalFamilyFiberAugmentation s V hTop).mapH n))
  simpa only [← KChainMap.mapH_comp, oneOpen_prismComparison_localFiber] using
    oneOpenFiberAugmentation_isQuasiIso s V n

/-- The inverse prism on an augmented local-fiber class is the ordinary local
family-fiber augmentation, with no homotopy correction remaining. -/
theorem oneOpen_augmentationPrismInverse_localFiber
    (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens))
    (n : ℤ) (x : (KComplex.fib ((augmentation s V).localMap ⊤)).H n) :
    ((augmentationPrismComparison_isQuasiIso s V hV (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top)).equiv n).symm
        ((oneOpenFiberAugmentation s V).mapH n x) =
      (oneOpenLocalFamilyFiberAugmentation s V hTop).mapH n x := by
  apply ((augmentationPrismComparison_isQuasiIso s V hV (singleOpenCover hTop)
    (fun _ ↦ 0) (fun _ ↦ le_top)).equiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (congrArg (fun φ ↦ φ.mapH n x)
    (oneOpen_prismComparison_localFiber s V hTop)).symm.trans
      (LinearMap.congr_fun (KChainMap.mapH_comp _ _ n) x)

end Prism

variable {K : Type} [Field K] {X Z : Scheme}
variable {s : X ⟶ Spec (CommRingCat.of K)} {m : ℕ} {V : Fin m → X.Opens}
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}

/-- The inverse outer roof on the normal unit collapses to the inverse local roof. -/
theorem oneOpen_inverseRoof_unit
    (D : CoherentNormalData s V iZ hZ (fun _ : Fin 1 ↦ ⊤))
    (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤)) :
    outerAugComplex_oneOpenEquiv s V 6
        ((outerRoofEquiv s V (fun _ : Fin 1 ↦ ⊤) h 6).symm
          (shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0
            ((outerNormalChainMap D).mapH 0
              (familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤))))) =
      (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
        (oneOpen_columnConcentrated s V h) 6).symm (normalUnitRowClass D ⊤) := by
  apply (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
    (oneOpen_columnConcentrated s V h) 6).injective
  rw [← outerRoofEquiv_oneOpen s V h 6, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, outerSupportedRow_oneOpenEquiv_unit]

end QcrGysinBTGlobalOuterUnitFinal

/-! ## Part 4: Canonical source units and one-open supported-row reduction -/

namespace QcrGysinBTGlobalOuterUnitClose

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterUnitDone
open QcrGysinBTGlobalOuterUnitSeal QcrGysinBTGlobalOuterUnitFinal
open QcrGysinBTLocalToGlobalUnit

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KChainMap.mapH outerNormalChainMap
attribute [local irreducible] augmentationFiberToSupportEquiv outerRoofEquiv
attribute [local irreducible] outerAugComplex_oneOpenEquiv concentratedTotalEquiv
attribute [local irreducible] outerFiberComparison
attribute [local irreducible] gysinToAugmentationFiber

section SourceUnit

variable {K : Type} [Field K] {X Z : Scheme} [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (iZ : Z ⟶ X)
variable (hZ : Nonempty (FinAffineCover Z)) {k : ℕ} (W : Fin k → X.Opens)
variable (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W i))
variable (hcov : ⨆ i, iZ ⁻¹ᵁ W i = ⊤)

/-- The canonical de Rham class represented by the constant family unit. -/
def globalUnit : H_dR (iZ ≫ s) hZ 0 :=
  H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hcov) 0
    (familyUnitClass (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))

/-- The source-cover inverse recovers exactly the specified unit representative. -/
theorem globalUnit_sourceCover :
    (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hcov) 0).symm
      (globalUnit s iZ hZ W haff hcov) =
      familyUnitClass (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i) :=
  LinearEquiv.symm_apply_apply _ _

end SourceUnit

section CurveUnit

open QcrGysinClass QcrGysinClassClosing QcrGysinBT QcrGysinBinding

/-- The class `1 ∈ H⁰(C)`, using the inverse-image incidence cover. -/
def curveGlobalUnit : H_dR (iC ≫ sAmbientXL) hCurve 0 :=
  globalUnit sAmbientXL iC hCurve curveCover.open_
    (fun i ↦ (curveCover.isAffine i).preimage iC)
    (iC.iSup_preimage_eq_top curveCover.covers)

/-- The normalized curve unit has the requested representative on every
choice of witnesses for its inverse-image cover. -/
theorem curveGlobalUnit_sourceCover
    (haff : ∀ i, IsAffineOpen (iC ⁻¹ᵁ curveCover.open_ i))
    (hcov : ⨆ i, iC ⁻¹ᵁ curveCover.open_ i = ⊤) :
    (H_dR_equiv (iC ≫ sAmbientXL) hCurve (normalSourceCover haff hcov) 0).symm
      curveGlobalUnit =
      familyUnitClass (iC ≫ sAmbientXL) (fun i ↦ iC ⁻¹ᵁ curveCover.open_ i) :=
  globalUnit_sourceCover sAmbientXL iC hCurve curveCover.open_ haff hcov

end CurveUnit

section OneOpen

variable {K : Type} [Field K] {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (U : X.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
variable (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
variable (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))

omit [X.IsSeparated] in
include h in
private theorem localColumnConcentrated (p q : ℕ) (hq : q ≠ 3) :
    Subsingleton ((KBicomplexHom.colComplex (augFixedBicomplex s V ⊤) p).H q) :=
  oneOpen_columnConcentrated s V h p q hq

/-- Local augmented cohomology identified with the local mapping fiber by
augmenting to the full one-open outer model and then cancelling its augmentation. -/
def oneOpenLocalAugmentedFiberEquiv (n : ℤ) :
    (augFixedBicomplex s V ⊤).tot.H n ≃ₗ[K]
      (KComplex.fib ((augmentation s V).localMap ⊤)).H n :=
  ((outerAugComplex_oneOpenEquiv s V n).symm.trans
    ((outerFiberComparison_isQuasiIso s V (fun _ : Fin 1 ↦ ⊤)).equiv n)).trans
      ((oneOpenFiberAugmentation_isQuasiIso s V).equiv n).symm

/-- The local fiber followed by the ordinary one-open family augmentation
and the canonical supported cover equivalence. -/
def oneOpenLocalFiberToSupport (n : ℤ) :
    (KComplex.fib ((augmentation s V).localMap ⊤)).H n →ₗ[K]
      H_dR_support (j := U.ι) (sX := s) rfl hX hU n :=
  (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU
    (singleOpenCover hTop) (complementCover U V hVle hV hcov)
    (fun _ ↦ 0) (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) n).toLinearMap.comp
      (((complementFiberComparison s U V hVle hV hcov (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top)).mapH n).comp
          ((oneOpenLocalFamilyFiberAugmentation s V hTop).mapH n))

/-- The actual inverse-prism supported map factors through the local fiber. -/
theorem oneOpen_augmentationFiberToSupport_localFiber (n : ℤ)
    (x : (KComplex.fib ((augmentation s V).localMap ⊤)).H n) :
    augmentationFiberToSupportEquiv s U V hVle hV hcov (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top) hX hU n
        ((oneOpenFiberAugmentation s V).mapH n x) =
      oneOpenLocalFiberToSupport s V hV hTop U hVle hcov hX hU n x := by
  unfold augmentationFiberToSupportEquiv
  change H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU
    (singleOpenCover hTop) (complementCover U V hVle hV hcov)
    (fun _ ↦ 0) (fun _ ↦ U.ι.preimage_mono (le_top : _ ≤ ⊤)) n
    ((complementFiberComparison s U V hVle hV hcov (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top)).mapH n
      (((augmentationPrismComparison_isQuasiIso s V hV (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top)).equiv n).symm
          ((oneOpenFiberAugmentation s V).mapH n x))) = _
  rw [oneOpen_augmentationPrismInverse_localFiber s V hV]
  rfl

/-- The surviving local row computed by the actual one-open inverse-prism roof. -/
def oneOpenSupportRowEquiv (n : ℤ) :
    H_dR_support (j := U.ι) (sX := s) rfl hX hU n ≃ₗ[K]
      (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.H n :=
  (augmentationFiberToSupportEquiv s U V hVle hV hcov (singleOpenCover hTop)
    (fun _ ↦ 0) (fun _ ↦ le_top) hX hU n).symm.trans
      (((outerFiberComparison_isQuasiIso s V (fun _ : Fin 1 ↦ ⊤)).equiv n).symm.trans
        ((outerAugComplex_oneOpenEquiv s V n).trans
          (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
            (localColumnConcentrated s V h) n)))

variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable (D : CoherentNormalData s V iZ hZ (fun _ : Fin 1 ↦ ⊤))
variable (haff : ∀ _ : Fin 1, IsAffineOpen (iZ ⁻¹ᵁ (⊤ : X.Opens)))
variable (hsrc : ⨆ _ : Fin 1, iZ ⁻¹ᵁ (⊤ : X.Opens) = ⊤)

/-- The global map sends the specified source unit to the specified normal row
under its own supported-row roof. -/
theorem oneOpen_globalGysin_unit_row :
    oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU 6
      (globalGysinFromData s U V hVle hV hcov (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top) D h haff hsrc hX hU 0
        (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc)) =
      normalUnitRowClass D ⊤ := by
  let u := familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤)
  have hu : gysinFromDeRhamToAugmentationFiber D h haff hsrc 0
      (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc) =
      gysinToAugmentationFiber D h 0 u :=
    congrArg (gysinToAugmentationFiber D h 0)
      (globalUnit_sourceCover s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc)
  have hg : globalGysinFromData s U V hVle hV hcov (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top) D h haff hsrc hX hU 0
      (globalUnit s iZ hZ (fun _ : Fin 1 ↦ ⊤) haff hsrc) =
      augmentationFiberToSupportEquiv s U V hVle hV hcov (singleOpenCover hTop)
        (fun _ ↦ 0) (fun _ ↦ le_top) hX hU 6
        (gysinToAugmentationFiber D h 0 u) :=
    congrArg (augmentationFiberToSupportEquiv s U V hVle hV hcov
      (singleOpenCover hTop) (fun _ ↦ 0) (fun _ ↦ le_top) hX hU 6) hu
  rw [hg]
  simp only [oneOpenSupportRowEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  unfold gysinToAugmentationFiber supportedRowFiberEquiv
  exact (congrArg (fun z ↦
      concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
        (localColumnConcentrated s V h) 6 (outerAugComplex_oneOpenEquiv s V 6 z))
    (((outerFiberComparison_isQuasiIso s V (fun _ : Fin 1 ↦ ⊤)).equiv 6).symm_apply_apply
      ((outerRoofEquiv s V (fun _ : Fin 1 ↦ ⊤) h 6).symm
        (shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0
          ((outerNormalChainMap D).mapH 0 u))))).trans
    ((congrArg (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
      (localColumnConcentrated s V h) 6) (oneOpen_inverseRoof_unit D h)).trans
        ((concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
          (localColumnConcentrated s V h) 6).apply_symm_apply (normalUnitRowClass D ⊤)))

end OneOpen

end QcrGysinBTGlobalOuterUnitClose

/-! ## Part 5: Local augmented model and one-open intersection unit -/

namespace QcrGysinBTGlobalOuterUnitEnd

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterUnitDone
open QcrGysinBTGlobalOuterUnitSeal QcrGysinBTGlobalOuterUnitFinal
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTLocalToGlobalUnit

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KChainMap.mapH outerNormalChainMap
attribute [local irreducible] augmentationFiberToSupportEquiv outerRoofEquiv
attribute [local irreducible] outerAugComplex_oneOpenEquiv concentratedTotalEquiv
attribute [local irreducible] outerFiberComparison

section OneOpen

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (U : X.Opens) (hVle : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
variable (h : OuterConcentrated s V (fun _ : Fin 1 ↦ ⊤))
variable (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))

/-- The local fiber computes supported cohomology through the actual
one-open inverse-prism roof. -/
def oneOpenLocalFiberToSupportEquiv (n : ℤ) :
    (KComplex.fib ((augmentation s V).localMap ⊤)).H n ≃ₗ[K]
      H_dR_support (j := U.ι) (sX := s) rfl hX hU n :=
  ((oneOpenFiberAugmentation_isQuasiIso s V).equiv n).trans
    (augmentationFiberToSupportEquiv s U V hVle hV hcov (singleOpenCover hTop)
      (fun _ ↦ 0) (fun _ ↦ le_top) hX hU n)

/-- Its underlying map is the ordinary local-family-fiber augmentation,
followed by the canonical supported cover equivalence. -/
theorem oneOpenLocalFiberToSupportEquiv_apply (n : ℤ)
    (x : (KComplex.fib ((augmentation s V).localMap ⊤)).H n) :
    oneOpenLocalFiberToSupportEquiv s V hV hTop U hVle hcov hX hU n x =
      oneOpenLocalFiberToSupport s V hV hTop U hVle hcov hX hU n x :=
  oneOpen_augmentationFiberToSupport_localFiber s V hV hTop U hVle hcov hX hU n x

/-- Supported cohomology computed by the local augmented total complex. -/
def oneOpenLocalAugmentedSupportEquiv (n : ℤ) :
    (augFixedBicomplex s V ⊤).tot.H n ≃ₗ[K]
      H_dR_support (j := U.ι) (sX := s) rfl hX hU n :=
  (oneOpenLocalAugmentedFiberEquiv s V n).trans
    (oneOpenLocalFiberToSupportEquiv s V hV hTop U hVle hcov hX hU n)

attribute [local irreducible] oneOpenLocalFiberToSupportEquiv oneOpenLocalAugmentedSupportEquiv

/-- The inverse-prism row comparison on the local augmented model is precisely
the local smart-truncation roof. -/
theorem oneOpenSupportRowEquiv_localAugmented (n : ℤ)
    (x : (augFixedBicomplex s V ⊤).tot.H n) :
    oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU n
      (oneOpenLocalFiberToSupport s V hV hTop U hVle hcov hX hU n
        (oneOpenLocalAugmentedFiberEquiv s V n x)) =
      concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
        (oneOpen_columnConcentrated s V h) n x := by
  rw [← oneOpen_augmentationFiberToSupport_localFiber]
  simp only [oneOpenSupportRowEquiv, oneOpenLocalAugmentedFiberEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
    (oneOpen_columnConcentrated s V h) n
    (outerAugComplex_oneOpenEquiv s V n
      (((outerFiberComparison_isQuasiIso s V (fun _ : Fin 1 ↦ ⊤)).equiv n).symm
        (((oneOpenFiberAugmentation_isQuasiIso s V).equiv n)
          (((oneOpenFiberAugmentation_isQuasiIso s V).equiv n).symm
            (((outerFiberComparison_isQuasiIso s V (fun _ : Fin 1 ↦ ⊤)).equiv n)
              ((outerAugComplex_oneOpenEquiv s V n).symm x)))))) = _
  simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- The supported-row roof factors through the local augmented model in
every degree, with no remaining outer Čech or inverse-prism comparison. -/
theorem oneOpenSupportRowEquiv_eq_localRoof (n : ℤ) :
    oneOpenSupportRowEquiv s V hV hTop U hVle hcov h hX hU n =
      (oneOpenLocalAugmentedSupportEquiv s V hV hTop U hVle hcov hX hU n).symm.trans
        (concentratedTotalEquiv (augFixedBicomplex s V ⊤) 3
          (oneOpen_columnConcentrated s V h) n) := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (oneOpenLocalAugmentedSupportEquiv s V hV hTop U hVle hcov hX hU n).surjective x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simpa only [oneOpenLocalAugmentedSupportEquiv, LinearEquiv.trans_apply,
    oneOpenLocalFiberToSupportEquiv_apply] using
      oneOpenSupportRowEquiv_localAugmented s V hV hTop U hVle hcov h hX hU n y

end OneOpen

section IntersectionUnit

open QcrGysinBTGlobalOuterNormal

attribute [local semireducible] KChainMap.mapH

variable {K : Type} [Field K] {X Z : Scheme}
variable {s : X ⟶ Spec (CommRingCat.of K)} {m : ℕ} {V : Fin m → X.Opens}
variable {iZ : Z ⟶ X}
variable (D : IntersectionNormalData s V iZ (fun _ : Fin 1 ↦ ⊤))

/-- The top-open normal unit needs only intersection normal data. -/
def oneOpenIntersectionUnitCochain :
    (cohomologyRow (augFixedBicomplex s V ⊤) 3).totObj 6 :=
  ((((augSections s V).row 3).total.sections 6).res
    (topInter 0 (fun _ ↦ 0)).ge)
      (D.rowSlot 0 0 (fun _ ↦ 0) (QcrGysinBTCoherentRow.deRhamOne (K := K)))

theorem oneOpenIntersectionUnitCochain_restrict (b : ℕ) (α : Fin (b + 1) → Fin 1) :
    D.rowSlot 0 b α (QcrGysinBTCoherentRow.deRhamOne (K := K)) =
      ((((augSections s V).row 3).total.sections 6).res (topInter b α).le)
        (oneOpenIntersectionUnitCochain D) := by
  unfold oneOpenIntersectionUnitCochain
  erw [LinearSections.res_comp]
  have hr := D.res 0 0 b (fun _ ↦ 0) α
    ((topInter b α).le.trans (topInter 0 (fun _ ↦ 0)).ge)
      (QcrGysinBTCoherentRow.deRhamOne (K := K))
  erw [QcrGysinBTCoherentRowCompat.deRhamMap_one] at hr
  exact hr

theorem oneOpenIntersectionUnitCochain_closed :
    (cohomologyRow (augFixedBicomplex s V ⊤) 3).totD 6
      (oneOpenIntersectionUnitCochain D) = 0 := by
  unfold oneOpenIntersectionUnitCochain
  change (((augSections s V).row 3).total.d 6 ⊤) _ = 0
  erw [← SectionsComplex.natural]
  have hd := D.diff 0 0 (fun _ ↦ 0) (QcrGysinBTCoherentRow.deRhamOne (K := K))
  erw [QcrGysinBTCoherentRowCompat.deRhamOne_closed, map_zero] at hd
  exact (congrArg (((((augSections s V).row 3).total.sections 7).res
    (topInter 0 (fun _ ↦ 0)).ge)) hd).trans (map_zero _)

/-- The one-open outer normal image of the unit is the augmentation of its
local unit cochain; no extension of the normal data to arbitrary opens is used. -/
theorem intersectionOuterNormalChainMap_oneOpen :
    (intersectionOuterNormalChainMap s V iZ D).f 0
        (QcrGysinBTGlobalOuterNormal.familyUnit (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤)) =
      (oneOpenAugmentation ((augSections s V).row 3).total).f 6
        (oneOpenIntersectionUnitCochain D) := by
  funext p q h α
  cases q with
  | zero =>
    have hp : p = 6 := by have := h.down; omega
    subst p
    exact (intersectionOuterNormalChainMap_one s V iZ D α).trans
      (oneOpenIntersectionUnitCochain_restrict D 0 α)
  | succ q =>
    have hp : ¬ 6 ≤ p := by
      have he : p + (q + 1) = 6 := h.down
      omega
    change shiftRowInclFun
      (((augSections s V).row 3).total.outer (fun _ : Fin 1 ↦ ⊤)) 6 0 _
      p (q + 1) h α = 0
    exact congrFun (shiftRowInclFun_of_lt
      (((augSections s V).row 3).total.outer (fun _ : Fin 1 ↦ ⊤))
      6 0 _ p (q + 1) h hp) α

/-- Cohomology class of the local unit of intersection normal data. -/
def oneOpenIntersectionUnitClass :
    (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.H 6 :=
  (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.mkH 6
    (oneOpenIntersectionUnitCochain D) (oneOpenIntersectionUnitCochain_closed D)

/-- Collapse of the one-open outer row recovers the local intersection unit. -/
theorem outerSupportedRow_oneOpenEquiv_intersectionUnit :
    outerSupportedRow_oneOpenEquiv s V 6
      (shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0
        ((intersectionOuterNormalChainMap s V iZ D).mapH 0
          (familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤)))) =
      oneOpenIntersectionUnitClass D := by
  have he :
      shiftCohomologyEquiv (outerSupportedRow s V (fun _ : Fin 1 ↦ ⊤)) 6 0
        ((intersectionOuterNormalChainMap s V iZ D).mapH 0
          (familyUnitClass (iZ ≫ s) (fun _ : Fin 1 ↦ iZ ⁻¹ᵁ ⊤))) =
        (oneOpenAugmentation ((augSections s V).row 3).total).mapH 6
          (oneOpenIntersectionUnitClass D) :=
    congrArg Submodule.Quotient.mk (Subtype.ext (intersectionOuterNormalChainMap_oneOpen D))
  exact (congrArg (outerSupportedRow_oneOpenEquiv s V 6) he).trans
    (LinearEquiv.symm_apply_apply
      ((oneOpenAugmentation_isQuasiIso ((augSections s V).row 3).total).equiv 6)
      (oneOpenIntersectionUnitClass D))

end IntersectionUnit

end QcrGysinBTGlobalOuterUnitEnd
