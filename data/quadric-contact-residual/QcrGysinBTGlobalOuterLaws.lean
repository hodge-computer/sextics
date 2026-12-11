import Proposal.QcrGysinBTGlobalOuterPrism

/-!
# Naturality of the explicit outer prism

Refinement maps must respect the chosen complement-to-ambient index maps.
All equalities below retain the negative off-diagonal prism correction.

This module establishes compatible ambient-cover refinement. The geometric
open-restriction law, the global Mayer–Vietoris law, and the global projection
formula for `globalGysinFromData` are not established here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism

namespace QcrGysinBTGlobalOuterLaws

variable {K : Type} [CommRing K] {X : Scheme}

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private theorem res_tuple_congr (s : X ⟶ Spec (CommRingCat.of K))
    {k p q : ℕ} (W : Fin k → X.Opens) (x : cechObj s W p q)
    {α β : Fin (q + 1) → Fin k} (he : α = β) {U : X.Opens}
    (hα : U ≤ opensInter W α) (hβ : U ≤ opensInter W β) :
    deRhamSecRes s hα p (x α) = deRhamSecRes s hβ p (x β) := by
  subst β
  rfl

variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (W T : FinAffineCover X) (τ : Fin T.m → Fin W.m)
variable (hτ : ∀ i, T.open_ i ≤ W.open_ (τ i))
variable (σ : Fin m → Fin T.m) (hσ : ∀ i, V i ≤ T.open_ (σ i))

/-- The diagonal-insertion prism commutes strictly with a compatible refinement
of the ambient cover. The complement family is fixed. -/
theorem doubleCechPrismHomotopy_natural (n : ℤ)
    (x : ((ambientSections s).outer W.open_).tot.obj n) :
    ((((tailSections s V).total).outerRefinement W.open_ T.open_ τ hτ).totMap).f (n - 1)
        ((doubleCechPrismHomotopy s V W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i)))).h n x) =
      (doubleCechPrismHomotopy s V T σ hσ).h n
        ((((ambientSections s).outerRefinement W.open_ T.open_ τ hτ).totMap).f n x) := by
  cases n with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      dsimp only [doubleCechPrismHomotopy, LinearMap.comp_apply]
      simp only [refinementHomotopy]
      erw [chainMap_objEq, chainMap_objEq, chainMap_objEq]
      apply congrArg ((outerTail s V T.open_).objEq _)
      funext r b e α p a h β
      change deRhamSecRes s _ p
          (deRhamSecRes s _ p ((-1 : ℤ) ^ (p + b * a + b) •
            deRhamSecRes s _ p (x p (b + a + 1) _ _))) =
        deRhamSecRes s _ p ((-1 : ℤ) ^ (p + b * a + b) •
          deRhamSecRes s _ p (deRhamSecRes s _ p (x p (b + a + 1) _ _)))
      simp only [map_zsmul]
      apply congrArg (fun z ↦ (-1 : ℤ) ^ (p + b * a + b) • z)
      erw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
        deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
      apply res_tuple_congr s W.open_ (x p (b + a + 1) _)
      funext i
      change (if hi : i.val < b + 1 then τ (α ⟨i.val, hi⟩)
        else τ (σ (β ⟨i.val - (b + 1), by omega⟩))) =
        τ (if hi : i.val < b + 1 then α ⟨i.val, hi⟩
          else σ (β ⟨i.val - (b + 1), by omega⟩))
      split_ifs <;> rfl

/-- The vertical augmentation commutes with outer restriction. -/
theorem verticalAugmentation_natural :
    (verticalAugmentation s V T.open_) =
      ((((tailSections s V).total).outerRefinement W.open_ T.open_ τ hτ).totMap).comp
        (verticalAugmentation s V W.open_) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r b e α p a h β
    cases b with
    | zero =>
      have hr : r = n := by have := e.down; omega
      subst r
      change deRhamSecRes s _ p (x p a h β) =
        deRhamSecRes s _ p (deRhamSecRes s _ p (x p a h β))
      exact (deRhamSecRes_comp_apply s _ _ p _).symm
    | succ b =>
      change 0 = deRhamSecRes s _ p 0
      exact (map_zero _).symm

/-- Compatible index maps make the complement restriction square strict. -/
theorem ambientToComplement_natural :
    (ambientToComplement s V T σ hσ).comp
        (((ambientSections s).outerRefinement W.open_ T.open_ τ hτ).totMap) =
      (KChainMap.id (familyBicomplex s V).tot).comp
        (ambientToComplement s V W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i)))) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e β
    change deRhamSecRes s _ p (deRhamSecRes s _ p (x p q e _)) =
      deRhamSecRes s _ p (x p q e _)
    exact deRhamSecRes_comp_apply s _ _ p _

/-- The strict restriction on the family mapping fiber. -/
def complementFamilyFiberRestriction :
    KChainMap
      (KComplex.fib (ambientToComplement s V W (τ ∘ σ)
        (fun i ↦ (hσ i).trans (hτ (σ i)))))
      (KComplex.fib (ambientToComplement s V T σ hσ)) :=
  KComplex.fibMap
    (((ambientSections s).outerRefinement W.open_ T.open_ τ hτ).totMap)
    (KChainMap.id (familyBicomplex s V).tot)
    (ambientToComplement_natural s V W T τ hτ σ hσ)

/-- The comparison includes `-H` on both sides of the strict restriction square. -/
theorem augmentationPrismComparison_natural [X.IsSeparated] :
    (augmentationPrismComparison s V T σ hσ).comp
        (complementFamilyFiberRestriction s V W T τ hτ σ hσ) =
      (outerFiberRestriction s V W.open_ T.open_ τ hτ).comp
        (augmentationPrismComparison s V W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i)))) := by
  apply fiberComparisonOfHomotopy_natural
  · simpa only [KChainMap.comp_id] using verticalAugmentation_natural s V W T τ hτ
  · exact doubleCechPrismHomotopy_natural s V W T τ hτ σ hσ

/-- Inverting the quasi-isomorphism preserves the strict refinement square. -/
theorem augmentationPrismInverse_natural [X.IsSeparated]
    (hV : ∀ i, IsAffineOpen (V i)) (n : ℤ)
    (x : (KComplex.fib (outerAugmentation s V W.open_)).H n) :
    ((augmentationPrismComparison_isQuasiIso s V hV T σ hσ).equiv n).symm
        ((outerFiberRestriction s V W.open_ T.open_ τ hτ).mapH n x) =
      (complementFamilyFiberRestriction s V W T τ hτ σ hσ).mapH n
        (((augmentationPrismComparison_isQuasiIso s V hV W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i)))).equiv n).symm x) := by
  apply ((augmentationPrismComparison_isQuasiIso s V hV T σ hσ).equiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hn := LinearMap.congr_fun
    (congrArg (fun f ↦ f.mapH n)
      (augmentationPrismComparison_natural s V W T τ hτ σ hσ))
    (((augmentationPrismComparison_isQuasiIso s V hV W (τ ∘ σ)
      (fun i ↦ (hσ i).trans (hτ (σ i)))).equiv n).symm x)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hn
  change ((augmentationPrismComparison_isQuasiIso s V hV T σ hσ).equiv n)
      ((complementFamilyFiberRestriction s V W T τ hτ σ hσ).mapH n
        (((augmentationPrismComparison_isQuasiIso s V hV W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i)))).equiv n).symm x)) =
    (outerFiberRestriction s V W.open_ T.open_ τ hτ).mapH n
      (((augmentationPrismComparison_isQuasiIso s V hV W (τ ∘ σ)
        (fun i ↦ (hσ i).trans (hτ (σ i)))).equiv n)
        (((augmentationPrismComparison_isQuasiIso s V hV W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i)))).equiv n).symm x)) at hn
  rw [LinearEquiv.apply_symm_apply] at hn
  exact hn.symm

/-- After choosing source covers, augmentation-fiber naturality also holds for
classes in canonical de Rham cohomology. -/
theorem gysinFromDeRhamToAugmentationFiber_refinement
    {Z : Scheme} [Z.IsSeparated] {iZ : Z ⟶ X}
    {hZ : Nonempty (FinAffineCover Z)}
    (D : CoherentNormalData s V iZ hZ W.open_)
    (hW : OuterConcentrated s V W.open_) (hT : OuterConcentrated s V T.open_)
    (haffW : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hcovW : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (haffT : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ T.open_ i))
    (hcovT : ⨆ i, iZ ⁻¹ᵁ T.open_ i = ⊤)
    (n : ℕ) (x : H_dR (iZ ≫ s) hZ n) :
    (outerFiberRestriction s V W.open_ T.open_ τ hτ).mapH (n + 6)
        (gysinFromDeRhamToAugmentationFiber D hW haffW hcovW n x) =
      gysinFromDeRhamToAugmentationFiber (D.restrict T.open_) hT haffT hcovT n x := by
  change (outerFiberRestriction s V W.open_ T.open_ τ hτ).mapH (n + 6)
      (gysinToAugmentationFiber D hW n
        ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x)) =
    gysinToAugmentationFiber (D.restrict T.open_) hT n
      ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffT hcovT) n).symm x)
  erw [gysinToAugmentationFiber_natural D T.open_ τ hτ hW hT]
  congr 1
  erw [sourceFamilyRestriction_eq_refinement T.open_ τ hτ haffW hcovW haffT hcovT,
    refinementMap_mapH_eq_coverIso]
  change coverIso (iZ ≫ s) (normalSourceCover haffW hcovW)
      (normalSourceCover haffT hcovT) n
      ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x) =
    (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffT hcovT) n).symm x
  apply (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffT hcovT) n).injective
  have he := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso (iZ ≫ s) hZ (normalSourceCover haffW hcovW)
      (normalSourceCover haffT hcovT) n)
    ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haffW hcovW) n).symm x)
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using he

section MayerVietoris

variable {L : Type} [DistribLattice L]
variable {A B C : KComplexRestrictionSystem K L}
variable (f : A.Map B) (j : B.Map C) (g : A.Map C)
variable (H : ∀ O, KHomotopy ((j.app O).comp (f.app O)) (g.app O))
variable (hH : ∀ {O T} (h : T ≤ O) n x,
  (C.res h).f (n - 1) ((H O).h n x) = (H T).h n ((A.res h).f n x))

include hH in
/-- The inverse prism roof commutes with the MV boundary, provided the
homotopies form a strict restriction system. -/
theorem homotopyFiberComparison_mv_inverse
    (hj : ∀ O, (j.app O).IsQuasiIso) (O₀ O₁ : L)
    (hf : (f.fiber.square O₀ O₁).comparison.IsQuasiIso)
    (hg : (g.fiber.square O₀ O₁).comparison.IsQuasiIso)
    (n : ℤ) (x : (g.fiber.square O₀ O₁).D.H n) :
    ((fiberComparisonOfHomotopy_isQuasiIso (f.app (O₀ ⊔ O₁)) (j.app (O₀ ⊔ O₁))
      (g.app (O₀ ⊔ O₁)) (H (O₀ ⊔ O₁)) (hj (O₀ ⊔ O₁))).equiv (n + 1)).symm
        (QcrGysinBTGlobalEnlargeDet.mayerVietorisConnecting _ hg n x) =
      QcrGysinBTGlobalEnlargeDet.mayerVietorisConnecting _ hf n
        (((fiberComparisonOfHomotopy_isQuasiIso (f.app (O₀ ⊓ O₁)) (j.app (O₀ ⊓ O₁))
          (g.app (O₀ ⊓ O₁)) (H (O₀ ⊓ O₁)) (hj (O₀ ⊓ O₁))).equiv n).symm x) := by
  apply ((fiberComparisonOfHomotopy_isQuasiIso (f.app (O₀ ⊔ O₁)) (j.app (O₀ ⊔ O₁))
    (g.app (O₀ ⊔ O₁)) (H (O₀ ⊔ O₁)) (hj (O₀ ⊔ O₁))).equiv (n + 1)).injective
  erw [LinearEquiv.apply_symm_apply]
  have hn := homotopyFiberComparison_mv f j g H hH O₀ O₁ hf hg n
    (((fiberComparisonOfHomotopy_isQuasiIso (f.app (O₀ ⊓ O₁)) (j.app (O₀ ⊓ O₁))
      (g.app (O₀ ⊓ O₁)) (H (O₀ ⊓ O₁)) (hj (O₀ ⊓ O₁))).equiv n).symm x)
  change ((fiberComparisonOfHomotopy_isQuasiIso (f.app (O₀ ⊔ O₁)) (j.app (O₀ ⊔ O₁))
      (g.app (O₀ ⊔ O₁)) (H (O₀ ⊔ O₁)) (hj (O₀ ⊔ O₁))).equiv (n + 1))
      (QcrGysinBTGlobalEnlargeDet.mayerVietorisConnecting _ hf n _) =
    QcrGysinBTGlobalEnlargeDet.mayerVietorisConnecting _ hg n
      (((fiberComparisonOfHomotopy_isQuasiIso (f.app (O₀ ⊓ O₁)) (j.app (O₀ ⊓ O₁))
        (g.app (O₀ ⊓ O₁)) (H (O₀ ⊓ O₁)) (hj (O₀ ⊓ O₁))).equiv n)
        (((fiberComparisonOfHomotopy_isQuasiIso (f.app (O₀ ⊓ O₁)) (j.app (O₀ ⊓ O₁))
          (g.app (O₀ ⊓ O₁)) (H (O₀ ⊓ O₁)) (hj (O₀ ⊓ O₁))).equiv n).symm x)) at hn
  erw [LinearEquiv.apply_symm_apply] at hn
  exact hn.symm

end MayerVietoris

/-- The degree-six shift has positive connecting sign. -/
theorem degreeSixConnectingSign : (-1 : ℤ) ^ 6 = 1 := by
  norm_num

/-- The right-wedge Koszul factor cancels the change of the normal fiber sign.
This is a scalar identity; it does not assert compatibility of the global roof
with cup products. -/
theorem normalRightCupSign (p q : ℕ) :
    (-1 : ℤ) ^ ((p + q + 3) + 2) * (-1 : ℤ) ^ (3 * q) =
      (-1 : ℤ) ^ ((p + 3) + 2) := by
  rw [← pow_add, show ((p + q + 3) + 2) + 3 * q = ((p + 3) + 2) + 4 * q by omega,
    pow_add, pow_mul]
  norm_num

end QcrGysinBTGlobalOuterLaws
