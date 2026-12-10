import Proposal.QcrGysinBTGlobalOuterLaws

/-!
# Refinement of the global outer roof

The complement family and the ambient scheme are fixed in this module's
refinement results. Geometric open restriction, its Mayer–Vietoris application,
and compatibility of the global roof with right cup products remain separate
obligations.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterLaws

namespace QcrGysinBTGlobalOuterSeal

variable {K : Type} [CommRing K] {X : Scheme}

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private theorem mapH_square {A B C D : KComplex K}
    (f : KChainMap A B) (g : KChainMap B D)
    (h : KChainMap A C) (j : KChainMap C D)
    (hsq : g.comp f = j.comp h) (n : ℤ) (x : A.H n) :
    g.mapH n (f.mapH n x) = j.mapH n (h.mapH n x) :=
  (LinearMap.congr_fun (KChainMap.mapH_comp g f n) x).symm.trans
    ((congrArg (fun k ↦ k.mapH n x) hsq).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp j h n) x))

variable (s : X ⟶ Spec (CommRingCat.of K))
variable (W T : FinAffineCover X) (τ : Fin T.m → Fin W.m)
variable (hτ : ∀ i, T.open_ i ≤ W.open_ (τ i))

/-- The ambient outer comparison intertwines the actual Čech refinement. -/
theorem ambientCoverComparison_refinement :
    (refinementMap s W T τ hτ).comp (ambientCoverComparison s W).totMap =
      (ambientCoverComparison s T).totMap.comp
        (((ambientSections s).outerRefinement W.open_ T.open_ τ hτ).totMap) := by
  exact KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat n => LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦
        funext fun e ↦ funext fun α ↦ refinementMap_apply s W T τ hτ n p q e x α

variable (U : X.Opens) {m : ℕ} (V : Fin m → X.Opens)
variable (hVle : ∀ i, V i ≤ U) (hV : ∀ i, IsAffineOpen (V i))
variable (hcov : ⨆ i, V i = U)
variable (σ : Fin m → Fin T.m) (hσ : ∀ i, V i ≤ T.open_ (σ i))

/-- The same complement cover works on both sides of ambient refinement. -/
theorem complementCover_refinement_square :
    (pullbackChainMap (f := U.ι) (sY := s) rfl
      (complementCover U V hVle hV hcov) T σ
      (fun i ↦ U.ι.preimage_mono (hσ i))).comp (refinementMap s W T τ hτ) =
    (KChainMap.id (cechDeRhamComplex (U.ι ≫ s)
      (complementCover U V hVle hV hcov))).comp
      (pullbackChainMap (f := U.ι) (sY := s) rfl
        (complementCover U V hVle hV hcov) W (τ ∘ σ)
        (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i))))) := by
  exact (pullbackChainMap_square (f₁ := 𝟙 X) (f₂ := U.ι) (g₁ := U.ι)
      (g₂ := 𝟙 U.toScheme) (Category.id_comp s) rfl rfl
      (Category.id_comp (U.ι ≫ s)) (by simp) W T
      (complementCover U V hVle hV hcov) (complementCover U V hVle hV hcov)
      τ hτ (τ ∘ σ)
      (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i)))) σ
      (fun i ↦ U.ι.preimage_mono (hσ i)) id (fun _ ↦ le_refl _) rfl).trans
    (congrArg (fun f ↦ f.comp
      (pullbackChainMap (f := U.ι) (sY := s) rfl
        (complementCover U V hVle hV hcov) W (τ ∘ σ)
        (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i))))))
      (refinementMap_id (U.ι ≫ s) (complementCover U V hVle hV hcov)))

/-- Refinement on support complexes, with the actual complement unchanged. -/
def supportCoverFiberRestriction :
    KChainMap
      (supportComplex (j := U.ι) (sX := s) rfl W
        (complementCover U V hVle hV hcov) (τ ∘ σ)
        (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i)))))
      (supportComplex (j := U.ι) (sX := s) rfl T
        (complementCover U V hVle hV hcov) σ
        (fun i ↦ U.ι.preimage_mono (hσ i))) :=
  KComplex.fibMap (refinementMap s W T τ hτ)
    (KChainMap.id (cechDeRhamComplex (U.ι ≫ s) (complementCover U V hVle hV hcov)))
    (complementCover_refinement_square s W T τ hτ U V hVle hV hcov σ hσ)

/-- The comparison with the actual complement respects ambient refinement. -/
theorem complementFiberComparison_refinement :
    (supportCoverFiberRestriction s W T τ hτ U V hVle hV hcov σ hσ).comp
        (complementFiberComparison s U V hVle hV hcov W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i)))) =
      (complementFiberComparison s U V hVle hV hcov T σ hσ).comp
        (complementFamilyFiberRestriction s V W T τ hτ σ hσ) := by
  exact KChainMap.ext fun n ↦ LinearMap.ext fun x ↦ Prod.ext
    (LinearMap.congr_fun (congrArg (fun f ↦ f.f n)
      (ambientCoverComparison_refinement s W T τ hτ)) x.1) rfl

variable [X.IsSeparated]
variable (hX : Nonempty (FinAffineCover X))
variable (hU : Nonempty (FinAffineCover U.toScheme))

/-- The map on canonical support groups calculated with these refining covers. -/
def supportCoverRefinement (n : ℤ) :
    H_dR_support (j := U.ι) (sX := s) rfl hX hU n →ₗ[K]
      H_dR_support (j := U.ι) (sX := s) rfl hX hU n :=
  supportMapOfCovers rfl rfl hX hU hX hU W
    (complementCover U V hVle hV hcov) T (complementCover U V hVle hV hcov)
    (τ ∘ σ) (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i))))
    σ (fun i ↦ U.ι.preimage_mono (hσ i)) (refinementMap s W T τ hτ)
    (KChainMap.id (cechDeRhamComplex (U.ι ≫ s) (complementCover U V hVle hV hcov)))
    (complementCover_refinement_square s W T τ hτ U V hVle hV hcov σ hσ) n

/-- Naturality of the complete inverse-prism roof for the chosen refinement. -/
theorem augmentationFiberToSupportEquiv_refinement (n : ℤ)
    (x : (KComplex.fib (outerAugmentation s V W.open_)).H n) :
    supportCoverRefinement s W T τ hτ U V hVle hV hcov σ hσ hX hU n
        (augmentationFiberToSupportEquiv s U V hVle hV hcov W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i))) hX hU n x) =
      augmentationFiberToSupportEquiv s U V hVle hV hcov T σ hσ hX hU n
        ((outerFiberRestriction s V W.open_ T.open_ τ hτ).mapH n x) := by
  exact congrArg
    (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU T
      (complementCover U V hVle hV hcov) σ (fun i ↦ U.ι.preimage_mono (hσ i)) n)
    ((congrArg
      ((supportCoverFiberRestriction s W T τ hτ U V hVle hV hcov σ hσ).mapH n)
      ((H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU W
        (complementCover U V hVle hV hcov) (τ ∘ σ)
        (fun i ↦ U.ι.preimage_mono ((hσ i).trans (hτ (σ i)))) n).symm_apply_apply _)).trans
      ((mapH_square _ _ _ _
        (complementFiberComparison_refinement s W T τ hτ U V hVle hV hcov σ hσ)
        n _).trans
          (congrArg ((complementFiberComparison s U V hVle hV hcov T σ hσ).mapH n)
            (augmentationPrismInverse_natural s V W T τ hτ σ hσ hV n x).symm)))

/-- Ambient cover refinement of the complete global Gysin map, computed with
the displayed strict map on support cover complexes. -/
theorem globalGysinFromData_refinement
    {Z : Scheme} [Z.IsSeparated] {iZ : Z ⟶ X}
    {hZ : Nonempty (FinAffineCover Z)}
    (D : CoherentNormalData s V iZ hZ W.open_)
    (hW : OuterConcentrated s V W.open_) (hT : OuterConcentrated s V T.open_)
    (haffW : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hcovW : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (haffT : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ T.open_ i))
    (hcovT : ⨆ i, iZ ⁻¹ᵁ T.open_ i = ⊤)
    (n : ℕ) (x : H_dR (iZ ≫ s) hZ n) :
    supportCoverRefinement s W T τ hτ U V hVle hV hcov σ hσ hX hU (n + 6)
        (globalGysinFromData s U V hVle hV hcov W (τ ∘ σ)
          (fun i ↦ (hσ i).trans (hτ (σ i))) D hW haffW hcovW hX hU n x) =
      globalGysinFromData s U V hVle hV hcov T σ hσ
        (D.restrict T.open_) hT haffT hcovT hX hU n x := by
  exact (augmentationFiberToSupportEquiv_refinement
    s W T τ hτ U V hVle hV hcov σ hσ hX hU (n + 6)
    (gysinFromDeRhamToAugmentationFiber D hW haffW hcovW n x)).trans
      (congrArg (augmentationFiberToSupportEquiv
        s U V hVle hV hcov T σ hσ hX hU (n + 6))
        (gysinFromDeRhamToAugmentationFiber_refinement
          s V W T τ hτ D hW hT haffW hcovW haffT hcovT n x))

end QcrGysinBTGlobalOuterSeal
