import Proposal.QcrGysinBTGlobalOuterSeal

/-!
# Open-family restrictions and Mayer–Vietoris for the outer roof

The results here concern the actual restriction systems on `X.Opens`. In
particular, a family restricted to a proper open is not treated as an affine
cover of `X`.

The smart-truncation square maps form a roof preserving the positive
two-open boundary. The degree-six map to the augmentation fiber respects
open-family restriction. The canonical supported roof still requires a
comparison across open subschemes; cover refinement on a fixed scheme does
not supply that comparison.

## Remaining interfaces

`globalGysinFromData_restrict` needs comparison of the restricted outer
complexes with the complexes over the open subscheme, including restriction
of the inner complement family and of the normal data. The frozen
`globalGysinFromData_refinement` keeps `X`, `Z`, and `V` fixed. It cannot be
applied by declaring a cover of a proper open to be a cover of `X`.

For `globalGysinFromData_mv`, that comparison must form maps of the two-open
squares. The results below supply the smart-roof boundary law and the
augmentation-fiber restriction law, not the final canonical supported
comparison or the degree-six shift of the source boundary.

For `globalGysinFromData_cup_right`, normal data need a right-module law in
addition to `CoherentNormalData.diff` and `CoherentNormalData.res`. After
constructing the cup chain maps and their compatibility squares, the precise
cohomological prism obligation is `hH` in
`fiberComparison_mapH_natural_of_boundary`: the defect on a closed ambient
cochain must belong to the boundary submodule, not merely the cycle submodule.
This module proves the implication from that obligation; it does not
construct the simplicial two-step homotopy discharging it.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterLaws QcrGysinBTGlobalOuterSeal
open QcrGysinBTGlobalEnlargeDet

namespace QcrGysinBTGlobalOuterRestrictMV

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] mayerVietorisConnecting KChainMap.mapH
attribute [local irreducible] KComplex.boundariesInCycles augSections
attribute [local irreducible] KBicomplex.tot

variable {K : Type} [CommRing K]

/-- Inverse naturality for the positive MV boundary. Only the union and
intersection components of the map of squares need to be invertible. -/
theorem mayerVietorisConnecting_inverse {S T : KChainSquare K} (j : S.Map T)
    (hS : S.comparison.IsQuasiIso) (hT : T.comparison.IsQuasiIso)
    (ha : j.a.IsQuasiIso) (hd : j.d.IsQuasiIso) (n : ℤ) (x : T.D.H n) :
    (ha.equiv (n + 1)).symm (mayerVietorisConnecting T hT n x) =
      mayerVietorisConnecting S hS n ((hd.equiv n).symm x) := by
  apply (ha.equiv (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural j hS hT n
    ((hd.equiv n).symm x)
  exact (congrArg (mayerVietorisConnecting T hT n)
    ((hd.equiv n).apply_symm_apply x)).symm.trans h.symm

/-- A roof of maps of squares preserves the positive MV boundary. -/
theorem mayerVietorisConnecting_roof {R S T : KChainSquare K}
    (i : R.Map S) (p : R.Map T)
    (hR : R.comparison.IsQuasiIso) (hS : S.comparison.IsQuasiIso)
    (hT : T.comparison.IsQuasiIso) (ha : i.a.IsQuasiIso) (hd : i.d.IsQuasiIso)
    (n : ℤ) (x : S.D.H n) :
    p.a.mapH (n + 1) ((ha.equiv (n + 1)).symm (mayerVietorisConnecting S hS n x)) =
      mayerVietorisConnecting T hT n (p.d.mapH n ((hd.equiv n).symm x)) := by
  rw [mayerVietorisConnecting_inverse i hR hS ha hd]
  exact QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural p hR hT n _

variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → X.Opens)

/-- The retained row as a system on actual ambient opens. -/
abbrev outerRowSystem : KComplexRestrictionSystem K X.Opens :=
  ((augSections s V).row 3).total.restrictionSystem W

/-- The smart truncation as a system on actual ambient opens. -/
abbrev outerTruncSystem : KComplexRestrictionSystem K X.Opens :=
  ((augSections s V).trunc 3).total.restrictionSystem W

/-- The actual smart-inclusion and smart-projection square maps form an MV
roof. The two displayed invertibility hypotheses concern the union and
intersection vertices, respectively. -/
theorem outerSmartRoof_mv (O₀ O₁ : X.Opens)
    (hTrunc : ((outerTruncSystem s V W).square O₀ O₁).comparison.IsQuasiIso)
    (hAug : ((outerAugSystem s V W).square O₀ O₁).comparison.IsQuasiIso)
    (hRow : ((outerRowSystem s V W).square O₀ O₁).comparison.IsQuasiIso)
    (ha : (smartIncl_squareMap s V W O₀ O₁).a.IsQuasiIso)
    (hd : (smartIncl_squareMap s V W O₀ O₁).d.IsQuasiIso)
    (n : ℤ) (x : ((outerAugSystem s V W).square O₀ O₁).D.H n) :
    (smartProj_squareMap s V W O₀ O₁).a.mapH (n + 1)
        ((ha.equiv (n + 1)).symm
          (mayerVietorisConnecting ((outerAugSystem s V W).square O₀ O₁) hAug n x)) =
      mayerVietorisConnecting ((outerRowSystem s V W).square O₀ O₁) hRow n
        ((smartProj_squareMap s V W O₀ O₁).d.mapH n ((hd.equiv n).symm x)) :=
  mayerVietorisConnecting_roof (smartIncl_squareMap s V W O₀ O₁)
    (smartProj_squareMap s V W O₀ O₁) hTrunc hAug hRow ha hd n x

section NormalRestriction

variable {s V W} {Z : Scheme} {iZ : Z ⟶ X}
variable {hZ : Nonempty (FinAffineCover Z)} (D : CoherentNormalData s V iZ hZ W)
variable {O T : X.Opens} (h : T ≤ O)

/-- Geometric open-family restriction of the degree-six map to the augmentation
fiber. Neither family is assumed to cover the whole ambient scheme. -/
theorem gysinToAugmentationFiber_open_restrict
    (hO : OuterConcentrated s V (fun i ↦ O ⊓ W i))
    (hT : OuterConcentrated s V (fun i ↦ T ⊓ W i)) (n : ℤ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ (O ⊓ W i))).tot.H n) :
    (outerFiberSystem s V W).resH h (n + 6)
        (gysinToAugmentationFiber (D.restrict (fun i ↦ O ⊓ W i)) hO n x) =
      gysinToAugmentationFiber (D.restrict (fun i ↦ T ⊓ W i)) hT n
        ((sourceFamilyRestriction s iZ (fun i ↦ O ⊓ W i)
          (fun i ↦ T ⊓ W i) id (fun i ↦ inf_le_inf_right (W i) h)).totMap.mapH n x) := by
  exact gysinToAugmentationFiber_natural (D.restrict (fun i ↦ O ⊓ W i))
    (fun i ↦ T ⊓ W i) id (fun i ↦ inf_le_inf_right (W i) h) hO hT n x

end NormalRestriction

section PrismCupInterface

variable {A B : KComplex K} (f : KChainMap A B)

/-- A boundary in the complement coordinate is a boundary in the fiber,
with the negative primitive prescribed by the fiber differential. -/
theorem fiber_mkH_eq_of_second_boundary (n : ℤ) (a : A.obj n)
    (b c : B.obj (n - 1))
    (hb : (KComplex.fib f).d n (a, b) = 0)
    (hc : (KComplex.fib f).d n (a, c) = 0)
    (hbc : b - c ∈ B.boundaries (n - 1)) :
    (KComplex.fib f).mkH n (a, b) hb = (KComplex.fib f).mkH n (a, c) hc := by
  apply (KComplex.mkH_eq_mkH_iff _ _ _ _ _ _).mpr
  obtain ⟨y, hy⟩ := hbc
  refine ⟨(0, -y), ?_⟩
  erw [KComplex.fib_dEq]
  simp only [map_zero, map_neg, zero_sub, neg_neg, KComplex.objEq_refl,
    LinearEquiv.refl_apply]
  change (0, B.dEq (sub_add_cancel (n - 1) 1) y) = (a - a, b - c)
  exact Prod.ext (sub_self a).symm hy

end PrismCupInterface

section CohomologicalPrismNaturality

attribute [local semireducible] KComplex.boundariesInCycles

variable {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex K}
variable (f₁ : KChainMap A₁ B₁) (j₁ : KChainMap B₁ C₁) (g₁ : KChainMap A₁ C₁)
variable (H₁ : KHomotopy (j₁.comp f₁) g₁)
variable (f₂ : KChainMap A₂ B₂) (j₂ : KChainMap B₂ C₂) (g₂ : KChainMap A₂ C₂)
variable (H₂ : KHomotopy (j₂.comp f₂) g₂)
variable (a : KChainMap A₁ A₂) (b : KChainMap B₁ B₂) (c : KChainMap C₁ C₂)
variable (hf : f₂.comp a = b.comp f₁) (hj : j₂.comp b = c.comp j₁)
variable (hg : g₂.comp a = c.comp g₁)

include hj in
/-- A prism defect need only be a boundary on closed ambient cochains.
For right cup by a closed class, use the corresponding shifted target
complexes. This criterion does not require strict equality of the prisms. -/
theorem fiberComparison_mapH_natural_of_boundary
    (hH : ∀ n (x : A₁.obj n), A₁.d n x = 0 →
      H₂.h n (a.f n x) - c.f (n - 1) (H₁.h n x) ∈ C₂.boundaries (n - 1))
    (n : ℤ) (z : (KComplex.fib f₁).H n) :
    (fiberComparisonOfHomotopy f₂ j₂ g₂ H₂).mapH n
        ((KComplex.fibMap a b hf).mapH n z) =
      (KComplex.fibMap a c hg).mapH n
        ((fiberComparisonOfHomotopy f₁ j₁ g₁ H₁).mapH n z) := by
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    have hz : (KComplex.fib f₁).d n z.val = 0 := z.property
    change (fiberComparisonOfHomotopy f₂ j₂ g₂ H₂).mapH n
      ((KComplex.fibMap a b hf).mapH n ((KComplex.fib f₁).mkH n z.val hz)) =
        (KComplex.fibMap a c hg).mapH n
          ((fiberComparisonOfHomotopy f₁ j₁ g₁ H₁).mapH n
            ((KComplex.fib f₁).mkH n z.val hz))
    erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH,
      KChainMap.mapH_mkH]
    apply fiber_mkH_eq_of_second_boundary g₂
    have hx : A₁.d n z.val.1 = 0 := congrArg Prod.fst hz
    have he := LinearMap.congr_fun (congrArg (fun t ↦ t.f (n - 1)) hj) z.val.2
    change j₂.f (n - 1) (b.f (n - 1) z.val.2) =
      c.f (n - 1) (j₁.f (n - 1) z.val.2) at he
    have heq : (j₂.f (n - 1) (b.f (n - 1) z.val.2) - H₂.h n (a.f n z.val.1)) -
        c.f (n - 1) (j₁.f (n - 1) z.val.2 - H₁.h n z.val.1) =
          -(H₂.h n (a.f n z.val.1) - c.f (n - 1) (H₁.h n z.val.1)) := by
      rw [map_sub, he]
      abel
    change (j₂.f (n - 1) (b.f (n - 1) z.val.2) - H₂.h n (a.f n z.val.1)) -
      c.f (n - 1) (j₁.f (n - 1) z.val.2 - H₁.h n z.val.1) ∈ C₂.boundaries (n - 1)
    rw [heq]
    exact (C₂.boundaries (n - 1)).neg_mem (hH n z.val.1 hx)

include hj in
/-- The same boundary criterion applies after inverting the prism comparison
on cohomology. This is the direction used by the final supported roof. -/
theorem fiberComparison_inverse_natural_of_boundary
    (hH : ∀ n (x : A₁.obj n), A₁.d n x = 0 →
      H₂.h n (a.f n x) - c.f (n - 1) (H₁.h n x) ∈ C₂.boundaries (n - 1))
    (hj₁ : j₁.IsQuasiIso) (hj₂ : j₂.IsQuasiIso)
    (n : ℤ) (z : (KComplex.fib g₁).H n) :
    ((fiberComparisonOfHomotopy_isQuasiIso f₂ j₂ g₂ H₂ hj₂).equiv n).symm
        ((KComplex.fibMap a c hg).mapH n z) =
      (KComplex.fibMap a b hf).mapH n
        (((fiberComparisonOfHomotopy_isQuasiIso f₁ j₁ g₁ H₁ hj₁).equiv n).symm z) := by
  apply ((fiberComparisonOfHomotopy_isQuasiIso f₂ j₂ g₂ H₂ hj₂).equiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hn := fiberComparison_mapH_natural_of_boundary
    f₁ j₁ g₁ H₁ f₂ j₂ g₂ H₂ a b c hf hj hg hH n
    (((fiberComparisonOfHomotopy_isQuasiIso f₁ j₁ g₁ H₁ hj₁).equiv n).symm z)
  have he : (fiberComparisonOfHomotopy f₁ j₁ g₁ H₁).mapH n
      (((fiberComparisonOfHomotopy_isQuasiIso f₁ j₁ g₁ H₁ hj₁).equiv n).symm z) = z :=
    ((fiberComparisonOfHomotopy_isQuasiIso f₁ j₁ g₁ H₁ hj₁).equiv n).apply_symm_apply z
  rw [he] at hn
  exact hn.symm

end CohomologicalPrismNaturality

end QcrGysinBTGlobalOuterRestrictMV
