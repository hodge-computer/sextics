import Proposal.QcrGysinBTGlobalOuterSupport

/-!
# Naturality tools for the outer Gysin construction

The shift convention is the unsigned convention of `shiftComplex`.
The results below concern the augmentation fiber. The comparison with the
actual open complement and the global projection formula are still required.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport

namespace QcrGysinBTGlobalOuterGysin

variable {K : Type} [CommRing K]

/-- Transport of a chain map through a degree equality. -/
theorem chainMap_objEq {A B : KComplex K} (f : KChainMap A B)
    {i j : ℤ} (h : i = j) (x : A.obj i) :
    f.f j (A.objEq h x) = B.objEq h (f.f i x) := by
  subst h
  rfl

/-- Shift a chain map using the frozen unsigned differential convention. -/
def shiftChainMap {A B : KComplex K} (f : KChainMap A B) (k : ℕ) :
    KChainMap (shiftComplex A k) (shiftComplex B k) where
  f n := f.f (n + k)
  comm n := LinearMap.ext fun x ↦ by
    change A.obj (n + k) at x
    change B.objEq _ (B.d (n + k) (f.f (n + k) x)) =
      f.f ((n + 1) + k) (A.objEq _ (A.d (n + k) x))
    rw [chainMap_objEq, f.comm_apply]

/-- Removing the shift on cohomology commutes with every chain map. -/
theorem shiftCohomologyEquiv_natural {A B : KComplex K}
    (f : KChainMap A B) (k : ℕ) (n : ℤ) (x : (shiftComplex A k).H n) :
    shiftCohomologyEquiv B k n ((shiftChainMap f k).mapH n x) =
      f.mapH (n + k) (shiftCohomologyEquiv A k n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

/-- Extension from a truncated row is natural before taking cohomology. -/
theorem shiftRowIncl_natural {B C : KBicomplex K} (f : KBicomplexHom B C) (k : ℕ) :
    (shiftChainMap f.totMap k).comp (shiftRowIncl B k) =
      (shiftRowIncl C k).comp (f.shiftRow k).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc n =>
    apply LinearMap.ext
    intro x
    change f.totMap.f _ 0 = 0
    exact map_zero _
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change (shiftRow B k).totObj n at x
    change (fun p q h ↦ f.map p q (shiftRowInclFun B k n x p q h)) =
      shiftRowInclFun C k n (fun p q h ↦ f.map (k + p) q (x p q h))
    funext p q h
    by_cases hp : k ≤ p
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
      erw [shiftRowInclFun_add, shiftRowInclFun_add]
    · erw [shiftRowInclFun_of_lt B k n x p q h hp,
        shiftRowInclFun_of_lt C k n _ p q h hp, map_zero]

section NormalNaturality

variable {X Z : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
variable {m : ℕ} (V : Fin m → X.Opens) (iZ : Z ⟶ X)

/-- Indexed restriction on the source family, without an affineness assumption. -/
def sourceFamilyRestriction {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    KBicomplexHom (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))
      (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ T i)) where
  map a b := QcrGysinBTGlobalSupportEnlarge.familyCechRestriction (iZ ≫ s) _ _ ρ
    (fun i ↦ iZ.preimage_mono (hρ i)) a b
  commH a _ x := funext fun α ↦ deRhamMap_diff _ a (x (ρ ∘ α))
  commV a b x := (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction_diff
    (iZ ≫ s) _ _ ρ (fun i ↦ iZ.preimage_mono (hρ i)) a b x).symm

theorem sourceFamilyComparison_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (sourceFamilyComparison s iZ T).totMap.comp
        (sourceFamilyRestriction s iZ W T ρ hρ).totMap =
      ((sourceSectionsComplex s iZ).outerRefinement W T ρ hρ).totMap.comp
        (sourceFamilyComparison s iZ W).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).totObj n at x
    funext a b h α
    change deRhamSecRes (iZ ≫ s) _ a (deRhamSecRes (iZ ≫ s) _ a (x a b h (ρ ∘ α))) =
      deRhamSecRes (iZ ≫ s) _ a (deRhamSecRes (iZ ≫ s) _ a (x a b h (ρ ∘ α)))
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

theorem normalTargetOuter_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (((((augSections s V).row 3).total.outerRefinement W T ρ hρ).shiftRow 6).totMap).comp
        (normalTargetOuter s V W).totMap =
      (normalTargetOuter s V T).totMap.comp
        ((normalTarget s V).outerRefinement W T ρ hρ).totMap := by
  apply KChainMap.ext
  intro n
  cases n <;> rfl

variable {s V iZ} {hZ : Nonempty (FinAffineCover Z)}
variable {k : ℕ} {W : Fin k → X.Opens} (D : CoherentNormalData s V iZ hZ W)

/-- The degree-six normal map is strictly natural in the outer family. -/
theorem outerNormalChainMap_natural {l : ℕ} (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (shiftChainMap ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap) 6).comp
        (outerNormalChainMap D) =
      (outerNormalChainMap (D.restrict T)).comp
        (sourceFamilyRestriction s iZ W T ρ hρ).totMap := by
  dsimp only [outerNormalChainMap]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections s V).row 3).total.outer T) 6),
    normalTargetOuter_natural]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun f ↦ (shiftRowIncl (((augSections s V).row 3).total.outer T) 6).comp
    ((normalTargetOuter s V T).totMap.comp f))
  rw [← KChainMap.comp_assoc, ← D.outer_natural, KChainMap.comp_assoc,
    ← sourceFamilyComparison_natural]

/-- Naturality of the normal map after the supported-row roof and shift removal. -/
theorem gysinToAugmentationFiber_natural {l : ℕ} (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
    (hW : OuterConcentrated s V W) (hT : OuterConcentrated s V T) (n : ℤ)
    (x : (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot.H n) :
    (outerFiberRestriction s V W T ρ hρ).mapH (n + 6)
        (gysinToAugmentationFiber D hW n x) =
      gysinToAugmentationFiber (D.restrict T) hT n
        ((sourceFamilyRestriction s iZ W T ρ hρ).totMap.mapH n x) := by
  unfold gysinToAugmentationFiber
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [supportedRowFiberEquiv_natural s V W T ρ hρ hW hT]
  erw [← shiftCohomologyEquiv_natural
    ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap) 6 n]
  apply congrArg (fun y ↦ supportedRowFiberEquiv s V T hT (n + 6)
    (shiftCohomologyEquiv (outerSupportedRow s V T) 6 n y))
  have h := LinearMap.congr_fun
    (congrArg (fun f ↦ f.mapH n) (outerNormalChainMap_natural D T ρ hρ)) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using h

/-- The source restriction agrees with ordinary cover refinement when both
families cover the source scheme. -/
theorem sourceFamilyRestriction_eq_refinement {l : ℕ} (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
    (haffW : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W i)) (hcovW : ⨆ i, iZ ⁻¹ᵁ W i = ⊤)
    (haffT : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ T i)) (hcovT : ⨆ i, iZ ⁻¹ᵁ T i = ⊤) :
    (sourceFamilyRestriction s iZ W T ρ hρ).totMap =
      refinementMap (iZ ≫ s) (normalSourceCover haffW hcovW) (normalSourceCover haffT hcovT)
        ρ (fun i ↦ iZ.preimage_mono (hρ i)) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).totObj n at x
    funext a b h α
    exact (refinementMap_apply (iZ ≫ s) (normalSourceCover haffW hcovW)
      (normalSourceCover haffT hcovT) ρ (fun i ↦ iZ.preimage_mono (hρ i))
      n a b h x α).symm

end NormalNaturality

end QcrGysinBTGlobalOuterGysin
