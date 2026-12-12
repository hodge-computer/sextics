import Proposal.GeometricSeedSectionSheafEvaluation
import Proposal.GeometricModuleSectionLimits
import Proposal.GeometricSeedSectionSheafGlobal
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Local sections and overlap compatibility of the twisted ideal

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The original chart ideals embed on every actual open

The maps below are the literal ideal inclusions already used to define
the fixed twisted source. Their injectivity is transported through the
original affine chart isomorphisms, then through the actual open-patch
pushforwards and section normalization. No affineness assumption on the
open set is required.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafMono

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SeedSectionSheaf
  CycleQ2SeedSectionSheafSections CycleQ2SeedSectionSheafEvaluation

attribute [local instance] CycleQ2SeedSectionSheafSections.patchSectionsCommRing

theorem affineInclusion_app_injective (i : Fin 3)
    (U : (Spec (CommRingCat.of (AffineRing i))).Opens) :
    Function.Injective ((affineInclusion i).app U) := by
  intro s t hst
  apply CycleQ2SeedImageSheafEmbedding.tilde_map_app_injective
    (ModuleCat.ofHom (OrbitIdeal i).subtype) Subtype.val_injective U
  apply iso_app_injective (tildeSelf (R := CommRingCat.of (AffineRing i))) U
  exact hst

theorem chartInclusion_app_injective (i : Fin 3)
    (U : (Patch i).toScheme.Opens) :
    Function.Injective ((chartInclusion i).app U) := by
  intro s t hst
  apply affineInclusion_app_injective i
    ((coordinateAffineChart 57 1 i.succ).hom ''ᵁ U)
  apply iso_app_injective
    (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom) U
  exact hst

theorem idealPatchInclusion_app_injective (i : Fin 3) (V : Surface.Opens) :
    Function.Injective ((idealPatchInclusion i).app V) :=
  chartInclusion_app_injective i ((Patch i).ι ⁻¹ᵁ V)

instance chartInclusion_mono (i : Fin 3) : Mono (chartInclusion i) where
  right_cancellation {P} g h H := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    apply chartInclusion_app_injective i U
    exact congrArg (fun f : P ⟶ structureModule (Patch i).toScheme => f.app U s) H

instance idealPatchInclusion_mono (i : Fin 3) : Mono (idealPatchInclusion i) where
  right_cancellation {P} g h H := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    apply idealPatchInclusion_app_injective i U
    exact congrArg (fun f : P ⟶ patchStructure (Patch i) => f.app U s) H

/-- The original chart-ideal inclusion, read in the ambient section ring. -/
def idealCoordinate (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    Γ(idealPatch i, V) →ₗ[Γ(Surface, V)] Γ(Surface, V) :=
  patchMap (idealPatchInclusion i) V hi

theorem idealCoordinate_injective (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Function.Injective (idealCoordinate i V hi) :=
  (patchSectionsEquiv (Patch i) V hi).injective.comp
    (idealPatchInclusion_app_injective i V)

theorem idealCoordinate_restrict (i : Fin 3) {V W : Surface.Opens}
    (hWV : W ≤ V) (hi : V ≤ Patch i) (s : Γ(idealPatch i, V)) :
    Surface.presheaf.map (homOfLE hWV).op (idealCoordinate i V hi s) =
      idealCoordinate i W (hWV.trans hi)
        ((idealPatch i).presheaf.map (homOfLE hWV).op s) :=
  patchMap_restrict _ hWV hi s

end CycleQ2SeedSectionSheafMono

end

/-!
## Actual sections of the twisted kernel

Evaluation of an original scheme module preserves limits.  Applying that
fact to the independently defined product and kernel identifies its
sections with compatible families of original chart-ideal sections.
The construction uses the native categorical limits; it does not replace
the source by a chosen compatible-family model.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafLimits

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf

/-- Native compatibility in the actual pairwise pushforward modules. -/
def FamilyCompatible (V : Surface.Opens) (s : ∀ i, Γ(idealPatch i, V)) : Prop :=
  ∀ i j, (leftIdealToPair i j).app V (s i) =
    (pairTwist i j).app V ((rightIdealToPair i j).app V (s j))

def sourceFamily (V : Surface.Opens) :
    Γ(twistedIdeal, V) →+ (∀ i, Γ(idealPatch i, V)) where
  toFun s i := (chartProjection i).app V s
  map_zero' := by funext i; exact map_zero ((chartProjection i).app V).hom
  map_add' := by intro s t; funext i; exact map_add ((chartProjection i).app V).hom s t

theorem sourceFamily_compatible (V : Surface.Opens) (s : Γ(twistedIdeal, V)) :
    FamilyCompatible V (sourceFamily V s) := by
  intro i j
  exact congrArg (fun f => f.app V s) (chartProjection_compatibility i j)

/-- The original chart projections jointly detect a section of the actual kernel. -/
theorem sourceFamily_injective (V : Surface.Opens) :
    Function.Injective (sourceFamily V) := by
  intro s t hst
  apply (sectionKernelEquiv twistedDifference V).injective
  apply Subtype.ext
  rw [sectionKernelEquiv_val, sectionKernelEquiv_val]
  apply (sectionProductEquiv idealPatch V).injective
  funext i
  rw [sectionProductEquiv_apply, sectionProductEquiv_apply]
  exact congrFun hst i

theorem familyProduct_mem_kernel (V : Surface.Opens)
    (s : ∀ i, Γ(idealPatch i, V)) (hs : FamilyCompatible V s) :
    (sectionProductEquiv idealPatch V).symm s ∈ (twistedDifference.app V).hom.ker := by
  change twistedDifference.app V ((sectionProductEquiv idealPatch V).symm s) = 0
  apply (sectionProductEquiv
    (fun p : Fin 3 × Fin 3 => patchStructure (PairPatch p.1 p.2)) V).injective
  funext p
  rw [sectionProductEquiv_apply, map_zero]
  change (twistedDifference ≫ Pi.π
    (fun p : Fin 3 × Fin 3 => patchStructure (PairPatch p.1 p.2)) p).app V
      ((sectionProductEquiv idealPatch V).symm s) = 0
  have component : twistedDifference ≫ Pi.π (fun q : Fin 3 × Fin 3 => patchStructure (PairPatch q.1 q.2)) p =
      Pi.π idealPatch p.1 ≫ leftIdealToPair p.1 p.2 -
        Pi.π idealPatch p.2 ≫ rightIdealToPair p.1 p.2 ≫ pairTwist p.1 p.2 := Pi.lift_comp_π _ _
  rw [component]
  change (leftIdealToPair p.1 p.2).app V
      ((Pi.π idealPatch p.1).app V ((sectionProductEquiv idealPatch V).symm s)) -
    (pairTwist p.1 p.2).app V ((rightIdealToPair p.1 p.2).app V
      ((Pi.π idealPatch p.2).app V ((sectionProductEquiv idealPatch V).symm s))) = 0
  rw [sectionProductEquiv_symm_apply, sectionProductEquiv_symm_apply]
  exact sub_eq_zero.mpr (hs p.1 p.2)

/-- A compatible family gives a section of the original kernel itself. -/
def compatibleFamilySection (V : Surface.Opens)
    (s : ∀ i, Γ(idealPatch i, V)) (hs : FamilyCompatible V s) : Γ(twistedIdeal, V) :=
  (sectionKernelEquiv twistedDifference V).symm
    ⟨(sectionProductEquiv idealPatch V).symm s, familyProduct_mem_kernel V s hs⟩

theorem compatibleFamilySection_projection (V : Surface.Opens)
    (s : ∀ i, Γ(idealPatch i, V)) (hs : FamilyCompatible V s) (i : Fin 3) :
    (chartProjection i).app V (compatibleFamilySection V s hs) = s i := by
  change (Pi.π idealPatch i).app V ((kernel.ι twistedDifference).app V
    ((sectionKernelEquiv twistedDifference V).symm _)) = s i
  rw [sectionKernelEquiv_symm_val]
  exact sectionProductEquiv_symm_apply idealPatch V s i

end CycleQ2SeedSectionSheafLimits

end

/-! Transport the three-by-three linkage frame and its generators from
the affine coordinate ring, through the chart, to the projective ideal sheaf.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafIdealOverlap

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality
  CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SeedSectionBalance
  CycleQ2SeedSectionSheaf CycleQ2SeedSectionSheafSections
  CycleQ2SeedSectionSheafEvaluation CycleQ2SeedSectionSheafMono

attribute [local instance] CycleQ2SeedSectionSheafSections.patchSectionsCommRing
  CycleQ2SeedSectionSheaf.ringCatSectionsCommRing

section Frame

variable {R : Type} [CommRing R]

/-- The actual coefficients in the linkage dual-frame reconstruction. -/
def frameMap (F : FactorData R) (q : Fin 3 × Fin 3) :
    ModuleCat.of R F.leftIdeal ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (weights F q • pairing F (rightElement F q.2))

/-- A chosen original ideal generator defines an actual module morphism. -/
def leftGeneratorMap (F : FactorData R) (a : Fin 3) :
    ModuleCat.of R R ⟶ ModuleCat.of R F.leftIdeal :=
  ModuleCat.ofHom
    { toFun := fun r => r • leftElement F a
      map_add' := fun r s => add_smul r s (leftElement F a)
      map_smul' := fun r s => mul_smul r s (leftElement F a) }

theorem leftGeneratorMap_inclusion (F : FactorData R) (a : Fin 3) :
    leftGeneratorMap F a ≫ idealInclusion F = scalarMap (F.left a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change r * F.left a = F.left a * r
  exact mul_comm _ _

theorem tilde_leftGeneratorMap_inclusion (F : FactorData R) (a : Fin 3) :
    tilde.map (R := CommRingCat.of R)
        (M := ModuleCat.of R R) (N := ModuleCat.of R F.leftIdeal) (leftGeneratorMap F a) ≫
      tilde.map (R := CommRingCat.of R)
        (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (idealInclusion F) =
      tilde.map (R := CommRingCat.of R)
        (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap (F.left a)) := by
  exact (tilde.map_comp (R := CommRingCat.of R)
    (M := ModuleCat.of R R) (N := ModuleCat.of R F.leftIdeal) (P := ModuleCat.of R R)
    (leftGeneratorMap F a) (idealInclusion F)).symm.trans
      (congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R =>
        tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R R) (N := ModuleCat.of R R) f)
        (leftGeneratorMap_inclusion F a))

/-- Reconstruction is an equality of the original inclusion morphisms. -/
theorem idealInclusion_frame (F : FactorData R) :
    idealInclusion F =
      ∑ q : Fin 3 × Fin 3, frameMap F q ≫ scalarMap (F.left q.1) := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (x : R) = ∑ q : Fin 3 × Fin 3,
    F.left q.1 * (weights F q * pairing F (rightElement F q.2) x)
  rw [left_reconstruction F x]
  apply Finset.sum_congr rfl
  intro q _
  exact mul_comm _ _

local instance tilde_additive : (tilde.functor (CommRingCat.of R)).Additive where
  map_add := by
    intro M N f g
    exact tilde.map_add (R := CommRingCat.of R) (M := M) (N := N) f g

theorem tilde_idealInclusion_frame (F : FactorData R) :
    tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (idealInclusion F) =
      ∑ q : Fin 3 × Fin 3,
        tilde.map (R := CommRingCat.of R)
          (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (frameMap F q) ≫
        tilde.map (R := CommRingCat.of R)
          (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap (F.left q.1)) := by
  have h := congrArg (tilde.functor (CommRingCat.of R)).map (idealInclusion_frame F)
  rw [Functor.map_sum] at h
  have hc (q : Fin 3 × Fin 3) :
      tilde.map (R := CommRingCat.of R)
          (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R)
          (frameMap F q ≫ scalarMap (F.left q.1)) =
        tilde.map (R := CommRingCat.of R)
            (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (frameMap F q) ≫
          tilde.map (R := CommRingCat.of R)
            (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap (F.left q.1)) :=
    tilde.map_comp (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (P := ModuleCat.of R R)
      (frameMap F q) (scalarMap (F.left q.1))
  simpa only [tilde.functor, hc] using h

end Frame

private theorem restrict_additive {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsOpenImmersion f] : (Scheme.Modules.restrictFunctor f).Additive where
  map_add := by
    intro M N a b
    apply Scheme.Modules.hom_ext
    intro U
    rfl

abbrev affineFrameCoefficient (i : Fin 3) (q : Fin 3 × Fin 3) :
    affineIdeal i ⟶ structureModule (Spec (CommRingCat.of (AffineRing i))) :=
  tilde.map (R := CommRingCat.of (AffineRing i))
    (M := ModuleCat.of (AffineRing i) (OrbitIdeal i))
    (N := ModuleCat.of (AffineRing i) (AffineRing i)) (frameMap (chartFactorData i) q)

/-- Each coefficient retains the original affine chart transport. -/
def chartFrameCoefficient (i : Fin 3) (q : Fin 3 × Fin 3) :
    chartIdeal i ⟶ structureModule (Patch i).toScheme :=
  (Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
      (affineFrameCoefficient i q) ≫
    (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom

def patchFrameCoefficient (i : Fin 3) (q : Fin 3 × Fin 3) :
    idealPatch i ⟶ patchStructure (Patch i) :=
  (Scheme.Modules.pushforward (Patch i).ι).map (chartFrameCoefficient i q)

private theorem transportFrame {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (T : C ⥤ D) [T.Additive]
    {I R : C} {O : D} {ι : Type*} [Fintype ι]
    (j : I ⟶ R) (c : ι → (I ⟶ R)) (L : ι → (R ⟶ R))
    (u : T.obj R ⟶ O) (l : ι → (O ⟶ O))
    (hj : j = ∑ q, c q ≫ L q)
    (hL : ∀ q, T.map (L q) ≫ u = u ≫ l q) :
    T.map j ≫ u = ∑ q, (T.map (c q) ≫ u) ≫ l q := by
  rw [hj, T.map_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = (T.map (c q) ≫ T.map (L q)) ≫ u :=
      congrArg (fun k => k ≫ u) (T.map_comp (c q) (L q))
    _ = T.map (c q) ≫ (T.map (L q) ≫ u) := Category.assoc _ _ _
    _ = T.map (c q) ≫ (u ≫ l q) := congrArg (fun k => T.map (c q) ≫ k) (hL q)
    _ = _ := (Category.assoc _ _ _).symm

private theorem frameOnSpec {R : Type} [CommRing R] (F : FactorData R) :
    tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R)
        (idealInclusion F) ≫ (tildeSelf (R := CommRingCat.of R)).hom =
      ∑ q : Fin 3 × Fin 3, tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal)
        (N := ModuleCat.of R R) (frameMap F q) ≫
          structureScalar (Spec (CommRingCat.of R)) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (F.left q.1)) := by
  simp only [tildeSelf, Iso.refl_hom, Category.comp_id]
  refine (tilde_idealInclusion_frame F).trans (Finset.sum_congr rfl ?_)
  intro q _
  let S := structureModule (Spec (CommRingCat.of R))
  let c := tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal)
    (N := ModuleCat.of R R) (frameMap F q)
  exact congrArg (fun L : S ⟶ S => c ≫ L) (tilde_scalarMap_structure (F.left q.1))

private theorem frameAfterRestriction {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    {I : Y.Modules} {ι : Type*} [Fintype ι]
    (j : I ⟶ structureModule Y) (c : ι → (I ⟶ structureModule Y)) (a : ι → Γ(Y,⊤))
    (e : j = ∑ q, c q ≫ structureScalar Y (a q)) :
    (Scheme.Modules.restrictFunctor f).map j ≫ (Scheme.Modules.restrictUnitIso f).hom =
      ∑ q, ((Scheme.Modules.restrictFunctor f).map (c q) ≫ (Scheme.Modules.restrictUnitIso f).hom) ≫
        structureScalar X (f.appTop (a q)) := by
  letI := restrict_additive f
  exact transportFrame (Scheme.Modules.restrictFunctor f) (I := I) (R := structureModule Y)
    (O := structureModule X) j c (fun q => structureScalar Y (a q)) (Scheme.Modules.restrictUnitIso f).hom
    (fun q => structureScalar X (f.appTop (a q))) e (fun q => restrict_structureScalar f (a q))

/-- The affine frame reconstruction after restriction to the chart. -/
theorem chartInclusion_frame (i : Fin 3) :
    let T := Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom
    let u := (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom
    T.map (affineInclusion i) ≫ u = ∑ q : Fin 3 × Fin 3,
      (T.map (affineFrameCoefficient i q) ≫ u) ≫ chartScalar i ((chartFactorData i).left q.1) :=
  frameAfterRestriction (coordinateAffineChart 57 1 i.succ).hom (I := affineIdeal i)
    (affineInclusion i) (affineFrameCoefficient i)
    (fun q => (Scheme.ΓSpecIso (CommRingCat.of (AffineRing i))).inv ((chartFactorData i).left q.1))
    (frameOnSpec (chartFactorData i))

private theorem pushFrame {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (P : C ⥤ D) [P.Additive] {I R : C} {ι : Type*} [Fintype ι]
    (j : I ⟶ R) (k : ι → (I ⟶ R)) (l : ι → (R ⟶ R)) (h : j = ∑ q, k q ≫ l q) :
    P.map j = ∑ q, P.map (k q) ≫ P.map (l q) := by
  rw [h, P.map_sum]
  exact Finset.sum_congr rfl (fun q _ => P.map_comp (k q) (l q))

theorem idealPatchInclusion_frame (i : Fin 3) :
    let T := Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom
    let u := (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom
    let P := Scheme.Modules.pushforward (Patch i).ι
    P.map (T.map (affineInclusion i) ≫ u) = ∑ q : Fin 3 × Fin 3,
      P.map (T.map (affineFrameCoefficient i q) ≫ u) ≫ P.map (chartScalar i ((chartFactorData i).left q.1)) :=
  pushFrame (Scheme.Modules.pushforward (Patch i).ι) _ _ _ (chartInclusion_frame i)

abbrev affineLeftGenerator (i : Fin 3) (a : Fin 3) :
    structureModule (Spec (CommRingCat.of (AffineRing i))) ⟶ affineIdeal i :=
  tilde.map (R := CommRingCat.of (AffineRing i))
    (M := ModuleCat.of (AffineRing i) (AffineRing i)) (N := ModuleCat.of (AffineRing i) (OrbitIdeal i))
    (leftGeneratorMap (chartFactorData i) a)

/-- The original generator as a morphism from the chart structure sheaf. -/
def chartLeftGenerator (i : Fin 3) (a : Fin 3) :
    structureModule (Patch i).toScheme ⟶ chartIdeal i :=
  (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).inv ≫
    (Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map (affineLeftGenerator i a)

private theorem transportGenerator {C D : Type*} [Category C] [Category D]
    (T : C ⥤ D) {R I : C} {O : D}
    (g : R ⟶ I) (j : I ⟶ R) (L : R ⟶ R) (e : T.obj R ≅ O) (l : O ⟶ O)
    (hgj : g ≫ j = L) (hL : T.map L ≫ e.hom = e.hom ≫ l) :
    (e.inv ≫ T.map g) ≫ (T.map j ≫ e.hom) = l := by
  calc
    _ = e.inv ≫ (T.map g ≫ T.map j) ≫ e.hom := by simp only [Category.assoc]
    _ = e.inv ≫ T.map (g ≫ j) ≫ e.hom := by rw [T.map_comp]
    _ = e.inv ≫ T.map L ≫ e.hom := by rw [hgj]
    _ = e.inv ≫ (e.hom ≫ l) := congrArg (fun k => e.inv ≫ k) hL
    _ = _ := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]

private theorem generatorOnSpec {R : Type} [CommRing R] (F : FactorData R) (a : Fin 3) :
    tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R R) (N := ModuleCat.of R F.leftIdeal)
      (leftGeneratorMap F a) ≫
      (tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R)
        (idealInclusion F) ≫ (tildeSelf (R := CommRingCat.of R)).hom) =
      structureScalar (Spec (CommRingCat.of R)) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (F.left a)) := by
  simp only [tildeSelf, Iso.refl_hom, Category.comp_id]
  exact (tilde_leftGeneratorMap_inclusion F a).trans (tilde_scalarMap_structure (F.left a))

theorem generatorAfterRestriction {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    {I : Y.Modules} (g : structureModule Y ⟶ I) (j : I ⟶ structureModule Y) (a : Γ(Y,⊤))
    (e : g ≫ j = structureScalar Y a) :
    ((Scheme.Modules.restrictUnitIso f).inv ≫ (Scheme.Modules.restrictFunctor f).map g) ≫
      ((Scheme.Modules.restrictFunctor f).map j ≫ (Scheme.Modules.restrictUnitIso f).hom) =
        structureScalar X (f.appTop a) :=
  transportGenerator (Scheme.Modules.restrictFunctor f) (R := structureModule Y) (I := I)
    (O := structureModule X) g j (structureScalar Y a) (Scheme.Modules.restrictUnitIso f)
    (structureScalar X (f.appTop a)) e (restrict_structureScalar f a)

theorem chartLeftGenerator_inclusion (i : Fin 3) (a : Fin 3) :
    let f := (coordinateAffineChart 57 1 i.succ).hom
    let T := Scheme.Modules.restrictFunctor f
    let e := Scheme.Modules.restrictUnitIso f
    (e.inv ≫ T.map (affineLeftGenerator i a)) ≫ (T.map (affineInclusion i) ≫ e.hom) =
      chartScalar i ((chartFactorData i).left a) :=
  generatorAfterRestriction (coordinateAffineChart 57 1 i.succ).hom (I := affineIdeal i)
    (affineLeftGenerator i a) (affineInclusion i)
    ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing i))).inv ((chartFactorData i).left a))
    (generatorOnSpec (chartFactorData i) a)

def patchLeftGenerator (i : Fin 3) (a : Fin 3) :
    patchStructure (Patch i) ⟶ idealPatch i :=
  (Scheme.Modules.pushforward (Patch i).ι).map (chartLeftGenerator i a)

theorem pushGenerator {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {I O : C} (g : O ⟶ I) (j : I ⟶ O) (a : O ⟶ O) (h : g ≫ j = a) :
    P.map g ≫ P.map j = P.map a :=
  (P.map_comp g j).symm.trans (congrArg P.map h)

theorem patchLeftGenerator_inclusion (i : Fin 3) (a : Fin 3) :
    let f := (coordinateAffineChart 57 1 i.succ).hom
    let T := Scheme.Modules.restrictFunctor f
    let e := Scheme.Modules.restrictUnitIso f
    let P := Scheme.Modules.pushforward (Patch i).ι
    P.map (e.inv ≫ T.map (affineLeftGenerator i a)) ≫ P.map (T.map (affineInclusion i) ≫ e.hom) =
      P.map (chartScalar i ((chartFactorData i).left a)) :=
  pushGenerator (Scheme.Modules.pushforward (Patch i).ι) _ _ _ (chartLeftGenerator_inclusion i a)

end CycleQ2SeedSectionSheafIdealOverlap
end

/-!
## The original ideal sheaves have the same image on every overlap

The original linkage pairing supplies a finite dual frame for each
original chart ideal. Applying its reconstruction identity to the actual
associated sheaf shows that the image on any open is generated by the
three original left sections. This works on arbitrary opens: no assertion
that an unspecified sheaf epimorphism is surjective on sections is used.

The degree-ten change of those generators is by an actual coordinate
unit. Consequently the two literal ideal inclusions have the same range
on every common projective subopen. Together with their injectivity this
provides the unique overlap transport needed for the fixed twisted source.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafIdealOverlap

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality
  CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SeedSectionBalance
  CycleQ2SeedSectionSheaf CycleQ2SeedSectionSheafSections
  CycleQ2SeedSectionSheafEvaluation CycleQ2SeedSectionSheafMono

attribute [local instance] CycleQ2SeedSectionSheafSections.patchSectionsCommRing
  CycleQ2SeedSectionSheaf.ringCatSectionsCommRing

private def atSection {X : Scheme.{0}} {M N : X.Modules} (V : X.Opens) (s : Γ(M,V)) :
    (M ⟶ N) →+ Γ(N,V) where
  toFun f := f.app V s
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem atFrame {X : Scheme.{0}} {M N : X.Modules} {ι : Type} [Fintype ι]
    {j : M ⟶ N} {c : ι → (M ⟶ N)} (h : j = ∑ k, c k)
    (V : X.Opens) (s : Γ(M,V)) :
    j.app V s = ∑ k, (c k).app V s :=
  (congrArg (atSection (N := N) V s) h).trans (map_sum (atSection V s) c Finset.univ)

private def originalFrameAt (i : Fin 3) :=
  atFrame (X := Surface) (ι := Fin 3 × Fin 3) (idealPatchInclusion_frame i)

private theorem inCoordinates {A B ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [Fintype ι]
    {x : A} {v : ι → A} (h : x = ∑ k, v k) (L : A →+ B) :
    L x = ∑ k, L (v k) :=
  (congrArg L h).trans (map_sum L v Finset.univ)

private theorem frameValues (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) (s : Γ(idealPatch i,V)) :
    let T := Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom
    let u := (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom
    let P := Scheme.Modules.pushforward (Patch i).ι
    let L := (patchSectionsEquiv (Patch i) V hi).toAddMonoidHom
    L ((P.map (T.map (affineInclusion i) ≫ u)).app V s) = ∑ q : Fin 3 × Fin 3,
      L ((P.map (T.map (affineFrameCoefficient i q) ≫ u) ≫
        P.map (chartScalar i ((chartFactorData i).left q.1))).app V s) :=
  inCoordinates (originalFrameAt i V s) (patchSectionsEquiv (Patch i) V hi).toAddMonoidHom

/-- A finite reconstruction in the original projective section ring,
valid for every section on any open contained in the chart. -/
theorem idealCoordinate_reconstruction (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (s : Γ(idealPatch i, V)) :
    idealCoordinate i V hi s = ∑ q : Fin 3 × Fin 3,
      sectionLeft i V hi q.1 * patchMap (patchFrameCoefficient i q) V hi s :=
  (frameValues i V hi s).trans (Finset.sum_congr rfl (fun q _ =>
    patchScalar_coordinate i V hi ((chartFactorData i).left q.1) ((patchFrameCoefficient i q).app V s)))

def generatorSection (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (a : Fin 3) : Γ(idealPatch i, V) :=
  (patchLeftGenerator i a).app V ((patchSectionsEquiv (Patch i) V hi).symm 1)

theorem generatorSection_coordinate (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (a : Fin 3) :
    idealCoordinate i V hi (generatorSection i V hi a) = sectionLeft i V hi a := by
  have h := congrArg
    (fun f : patchStructure (Patch i) ⟶ patchStructure (Patch i) =>
      patchSectionsEquiv (Patch i) V hi
        (f.app V ((patchSectionsEquiv (Patch i) V hi).symm 1)))
    (patchLeftGenerator_inclusion i a)
  change idealCoordinate i V hi (generatorSection i V hi a) =
    patchSectionsEquiv (Patch i) V hi
      ((patchScalar i ((chartFactorData i).left a)).app V
        ((patchSectionsEquiv (Patch i) V hi).symm 1)) at h
  rw [patchScalar_coordinate, RingEquiv.apply_symm_apply, mul_one] at h
  exact h

/-- The section image is generated by the three actual left sections.
The dual-frame proof gives this on arbitrary, possibly nonaffine opens. -/
theorem idealCoordinate_range_span (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) :
    LinearMap.range (idealCoordinate i V hi) =
      Ideal.span (Set.range (sectionLeft i V hi)) := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    rw [idealCoordinate_reconstruction]
    apply Ideal.sum_mem
    intro q _
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q.1, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨generatorSection i V hi a, generatorSection_coordinate i V hi a⟩

theorem sectionLeft_span_eq (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) :
    Ideal.span (Set.range (sectionLeft i V hi)) =
      Ideal.span (Set.range (sectionLeft j V hj)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have h := congrFun (sectionLeft_change j i V hj hi) a
    change sectionLeft i V hi a =
      (transitionUnit j i V hj hi : Γ(Surface, V)) ^ 10 * sectionLeft j V hj a at h
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have h := congrFun (sectionLeft_change i j V hi hj) a
    change sectionLeft j V hj a =
      (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 10 * sectionLeft i V hi a at h
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)

/-- CLOSED SOURCE-LEVEL ENDPOINT: the literal original ideal inclusions
have the same range on every common original projective subopen. -/
theorem idealCoordinate_range_eq (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) :
    LinearMap.range (idealCoordinate i V hi) =
      LinearMap.range (idealCoordinate j V hj) := by
  rw [idealCoordinate_range_span, idealCoordinate_range_span]
  exact sectionLeft_span_eq i j V hi hj

end CycleQ2SeedSectionSheafIdealOverlap

end

/-!
## Local effectiveness of the original twisted ideal source

The original chart projections are studied on actual open subsets of the
surface.  Restriction of a pushed-forward chart sheaf from V to V intersect
that chart is a canonical section isomorphism.  Together with the literal
ideal inclusions, this permits comparison inside the original structure
sheaf without replacing any chart map. Equal actual ideal ranges provide
the prescribed negative-fourth-power transfers. Their original unit
cocycle constructs an inverse section in the native kernel, and hence an
actual isomorphism from the restricted source to each original chart ideal.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafLocal

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf
  CycleQ2SeedSectionSheafSections CycleQ2SeedSectionSheafTwist
  CycleQ2SeedSectionSheafLimits CycleQ2SeedSectionSheafMono
  CycleQ2SeedSectionSheafIdealOverlap

section Restrictions

variable {X : Scheme.{0}}

theorem open_preimage_inf_self (U V : X.Opens) :
    U.ι ⁻¹ᵁ (V ⊓ U) = U.ι ⁻¹ᵁ V := by
  ext x
  change (x.1 ∈ V ∧ x.1 ∈ U) ↔ x.1 ∈ V
  exact and_iff_left x.2

/-- This is the actual pushforward restriction, not an abstract extension
of a section beyond the chart on which it is defined. -/
def pushforwardInfEquiv (U : X.Opens) (M : U.toScheme.Modules) (V : X.Opens) :
    Γ((Scheme.Modules.pushforward U.ι).obj M, V) ≃+
      Γ((Scheme.Modules.pushforward U.ι).obj M, V ⊓ U) :=
  (M.presheaf.mapIso (eqToIso (open_preimage_inf_self U V)).op).addCommGroupIsoToAddEquiv

theorem pushforwardInfEquiv_apply (U : X.Opens) (M : U.toScheme.Modules)
    (V : X.Opens) (s : Γ((Scheme.Modules.pushforward U.ι).obj M, V)) :
    pushforwardInfEquiv U M V s =
      moduleRes ((Scheme.Modules.pushforward U.ι).obj M)
        (show V ⊓ U ≤ V from inf_le_left) s := by
  change M.presheaf.map _ s = M.presheaf.map _ s
  exact congrArg (fun f => M.presheaf.map f s) (Subsingleton.elim _ _)

theorem pushforwardInfEquiv_symm_restrict (U : X.Opens) (M : U.toScheme.Modules)
    (V : X.Opens) (s : Γ((Scheme.Modules.pushforward U.ι).obj M, V ⊓ U)) :
    moduleRes ((Scheme.Modules.pushforward U.ι).obj M)
        (show V ⊓ U ≤ V from inf_le_left) ((pushforwardInfEquiv U M V).symm s) = s := by
  rw [← pushforwardInfEquiv_apply, AddEquiv.apply_symm_apply]

theorem pushforwardInfEquiv_symm_restrict_subopen (U : X.Opens)
    (M : U.toScheme.Modules) (V W : X.Opens) (hWV : W ≤ V) (hWU : W ≤ U)
    (s : Γ((Scheme.Modules.pushforward U.ι).obj M, V ⊓ U)) :
    moduleRes ((Scheme.Modules.pushforward U.ι).obj M) hWV
        ((pushforwardInfEquiv U M V).symm s) =
      moduleRes ((Scheme.Modules.pushforward U.ι).obj M) (le_inf hWV hWU) s := by
  calc
    _ = moduleRes ((Scheme.Modules.pushforward U.ι).obj M) (le_inf hWV hWU)
        (moduleRes ((Scheme.Modules.pushforward U.ι).obj M)
          (show V ⊓ U ≤ V from inf_le_left) ((pushforwardInfEquiv U M V).symm s)) := by
      rw [moduleRes_comp]
    _ = _ := by rw [pushforwardInfEquiv_symm_restrict]

end Restrictions

def idealPatchInfEquiv (i : Fin 3) (V : Surface.Opens) :
    Γ(idealPatch i, V) ≃+ Γ(idealPatch i, V ⊓ Patch i) :=
  pushforwardInfEquiv (X := Surface) (Patch i) (chartIdeal i) V

theorem idealPatchInfEquiv_apply (i : Fin 3) (V : Surface.Opens)
    (s : Γ(idealPatch i, V)) :
    idealPatchInfEquiv i V s =
      moduleRes (X := Surface) (idealPatch i) (show V ⊓ Patch i ≤ V from inf_le_left) s :=
  pushforwardInfEquiv_apply (X := Surface) (Patch i) (chartIdeal i) V s

theorem idealPatchInfEquiv_symm_restrict_subopen (i : Fin 3)
    (V W : Surface.Opens) (hWV : W ≤ V) (hWi : W ≤ Patch i)
    (s : Γ(idealPatch i, V ⊓ Patch i)) :
    moduleRes (X := Surface) (idealPatch i) hWV ((idealPatchInfEquiv i V).symm s) =
      moduleRes (X := Surface) (idealPatch i) (le_inf hWV hWi) s :=
  pushforwardInfEquiv_symm_restrict_subopen (X := Surface)
    (Patch i) (chartIdeal i) V W hWV hWi s

def pairPatchInfEquiv (i j : Fin 3) (V : Surface.Opens) :
    Γ(patchStructure (PairPatch i j), V) ≃+
      Γ(patchStructure (PairPatch i j), V ⊓ PairPatch i j) :=
  pushforwardInfEquiv (X := Surface) (PairPatch i j)
    (structureModule (PairPatch i j).toScheme) V

theorem pairPatchInfEquiv_apply (i j : Fin 3) (V : Surface.Opens)
    (s : Γ(patchStructure (PairPatch i j), V)) :
    pairPatchInfEquiv i j V s = moduleRes (X := Surface) (patchStructure (PairPatch i j))
      (show V ⊓ PairPatch i j ≤ V from inf_le_left) s :=
  pushforwardInfEquiv_apply (X := Surface) (PairPatch i j)
    (structureModule (PairPatch i j).toScheme) V s

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- On each original chart, its projection already detects every section
of the independent global source.  The other coordinates are forced by
the original transition equation and the literal ideal embeddings. -/
theorem chartProjection_app_injective (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Function.Injective ((chartProjection i).app V) := by
  intro s t hst
  apply sourceFamily_injective V
  funext j
  change (chartProjection j).app V s = (chartProjection j).app V t
  apply (idealPatchInfEquiv j V).injective
  rw [idealPatchInfEquiv_apply, idealPatchInfEquiv_apply]
  apply idealCoordinate_injective j (V ⊓ Patch j) inf_le_right
  rw [moduleRes_app (X := Surface) (M := twistedIdeal) (N := idealPatch j) (chartProjection j),
    moduleRes_app (X := Surface) (M := twistedIdeal) (N := idealPatch j) (chartProjection j)]
  change sourceCoordinate j (V ⊓ Patch j) inf_le_right
      (moduleRes (X := Surface) twistedIdeal inf_le_left s) =
    sourceCoordinate j (V ⊓ Patch j) inf_le_right
      (moduleRes (X := Surface) twistedIdeal inf_le_left t)
  have hc : sourceCoordinate i V hi s = sourceCoordinate i V hi t :=
    congrArg (idealCoordinate i V hi) hst
  have hr := congrArg (Surface.presheaf.map
    (homOfLE (show V ⊓ Patch j ≤ V from inf_le_left)).op) hc
  rw [sourceCoordinate_restrict, sourceCoordinate_restrict] at hr
  rw [sourceCoordinate_transition j i (V ⊓ Patch j) inf_le_right
      (inf_le_left.trans hi) (moduleRes (X := Surface) twistedIdeal inf_le_left s),
    sourceCoordinate_transition j i (V ⊓ Patch j) inf_le_right
      (inf_le_left.trans hi) (moduleRes (X := Surface) twistedIdeal inf_le_left t)]
  exact congrArg (fun a =>
    (transitionUnit j i (V ⊓ Patch j) inf_le_right (inf_le_left.trans hi) :
      Γ(Surface, V ⊓ Patch j)) ^ 4 * a) hr

/-! ## The inverse uses the actual ideal ranges and the prescribed twist -/

theorem overlapTransfer_exists (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) (x : Γ(idealPatch i, V)) :
    ∃ y : Γ(idealPatch j, V), idealCoordinate j V hj y =
      (transitionUnit j i V hj hi : Γ(Surface, V)) ^ 4 * idealCoordinate i V hi x := by
  have hx : idealCoordinate i V hi x ∈ LinearMap.range (idealCoordinate j V hj) := by
    rw [← idealCoordinate_range_eq i j V hi hj]
    exact ⟨x, rfl⟩
  have h := (LinearMap.range (idealCoordinate j V hj)).smul_mem
    ((transitionUnit j i V hj hi : Γ(Surface, V)) ^ 4) hx
  exact h

/-- The unique original ideal section whose coordinate is multiplied by
u_ji^4 = u_ij^(-4). This is independent of the curve parameter. -/
def overlapTransfer (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) (x : Γ(idealPatch i, V)) :
    Γ(idealPatch j, V) :=
  Classical.choose (overlapTransfer_exists i j V hi hj x)

theorem overlapTransfer_coordinate (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) (x : Γ(idealPatch i, V)) :
    idealCoordinate j V hj (overlapTransfer i j V hi hj x) =
      (transitionUnit j i V hj hi : Γ(Surface, V)) ^ 4 * idealCoordinate i V hi x :=
  Classical.choose_spec (overlapTransfer_exists i j V hi hj x)

theorem overlapTransfer_self (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (x : Γ(idealPatch i, V)) :
    overlapTransfer i i V hi hi x = x := by
  apply idealCoordinate_injective i V hi
  rw [overlapTransfer_coordinate, transitionUnit_self]
  simp only [Units.val_one, one_pow, one_mul]

theorem overlapTransfer_restrict (i j : Fin 3) {V W : Surface.Opens}
    (hWV : W ≤ V) (hi : V ≤ Patch i) (hj : V ≤ Patch j)
    (x : Γ(idealPatch i, V)) :
    moduleRes (X := Surface) (idealPatch j) hWV (overlapTransfer i j V hi hj x) =
      overlapTransfer i j W (hWV.trans hi) (hWV.trans hj)
        (moduleRes (X := Surface) (idealPatch i) hWV x) := by
  apply idealCoordinate_injective j W (hWV.trans hj)
  have hu := congrArg (fun u : Γ(Surface, W)ˣ => (u : Γ(Surface, W)))
    (transitionUnit_restrict j i V W hWV hj hi)
  change Surface.presheaf.map (homOfLE hWV).op
      (transitionUnit j i V hj hi : Γ(Surface, V)) =
    (transitionUnit j i W (hWV.trans hj) (hWV.trans hi) : Γ(Surface, W)) at hu
  calc
    _ = Surface.presheaf.map (homOfLE hWV).op
        (idealCoordinate j V hj (overlapTransfer i j V hi hj x)) :=
      (idealCoordinate_restrict j hWV hj _).symm
    _ = Surface.presheaf.map (homOfLE hWV).op
        ((transitionUnit j i V hj hi : Γ(Surface, V)) ^ 4 *
          idealCoordinate i V hi x) := by rw [overlapTransfer_coordinate]
    _ = (transitionUnit j i W (hWV.trans hj) (hWV.trans hi) : Γ(Surface, W)) ^ 4 *
        idealCoordinate i W (hWV.trans hi) (moduleRes (X := Surface) (idealPatch i) hWV x) := by
      rw [map_mul, map_pow, hu, idealCoordinate_restrict]
      rfl
    _ = _ := (overlapTransfer_coordinate i j W (hWV.trans hi) (hWV.trans hj) _).symm

/-- Starting with one original chart-ideal section, the other components
are its prescribed negative-fourth-power transfers on the real overlaps. -/
def chartFamily (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (x : Γ(idealPatch i, V)) (j : Fin 3) : Γ(idealPatch j, V) :=
  (idealPatchInfEquiv j V).symm
    (overlapTransfer i j (V ⊓ Patch j) (inf_le_left.trans hi) inf_le_right
      (moduleRes (X := Surface) (idealPatch i) inf_le_left x))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem chartFamily_restrict (i j : Fin 3) (V W : Surface.Opens)
    (hi : V ≤ Patch i) (hWV : W ≤ V) (hj : W ≤ Patch j)
    (x : Γ(idealPatch i, V)) :
    moduleRes (X := Surface) (idealPatch j) hWV (chartFamily i V hi x j) =
      overlapTransfer i j W (hWV.trans hi) hj (moduleRes (X := Surface) (idealPatch i) hWV x) := by
  unfold chartFamily
  rw [idealPatchInfEquiv_symm_restrict_subopen j V W hWV hj,
    overlapTransfer_restrict, moduleRes_comp (X := Surface)]

theorem chartFamily_self (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (x : Γ(idealPatch i, V)) : chartFamily i V hi x i = x := by
  have h := chartFamily_restrict i i V V hi (le_refl V) hi x
  simpa only [moduleRes_refl (X := Surface), overlapTransfer_self] using h

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem chartFamily_compatible (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (x : Γ(idealPatch i, V)) :
    FamilyCompatible V (chartFamily i V hi x) := by
  intro j k
  let W : Surface.Opens := V ⊓ PairPatch j k
  have hWV : W ≤ V := inf_le_left
  have hWj : W ≤ Patch j := inf_le_right.trans inf_le_left
  have hWk : W ≤ Patch k := inf_le_right.trans inf_le_right
  have hWi : W ≤ Patch i := hWV.trans hi
  letI : CommRing Γ(patchStructure (PairPatch j k), W) :=
    CycleQ2SeedSectionSheafSections.patchSectionsCommRing (PairPatch j k) W
  apply (pairPatchInfEquiv j k V).injective
  rw [pairPatchInfEquiv_apply, pairPatchInfEquiv_apply]
  rw [moduleRes_app (X := Surface) (M := idealPatch j)
      (N := patchStructure (PairPatch j k)) (leftIdealToPair j k),
    moduleRes_app (X := Surface) (M := patchStructure (PairPatch j k))
      (N := patchStructure (PairPatch j k)) (pairTwist j k),
    moduleRes_app (X := Surface) (M := idealPatch k)
      (N := patchStructure (PairPatch j k)) (rightIdealToPair j k)]
  change (leftIdealToPair j k).app W
      (moduleRes (X := Surface) (idealPatch j) hWV (chartFamily i V hi x j)) =
    (pairTwist j k).app W ((rightIdealToPair j k).app W
      (moduleRes (X := Surface) (idealPatch k) hWV (chartFamily i V hi x k)))
  rw [chartFamily_restrict i j V W hi hWV hWj,
    chartFamily_restrict i k V W hi hWV hWk]
  apply (patchSectionsEquiv (PairPatch j k) W (le_inf hWj hWk)).injective
  change patchSectionsEquiv (PairPatch j k) W (le_inf hWj hWk)
      ((patchStructureRestriction (show PairPatch j k ≤ Patch j from inf_le_left)).app W
        ((idealPatchInclusion j).app W
          (overlapTransfer i j W hWi hWj (moduleRes (X := Surface) (idealPatch i) hWV x)))) =
    patchSectionsEquiv (PairPatch j k) W (le_inf hWj hWk)
      ((pairTwist j k).app W
        ((patchStructureRestriction (show PairPatch j k ≤ Patch k from inf_le_right)).app W
          ((idealPatchInclusion k).app W
            (overlapTransfer i k W hWi hWk (moduleRes (X := Surface) (idealPatch i) hWV x)))))
  rw [patchSectionsEquiv_patchRestriction, pairTwist_coordinate,
    patchSectionsEquiv_patchRestriction]
  change idealCoordinate j W hWj
      (overlapTransfer i j W hWi hWj (moduleRes (X := Surface) (idealPatch i) hWV x)) =
    (transitionUnit j k W hWj hWk : Γ(Surface, W)) ^ 4 *
      idealCoordinate k W hWk
        (overlapTransfer i k W hWi hWk (moduleRes (X := Surface) (idealPatch i) hWV x))
  rw [overlapTransfer_coordinate, overlapTransfer_coordinate]
  have hu' := congrArg (fun u : Γ(Surface, W)ˣ => (u : Γ(Surface, W)))
    (transitionUnit_cocycle j k i W hWj hWk hWi)
  change (transitionUnit k i W hWk hWi : Γ(Surface, W)) *
      (transitionUnit j k W hWj hWk : Γ(Surface, W)) =
    (transitionUnit j i W hWj hWi : Γ(Surface, W)) at hu'
  have hu : (transitionUnit j k W hWj hWk : Γ(Surface, W)) *
      (transitionUnit k i W hWk hWi : Γ(Surface, W)) =
    (transitionUnit j i W hWj hWi : Γ(Surface, W)) := (mul_comm _ _).trans hu'
  rw [← mul_assoc, ← mul_pow, hu]

/-- The inverse lands in the already defined kernel, using its native
limit universal property and the original overlap compatibility. -/
def sourceOfChartSection (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (x : Γ(idealPatch i, V)) : Γ(twistedIdeal, V) :=
  compatibleFamilySection V (chartFamily i V hi x) (chartFamily_compatible i V hi x)

theorem chartProjection_sourceOfChartSection (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (x : Γ(idealPatch i, V)) :
    (chartProjection i).app V (sourceOfChartSection i V hi x) = x := by
  rw [sourceOfChartSection, compatibleFamilySection_projection, chartFamily_self]

theorem chartProjection_app_surjective (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Function.Surjective ((chartProjection i).app V) :=
  fun x => ⟨sourceOfChartSection i V hi x,
    chartProjection_sourceOfChartSection i V hi x⟩

theorem chartProjection_app_bijective (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Function.Bijective ((chartProjection i).app V) :=
  ⟨chartProjection_app_injective i V hi, chartProjection_app_surjective i V hi⟩

/-- The actual chart projection is a linear equivalence on every subopen. -/
def chartProjectionSectionsEquiv (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) :
    Γ(twistedIdeal, V) ≃ₗ[Γ(Surface, V)] Γ(idealPatch i, V) :=
  LinearEquiv.ofBijective ((chartProjection i).val.app (op V)).hom
    (chartProjection_app_bijective i V hi)

theorem chartProjectionSectionsEquiv_apply (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (s : Γ(twistedIdeal, V)) :
    chartProjectionSectionsEquiv i V hi s = (chartProjection i).app V s := rfl

/-! ## An actual isomorphism on the original open subscheme -/

def chartRestrictionProjection (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (Patch i).ι).obj twistedIdeal ⟶ chartIdeal i :=
  (Scheme.Modules.restrictFunctor (Patch i).ι).map (chartProjection i) ≫
    (Scheme.Modules.restrictAdjunction (Patch i).ι).counit.app (chartIdeal i)

theorem chartRestrictionProjection_app_bijective (i : Fin 3)
    (U : (Patch i).toScheme.Opens) :
    Function.Bijective ((chartRestrictionProjection i).app U) := by
  have hi : (Patch i).ι ''ᵁ U ≤ Patch i := by
    simpa only [Scheme.Opens.opensRange_ι] using (Patch i).ι.image_le_opensRange U
  change Function.Bijective (fun s =>
    ((Scheme.Modules.restrictAdjunction (Patch i).ι).counit.app (chartIdeal i)).app U
      ((chartProjection i).app ((Patch i).ι ''ᵁ U) s))
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictAdjunction (Patch i).ι).counit.app (chartIdeal i)).app U)).comp
      (chartProjection_app_bijective i ((Patch i).ι ''ᵁ U) hi)

instance chartRestrictionProjection_isIso (i : Fin 3) :
    IsIso (chartRestrictionProjection i) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (chartRestrictionProjection_app_bijective i U)

/-- CLOSED SOURCE-LEVEL ENDPOINT: the independent global kernel source
restricts to the unchanged original ideal sheaf on every original chart.
Its transition remains x_i = u_ij^4*x_j, hence the negative-fourth twist. -/
def chartRestrictionIso (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (Patch i).ι).obj twistedIdeal ≅ chartIdeal i :=
  asIso (chartRestrictionProjection i)

end CycleQ2SeedSectionSheafLocal

end
