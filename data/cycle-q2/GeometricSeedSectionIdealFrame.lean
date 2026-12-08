import Proposal.GeometricSeedSectionSheafMono

/-! Transport the three-by-three linkage frame and its generators from
the affine coordinate ring, through the chart, to the projective ideal sheaf.
Prepared for fqlx with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

private abbrev affineLeftGenerator (i : Fin 3) (a : Fin 3) :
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

private theorem generatorAfterRestriction {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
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

private theorem pushGenerator {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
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

#print axioms CycleQ2SeedSectionSheafIdealOverlap.idealPatchInclusion_frame
#print axioms CycleQ2SeedSectionSheafIdealOverlap.patchLeftGenerator_inclusion
