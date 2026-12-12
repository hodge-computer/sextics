import Proposal.GeometricSeedSectionInverse
import Proposal.GeometricSeedImageSheafEmbedding
import Proposal.GeometricSeedProjectiveImageCocycle
import Proposal.GeometricSeedSectionIdealComparison
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Evaluation of the twisted ideal on the seed surface

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The original section functional satisfies its linkage equation

The balance identity is proved on the original left generators and then
extended to the whole original ideal. It uses the original section
functional and the original right generators; no auxiliary functional is
chosen. Functoriality transports the equation to every section module of
the actual associated sheaves. Regularity of the linkage element also
survives on those section modules.
-/

noncomputable section

universe u

namespace CycleQ2SeedSectionBalance

open CategoryTheory AlgebraicGeometry Matrix
open CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality
  CycleQ2SeedProjectiveImageTwist CycleQ2SeedSectionInverse
  CycleQ2SeedImageSheafEmbedding

variable {R : Type u} [CommRing R]

local instance (priority := 10) nativeSectionAlgebra (U : (Spec (CommRingCat.of R)).Opens) :
    Algebra R Γ(Spec (CommRingCat.of R), U) :=
  inferInstanceAs (Algebra R ((Spec.structureSheaf R).obj.obj (Opposite.op U)))

local instance (priority := 10) nativeSectionsModule (M : (Spec (CommRingCat.of R)).Modules)
    (U : (Spec (CommRingCat.of R)).Opens) : Module R Γ(M, U) :=
  inferInstanceAs (Module R ((modulesSpecToSheaf.obj M).presheaf.obj (Opposite.op U)))

theorem sectionFunctional_balance_linear (F : FactorData R) (t : Fin 3 → R) :
    F.linkage • sectionFunctional F t =
      (∑ b, t b * F.right b) • F.leftIdeal.subtype := by
  apply Regrading.dual_ext F
  intro a
  change F.linkage * sectionFunctional F t (leftElement F a) =
    (∑ b, t b * F.right b) * F.left a
  rw [sectionFunctional_left]
  change F.linkage * (∑ b, F.matrix a b * t b) =
    (∑ b, t b * F.right b) * F.left a
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  calc
    F.linkage * (F.matrix a b * t b) = t b * (F.linkage * F.matrix a b) := by ring
    _ = t b * (F.left a * F.right b) := by rw [← F.product a b]
    _ = (t b * F.right b) * F.left a := by ring

/-- The literal linkage equation holds for every element of the original
left ideal, not only the three distinguished generators. -/
theorem sectionFunctional_balance (F : FactorData R) (t : Fin 3 → R)
    (x : F.leftIdeal) :
    F.linkage * sectionFunctional F t x = (x : R) * ∑ b, t b * F.right b := by
  calc
    F.linkage * sectionFunctional F t x = (∑ b, t b * F.right b) * (x : R) :=
      LinearMap.congr_fun (sectionFunctional_balance_linear F t) x
    _ = (x : R) * ∑ b, t b * F.right b := mul_comm _ _

/-- The linkage equation determines the original functional value
uniquely because the linkage element is regular. -/
theorem eq_sectionFunctional_of_balance (F : FactorData R) (t : Fin 3 → R)
    (x : F.leftIdeal) (y : R)
    (hy : F.linkage * y = (x : R) * ∑ b, t b * F.right b) :
    y = sectionFunctional F t x :=
  F.regular (hy.trans (sectionFunctional_balance F t x).symm)

/-- Multiplication as an actual morphism of the original affine module. -/
def scalarMap (a : R) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (a • (LinearMap.id : R →ₗ[R] R))

def functionalMap (F : FactorData R) (t : Fin 3 → R) :
    ModuleCat.of R F.leftIdeal ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (sectionFunctional F t)

def idealInclusion (F : FactorData R) :
    ModuleCat.of R F.leftIdeal ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom F.leftIdeal.subtype

theorem functionalMap_balance (F : FactorData R) (t : Fin 3 → R) :
    functionalMap F t ≫ scalarMap F.linkage =
      idealInclusion F ≫ scalarMap (R := R) (∑ b, t b * F.right b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun (sectionFunctional_balance_linear F t) x

/-- Balance in the category of actual sheaves on Spec R. -/
theorem tilde_balance (F : FactorData R) (t : Fin 3 → R) :
    tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (functionalMap F t) ≫ tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap F.linkage) =
      tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (idealInclusion F) ≫ tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap (R := R) (∑ b, t b * F.right b)) := by
  rw [← tilde.map_comp, ← tilde.map_comp, functionalMap_balance]

/-- The same identity on every actual open, including nonprincipal opens. -/
theorem tilde_balance_app (F : FactorData R) (t : Fin 3 → R)
    (U : (Spec (CommRingCat.of R)).Opens)
    (s : Γ(tilde (R := CommRingCat.of R) (ModuleCat.of R F.leftIdeal), U)) :
    (tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap F.linkage)).app U
        ((tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (functionalMap F t)).app U s) =
      (tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap (R := R) (∑ b, t b * F.right b))).app U
        ((tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (idealInclusion F)).app U s) := by
  exact congrArg (fun f : tilde (R := CommRingCat.of R) (ModuleCat.of R F.leftIdeal) ⟶
    tilde (R := CommRingCat.of R) (ModuleCat.of R R) => f.app U s) (tilde_balance F t)

/-- Multiplication by the original regular linkage element stays
injective on every actual associated-sheaf section module. -/
theorem tilde_linkage_app_injective (F : FactorData R)
    (U : (Spec (CommRingCat.of R)).Opens) :
    Function.Injective ((tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap F.linkage)).app U) :=
  tilde_map_app_injective (R := CommRingCat.of R)
    (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap F.linkage) F.regular U

/-- The associated-sheaf map of multiplication is the canonical scalar
action on sections. The comparison iso is needed because the two native
R-module presentations of these sections are not definitionally equal. -/
theorem tilde_scalarMap_app (a : R)
    (U : (Spec (CommRingCat.of R)).Opens)
    (s : Γ(tilde (R := CommRingCat.of R) (ModuleCat.of R R), U)) :
    (tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap a)).app U s = a • s := by
  let e := ((tilde.modulesSpecToSheafIso (R := CommRingCat.of R) (ModuleCat.of R R)).app
    (Opposite.op U)).toLinearEquiv
  apply e.injective
  rw [e.map_smul]
  apply Subtype.ext
  funext x
  change IsLocalizedModule.map x.1.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl R)
      (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl R)
      (a • (LinearMap.id : R →ₗ[R] R)) (s.1 x) = a • s.1 x
  rw [map_smul, IsLocalizedModule.map_id]
  rfl

/-- The linkage element is regular for the canonical R-action on every
actual associated-sheaf section module. -/
theorem tilde_linkage_isSMulRegular (F : FactorData R)
    (U : (Spec (CommRingCat.of R)).Opens) :
    IsSMulRegular Γ(tilde (R := CommRingCat.of R) (ModuleCat.of R R), U) F.linkage := by
  intro s t h
  apply tilde_linkage_app_injective F U
  simpa only [tilde_scalarMap_app] using h

/-- Balance expressed using the canonical scalar action, ready for the
structure-sheaf multiplication comparison `Scheme.Modules.smul_Spec_def`. -/
theorem tilde_balance_smul (F : FactorData R) (t : Fin 3 → R)
    (U : (Spec (CommRingCat.of R)).Opens)
    (s : Γ(tilde (R := CommRingCat.of R) (ModuleCat.of R F.leftIdeal), U)) :
    F.linkage • ((tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (functionalMap F t)).app U s) =
      (∑ b, t b * F.right b) • ((tilde.map (R := CommRingCat.of R)
      (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (idealInclusion F)).app U s) := by
  simpa only [tilde_scalarMap_app] using tilde_balance_app F t U s

/-! ## The same linkage equation in actual projective sections -/

open MvPolynomial CycleQ2SeedTrace CycleQ2CartierSurfaceGrading
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SeedProjectiveImageChart
  CycleQ2SeedProjectiveImageCocycle

def sectionLinkage (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    Γ(Surface, V) := chartSectionMap i V hi (chartFactorData i).linkage

theorem sectionLinkage_entry (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    sectionLinkage i V hi =
      polynomialSection i V hi (CycleQ2SeedFactorHomogeneous.polynomialLinkage (57 : ℂ)) := by
  change chartSectionMap i V hi (coneToChart i (conePolynomial i
      (CycleQ2SeedFactorHomogeneous.polynomialLinkage (57 : ℂ)))) =
    chartSectionMap i V hi (affinePolynomial i
      (CycleQ2SeedFactorHomogeneous.polynomialLinkage (57 : ℂ)))
  exact congrArg (chartSectionMap i V hi) (coneToChart_polynomial i _)

theorem sectionLinkage_change (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) :
    sectionLinkage j V hj =
      (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 4 * sectionLinkage i V hi := by
  rw [sectionLinkage_entry, sectionLinkage_entry]
  exact polynomialSection_change i j V hi hj 4 _ linkage_weighted_homogeneous

def sectionRight (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    Fin 3 → Γ(Surface, V) :=
  fun b => chartSectionMap i V hi ((chartFactorData i).right b)

theorem sectionRight_entry (i b : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    sectionRight i V hi b =
      polynomialSection i V hi (CycleQ2SeedFactorHomogeneous.polynomialRight (57 : ℂ) b) := by
  change chartSectionMap i V hi (coneToChart i (conePolynomial i
      (CycleQ2SeedFactorHomogeneous.polynomialRight (57 : ℂ) b))) =
    chartSectionMap i V hi (affinePolynomial i
      (CycleQ2SeedFactorHomogeneous.polynomialRight (57 : ℂ) b))
  exact congrArg (chartSectionMap i V hi) (coneToChart_polynomial i _)

theorem sectionRight_change (i j b : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) :
    sectionRight j V hj b =
      (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 8 * sectionRight i V hi b := by
  rw [sectionRight_entry, sectionRight_entry]
  exact polynomialSection_change i j V hi hj 8 _
    (CycleQ2GeometricIncidenceProj.homogeneous_of_character
      (CycleQ2SeedFactorHomogeneous.polynomialRight_homogeneous (57 : ℂ) b))

theorem affinePolynomial_constant (i : Fin 3) (c : ℂ) :
    affinePolynomial i (C c) = algebraMap ℂ (AffineRing i) c := by
  change dehomogenizedMap 57 1 i.succ (dehomogenize i.succ (C c)) = _
  rw [show dehomogenize i.succ (C c) = C c from by
    simpa only [MvPolynomial.algebraMap_eq] using (dehomogenize i.succ).commutes c]
  rfl

def sectionConstant (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) (c : ℂ) :
    Γ(Surface, V) := chartSectionMap i V hi (algebraMap ℂ (AffineRing i) c)

theorem sectionConstant_entry (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (c : ℂ) : sectionConstant i V hi c = polynomialSection i V hi (C c) := by
  exact congrArg (chartSectionMap i V hi) (affinePolynomial_constant i c).symm

theorem sectionConstant_change (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) (c : ℂ) :
    sectionConstant j V hj c = sectionConstant i V hi c := by
  rw [sectionConstant_entry, sectionConstant_entry]
  simpa only [pow_zero, one_mul] using
    polynomialSection_change i j V hi hj 0 (C c) (isWeightedHomogeneous_C weight c)

def sectionRightCombination (t : Fin 3 → ℂ) (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Γ(Surface, V) :=
  chartSectionMap i V hi
    (∑ b, algebraMap ℂ (AffineRing i) (t b) * (chartFactorData i).right b)

theorem sectionRightCombination_eq_sum (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    sectionRightCombination t i V hi =
      ∑ b, sectionConstant i V hi (t b) * sectionRight i V hi b := by
  simp only [sectionRightCombination, map_sum, map_mul, sectionConstant, sectionRight]

/-- The same complex vector has degree-eight right-combination transition
on every actual common open. Its coefficient sections agree across charts. -/
theorem sectionRightCombination_change (t : Fin 3 → ℂ) (i j : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (hj : V ≤ Patch j) :
    sectionRightCombination t j V hj =
      (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 8 *
        sectionRightCombination t i V hi := by
  rw [sectionRightCombination_eq_sum, sectionRightCombination_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [sectionConstant_change i j V hi hj (t b), sectionRight_change i j b V hi hj]
  ring

end CycleQ2SeedSectionBalance

end

/-!
## The original twisted ideal as a global kernel sheaf

The source below is defined before choosing a section vector.  It is the
kernel of the actual coordinate-chart ideal inclusions on the pairwise
intersections, with the prescribed compatibility x_i = (X_i/X_j)^4 x_j.
Thus its construction retains the negative-fourth-power source transition
and does not define its compatibility using evaluation at a chosen t.

The local ideals are the original OrbitIdeal modules, transported along
the original affine chart isomorphisms and pushed forward to the original
surface.  All objects and morphisms live in Surface.Modules.

The global evaluation and comparison with the closed-curve ideal are
subsequent constructions; no certificate exactness is asserted here.
Prepared for fqlx with OpenAI ChatGPT assistance; see solution.md for the
geometric route, its attribution, and the remaining protected obligation.
-/

noncomputable section

namespace CycleQ2SeedSectionSheaf

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SeedSectionInverse

abbrev structureModule (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

local instance ringCatSectionsCommRing (X : Scheme.{0}) (O : (Opens X)ᵒᵖ) :
    CommRing (X.ringCatSheaf.obj.obj O) :=
  inferInstanceAs (CommRing (X.presheaf.obj O))

section StructureMaps

variable {X Y : Scheme.{0}}

/-- The ordinary structure restriction, supplied by the actual open
immersion adjunction and its canonical structure-module identification. -/
def openStructureMap (f : X ⟶ Y) [IsOpenImmersion f] :
    structureModule Y ⟶ (Scheme.Modules.pushforward f).obj (structureModule X) :=
  (Scheme.Modules.restrictAdjunction f).unit.app (structureModule Y) ≫
    (Scheme.Modules.pushforward f).map (Scheme.Modules.restrictUnitIso f).hom

@[simp] theorem openStructureMap_app (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (a : Γ(Y, U)) :
    (openStructureMap f).app U a = f.app U a := by
  change (f.appIso (f ⁻¹ᵁ U)).hom
      (Y.presheaf.map (homOfLE (f.image_preimage_le U)).op a) = f.app U a
  have h : f.app U = Y.presheaf.map (homOfLE (f.image_preimage_le U)).op ≫
      (f.appIso (f ⁻¹ᵁ U)).hom :=
    (Iso.comp_inv_eq _).mp (f.app_appIso_inv U)
  simpa only [ConcreteCategory.comp_apply] using (ConcreteCategory.congr_hom h a).symm

@[reassoc] theorem openStructureMap_comp {Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    openStructureMap g ≫ (Scheme.Modules.pushforward g).map (openStructureMap f) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app (structureModule X) =
      openStructureMap (f ≫ g) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro a
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    openStructureMap_app]
  erw [openStructureMap_app f]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_app f g U) a).symm

theorem openStructureMap_congr {f g : X ⟶ Y} (h : f = g)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    openStructureMap f ≫ (Scheme.Modules.pushforwardCongr h).hom.app
        (structureModule X) = openStructureMap g := by
  subst g
  apply Scheme.Modules.hom_ext
  intro U
  simp only [Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, eqToHom_refl, op_id]
  apply ConcreteCategory.hom_ext
  intro a
  change X.presheaf.map (𝟙 (op (f ⁻¹ᵁ U))) ((openStructureMap f).app U a) =
    (openStructureMap f).app U a
  erw [X.presheaf.map_id (op (f ⁻¹ᵁ U))]
  rfl

/-- Multiplication by one actual global regular function on every open. -/
def structureScalar (X : Scheme.{0}) (a : Γ(X, ⊤)) :
    structureModule X ⟶ structureModule X where
  val.app O := ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj O)
    { toFun := fun b =>
        (show X.ringCatSheaf.obj.obj O from
          X.presheaf.map (homOfLE (show O.unop ≤ ⊤ from le_top)).op a) *
            (show X.ringCatSheaf.obj.obj O from b)
      map_add' := by intro b c; exact mul_add _ _ _
      map_smul' := by
        intro b c
        change _ * (b * c) = b * (_ * c)
        ring }
  val.naturality {O P} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change (show Γ(X, P.unop) from
        X.presheaf.map (homOfLE (show P.unop ≤ ⊤ from le_top)).op a) *
        (show Γ(X, P.unop) from X.presheaf.map f b) =
      X.presheaf.map f
        ((show Γ(X, O.unop) from
          X.presheaf.map (homOfLE (show O.unop ≤ ⊤ from le_top)).op a) *
            (show Γ(X, O.unop) from b))
    rw [map_mul]
    congr 1
    change X.presheaf.map _ a =
      (X.presheaf.map (homOfLE (show O.unop ≤ ⊤ from le_top)).op ≫
        X.presheaf.map f) a
    rw [← Functor.map_comp]
    exact congrArg (fun h => X.presheaf.map h a) (Subsingleton.elim _ _)

@[simp] theorem structureScalar_app (X : Scheme.{0}) (a : Γ(X, ⊤))
    (O : X.Opens) (b : Γ(X, O)) :
    (structureScalar X a).app O b =
      X.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op a * b := rfl

/-- Pushforward of the structure module of an actual open. -/
def patchStructure (U : Surface.Opens) : Surface.Modules :=
  (Scheme.Modules.pushforward U.ι).obj (structureModule U.toScheme)

/-- The restriction from one actual patch to an actual subpatch. -/
def patchStructureRestriction {U V : Surface.Opens} (h : V ≤ U) :
    patchStructure U ⟶ patchStructure V :=
  (Scheme.Modules.pushforward U.ι).map
      (openStructureMap (Surface.homOfLE h)) ≫
    (Scheme.Modules.pushforwardComp (Surface.homOfLE h) U.ι).hom.app
      (structureModule V.toScheme) ≫
    (Scheme.Modules.pushforwardCongr
      (show Surface.homOfLE h ≫ U.ι = V.ι by simp)).hom.app
        (structureModule V.toScheme)

theorem structureMap_patchRestriction {U V : Surface.Opens} (h : V ≤ U) :
    openStructureMap U.ι ≫ patchStructureRestriction h = openStructureMap V.ι := by
  dsimp only [patchStructureRestriction, patchStructure]
  erw [openStructureMap_comp_assoc (Surface.homOfLE h) U.ι]
  exact openStructureMap_congr (by simp)

end StructureMaps

/-! ## The original ideal sheaves and their literal inclusions -/

def affineIdeal (i : Fin 3) : (Spec (CommRingCat.of (AffineRing i))).Modules :=
  tilde (ModuleCat.of (AffineRing i) (OrbitIdeal i))

def affineInclusion (i : Fin 3) :
    affineIdeal i ⟶ structureModule (Spec (CommRingCat.of (AffineRing i))) :=
  tilde.map (ModuleCat.ofHom (OrbitIdeal i).subtype) ≫
    (tildeSelf (R := CommRingCat.of (AffineRing i))).hom

def chartIdeal (i : Fin 3) : (Patch i).toScheme.Modules :=
  (Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).obj
    (affineIdeal i)

def chartInclusion (i : Fin 3) : chartIdeal i ⟶ structureModule (Patch i).toScheme :=
  (Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
      (affineInclusion i) ≫
    (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom

/-- These are pushforwards of the actual chart ideals, not free modules
chosen to model an unspecified line bundle. -/
def idealPatch (i : Fin 3) : Surface.Modules :=
  (Scheme.Modules.pushforward (Patch i).ι).obj (chartIdeal i)

def idealPatchInclusion (i : Fin 3) : idealPatch i ⟶ patchStructure (Patch i) :=
  (Scheme.Modules.pushforward (Patch i).ι).map (chartInclusion i)

abbrev PairPatch (i j : Fin 3) : Surface.Opens := Patch i ⊓ Patch j

def pairTwist (i j : Fin 3) :
    patchStructure (PairPatch i j) ⟶ patchStructure (PairPatch i j) :=
  (Scheme.Modules.pushforward (PairPatch i j).ι).map
    (structureScalar (PairPatch i j).toScheme
      ((PairPatch i j).topIso.inv
        ((transitionUnit i j (PairPatch i j) inf_le_left inf_le_right :
          Γ(Surface, PairPatch i j)) ^ 4)))

def leftIdealToPair (i j : Fin 3) :
    idealPatch i ⟶ patchStructure (PairPatch i j) :=
  idealPatchInclusion i ≫ patchStructureRestriction inf_le_left

def rightIdealToPair (i j : Fin 3) :
    idealPatch j ⟶ patchStructure (PairPatch i j) :=
  idealPatchInclusion j ≫ patchStructureRestriction inf_le_right

def idealProduct : Surface.Modules := ∏ᶜ idealPatch

def overlapProduct : Surface.Modules :=
  ∏ᶜ (fun p : Fin 3 × Fin 3 => patchStructure (PairPatch p.1 p.2))

/-- The source descent condition is fixed independently of the chosen
curve parameter: x_i = u_ij^4*x_j in the actual overlap structure sheaf. -/
def twistedDifference : idealProduct ⟶ overlapProduct :=
  Pi.lift fun p : Fin 3 × Fin 3 =>
    Pi.π idealPatch p.1 ≫ leftIdealToPair p.1 p.2 -
      Pi.π idealPatch p.2 ≫ rightIdealToPair p.1 p.2 ≫ pairTwist p.1 p.2

/-- A genuine global sheaf defined by the original ideals and the
prescribed negative fourth-power transition. No section vector occurs. -/
def twistedIdeal : Surface.Modules := kernel twistedDifference

def chartProjection (i : Fin 3) : twistedIdeal ⟶ idealPatch i :=
  kernel.ι twistedDifference ≫ Pi.π idealPatch i

/-- The actual global source has its required literal overlap relation. -/
theorem chartProjection_compatibility (i j : Fin 3) :
    chartProjection i ≫ leftIdealToPair i j =
      chartProjection j ≫ rightIdealToPair i j ≫ pairTwist i j := by
  have component : twistedDifference ≫
      Pi.π (fun p : Fin 3 × Fin 3 => patchStructure (PairPatch p.1 p.2)) (i,j) =
      Pi.π idealPatch i ≫ leftIdealToPair i j -
      Pi.π idealPatch j ≫ rightIdealToPair i j ≫ pairTwist i j := Pi.lift_comp_π _ _
  apply sub_eq_zero.mp
  dsimp only [chartProjection]
  rw [Category.assoc, Category.assoc, ← Preadditive.comp_sub, ← component,
    ← Category.assoc,kernel.condition,Limits.zero_comp]

/-! ## Evaluation by the unchanged original vector -/

def affineEvaluation (t : Fin 3 → ℂ) (i : Fin 3) :
    affineIdeal i ⟶ structureModule (Spec (CommRingCat.of (AffineRing i))) :=
  tilde.map (ModuleCat.ofHom
      (sectionFunctional (chartFactorData i) (fun b => algebraMap ℂ (AffineRing i) (t b)))) ≫
    (tildeSelf (R := CommRingCat.of (AffineRing i))).hom

def chartEvaluation (t : Fin 3 → ℂ) (i : Fin 3) :
    chartIdeal i ⟶ structureModule (Patch i).toScheme :=
  (Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
      (affineEvaluation t i) ≫
    (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom

def patchEvaluation (t : Fin 3 → ℂ) (i : Fin 3) :
    idealPatch i ⟶ patchStructure (Patch i) :=
  (Scheme.Modules.pushforward (Patch i).ι).map (chartEvaluation t i)

/-- Each component of evaluation starts on the fixed twisted source and
uses exactly the original affine functional transported by its chart. -/
def localEvaluation (t : Fin 3 → ℂ) (i : Fin 3) :
    twistedIdeal ⟶ patchStructure (Patch i) :=
  chartProjection i ≫ patchEvaluation t i

end CycleQ2SeedSectionSheaf

end

/-!
## Reading the twisted source in actual projective section rings

The maps here identify the sections of each pushed-forward structure
module with the original structure-sheaf sections on every subopen of
that patch.  The comparison uses the inverse of the actual open-immersion
section map, and is natural under all original restrictions.

This component does not replace any of the original ideal sheaves by a
free module.  It reads the already constructed global kernel source in
the ordinary projective section rings where its transition equations and
the section-functional balance are expressed.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafSections

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf

local instance patchSectionsCommRing (U V : Surface.Opens) :
    CommRing Γ(patchStructure U, V) :=
  inferInstanceAs (CommRing Γ(U.toScheme, U.ι ⁻¹ᵁ V))

private theorem patch_app_isIso (U V : Surface.Opens) (hV : V ≤ U) :
    IsIso (U.ι.app V) :=
  Scheme.Hom.isIso_app U.ι V (by simpa only [Scheme.Opens.opensRange_ι] using hV)

/-- The inverse of the original restriction to the open subscheme. -/
def patchSectionsEquiv (U V : Surface.Opens) (hV : V ≤ U) :
    Γ(patchStructure U, V) ≃+* Γ(Surface, V) :=
  letI := patch_app_isIso U V hV
  (asIso (U.ι.app V)).commRingCatIsoToRingEquiv.symm

@[simp] theorem patchSectionsEquiv_symm_apply (U V : Surface.Opens) (hV : V ≤ U)
    (a : Γ(Surface, V)) :
    (patchSectionsEquiv U V hV).symm a = U.ι.app V a := rfl

theorem patchSectionsEquiv_smul (U V : Surface.Opens) (hV : V ≤ U)
    (a : Γ(Surface, V)) (s : Γ(patchStructure U, V)) :
    patchSectionsEquiv U V hV (a • s) = a * patchSectionsEquiv U V hV s := by
  change patchSectionsEquiv U V hV
    ((show Γ(patchStructure U, V) from U.ι.app V a) * s) = _
  rw [map_mul]
  change patchSectionsEquiv U V hV ((patchSectionsEquiv U V hV).symm a) * _ = _
  rw [RingEquiv.apply_symm_apply]

/-- The actual normalization commutes with every smaller-open restriction. -/
theorem patchSectionsEquiv_restrict (U : Surface.Opens) {V W : Surface.Opens}
    (hWV : W ≤ V) (hV : V ≤ U) (s : Γ(patchStructure U, V)) :
    patchSectionsEquiv U W (hWV.trans hV)
        ((patchStructure U).presheaf.map (homOfLE hWV).op s) =
      Surface.presheaf.map (homOfLE hWV).op (patchSectionsEquiv U V hV s) := by
  apply (patchSectionsEquiv U W (hWV.trans hV)).symm.injective
  rw [RingEquiv.symm_apply_apply, patchSectionsEquiv_symm_apply]
  have h := ConcreteCategory.congr_hom
    (U.ι.naturality (homOfLE hWV).op) (patchSectionsEquiv U V hV s)
  change U.ι.app W
      (Surface.presheaf.map (homOfLE hWV).op (patchSectionsEquiv U V hV s)) =
    (patchStructure U).presheaf.map (homOfLE hWV).op
      ((patchSectionsEquiv U V hV).symm (patchSectionsEquiv U V hV s)) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

/-- Passing to a smaller patch does not change a section in the ambient
projective section ring. -/
theorem patchSectionsEquiv_patchRestriction {U V W : Surface.Opens}
    (hVU : V ≤ U) (hWV : W ≤ V) (s : Γ(patchStructure U, W)) :
    patchSectionsEquiv V W hWV ((patchStructureRestriction hVU).app W s) =
      patchSectionsEquiv U W (hWV.trans hVU) s := by
  obtain ⟨a, ha⟩ := (patchSectionsEquiv U W (hWV.trans hVU)).symm.surjective s
  subst s
  have h := congrArg
    (fun f : structureModule Surface ⟶ patchStructure V => f.app W a)
      (structureMap_patchRestriction hVU)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  have h' :=
    (congrArg (fun z : Γ(patchStructure U, W) => (patchStructureRestriction hVU).app W z)
      (openStructureMap_app U.ι W a)).symm.trans
        (h.trans (openStructureMap_app V.ι W a))
  rw [patchSectionsEquiv_symm_apply U W (hWV.trans hVU), h']
  change patchSectionsEquiv V W hWV ((patchSectionsEquiv V W hWV).symm a) =
    patchSectionsEquiv U W (hWV.trans hVU)
      ((patchSectionsEquiv U W (hWV.trans hVU)).symm a)
  exact (RingEquiv.apply_symm_apply (patchSectionsEquiv V W hWV) a).trans
    (RingEquiv.apply_symm_apply (patchSectionsEquiv U W (hWV.trans hVU)) a).symm

section Morphism

variable {M : Surface.Modules} {U : Surface.Opens}

/-- Read a genuine morphism into a patch structure module as a natural
linear map into the original structure sheaf on each subopen. -/
def patchMap (f : M ⟶ patchStructure U) (V : Surface.Opens) (hV : V ≤ U) :
    Γ(M, V) →ₗ[Γ(Surface, V)] Γ(Surface, V) where
  toFun s := patchSectionsEquiv U V hV (f.app V s)
  map_add' s t := by rw [map_add, map_add]
  map_smul' a s := by
    rw [Scheme.Modules.Hom.app_smul, patchSectionsEquiv_smul] <;> rfl

theorem patchMap_restrict (f : M ⟶ patchStructure U) {V W : Surface.Opens}
    (hWV : W ≤ V) (hV : V ≤ U) (s : Γ(M, V)) :
    Surface.presheaf.map (homOfLE hWV).op (patchMap f V hV s) =
      patchMap f W (hWV.trans hV) (M.presheaf.map (homOfLE hWV).op s) := by
  change Surface.presheaf.map (homOfLE hWV).op
      (patchSectionsEquiv U V hV (f.app V s)) = _
  rw [← patchSectionsEquiv_restrict]
  have h := ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE hWV).op) s
  exact congrArg (patchSectionsEquiv U W (hWV.trans hV)) h.symm

end Morphism

/-- The original ideal coordinate of a section of the fixed global source. -/
def sourceCoordinate (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i) :
    Γ(twistedIdeal, V) →ₗ[Γ(Surface, V)] Γ(Surface, V) :=
  patchMap (chartProjection i ≫ idealPatchInclusion i) V hi

/-- The original evaluation functional on that same source coordinate. -/
def evaluatedCoordinate (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    Γ(twistedIdeal, V) →ₗ[Γ(Surface, V)] Γ(Surface, V) :=
  patchMap (localEvaluation t i) V hi

theorem sourceCoordinate_restrict (i : Fin 3) {V W : Surface.Opens}
    (hWV : W ≤ V) (hi : V ≤ Patch i) (s : Γ(twistedIdeal, V)) :
    Surface.presheaf.map (homOfLE hWV).op (sourceCoordinate i V hi s) =
      sourceCoordinate i W (hWV.trans hi)
        (twistedIdeal.presheaf.map (homOfLE hWV).op s) :=
  patchMap_restrict _ hWV hi s

theorem evaluatedCoordinate_restrict (t : Fin 3 → ℂ) (i : Fin 3)
    {V W : Surface.Opens} (hWV : W ≤ V) (hi : V ≤ Patch i)
    (s : Γ(twistedIdeal, V)) :
    Surface.presheaf.map (homOfLE hWV).op (evaluatedCoordinate t i V hi s) =
      evaluatedCoordinate t i W (hWV.trans hi)
        (twistedIdeal.presheaf.map (homOfLE hWV).op s) :=
  patchMap_restrict _ hWV hi s

end CycleQ2SeedSectionSheafSections

end

/-!
## The prescribed ideal twist in the actual projective section rings

The kernel source has its transition relation as an equality of genuine
sheaf morphisms.  This file reads that equality in the original structure
sheaf on every common subopen.  Multiplication is transported through the
actual open-immersion section map and its top-section isomorphism; it is
not replaced by an unrelated scalar action on a chart model.

The resulting source-coordinate equation is independent of the curve
parameter and retains the negative fourth-power transition of I_E(-4).
-/

noncomputable section

namespace CycleQ2SeedSectionSheafTwist

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf
  CycleQ2SeedSectionSheafSections

attribute [local instance] CycleQ2SeedSectionSheafSections.patchSectionsCommRing

section OpenSections

variable {X : Scheme.{0}}

/-- The actual top-section identification commutes with restriction to
any subopen, followed by the original open immersion. -/
theorem topIso_restrict (U V : X.Opens) (hV : V ≤ U) :
    U.topIso.hom ≫ X.presheaf.map (homOfLE hV).op ≫ U.ι.app V =
      U.toScheme.presheaf.map
        (homOfLE (show U.ι ⁻¹ᵁ V ≤ ⊤ from le_top)).op := by
  simp only [Scheme.Opens.topIso_hom, Scheme.Opens.ι_app,
    Scheme.Opens.toScheme_presheaf_map, ← X.presheaf.map_comp]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

theorem topIso_inv_restrict (U V : X.Opens) (hV : V ≤ U)
    (a : Γ(X, U)) :
    U.toScheme.presheaf.map
        (homOfLE (show U.ι ⁻¹ᵁ V ≤ ⊤ from le_top)).op (U.topIso.inv a) =
      U.ι.app V (X.presheaf.map (homOfLE hV).op a) := by
  have h := ConcreteCategory.congr_hom (topIso_restrict U V hV) (U.topIso.inv a)
  change U.ι.app V
      (X.presheaf.map (homOfLE hV).op (U.topIso.hom (U.topIso.inv a))) =
    U.toScheme.presheaf.map
      (homOfLE (show U.ι ⁻¹ᵁ V ≤ ⊤ from le_top)).op (U.topIso.inv a) at h
  have hc : U.topIso.hom (U.topIso.inv a) = a :=
    ConcreteCategory.congr_hom U.topIso.inv_hom_id a
  rw [hc] at h
  exact h.symm

end OpenSections

/-- The actual pushed-forward multiplication by a section on a patch. -/
def patchScalar (U : Surface.Opens) (a : Γ(Surface, U)) :
    patchStructure U ⟶ patchStructure U :=
  (Scheme.Modules.pushforward U.ι).map
    (structureScalar U.toScheme (U.topIso.inv a))

/-- In the original projective section ring this is multiplication by
the restriction of the same original section. -/
theorem patchSectionsEquiv_scalar (U V : Surface.Opens) (hV : V ≤ U)
    (a : Γ(Surface, U)) (y : Γ(patchStructure U, V)) :
    patchSectionsEquiv U V hV ((patchScalar U a).app V y) =
      Surface.presheaf.map (homOfLE hV).op a * patchSectionsEquiv U V hV y := by
  rw [patchScalar, Scheme.Modules.pushforward_map_app]
  erw [structureScalar_app U.toScheme (U.topIso.inv a) (U.ι ⁻¹ᵁ V)
    (show Γ(U.toScheme, U.ι ⁻¹ᵁ V) from y)]
  rw [topIso_inv_restrict U V hV a, map_mul]
  change patchSectionsEquiv U V hV
      ((patchSectionsEquiv U V hV).symm
        (Surface.presheaf.map (homOfLE hV).op a)) * _ = _
  rw [RingEquiv.apply_symm_apply]

/-- The pair-overlap twist uses the fourth power of the actual coordinate
ratio after restriction to any common subopen. -/
theorem pairTwist_coordinate (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j)
    (y : Γ(patchStructure (PairPatch i j), V)) :
    patchSectionsEquiv (PairPatch i j) V (le_inf hi hj)
        ((pairTwist i j).app V y) =
      (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 4 *
        patchSectionsEquiv (PairPatch i j) V (le_inf hi hj) y := by
  change patchSectionsEquiv (PairPatch i j) V (le_inf hi hj)
      ((patchScalar (PairPatch i j)
        ((transitionUnit i j (PairPatch i j) inf_le_left inf_le_right :
          Γ(Surface, PairPatch i j)) ^ 4)).app V y) = _
  rw [patchSectionsEquiv_scalar, map_pow]
  have hu := congrArg (fun u : Γ(Surface, V)ˣ => (u : Γ(Surface, V)))
    (transitionUnit_restrict i j (PairPatch i j) V
      (le_inf hi hj) inf_le_left inf_le_right)
  change Surface.presheaf.map (homOfLE (le_inf hi hj)).op
      (transitionUnit i j (PairPatch i j) inf_le_left inf_le_right :
        Γ(Surface, PairPatch i j)) =
    (transitionUnit i j V hi hj : Γ(Surface, V)) at hu
  rw [hu]

/-- Every section of the independently constructed global source has the
original negative-fourth-power coordinate transition. -/
theorem sourceCoordinate_transition (i j : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (hj : V ≤ Patch j) (s : Γ(twistedIdeal, V)) :
    sourceCoordinate i V hi s =
      (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 4 *
        sourceCoordinate j V hj s := by
  have h := congrArg
    (fun f : twistedIdeal ⟶ patchStructure (PairPatch i j) => f.app V s)
    (chartProjection_compatibility i j)
  have hc := congrArg (patchSectionsEquiv (PairPatch i j) V (le_inf hi hj)) h
  change patchSectionsEquiv (PairPatch i j) V (le_inf hi hj)
      ((patchStructureRestriction (show PairPatch i j ≤ Patch i from inf_le_left)).app V
        ((idealPatchInclusion i).app V ((chartProjection i).app V s))) =
    patchSectionsEquiv (PairPatch i j) V (le_inf hi hj)
      ((pairTwist i j).app V
        ((patchStructureRestriction (show PairPatch i j ≤ Patch j from inf_le_right)).app V
          ((idealPatchInclusion j).app V ((chartProjection j).app V s)))) at hc
  rw [patchSectionsEquiv_patchRestriction, pairTwist_coordinate,
    patchSectionsEquiv_patchRestriction] at hc
  exact hc

end CycleQ2SeedSectionSheafTwist

end

/-!
## The original linkage balance after actual chart transport

The associated-sheaf multiplication maps are identified with multiplication
in the actual structure sheaf.  The square is transported through the
original affine chart isomorphism, retaining its actual coefficient map.
This gives the linkage balance for the evaluation morphisms of the fixed
global twisted source, before using it to glue their outputs.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafEvaluation

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2GeometricAffineChartSections
  CycleQ2SeedSectionSheaf CycleQ2SeedSectionSheafSections CycleQ2SeedSectionBalance

attribute [local instance] CycleQ2SeedSectionSheafSections.patchSectionsCommRing
  CycleQ2SeedSectionSheaf.ringCatSectionsCommRing

section ScalarTransport

variable {R : Type} [CommRing R]

theorem iso_app_hom_inv {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) (s : Γ(M, U)) : e.inv.app U (e.hom.app U s) = s :=
  congrArg (fun f : M ⟶ M => f.app U s) e.hom_inv_id

theorem iso_app_inv_hom {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) (s : Γ(N, U)) : e.hom.app U (e.inv.app U s) = s :=
  congrArg (fun f : N ⟶ N => f.app U s) e.inv_hom_id

theorem iso_app_injective {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) : Function.Injective (e.hom.app U) := by
  intro s t hst
  have h := congrArg (e.inv.app U) hst
  simpa only [iso_app_hom_inv] using h

/-- Associated-sheaf multiplication has the actual affine coefficient
given by ΓSpecIso, including on nonprincipal opens. -/
theorem tilde_scalarMap_structure (a : R) :
    tilde.map (R := CommRingCat.of (R))
      (M := ModuleCat.of (R) (R)) (N := ModuleCat.of (R) (R)) (scalarMap a) =
      structureScalar (Spec (CommRingCat.of R))
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  rw [tilde_scalarMap_app]
  erw [structureScalar_app (Spec (CommRingCat.of R))
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) U
      (show Γ(Spec (CommRingCat.of R), U) from s)]
  erw [Scheme.Modules.smul_Spec_def]
  rfl

/-- The actual open-immersion structure-module isomorphism intertwines
multiplication with the ordinary pullback of the global coefficient. -/
theorem restrict_structureScalar {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsOpenImmersion f] (a : Γ(Y, ⊤)) :
    (Scheme.Modules.restrictFunctor f).map (structureScalar Y a) ≫
        (Scheme.Modules.restrictUnitIso f).hom =
      (Scheme.Modules.restrictUnitIso f).hom ≫ structureScalar X (f.appTop a) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  change (f.appIso U).hom
      (Y.presheaf.map (homOfLE (show f ''ᵁ U ≤ ⊤ from le_top)).op a *
        (show Γ(Y, f ''ᵁ U) from s)) =
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (f.appTop a) *
      (f.appIso U).hom (show Γ(Y, f ''ᵁ U) from s)
  rw [map_mul]
  congr 1
  have h : Y.presheaf.map (homOfLE (show f ''ᵁ U ≤ ⊤ from le_top)).op ≫
      (f.appIso U).hom =
    f.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE] <;> rfl
  exact ConcreteCategory.congr_hom h a

end ScalarTransport

def chartCoefficient (i : Fin 3) (a : AffineRing i) : Γ((Patch i).toScheme, ⊤) :=
  (coordinateAffineChart 57 1 i.succ).hom.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing i))).inv a)

/-- The native chart coefficient is the original chartSectionMap under
the canonical global-section isomorphism of the open subscheme. -/
theorem chartCoefficient_top (i : Fin 3) (a : AffineRing i) :
    (Patch i).topIso.inv (chartSectionMap i (Patch i) le_rfl a) = chartCoefficient i a := by
  have h := ConcreteCategory.congr_hom
    (chartSection_top (coordinateAffineChart 57 1 i.succ)) a
  change chartSectionMap i (Patch i) le_rfl a =
    (Patch i).topIso.hom (chartCoefficient i a) at h
  rw [h]
  exact Iso.hom_inv_id_apply (Patch i).topIso _

theorem chartSectionMap_restrict (i : Fin 3) (V W : Surface.Opens)
    (hWV : W ≤ V) (hi : V ≤ Patch i) (a : AffineRing i) :
    Surface.presheaf.map (homOfLE hWV).op (chartSectionMap i V hi a) =
      chartSectionMap i W (hWV.trans hi) a := by
  exact chartSection_naturality (coordinateAffineChart 57 1 i.succ)
    (V := Over.mk (homOfLE (hWV.trans hi))) (W := Over.mk (homOfLE hi))
    (Over.homMk (show W ⟶ V from homOfLE hWV)) a

def chartScalar (i : Fin 3) (a : AffineRing i) :
    structureModule (Patch i).toScheme ⟶ structureModule (Patch i).toScheme :=
  structureScalar (Patch i).toScheme (chartCoefficient i a)

theorem chartScalar_square (i : Fin 3) (a : AffineRing i) :
    (Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
        (tilde.map (R := CommRingCat.of (AffineRing i))
      (M := ModuleCat.of (AffineRing i) (AffineRing i)) (N := ModuleCat.of (AffineRing i) (AffineRing i)) (scalarMap a)) ≫
        (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom =
      (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom ≫
        chartScalar i a := by
  rw [tilde_scalarMap_structure]
  exact restrict_structureScalar (coordinateAffineChart 57 1 i.succ).hom _

def patchScalar (i : Fin 3) (a : AffineRing i) :
    patchStructure (Patch i) ⟶ patchStructure (Patch i) :=
  (Scheme.Modules.pushforward (Patch i).ι).map (chartScalar i a)

private theorem transportScalarBalance {C D : Type*} [Category C] [Category D]
    (T : C ⥤ D) {I R : C} {O : D}
    (φ j : I ⟶ R) (L Q : R ⟶ R) (u : T.obj R ⟶ O) (l q : O ⟶ O)
    (hb : φ ≫ L = j ≫ Q)
    (hL : T.map L ≫ u = u ≫ l) (hQ : T.map Q ≫ u = u ≫ q) :
    (T.map φ ≫ u) ≫ l = (T.map j ≫ u) ≫ q := by
  have h := (T.map_comp φ L).symm.trans
    ((congrArg T.map hb).trans (T.map_comp j Q))
  calc
    _ = T.map φ ≫ (u ≫ l) := Category.assoc _ _ _
    _ = T.map φ ≫ (T.map L ≫ u) := congrArg (fun k => T.map φ ≫ k) hL.symm
    _ = (T.map φ ≫ T.map L) ≫ u := (Category.assoc _ _ _).symm
    _ = (T.map j ≫ T.map Q) ≫ u := congrArg (fun k => k ≫ u) h
    _ = T.map j ≫ (T.map Q ≫ u) := Category.assoc _ _ _
    _ = T.map j ≫ (u ≫ q) := congrArg (fun k => T.map j ≫ k) hQ
    _ = _ := (Category.assoc _ _ _).symm

private def affineScalar {R : Type} [CommRing R] (a : R) :
    structureModule (Spec (CommRingCat.of R)) ⟶ structureModule (Spec (CommRingCat.of R)) :=
  structureScalar _ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)

private theorem balanceOnSpec {R : Type} [CommRing R] (F : CycleQ2SegreFactorSequence.FactorData R) (v : Fin 3 → R) :
    (tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R)
      (functionalMap F v) ≫ (tildeSelf (R := CommRingCat.of R)).hom) ≫ affineScalar F.linkage =
    (tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R)
      (idealInclusion F) ≫ (tildeSelf (R := CommRingCat.of R)).hom) ≫ affineScalar (∑ b, v b * F.right b) := by
  simp only [tildeSelf, Iso.refl_hom, Category.comp_id]
  let S := structureModule (Spec (CommRingCat.of R))
  let post (k : tilde (R := CommRingCat.of R) (ModuleCat.of R F.leftIdeal) ⟶ S) (L : S ⟶ S) := k ≫ L
  exact (congrArg (post (tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal)
    (N := ModuleCat.of R R) (functionalMap F v))) (tilde_scalarMap_structure F.linkage).symm).trans
    ((tilde_balance F v).trans
      (congrArg (post (tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal)
        (N := ModuleCat.of R R) (idealInclusion F))) (tilde_scalarMap_structure _)))

private theorem affineEvaluation_balance (t : Fin 3 → ℂ) (i : Fin 3) :
    affineEvaluation t i ≫ affineScalar (chartFactorData i).linkage =
    affineInclusion i ≫ affineScalar (∑ b, algebraMap ℂ (AffineRing i) (t b) * (chartFactorData i).right b) := by
  unfold affineEvaluation affineInclusion
  exact balanceOnSpec (chartFactorData i) (fun b => algebraMap ℂ (AffineRing i) (t b))

private theorem balanceAfterRestriction {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    {I : Y.Modules} (φ j : I ⟶ structureModule Y) (a b : Γ(Y,⊤))
    (h : φ ≫ structureScalar Y a = j ≫ structureScalar Y b) :
    ((Scheme.Modules.restrictFunctor f).map φ ≫ (Scheme.Modules.restrictUnitIso f).hom) ≫
      structureScalar X (f.appTop a) =
    ((Scheme.Modules.restrictFunctor f).map j ≫ (Scheme.Modules.restrictUnitIso f).hom) ≫
      structureScalar X (f.appTop b) :=
  transportScalarBalance (Scheme.Modules.restrictFunctor f) (I := I) (R := structureModule Y)
    (O := structureModule X) φ j (structureScalar Y a) (structureScalar Y b)
    (Scheme.Modules.restrictUnitIso f).hom _ _ h (restrict_structureScalar f a) (restrict_structureScalar f b)

private theorem balanceInChart (i : Fin 3)
    (φ j : affineIdeal i ⟶ structureModule (Spec (CommRingCat.of (AffineRing i))))
    (a b : AffineRing i) (h : φ ≫ affineScalar a = j ≫ affineScalar b) :
    ((Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map φ ≫
      (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom) ≫ chartScalar i a =
    ((Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map j ≫
      (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom) ≫ chartScalar i b :=
  balanceAfterRestriction (coordinateAffineChart 57 1 i.succ).hom (I := affineIdeal i) φ j
    ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing i))).inv a)
    ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing i))).inv b) h

/-- Chart evaluation and inclusion satisfy the linkage balance after restriction of scalars. -/
theorem chartEvaluation_balance (t : Fin 3 → ℂ) (i : Fin 3) :
    let T := Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom
    let u := (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom
    (T.map (affineEvaluation t i) ≫ u) ≫ chartScalar i (chartFactorData i).linkage =
      (T.map (affineInclusion i) ≫ u) ≫ chartScalar i
        (∑ b, algebraMap ℂ (AffineRing i) (t b) * (chartFactorData i).right b) :=
  balanceInChart i (affineEvaluation t i) (affineInclusion i) (chartFactorData i).linkage
    (∑ b, algebraMap ℂ (AffineRing i) (t b) * (chartFactorData i).right b) (affineEvaluation_balance t i)

private theorem mapBalance {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {I R : C} {m n : I ⟶ R} {l q : R ⟶ R} (h : m ≫ l = n ≫ q) :
    P.map m ≫ P.map l = P.map n ≫ P.map q :=
  (P.map_comp m l).symm.trans ((congrArg P.map h).trans (P.map_comp n q))

/-- Pushforward of the same balance along the open immersion into the marked surface. -/
theorem patchEvaluation_balance (t : Fin 3 → ℂ) (i : Fin 3) :
    let T := Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom
    let u := (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom).hom
    let P := Scheme.Modules.pushforward (Patch i).ι
    P.map (T.map (affineEvaluation t i) ≫ u) ≫ P.map (chartScalar i (chartFactorData i).linkage) =
      P.map (T.map (affineInclusion i) ≫ u) ≫ P.map (chartScalar i
        (∑ b, algebraMap ℂ (AffineRing i) (t b) * (chartFactorData i).right b)) :=
  mapBalance (Scheme.Modules.pushforward (Patch i).ι) (chartEvaluation_balance t i)

/-- Regularity of the actual linkage multiplication survives transport
to every open of the original projective coordinate chart. -/
theorem chartScalar_linkage_app_injective (i : Fin 3) (U : (Patch i).toScheme.Opens) :
    Function.Injective ((chartScalar i (chartFactorData i).linkage).app U) := by
  let e := (Scheme.Modules.restrictUnitIso (coordinateAffineChart 57 1 i.succ).hom)
  intro s t hst
  apply iso_app_injective e.symm U
  have hs := congrArg (fun k => k.app U (e.inv.app U s))
    (chartScalar_square i (chartFactorData i).linkage)
  have ht := congrArg (fun k => k.app U (e.inv.app U t))
    (chartScalar_square i (chartFactorData i).linkage)
  change e.hom.app U
      (((Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
        (tilde.map (R := CommRingCat.of (AffineRing i))
      (M := ModuleCat.of (AffineRing i) (AffineRing i)) (N := ModuleCat.of (AffineRing i) (AffineRing i)) (scalarMap (chartFactorData i).linkage))).app U (e.inv.app U s)) =
    (chartScalar i (chartFactorData i).linkage).app U (e.hom.app U (e.inv.app U s)) at hs
  change e.hom.app U
      (((Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
        (tilde.map (R := CommRingCat.of (AffineRing i))
      (M := ModuleCat.of (AffineRing i) (AffineRing i)) (N := ModuleCat.of (AffineRing i) (AffineRing i)) (scalarMap (chartFactorData i).linkage))).app U (e.inv.app U t)) =
    (chartScalar i (chartFactorData i).linkage).app U (e.hom.app U (e.inv.app U t)) at ht
  rw [iso_app_inv_hom] at hs ht
  have hc :
      ((Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
          (tilde.map (R := CommRingCat.of (AffineRing i))
      (M := ModuleCat.of (AffineRing i) (AffineRing i)) (N := ModuleCat.of (AffineRing i) (AffineRing i)) (scalarMap (chartFactorData i).linkage))).app U (e.inv.app U s) =
      ((Scheme.Modules.restrictFunctor (coordinateAffineChart 57 1 i.succ).hom).map
          (tilde.map (R := CommRingCat.of (AffineRing i))
      (M := ModuleCat.of (AffineRing i) (AffineRing i)) (N := ModuleCat.of (AffineRing i) (AffineRing i)) (scalarMap (chartFactorData i).linkage))).app U (e.inv.app U t) := by
    apply iso_app_injective e U
    exact hs.trans (hst.trans ht.symm)
  exact tilde_linkage_app_injective (chartFactorData i)
    ((coordinateAffineChart 57 1 i.succ).hom ''ᵁ U) hc

theorem patchScalar_linkage_app_injective (i : Fin 3) (V : Surface.Opens) :
    Function.Injective ((patchScalar i (chartFactorData i).linkage).app V) :=
  chartScalar_linkage_app_injective i ((Patch i).ι ⁻¹ᵁ V)

/-- The chart scalar is normalized by the same original coefficient
map used by the original linkage and matrix equations. -/
theorem patchScalar_eq (i : Fin 3) (a : AffineRing i) :
    patchScalar i a = CycleQ2SeedSectionSheafTwist.patchScalar (Patch i)
      (chartSectionMap i (Patch i) le_rfl a) := by
  unfold patchScalar chartScalar CycleQ2SeedSectionSheafTwist.patchScalar
  rw [chartCoefficient_top]

theorem patchScalar_coordinate (i : Fin 3) (V : Surface.Opens) (hi : V ≤ Patch i)
    (a : AffineRing i) (y : Γ(patchStructure (Patch i), V)) :
    patchSectionsEquiv (Patch i) V hi ((patchScalar i a).app V y) =
      chartSectionMap i V hi a * patchSectionsEquiv (Patch i) V hi y := by
  rw [patchScalar_eq, CycleQ2SeedSectionSheafTwist.patchSectionsEquiv_scalar,
    chartSectionMap_restrict]

/-- The original linkage element is regular in the actual section ring
of every projective subopen of its chart. No localization hypothesis on
the subopen is supplied by a caller. -/
theorem sectionLinkage_isSMulRegular (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : IsSMulRegular Γ(Surface, V) (sectionLinkage i V hi) := by
  intro a b hab
  let e := patchSectionsEquiv (Patch i) V hi
  have h : (patchScalar i (chartFactorData i).linkage).app V (e.symm a) =
      (patchScalar i (chartFactorData i).linkage).app V (e.symm b) := by
    apply e.injective
    rw [patchScalar_coordinate, patchScalar_coordinate]
    simpa only [e, RingEquiv.apply_symm_apply, sectionLinkage, smul_eq_mul] using hab
  exact e.symm.injective (patchScalar_linkage_app_injective i V h)

/-- Balance for the actual global source section in the actual original
projective section ring, retaining the same original t. -/
theorem evaluatedCoordinate_balance (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (s : Γ(twistedIdeal, V)) :
    sectionLinkage i V hi * evaluatedCoordinate t i V hi s =
      sourceCoordinate i V hi s * sectionRightCombination t i V hi := by
  have h := congrArg
    (fun f : idealPatch i ⟶ patchStructure (Patch i) =>
      f.app V ((chartProjection i).app V s)) (patchEvaluation_balance t i)
  have h' := congrArg (patchSectionsEquiv (Patch i) V hi) h
  change patchSectionsEquiv (Patch i) V hi
      ((patchScalar i (chartFactorData i).linkage).app V
        ((patchEvaluation t i).app V ((chartProjection i).app V s))) =
    patchSectionsEquiv (Patch i) V hi
      ((patchScalar i (∑ b, algebraMap ℂ (AffineRing i) (t b) *
        (chartFactorData i).right b)).app V
        ((idealPatchInclusion i).app V ((chartProjection i).app V s))) at h'
  rw [patchScalar_coordinate, patchScalar_coordinate] at h'
  exact h'.trans (mul_comm _ _)

/-- The outputs of the original local functionals agree on every common
subopen. The proof cancels the actual regular linkage section after using
the prescribed source twist and the degree-eight right-generator change. -/
theorem evaluatedCoordinate_compatible (t : Fin 3 → ℂ) (i j : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (hj : V ≤ Patch j)
    (s : Γ(twistedIdeal, V)) :
    evaluatedCoordinate t i V hi s = evaluatedCoordinate t j V hj s := by
  apply sectionLinkage_isSMulRegular j V hj
  change sectionLinkage j V hj * evaluatedCoordinate t i V hi s =
    sectionLinkage j V hj * evaluatedCoordinate t j V hj s
  calc
    _ = (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 4 *
        (sectionLinkage i V hi * evaluatedCoordinate t i V hi s) := by
      rw [sectionLinkage_change i j V hi hj]
      ring
    _ = (transitionUnit i j V hi hj : Γ(Surface, V)) ^ 4 *
        (sourceCoordinate i V hi s * sectionRightCombination t i V hi) := by
      rw [evaluatedCoordinate_balance]
    _ = sourceCoordinate j V hj s *
        ((transitionUnit i j V hi hj : Γ(Surface, V)) ^ 8 *
          sectionRightCombination t i V hi) := by
      rw [CycleQ2SeedSectionSheafTwist.sourceCoordinate_transition i j V hi hj s]
      ring
    _ = sourceCoordinate j V hj s * sectionRightCombination t j V hj := by
      rw [sectionRightCombination_change t i j V hi hj]
    _ = _ := (evaluatedCoordinate_balance t j V hj s).symm

end CycleQ2SeedSectionSheafEvaluation

end
