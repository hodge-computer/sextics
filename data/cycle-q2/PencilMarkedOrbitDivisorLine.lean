import Proposal.PencilMarkedOrbitDivisorSequence
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! Identification of the regular term in the marked pole sequence with the
positive hyperplane line, by its actual projective-coordinate frames. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitDivisorLine
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSequence CycleQ2PencilMarkedSurfaceTwistDescent
  CycleQ2PencilMarkedSurfaceLine CycleQ2ProjectiveCoordinateCohomology
  CycleQ2HodgeAtlasLine CycleQ2GeometricSheafLocalIso

theorem coordinate_patch (i : Fin 3) : U i = Patch i :=
  (coordinateIntersection_singleton 57 1 i).trans (CycleQ2SurfaceSectionCoefficients.coordinateOpen_eq 57 1 i)

theorem covers (x : Surface) : ∃ i, x ∈ Patch i := by
  have h : x ∈ ⨆ i, coordinateOpen 57 1 i := by
    rw [coordinate_cover 57 1 one_ne_zero]
    trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
  exact ⟨i, (show coordinateOpen 57 1 i ≤ Patch i from (CycleQ2SurfaceSectionCoefficients.coordinateOpen_eq 57 1 i).le) hi⟩

variable (G : ChartGroups) (F : AddSheaf Surface)
structure Model where
  coord : ∀ A : Chart, F.obj.obj (op A.V) ≃+ G.group A
  natural : ∀ {A B : Chart} (h : B.V ≤ A.V) (s : F.obj.obj (op A.V)),
    coord B (res F h s) = G.restrict h (coord A s)

variable {F G} (M : Model G F)
open Classical in
def realize (V : Surface.Opens) : localFamily G V →+ F.obj.obj (op V) :=
  if b : SmallOpen V then ((M.coord (chooseChart V b)).symm.toAddMonoidHom).comp
    (Pi.evalAddMonoidHom _ ⟨b⟩) else 0

theorem realize_small {V : Surface.Opens} (b : SmallOpen V) (s : localFamily G V) :
    realize M V s = (M.coord (chooseChart V b)).symm (s ⟨b⟩) := by
  classical
  unfold realize
  rw [dite_eq_left b]
  rfl

open Classical in
def comparison : presheaf G ⟶ F.obj where
  app V := AddCommGrpCat.ofHom (realize M V.unop)
  naturality {V W} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    change localFamily G V.unop at s
    change realize M W.unop (familyRes G f.unop.le s) = res F f.unop.le (realize M V.unop s)
    by_cases b : SmallOpen W.unop
    · by_cases a : SmallOpen V.unop
      · apply (M.coord (chooseChart W.unop b)).injective
        exact ((congrArg (M.coord _) (realize_small M b _)).trans
          ((M.coord _).apply_symm_apply _)).trans (by
            change familyRes G f.unop.le s ⟨b⟩ = _
            let A := chooseChart V.unop a
            let B := chooseChart W.unop b
            have eval : M.coord A (realize M V.unop s) = s ⟨a⟩ :=
              (congrArg (M.coord A) (realize_small M a s)).trans ((M.coord A).apply_symm_apply _)
            exact (show familyRes G f.unop.le s ⟨b⟩ = G.restrict (A := A) (B := B) f.unop.le (s ⟨a⟩)
              from dite_eq_left a).trans ((congrArg (G.restrict (A := A) (B := B) f.unop.le) eval.symm).trans
                (M.natural (A := A) (B := B) f.unop.le (realize M V.unop s)).symm))
      · rw [realize_small M b]
        have hz : familyRes G f.unop.le s ⟨b⟩ = 0 := dite_eq_right a
        rw [hz,map_zero]
        simp [realize,a]
    · have a : ¬ SmallOpen V.unop := fun ⟨i,hi⟩ => b ⟨i,f.unop.le.trans hi⟩
      simp [realize, a, b]

private theorem realization_injective (V : Surface.Opens) : Function.Injective (realize M V) := by
  classical
  intro s t h
  funext b
  apply (M.coord (chooseChart V b.down)).symm.injective
  exact (realize_small M b.down s).symm.trans (h.trans (realize_small M b.down t))

theorem comparison_local : (Opens.grothendieckTopology Surface).W (comparison M) := by
  classical
  apply ((Opens.grothendieckTopology Surface).W_iff_isLocallyBijective _).mpr
  refine ⟨Presheaf.isLocallyInjective_of_injective _ _ (fun V => realization_injective M V.unop), ?_⟩
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro V s x hx
  obtain ⟨i,hi⟩ := covers x
  let W := V ⊓ Patch i
  have b : SmallOpen W := ⟨i,inf_le_right⟩
  have h : W ≤ V := inf_le_left
  refine ⟨W,h,⟨fun z : Witness W => M.coord (chooseChart W z.down) (res F h s),?_⟩,hx,hi⟩
  change realize M W _ = res F h s
  exact (realize_small M b _).trans ((M.coord _).symm_apply_apply _)

def modelIso : sheafify.obj (presheaf G) ≅ F :=
  letI : IsIso (sheafify.map (comparison M)) := ((Opens.grothendieckTopology Surface).W_iff _).mp (comparison_local M)
  asIso (sheafify.map (comparison M)) ≪≫ asIso ((sheafificationAdjunction _ _).counit.app F)

private theorem frameWithin (A : Chart) : A.V ≤ U A.i := (coordinate_patch A.i).symm ▸ A.within

def scalarModel (d : ℕ) : Model (scalars d) (lineSheaf d) where
  coord A := (frames d A.i).app A.V (frameWithin A)
  natural {A B} h s := by
    have e := coordinate_transition (twist d) B.i A.i B.V (frameWithin B) (h.trans (frameWithin A))
      (CycleQ2SeedSectionSheafLocal.moduleRes (line (twist d)) h s)
    rw [coordinate_restrict (twist d) A.i (frameWithin A) h] at e
    exact e

def leftIso (d : ℕ) : (sequence d).X₁ ≅ lineSheaf d := modelIso (scalarModel d)

local instance : HasExt.{1} (AddSheaf Surface) := HasExt.standard _

theorem regular_hOne (d : ℕ) : Subsingleton ((sequence d).X₁.H' 1 ⊤) :=
  let e := (CategoryTheory.Abelian.extFunctorObj (CycleQ2InjectiveCech.freeOpen (⊤ : Surface.Opens)) 1).mapIso (leftIso d)
  ⟨fun _ _ => e.addCommGroupIsoToAddEquiv.injective ((CycleQ2PencilMarkedSurfaceLine.hOne d).elim _ _)⟩

end CycleQ2PencilMarkedOrbitDivisorLine
#print axioms CycleQ2PencilMarkedOrbitDivisorLine.leftIso
#print axioms CycleQ2PencilMarkedOrbitDivisorLine.regular_hOne
