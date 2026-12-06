import Proposal.PencilMarkedCanonicalFrames
import Proposal.GeometricCanonicalCechBoundary
import Proposal.GeometricAffineCohomology
import Proposal.GeometricCartierDerivedClass

/-! The sheaf cokernel by regular two-forms is computed on sections on
every affine subopen of the three marked surface charts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedResidueSections
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2SurfaceCoordinateFrames CycleQ2GeometricSheafLocalIso CycleQ2GeometricProjectiveHOne
  CycleQ2GeometricConeCech.HZero CycleQ2GeometricCanonicalCechBoundary CycleQ2InjectiveCech
local instance : HasExt.{1} (Sheaf (Opens.grothendieckTopology Surface) AddCommGrpCat.{0}) := HasExt.standard _

theorem canonical_hOne (i : Fin 3) (V : Surface.Opens) (hV : IsAffineOpen V)
    (hi : V ≤ CycleQ2SeedProjectiveImageCocycle.Patch i) : Subsingleton (canonicalAdditiveSheaf.H' 1 V) := by
  let frame := coordinateCanonicalAdditiveFrame i
  let e : PatchIso canonicalAdditiveSheaf _ V :=
    { app W h := frame.app W (h.trans hi)
      naturality h hW s := frame.naturality h (hW.trans hi) s }
  exact affineFrameHOne_subsingleton hV.isoSpec canonicalAdditiveSheaf (overIsoOfPatchIso e)

variable {G : TopCat.Sheaf AddCommGrpCat.{0} Surface} (f : canonicalAdditiveSheaf ⟶ G) [Mono f]
  (i : Fin 3) (V : Surface.Opens) (hV : IsAffineOpen V) (hi : V ≤ CycleQ2SeedProjectiveImageCocycle.Patch i)

include i hV hi
set_option maxHeartbeats 1200000

/-- Every section of the residue cokernel on these affine opens has a pole representative. -/
theorem lift_section : Function.Surjective ((cokernel.π f).hom.app (op V)) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) (inferInstance : Mono f) (inferInstance : Epi (cokernel.π f))
  intro y
  let x := (sectionsEquiv S.X₃ V).symm y
  have hz : x.comp hS.extClass rfl = 0 := (canonical_hOne i V hV hi).elim _ _
  obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₃ (freeOpen V) hS x rfl hz
  refine ⟨sectionsEquiv S.X₂ V b,?_⟩
  exact (sectionsEquiv_map S.g V b).symm.trans ((congrArg (sectionsEquiv S.X₃ V) hb).trans
    ((sectionsEquiv S.X₃ V).apply_symm_apply y))

omit i hV hi in
theorem section_range_eq_kernel : (f.hom.app (op V)).hom.range =
    ((cokernel.π f).hom.app (op V)).hom.ker := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f)
    (inferInstance : Mono f) (inferInstance : Epi (cokernel.π f))
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact congrArg (fun k : canonicalAdditiveSheaf ⟶ cokernel f => k.hom.app (op V) y) (cokernel.condition f)
  · exact CycleQ2CechTwoToDerived.sections_exact hS V x

/-- The cokernel on affine sections is the quotient by regular two-forms. -/
def quotientEquiv : (G.obj.obj (op V) ⧸ (f.hom.app (op V)).hom.range) ≃+
    (cokernel f).obj.obj (op V) :=
  (QuotientAddGroup.quotientAddEquivOfEq (section_range_eq_kernel f V)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (lift_section f i V hV hi))

@[simp] theorem quotientEquiv_mk (x : G.obj.obj (op V)) :
    quotientEquiv f i V hV hi (QuotientAddGroup.mk x) = (cokernel.π f).hom.app (op V) x := rfl

end CycleQ2PencilMarkedResidueSections
#print axioms CycleQ2PencilMarkedResidueSections.lift_section
#print axioms CycleQ2PencilMarkedResidueSections.quotientEquiv
