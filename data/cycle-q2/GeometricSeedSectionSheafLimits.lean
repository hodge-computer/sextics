import Proposal.GeometricModuleSectionLimits
import Proposal.GeometricSeedSectionSheafGlobal
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Actual sections of the twisted kernel

Evaluation of an original scheme module preserves limits.  Applying that
fact to the independently defined product and kernel identifies its
sections with compatible families of original chart-ideal sections.
The construction uses the native categorical limits; it does not replace
the source by a chosen compatible-family model.

Prepared for fqlx with OpenAI ChatGPT assistance; see solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

#print axioms CycleQ2SeedSectionSheafLimits.sectionKernelEquiv
#print axioms CycleQ2SeedSectionSheafLimits.sourceFamily_injective
#print axioms CycleQ2SeedSectionSheafLimits.compatibleFamilySection_projection
