import Proposal.NativeModuleCech
import Proposal.GeometricInjectiveTupleRows
import Proposal.GeometricModuleLocalIso

/-!
# Global sections and the actual ordered module Čech H⁰

The augmentation uses the original section restrictions and the structural
coefficient action. Ordered degree-zero cocycles glue on the given cover,
including all repeated tuples. No cohomological comparison is assumed.

Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeModuleGlobalSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2NativeConormalCech
open CycleQ2GeometricModuleLocalIso (addSheaf)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K)
    (M : (threefold φ).Modules)

private def cover : FormalCoproduct (TopologicalSpace.Opens (threefold φ)) :=
  ⟨Fin 4, coordinateOpen φ⟩

/-- Restrict an original global module section to every ordered singleton. -/
def globalCochain : Γ(M,⊤) →ₗ[K] moduleCochains φ M 0 :=
  LinearMap.pi fun α => moduleRestriction φ M (show opensInter (coordinateOpen φ) α ≤ ⊤ from le_top)

theorem globalCochain_closed (s : Γ(M,⊤)) :
    moduleDiff φ M 0 (globalCochain φ M s) = 0 := by
  change CycleQ2InjectiveTupleRows.delta (addSheaf M).obj (cover φ) 0
    (CycleQ2InjectiveTupleRows.augment (addSheaf M).obj (cover φ) s) = 0
  exact CycleQ2InjectiveTupleRows.delta_augment (addSheaf M).obj (cover φ) s

/-- The actual degree-zero class of the original global section. -/
def globalClass : Γ(M,⊤) →ₗ[K] (moduleComplex φ M).H 0 :=
  ((moduleComplex φ M).boundariesInCycles 0).mkQ.comp
    (LinearMap.codRestrict ((moduleComplex φ M).cycles 0) (globalCochain φ M)
      (globalCochain_closed φ M))

theorem globalClass_surjective (hcover : (⨆ i, coordinateOpen φ i) = ⊤) :
    Function.Surjective (globalClass φ M) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : CycleQ2InjectiveTupleRows.delta (addSheaf M).obj (cover φ) 0 c.val = 0 :=
      c.property
    obtain ⟨s, hs, _⟩ := CycleQ2InjectiveTupleRows.augment_exact
      (cover φ) (addSheaf M) hcover c.val hc
    refine ⟨s, ?_⟩
    change ((moduleComplex φ M).boundariesInCycles 0).mkQ
      ((LinearMap.codRestrict ((moduleComplex φ M).cycles 0) (globalCochain φ M)
        (globalCochain_closed φ M)) s) =
      ((moduleComplex φ M).boundariesInCycles 0).mkQ c
    apply congrArg ((moduleComplex φ M).boundariesInCycles 0).mkQ
    exact Subtype.ext hs

/-- Naturality is the original module-morphism restriction identity. -/
theorem globalClass_natural {N : (threefold φ).Modules} (f : M ⟶ N)
    (s : Γ(M,⊤)) :
    (moduleHomChain φ f).mapH 0 (globalClass φ M s) =
      globalClass φ N (f.app ⊤ s) := by
  change (moduleHomChain φ f).mapH 0
    ((moduleComplex φ M).mkH 0 (globalCochain φ M s) (globalCochain_closed φ M s)) = _
  refine (KChainMap.mapH_mkH (moduleHomChain φ f) 0
    (globalCochain φ M s) (globalCochain_closed φ M s)).trans ?_
  apply congrArg ((moduleComplex φ N).boundariesInCycles 0).mkQ
  apply Subtype.ext
  funext α
  exact (CycleQ2SeedSectionSheafLocal.moduleRes_app f
    (show opensInter (coordinateOpen φ) α ≤ ⊤ from le_top) s).symm

end CycleQ2NativeModuleGlobalSections

#print axioms CycleQ2NativeModuleGlobalSections.globalClass_surjective
#print axioms CycleQ2NativeModuleGlobalSections.globalClass_natural
