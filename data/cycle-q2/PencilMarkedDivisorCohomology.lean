import Proposal.PencilMarkedSurfaceLine
import Proposal.PencilMarkedOrbitLine
import Proposal.GeometricClosedEmbeddingCohomology

/-! Cohomology of the surface term and all translated curve terms in the
marked divisor sequence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedDivisorCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  TopologicalSpace CycleQ2GeometricSheafLocalIso CycleQ2ProjectiveCurveSurface
  CycleQ2ProjectiveClosedImmersion CycleQ2ClosedEmbeddingCohomology CycleQ2ClosedEmbeddingSheafExact
  CycleQ2InjectiveCech CycleQ2PencilMarkedOrbitOverlap CycleQ2PencilMarkedSurfaceTwistDescent
local instance (X : Scheme.{0}) : HasExt.{1} (AddSheaf X) := HasExt.standard _

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

abbrev inclusion (σ : S ≅ S) : C₀ ⟶ S := curveToSurface 57 1 ≫ σ.hom
abbrev orbitTerm (σ : S ≅ S) : AddSheaf S := (CycleQ2ClosedEmbeddingSheafExact.push (inclusion σ).base).obj
  (CycleQ2PencilMarkedOrbitLine.F 5)

/-- Direct image of the degree-five twist on each actual translated closed curve. -/
theorem orbit_hOne (σ : S ≅ S) : Subsingleton ((orbitTerm σ).H' 1 ⊤) := by
  letI := curveToSurface_isClosedImmersion 57 1
  letI : IsClosedImmersion (inclusion σ) := inferInstanceAs (IsClosedImmersion (curveToSurface 57 1 ≫ σ.hom))
  letI := CycleQ2PencilMarkedOrbitLine.hOne 5 (by decide)
  exact (pushHEquiv (inclusion σ).base (inclusion σ).isClosedEmbedding
    (CycleQ2PencilMarkedOrbitLine.F 5) 1).symm.injective.subsingleton

abbrev terms (σ : Fin 3 → (S ≅ S)) : AddSheaf S := biproduct (fun i : Fin 3 => orbitTerm (σ i))

theorem terms_hOne (σ : Fin 3 → (S ≅ S)) : Subsingleton ((terms σ).H' 1 ⊤) := by
  let e := Ext.addEquivBiproduct (freeOpen (⊤ : S.Opens)) (biproduct.isBilimit (fun i => orbitTerm (σ i))) 1
  exact ⟨fun a b => e.injective (funext fun i => (orbit_hOne (σ i)).elim _ _)⟩

/-- For a divisor sequence with these outer sheaves, exactness forces
first cohomology of its middle sheaf to vanish. -/
theorem middle_hOne (σ : Fin 3 → (S ≅ S)) (D : ShortComplex (AddSheaf S)) (hd : D.ShortExact)
    (l : D.X₁ ≅ CycleQ2PencilMarkedSurfaceLine.lineSheaf 7) (r : D.X₃ ≅ terms σ) :
    Subsingleton (D.X₂.H' 1 ⊤) := by
  let A := freeOpen (⊤ : S.Opens)
  have left : Subsingleton (Ext A D.X₁ 1) := ⟨fun a b =>
    ((extFunctorObj A 1).mapIso l).addCommGroupIsoToAddEquiv.injective ((CycleQ2PencilMarkedSurfaceLine.hOne 7).elim _ _)⟩
  have right : Subsingleton (Ext A D.X₃ 1) := ⟨fun a b =>
    ((extFunctorObj A 1).mapIso r).addCommGroupIsoToAddEquiv.injective ((terms_hOne σ).elim _ _)⟩
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,e⟩ := Ext.covariant_sequence_exact₂ A hd x
    (right.elim (x.comp (Ext.mk₀ D.g) (add_zero 1)) 0)
  rw [← e,left.elim y 0,Ext.zero_comp]

end CycleQ2PencilMarkedDivisorCohomology
#print axioms CycleQ2PencilMarkedDivisorCohomology.terms_hOne
#print axioms CycleQ2PencilMarkedDivisorCohomology.middle_hOne
