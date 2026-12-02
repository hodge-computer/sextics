import Proposal.AffineChartResiduePrimitive
import Proposal.GeometricMarkedGysinNumerator
import Proposal.SupportedFrame
import Proposal.GeometricWeightedPoleThree

/-!
# Certificate from the supported incidence correspondence

The arithmetic dichotomy for the weighted residue frame reduces exactness to a
nonzero kernel vector. The geometric obligation is to realize and detect the
supported class on the marked parameter curve times the generic threefold.
-/

noncomputable section
namespace CycleQ2Nonconstructive

/-- Exactness of the protected residue on the affine chart. -/
def AffineResidueFormExact : Prop :=
  ∃ η : CycleQ2AffineExterior.Form 3,
    CycleQ2AffineExterior.exteriorD3 η =
      CycleQ2AffineExactness.residueSourceForm CycleQ2AffineClearing.affineA

end CycleQ2Nonconstructive

namespace Submission

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2WeightedPoleJets (genericFrameKernel)
open CycleQ2NativeFrameResidue (frameClass spatialNormal restrictClass_comp_frameClass)
open CycleQ2NativeResidueOffGraph (patchInclusion)

/-- Apply the supported-class construction to the parameter curve carrying
the marked trace. The remaining input is a global supported lift, its trace
comparison, and its realization by the weighted frame on an affine subopen. -/
theorem genericFrameKernel_ne_bot : genericFrameKernel ≠ ⊥ := by
  obtain ⟨t, ht, V, hV, C, c, r, hc, chart, j, a, ha, hC, hp, hs, hseed, hgraph⟩ :=
    CycleQ2MarkedGysinNumerator.ProjectiveEdge.exists_literal_graph_with_seed_trace
  let : IsProper c := hp
  let : C.IsSeparated := by
    refine ⟨?_⟩
    rw [← terminal.comp_from c]
    infer_instance
  let : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated
  let : IsProper ambientToField := CycleQ2NativeWeightedCover.ambient_proper
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : CompactSpace genericAmbient := QuasiCompact.compactSpace_of_compactSpace ambientToField
  have coverC := CycleQ2SupportedFrame.hasFiniteAffineCover C
  have coverT := CycleQ2SupportedFrame.hasFiniteAffineCover genericAmbient
  have hclass : ∃ g : CycleQ2NormalWeightedCotangent.A, g ≠ 0 ∧
      let i := patchInclusion (g * spatialNormal)
      i.opensRange ≤ CycleQ2GenericProperGraphSupport.complement V t ∧
        Nonempty (CycleQ2SupportedFrame.DetectedClass c ambientToField i.opensRange
          coverC coverT (isAffineOpen_opensRange i) (frameClass g)) := by
    sorry
  obtain ⟨g, hg, _, ⟨G⟩⟩ := hclass
  rw [CycleQ2WeightedPoleJets.genericFrameKernel, ← restrictClass_comp_frameClass g hg]
  exact ne_bot_of_le_ne_bot G.ker_ne_bot (LinearMap.ker_le_ker_comp _ _)

theorem missing_geometric_existence :
    CycleQ2Nonconstructive.AffineResidueFormExact :=
  CycleQ2ArithmeticKernelSimplicity.protected_exact_of_genericFrameKernel_ne_bot
    genericFrameKernel_ne_bot

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2AffineExactness.protected_certificate_of_exact_residueSourceForm
    missing_geometric_existence

end Submission

#print axioms Submission.genericFrameKernel_ne_bot
#print axioms Submission.certificate
