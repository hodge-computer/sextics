import Proposal.AffineChartResiduePrimitive
import Proposal.GeometricMarkedGysinNumerator
import Proposal.SupportedFrame
import Proposal.GeometricCechRegularOneForms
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

namespace CycleQ2WeightedCoordinateExterior

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

/-- The signed divergence in an exact coordinate basis gives the ordinary de Rham differential. -/
theorem deRhamDiff_eq_exteriorD2 {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (B : Module.Basis (Fin 3) A Ω[A⁄K]) (u : Fin 3 → A)
    (hu : ∀ k, B k = KaehlerDifferential.D K A (u k)) :
    deRhamDiff K A 2 = exteriorD2 B (exactFrameDirection B) := by
  have h := twoFormMap_ext B u hu (deRhamDiff K A 2).toAddMonoidHom
    (exteriorD2 B (exactFrameDirection B)).toAddMonoidHom (fun a b c =>
      (CycleQ2AffinePatchComparison.diff_exact_pair (K := K) a b c).trans
        (exteriorD2_exactFrame B u hu a b c).symm)
  exact LinearMap.ext (fun x => DFunLike.congr_fun h x)

end CycleQ2WeightedCoordinateExterior

namespace CycleQ2NativeFrameResidue

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NormalWeightedCotangent (A)
open CycleQ2NativeNormalResidue (Patch liftedBasis liftedBasis_apply)
open CycleQ2NativeResidueOffGraph (patchInclusion)
open CycleQ2NativeWeightedCover (ambientToField patch_over)
open CycleQ2WeightedCoordinateExterior (Form exteriorD2 exactFrameDirection deRhamDiff_eq_exteriorD2)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

/-- Čech cohomology of the native principal open in the coordinates of its residue frame. -/
def cechPatchEquiv (s : A) :
    let i := patchInclusion s
    H_dR (i.opensRange.ι ≫ ambientToField) ⟨FinAffineCover.ofIsAffineOpen (isAffineOpen_opensRange i)⟩ 3
      ≃ₗ[K] PatchClasses s := by
  let B := liftedBasis (Patch s)
  change _ ≃ₗ[K] Form K (Patch s) 3 ⧸ LinearMap.range (exteriorD2 B (exactFrameDirection B))
  rw [← deRhamDiff_eq_exteriorD2 B _ (liftedBasis_apply _)]
  exact CycleQ2AffinePatchComparison.compareOpen ambientToField (patchInclusion s) (patch_over s) _ B

end CycleQ2NativeFrameResidue

namespace Submission

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2WeightedPoleJets (genericFrameKernel)
open CycleQ2NativeFrameResidue (cechPatchEquiv frameClass spatialNormal restrictClass_comp_frameClass)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2UniversalPoleFrame (Label)
open CycleQ2NativeResidueOffGraph (patchInclusion)

/-- The full marked graph class and the native off-graph patch are available on
the same parameter curve. It remains to compare its ordinary class, cup trace,
and global weighted residue frame in the Čech complex. -/
theorem genericFrameKernel_ne_bot : genericFrameKernel ≠ ⊥ := by
  obtain ⟨t, ht, V, hV, C, c, r, hc, chart, j, a, ha, hseed, hC, hp, hs, _, _, _, _,
    _, _, _, _, hm, hb, h₄, w, _, _, Γ, hΓ, hnorm, O, hpoint, hoff, hvanish⟩ :=
    CycleQ2SeedCompatibleClosureClass.exists_full_product_class
  letI := hb
  letI := h₄
  obtain ⟨hreg, _⟩ := hseed.1
  have htrace := CycleQ2MarkedGysinNumerator.ProjectiveEdge.numerator_trace_ne_zero t V hV ht hreg
  obtain ⟨g, hg, hpatch⟩ := CycleQ2NativeResidueOffGraph.exists_frame_patch hpoint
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
  let i := patchInclusion (g * spatialNormal)
  let π := pullback.snd c ambientToField
  have hpatchOff := (π.preimage_mono hpatch).trans hoff
  have hpatchZero := CycleQ2MarkedFunctionPoint.forget_off _ (π ⁻¹ᵁ i.opensRange) hpatchOff Γ
  have hclass : ∃ G : CycleQ2SupportedFrame.DetectedClass c ambientToField i.opensRange
        coverC coverT (isAffineOpen_opensRange i) (Label → K),
      (cechPatchEquiv (g * spatialNormal)).toLinearMap.comp G.restrictedFrame = frameClass g := by
    sorry
  obtain ⟨G, hframe⟩ := hclass
  have hker : LinearMap.ker (frameClass g) ≠ ⊥ := by
    rw [← hframe, LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr (cechPatchEquiv (g * spatialNormal)).injective)]
    exact G.ker_ne_bot
  rw [CycleQ2WeightedPoleJets.genericFrameKernel, ← restrictClass_comp_frameClass g hg]
  exact ne_bot_of_le_ne_bot hker (LinearMap.ker_le_ker_comp _ _)

theorem missing_geometric_existence :
    CycleQ2Nonconstructive.AffineResidueFormExact :=
  CycleQ2ArithmeticKernelSimplicity.protected_exact_of_genericFrameKernel_ne_bot
    genericFrameKernel_ne_bot

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2AffineExactness.protected_certificate_of_exact_residueSourceForm
    missing_geometric_existence

end Submission

#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv
#print axioms Submission.genericFrameKernel_ne_bot
#print axioms Submission.certificate
