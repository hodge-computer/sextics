import Proposal.AffineChartResiduePrimitive
import Proposal.GeometricMarkedGysinNumerator
import Proposal.GeometricIntrinsicOrdinaryComparison
import Proposal.GeometricNativeLowerFrame
import Proposal.GeometricSupportedUpperRank
import Proposal.GeometricGenericOrbitPoint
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
  let hD := deRhamDiff_eq_exteriorD2 B _ (liftedBasis_apply _)
  exact (CycleQ2AffinePatchComparison.compareOpen ambientToField (patchInclusion s) (patch_over s) _ B).trans
    (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range hD))

/-- Each upper global class restricts to its prescribed native affine frame column. -/
theorem cechPatchEquiv_upperClass (g : A) (i : Fin 33) :
    let j := patchInclusion (g * spatialNormal)
    let hU := Nonempty.intro (FinAffineCover.ofIsAffineOpen (isAffineOpen_opensRange j))
    cechPatchEquiv (g * spatialNormal)
      (H_dR_pullback (f := j.opensRange.ι) rfl hU CycleQ2NativeGenericDoublePoleResidue.hasCover 3
        (CycleQ2NativeUpperFrame.upperClass i)) = frameClass g (Pi.single (.inl i) 1) := by
  dsimp only
  unfold cechPatchEquiv
  rw [LinearEquiv.trans_apply, CycleQ2NativeUpperFrame.compare_upperClass]
  rfl

/-- Each lower global class restricts to its prescribed native affine frame column. -/
theorem cechPatchEquiv_lowerClass (g : A) (i : Fin 33) :
    let j := patchInclusion (g * spatialNormal)
    let hU := Nonempty.intro (FinAffineCover.ofIsAffineOpen (isAffineOpen_opensRange j))
    cechPatchEquiv (g * spatialNormal)
      (H_dR_pullback (f := j.opensRange.ι) rfl hU CycleQ2NativeGenericDoublePoleResidue.hasCover 3
        (CycleQ2NativeLowerFrame.lowerClass i)) = frameClass g (Pi.single (.inr i) 1) := by
  dsimp only
  unfold cechPatchEquiv
  rw [LinearEquiv.trans_apply, CycleQ2NativeLowerFrame.compare_lowerClass]
  rfl

end CycleQ2NativeFrameResidue

namespace CycleQ2SupportedFrame

variable {K V R : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup R] [Module K R]

/-- Extend the prescribed upper and lower classes on the two sets of labels. -/
def frameFromColumns (upper lower : Fin 33 → V) : ((Fin 33 ⊕ Fin 33) → K) →ₗ[K] V :=
  (Pi.basisFun K (Fin 33 ⊕ Fin 33)).constr K (Sum.elim upper lower)

/-- Restriction of the linear frame is determined by its 33 upper and 33 lower columns. -/
theorem comp_frameFromColumns (upper lower : Fin 33 → V) (restrict : V →ₗ[K] R)
    (native : ((Fin 33 ⊕ Fin 33) → K) →ₗ[K] R)
    (hu : ∀ i, restrict (upper i) = native (Pi.single (.inl i) 1))
    (hl : ∀ i, restrict (lower i) = native (Pi.single (.inr i) 1)) :
    restrict.comp (frameFromColumns upper lower) = native := by
  apply (Pi.basisFun K (Fin 33 ⊕ Fin 33)).ext
  intro j
  rw [LinearMap.comp_apply, frameFromColumns, Module.Basis.constr_basis, Pi.basisFun_apply]
  cases j with
  | inl i => exact hu i
  | inr i => exact hl i

end CycleQ2SupportedFrame

namespace CycleQ2NativeFrameResidue

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NormalWeightedCotangent (A)
open CycleQ2NativeResidueOffGraph (patchInclusion)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

/-- All 66 global columns restrict to the native frame on the same spatial patch. -/
theorem cechPatchEquiv_frame (g : A) :
    let j := patchInclusion (g * spatialNormal)
    let hU := Nonempty.intro (FinAffineCover.ofIsAffineOpen (isAffineOpen_opensRange j))
    let onU := H_dR_pullback (f := j.opensRange.ι) (sY := ambientToField) rfl hU hasCover 3
    ((cechPatchEquiv (g * spatialNormal)).toLinearMap.comp onU).comp
        (CycleQ2SupportedFrame.frameFromColumns CycleQ2NativeUpperFrame.upperClass
          CycleQ2NativeLowerFrame.lowerClass) = frameClass g :=
  CycleQ2SupportedFrame.comp_frameFromColumns _ _ _ _
    (cechPatchEquiv_upperClass g) (cechPatchEquiv_lowerClass g)

end CycleQ2NativeFrameResidue

namespace Submission

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericSmoothCurveGraph (fromTest embeddingGeneric)
open CycleQ2WeightedPoleJets (genericFrameKernel)
open CycleQ2NativeFrameResidue (cechPatchEquiv cechPatchEquiv_frame frameClass spatialNormal spatialNormal_ne_zero
  restrictClass restrictClass_comp_frameClass)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NativeResidueOffGraph (patchInclusion)

/-- The 66 global residue classes restrict to the native frame on the common orbit patch.
Invariant spanning and detection by the marked cup give a relation in that frame. -/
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
  let D := KProdData.ofPullback c ambientToField
  let covP := Nonempty.intro (D.cover (Classical.choice coverC) (Classical.choice coverT))
  let hU := isAffineOpen_opensRange i
  let covU := Nonempty.intro (FinAffineCover.ofIsAffineOpen hU)
  let covPU := Nonempty.intro ((D.restrictRight i.opensRange).cover
    (Classical.choice coverC) (FinAffineCover.ofIsAffineOpen hU))
  let q := pullback.fst c ambientToField ≫ c
  let b := (fromTest V t r j a ha).imageι ≫ embeddingGeneric V t r c hc
  let ξ := CycleQ2SharedIntrinsic.ordinaryImage q b covP Γ
  have hξchart := CycleQ2SharedIntrinsic.ordinaryImage_on_equation_chart q b covP Γ _ hnorm
  have hξzero := CycleQ2SharedIntrinsic.ordinaryImage_restrict_zero q b covP Γ
    (π ⁻¹ᵁ i.opensRange).ι covPU (by simpa only [Scheme.Opens.opensRange_ι] using hpatchOff)
  let τ := CycleQ2GenericOrbitAction.generator.hom
  have hτ : τ ≫ ambientToField = ambientToField := CycleQ2GenericOrbitAction.generator_over
  obtain ⟨k, hk, hsub⟩ := CycleQ2GenericOrbitAction.exists_smaller_orbit_patch g hg
  let iw := patchInclusion (k * spatialNormal)
  let W := iw.opensRange
  let covW := Nonempty.intro (FinAffineCover.ofIsAffineOpen (isAffineOpen_opensRange iw))
  let onW := H_dR_pullback (f := W.ι) (sY := ambientToField) rfl covW coverT 3
  let f := restrictClass (k * spatialNormal) (mul_ne_zero hk spatialNormal_ne_zero)
  let eval := f.comp (cechPatchEquiv (k * spatialNormal)).toLinearMap
  let a₃ := H_dR_pullback hτ coverT coverT 3
  let a₆ := H_dR_pullback hτ coverT coverT 6
  let frame := CycleQ2SupportedFrame.frameFromColumns (K := K)
    CycleQ2NativeUpperFrame.upperClass CycleQ2NativeLowerFrame.lowerClass
  have hframe : (eval.comp onW).comp frame = f.comp (frameClass k) :=
    congrArg (fun cols => f.comp cols) (cechPatchEquiv_frame k)
  have hgeometry :
      ∃ (test : H_dR ambientToField coverT 3) (tr : H_dR ambientToField coverT 6 →ₗ[K] K),
        (∀ x, a₃ x = x → x ∈ LinearMap.range frame) ∧
        a₃ test = test ∧ tr.comp a₆ = tr ∧
        kunnethPushforward D coverC coverT covP 1 6 tr
          (H_dR_cup q covP 4 3 ξ (H_dR_pullback D.h₂ covP coverT 3 test)) ≠ 0 := by
    sorry
  obtain ⟨test, tr, hspan, htest, htr, hdet⟩ := hgeometry
  let B := CycleQ2SupportedFrame.RationalFrameComparison.ofOpenOrbit
    (c := c) (s := ambientToField) (U := i.opensRange) (hT := coverT) (hU := hU)
    τ hτ CycleQ2GenericOrbitAction.generator_cube W
    ((hsub.trans inf_le_left).trans inf_le_left) ((hsub.trans inf_le_left).trans inf_le_right)
    (hsub.trans inf_le_right) covW eval (f.comp (frameClass k)) frame hspan hframe
  rw [genericFrameKernel, ← restrictClass_comp_frameClass k hk]
  exact B.ker_ne_bot c ambientToField i.opensRange coverC coverT hU ξ hξzero test tr hdet
    (CycleQ2SupportedFrame.averagedPullback_pair ambientToField coverT τ hτ test tr htest htr)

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
#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv_lowerClass
#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv_upperClass
#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv_frame
#print axioms CycleQ2SupportedFrame.comp_frameFromColumns
#print axioms Submission.genericFrameKernel_ne_bot
#print axioms Submission.certificate
