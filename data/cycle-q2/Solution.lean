import Proposal.GeometricNativeFrameInvariance
import Proposal.GeometricMovingCurveFrameDetection
import Proposal.GeometricGenericOrbitPoint
import Proposal.NativeGenericFixedH3Dimension
import Proposal.NativeSharedTraceAction
import Proposal.IncidenceAtlasGeneric
import Proposal.IncidenceVerticalGeneric

/-!
# Certificate from the supported incidence correspondence

The arithmetic dichotomy for the weighted residue frame reduces exactness to a
nonzero kernel vector. The incidence class on the product of the test curve and the generic
threefold gives such a vector through its nonzero cup trace.
-/

noncomputable section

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
open CycleQ2WeightedCoordinateExterior (deRhamDiff_eq_exteriorD2)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2GenericOrbitAction (generator_over)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2NativeLowerFrame (lowerClass)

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

/-- The 33 upper and 33 lower residues on the generic threefold, in label order. -/
def globalFrame : ((Fin 33 ⊕ Fin 33) → K) →ₗ[K] H_dR ambientToField hasCover 3 :=
  (Pi.basisFun K (Fin 33 ⊕ Fin 33)).constr K (Sum.elim upperClass lowerClass)

/-- All 66 global columns restrict to the native frame on the same spatial patch. -/
theorem cechPatchEquiv_frame (g : A) :
    let j := patchInclusion (g * spatialNormal)
    let hU := Nonempty.intro (FinAffineCover.ofIsAffineOpen (isAffineOpen_opensRange j))
    let onU := H_dR_pullback (f := j.opensRange.ι) (sY := ambientToField) rfl hU hasCover 3
    ((cechPatchEquiv (g * spatialNormal)).toLinearMap.comp onU).comp globalFrame = frameClass g := by
  dsimp only
  apply (Pi.basisFun K (Fin 33 ⊕ Fin 33)).ext
  intro j
  rw [LinearMap.comp_apply, globalFrame, Module.Basis.constr_basis, Pi.basisFun_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, cechPatchEquiv, LinearEquiv.trans_apply]
  cases j with
  | inl i =>
    rw [Sum.elim_inl, CycleQ2NativeUpperFrame.compare_upperClass]
    rfl
  | inr i =>
    rw [Sum.elim_inr, CycleQ2NativeLowerFrame.compare_lowerClass]
    rfl

/-- The entire native frame lands in the fixed space on the generic threefold. -/
theorem generator_comp_frame :
    (H_dR_pullback generator_over hasCover hasCover 3).comp globalFrame = globalFrame := by
  apply (Pi.basisFun K (Fin 33 ⊕ Fin 33)).ext
  intro j
  rw [LinearMap.comp_apply, globalFrame, Module.Basis.constr_basis]
  cases j with
  | inl i => exact CycleQ2MarkedUpperInvariance.upper_fixed i
  | inr i => exact CycleQ2NativeLowerFrame.lower_fixed i

end CycleQ2NativeFrameResidue

namespace Submission

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2WeightedPoleJets (genericFrameKernel)
open CycleQ2NativeFrameResidue (cechPatchEquiv cechPatchEquiv_frame frameClass globalFrame spatialNormal
  spatialNormal_ne_zero restrictClass restrictClass_comp_frameClass)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NativeResidueOffGraph (patchInclusion)

section NativeFixedSpace

attribute [local instance 2000] Field.toCommRing
attribute [local instance 2000] CommRing.toCommSemiring CommSemiring.toSemiring

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

section Assembly

variable {P : Scheme} [P.IsSeparated] (c : P ⟶ Spec (CommRingCat.of K))
    (coverP : Nonempty (FinAffineCover P)) (coverT : Nonempty (FinAffineCover genericAmbient))
local notation "D" => KProdData.ofPullback c ambientToField
local notation "q" => pullback.fst c ambientToField ≫ c
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice coverP) (Classical.choice coverT))

/-- Final assembly of the kernel statement from any product class.

Let `P` be a separated scheme over the generic coefficient field with a finite affine
cover. A degree-four class on the product of `P` with the generic threefold whose
restriction over a neighbourhood of the chart function point vanishes, and whose cup with
the first upper column has a nonzero averaged Künneth pushforward to `P`, forces a relation
among the 66 native columns. The statement does not depend on how the class is constructed. -/
theorem genericFrameKernel_ne_bot_of_product_class
    (O : genericAmbient.Opens)
    (hpoint : Set.range CycleQ2GenericGraphFunctionStalk.functionPoint ⊆ (O : Set genericAmbient))
    (z : H_dR q covP 4)
    (hz : ∀ (U : genericAmbient.Opens) (hU : IsAffineOpen U), U ≤ O →
      H_dR_pullback (KProdHom.ofRestrictRight D U).hP
        ⟨(KProdData.restrictRight D U).cover (Classical.choice coverP)
          (FinAffineCover.ofIsAffineOpen hU)⟩ covP 4 z = 0)
    (tr : H_dR ambientToField coverT 6 →ₗ[K] K)
    (hcup : kunnethPushforward D coverP coverT covP 1 6
      (tr.comp (CycleQ2SupportedFrame.orderThreeAverage
        (H_dR_pullback CycleQ2GenericOrbitAction.generator_over coverT coverT 6)))
      (H_dR_cup q covP 4 3 z (H_dR_pullback (KProdData.h₂ D) covP coverT 3
        (CycleQ2NativeUpperFrame.upperClass 0))) ≠ 0) :
    genericFrameKernel ≠ ⊥ := by
  obtain ⟨g, hg, hpatch⟩ := CycleQ2NativeResidueOffGraph.exists_frame_patch hpoint
  let i := patchInclusion (g * spatialNormal)
  let hU := isAffineOpen_opensRange i
  let τ := CycleQ2GenericOrbitAction.generator.hom
  have hτ : τ ≫ ambientToField = ambientToField := CycleQ2GenericOrbitAction.generator_over
  obtain ⟨k, hk, hsub⟩ := CycleQ2GenericOrbitAction.exists_smaller_orbit_patch g hg
  let iw := patchInclusion (k * spatialNormal)
  let W := iw.opensRange
  let covW := Nonempty.intro (FinAffineCover.ofIsAffineOpen (isAffineOpen_opensRange iw))
  let onW := H_dR_pullback (f := W.ι) (sY := ambientToField) rfl covW coverT 3
  let f := restrictClass (k * spatialNormal) (mul_ne_zero hk spatialNormal_ne_zero)
  let eval := f.comp (cechPatchEquiv (k * spatialNormal)).toLinearMap
  have hframe : (eval.comp onW).comp globalFrame = f.comp (frameClass k) :=
    congrArg (fun cols => f.comp cols) (cechPatchEquiv_frame k)
  obtain ⟨hfinite, hdim⟩ := CycleQ2NativeGenericFixedH3Dimension.required_fixed_space coverT
  have := hfinite
  rw [genericFrameKernel, ← restrictClass_comp_frameClass k hk]
  apply CycleQ2SupportedFrame.ker_ne_bot_of_fixed_frame_cup c ambientToField coverP coverT
    i.opensRange W hU covW τ hτ ((hsub.trans inf_le_left).trans inf_le_left)
    ((hsub.trans inf_le_left).trans inf_le_right) (hsub.trans inf_le_right) eval globalFrame
    (f.comp (frameClass k)) z (hz i.opensRange hU hpatch) hframe
    CycleQ2GenericOrbitAction.generator_cube
    CycleQ2NativeFrameResidue.generator_comp_frame ?_ (CycleQ2NativeUpperFrame.upperClass 0)
    CycleQ2MarkedUpperInvariance.marked_upper_fixed tr hcup
  simpa using hdim

end Assembly

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericPoint)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2IncidenceCupGlobal (exists_marked_cup_test genericVertical atlasPullback)

/-- The two geometric comparisons turn the marked degree calculation into a
nonzero curve-valued cup trace against the first upper column. -/
theorem exists_incidence_cup_trace :
    ∃ (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (C D : Scheme.{0})
      (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of K))
      (hc : r ≫ structureMap V = c ≫ genericPoint)
      (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
      (_ : IsOpenImmersion j) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : D.IsSeparated) (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
      (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient)),
      theta V t r c hc j a ha hs hD hT ≠ 0 := by
  obtain ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, hD, hT, hI, hnD, hnT,
    hV, ht, _, seed, v, hv, test⟩ := exists_marked_cup_test
  exact ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, hD, hT, test
    (genericVertical V t r c hc j a ha hs ht hV seed v hv)
    (atlasPullback V t r c hc j a ha hs v hv (AlgebraicClosure (CycleQ2CurveGenericSections.GenericField c)))⟩

/-- The same incidence class has nonzero cup trace and vanishes off the graph.
On the common orbit patch this gives a relation among the 66 residue columns. -/
theorem genericFrameKernel_ne_bot : genericFrameKernel ≠ ⊥ := by
  obtain ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hD, hs, coverD, coverT, hcup⟩ :=
    exists_incidence_cup_trace
  obtain ⟨A, hpoint, hoff⟩ :=
    CycleQ2SeedCompatibleClosureClass.full_product_avoiding V t r c hc j a ha hs
  refine genericFrameKernel_ne_bot_of_product_class (j ≫ c) coverD coverT A hpoint
    (CycleQ2IncidenceAtlasClass.incidenceClass V t r c hc j a ha hs coverD coverT)
    (fun U hU hUA ↦ CycleQ2IncidenceAtlasClass.incidenceClass_restrict_eq_zero V t r c hc j a ha
      hs coverD coverT A hoff U hU hUA)
    (CycleQ2GenericSharedCanonicalTrace.originalTrace coverT) ?_
  rw [CycleQ2GenericSharedTraceAction.originalTrace_comp_average coverT]
  exact hcup

end NativeFixedSpace

/-- Arithmetic simplicity propagates one relation to the protected residue.
An affine primitive then yields the polynomial certificate. -/
theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2AffineExactness.protected_certificate_of_exact_residueSourceForm
    (CycleQ2ArithmeticKernelSimplicity.protected_exact_of_genericFrameKernel_ne_bot
      genericFrameKernel_ne_bot)

end Submission
end

#print axioms Submission.exists_incidence_cup_trace
#print axioms Submission.certificate
