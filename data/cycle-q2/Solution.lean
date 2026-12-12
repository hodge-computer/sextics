import Proposal.AffineChartResiduePrimitive
import Proposal.CyclicSourceTransfer
import Proposal.GeometricProtectedWeightedSupport
import Proposal.GeometricProtectedPencilProjector
import Proposal.GeometricPencilAlgebraicDescent
import Proposal.GeometricMovingCurveCylinder
import Proposal.GeometricMovingCurveProjector
import Proposal.GeometricCubicSheetResidue
import Proposal.GeometricPencilCubicLines
import Proposal.GeometricMarkedUpperInvariance
import Proposal.GeometricNativeFrameInvariance
import Proposal.GeometricMovingCurveFrameDetection
import Proposal.GeometricGenericOrbitPoint
import Proposal.GeometricMarkedCurveEvaluation
import Proposal.GeometricWeightedPoleThree
import Proposal.NativeGenericFixedH3Dimension
import Proposal.GeometricIncidenceAtlasClass
import Proposal.NativeSharedTraceAction
import Proposal.IncidenceMarkedDegree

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

namespace CycleQ2NativeFrameResidue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open CycleQ2GenericOrbitAction (generator_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2SupportedFrame (curveCoefficient mixedComponent orderThreeAverage)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable {C : Scheme} [C.IsSeparated] (c : C ⟶ Spec (CommRingCat.of K))
    (covC : Nonempty (FinAffineCover C))
local notation "D" => KProdData.ofPullback c ambientToField
local notation "q" => pullback.fst c ambientToField ≫ c
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice covC) (Classical.choice hasCover))

/-- The entire native frame lands in the fixed space on the generic threefold. -/
theorem generator_comp_frame :
    (H_dR_pullback generator_over hasCover hasCover 3).comp
        (CycleQ2SupportedFrame.frameFromColumns (K := K) upperClass CycleQ2NativeLowerFrame.lowerClass) =
      CycleQ2SupportedFrame.frameFromColumns upperClass CycleQ2NativeLowerFrame.lowerClass := by
  apply (Pi.basisFun K (Fin 33 ⊕ Fin 33)).ext
  intro j
  rw [LinearMap.comp_apply, CycleQ2SupportedFrame.frameFromColumns, Module.Basis.constr_basis]
  cases j with
  | inl i => exact CycleQ2MarkedUpperInvariance.upper_fixed i
  | inr i => exact CycleQ2NativeLowerFrame.lower_fixed i

/-- The cup with the marked matrix column computes the pairing of one averaged
spatial coefficient on the original generic threefold. -/
theorem marked_cup_coefficient (z : H_dR q covP 4) (tr : H_dR ambientToField hasCover 6 →ₗ[K] K)
    (l : H_dR c covC 1 →ₗ[K] K) :
    l (kunnethPushforward D covC hasCover covP 1 6
      (tr.comp (orderThreeAverage (H_dR_pullback generator_over hasCover hasCover 6)))
      (H_dR_cup q covP 4 3 z (H_dR_pullback (D).h₂ covP hasCover 3 (upperClass 0)))) =
    tr (H_dR_cup ambientToField hasCover 3 3
      (orderThreeAverage (H_dR_pullback generator_over hasCover hasCover 3)
        (curveCoefficient l (mixedComponent c ambientToField covC hasCover z))) (upperClass 0)) :=
  CycleQ2SupportedFrame.coefficient_of_averaged_cup c ambientToField covC hasCover
    CycleQ2GenericOrbitAction.generator.hom generator_over z (upperClass 0)
    CycleQ2MarkedUpperInvariance.marked_upper_fixed tr l

/-- A regular representative of the graph cup with a nonzero marked evaluation
selects a nonzero spatial coefficient of that very graph. -/
theorem exists_marked_coefficient [IsIntegral C] [IsProper c]
    (z : H_dR q covP 4) (tr : H_dR ambientToField hasCover 6 →ₗ[K] K)
    (U : FinAffineCover C) (ω : CycleQ2CechRegularOneForms.closedRegularForms c U)
    (ev : CycleQ2CechRegularOneForms.closedRegularForms c U →ₗ[K] K) (hn : ev ω ≠ 0)
    (hcup : kunnethPushforward D covC hasCover covP 1 6
      (tr.comp (orderThreeAverage (H_dR_pullback generator_over hasCover hasCover 6)))
      (H_dR_cup q covP 4 3 z (H_dR_pullback (D).h₂ covP hasCover 3 (upperClass 0))) =
        CycleQ2CechRegularOneForms.regularClassMap c covC U ω) :
    ∃ l : H_dR c covC 1 →ₗ[K] K,
      (∀ η, l (CycleQ2CechRegularOneForms.regularClassMap c covC U η) = ev η) ∧
      orderThreeAverage (H_dR_pullback generator_over hasCover hasCover 3)
        (curveCoefficient l (mixedComponent c ambientToField covC hasCover z)) ≠ 0 := by
  obtain ⟨l, hl⟩ := CycleQ2CechRegularOneForms.exists_extension_to_deRham c covC U ev
  refine ⟨l, hl, ?_⟩
  intro hz
  have he := marked_cup_coefficient c covC z tr l
  rw [hcup, hl, hz, map_zero, LinearMap.zero_apply, map_zero] at he
  exact hn he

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

/-- The Chapter 3D.5 route through divisor support on the weighted pencil. -/
theorem certificate_of_weighted_divisor_support
    (h : ∃ s : CycleQ2ProtectedWeightedSupport.B, s ≠ 0 ∧
      CycleQ2ProtectedWeightedSupport.BoundaryOnOpen s CycleQ2ProtectedWeightedSupport.chartResidue) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨s,hs,hbound⟩ := h
  exact CycleQ2ProtectedWeightedSupport.certificate_of_boundary_on_open s hs hbound

/-- Divisor support of the protected triple-pole class on the projective generic fiber suffices. -/
theorem certificate_of_projective_divisor_support
    (h : CycleQ2ProtectedPencilDensity.DivisorSupported) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2ProtectedPencilDensity.certificate_of_divisor_support h

/-- The divisor-support theorem for the fixed sector of the protected pencil suffices. -/
theorem certificate_of_invariant_pencil_support
    (h : CycleQ2ProtectedPencilProjector.InvariantSectorSupported
      CycleQ2ProtectedPencilProjector.generatorRoot
      CycleQ2ProtectedPencilProjector.generatorRoot_primitive.pow_eq_one) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2ProtectedPencilProjector.certificate_of_invariant_sector_support _ _ h

/-- A rational primitive on the chart of one transcendental complex member
of the protected pencil suffices for the original certificate. -/
theorem certificate_of_transcendental_pencil_boundary (z : ℂ) (hz : Transcendental ℚ z)
    (h : CycleQ2PencilAlgebraicDescent.ComplexChartBoundary z hz) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2PencilAlgebraicDescent.certificate_of_complex_chart_boundary z hz h

/-- A moving-curve presentation of the averaged residue on one protected
complex fiber suffices. Its curve coefficients vanish off the swept divisor. -/
theorem certificate_of_moving_curve_span (z : ℂ) (hz : Transcendental ℚ z)
    (H : MvPolynomial (Fin 3) ℂ) (hH : H ≠ 0)
    {C : Scheme} [C.IsSeparated] (c : C ⟶ Spec (CommRingCat.of ℂ))
    (hC : Nonempty (FinAffineCover C))
    (hm : CycleQ2MovingCurveCylinder.ProtectedInCylinderSpan z hz H c hC) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2MovingCurveCylinder.certificate_of_moving_curve_span z hz H hH c hC hm

/-- A degree-six correspondence on the chosen fiber fixing the residue by
contraction suffices when it is supported away from the principal open. -/
theorem certificate_of_supported_projector_coefficient (z : ℂ) (hz : Transcendental ℚ z)
    (H : MvPolynomial (Fin 3) ℂ) (hH : H ≠ 0) {X : Scheme} [X.IsSeparated]
    (c : X ⟶ Spec (CommRingCat.of ℂ)) (hX : Nonempty (FinAffineCover X))
    (h : CycleQ2MovingCurveProjector.HasProtectedCoefficient z hz H c hX) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2MovingCurveProjector.certificate_of_supported_coefficient z hz H hH c hX h

/-- A primitive for the difference of the two specified cubic residues recovers
the protected residue by summing over the two companion sheets. -/
theorem certificate_of_cubic_sheet_difference
    (h : ∃ η : deRhamModule CycleQ2PencilFiberBoundary.F CycleQ2CubicSheetResidue.PairAlgebra 2,
      deRhamDiff CycleQ2PencilFiberBoundary.F CycleQ2CubicSheetResidue.PairAlgebra 2 η =
        CycleQ2CubicSheetResidue.differenceForm) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2CubicSheetResidue.certificate_of_sheet_difference h

/-- The explicit rational two-form reduces the cubic route to exactness of the
remaining root difference times a three-form from the projection base. -/
theorem certificate_of_cubic_root_remainder
    (h : ∃ ξ : deRhamModule CycleQ2PencilFiberBoundary.F CycleQ2CubicSheetResidue.PairAlgebra 2,
      deRhamDiff CycleQ2PencilFiberBoundary.F CycleQ2CubicSheetResidue.PairAlgebra 2 ξ =
        CycleQ2CubicSheetResidue.rootRemainder) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2CubicSheetResidue.certificate_of_rootRemainder h

/-- The rational two-form obtained by adding the simultaneous translation correction. -/
noncomputable def cubicTranslationForm :=
  CycleQ2CubicSheetResidue.reducedSheetForm + CycleQ2CubicSheetResidue.translationCorrection

open CycleQ2CubicSheetResidue in
theorem cubicTranslationForm_diff :
    deRhamDiff CycleQ2PencilFiberBoundary.F PairAlgebra 2 cubicTranslationForm =
      differenceForm - translationRemainder := by
  rw [cubicTranslationForm, map_add, reducedSheetForm_diff, translationCorrection_diff]
  abel

/-- A primitive for the remainder after translating the three cubic roots suffices. -/
theorem certificate_of_cubic_translation_remainder
    (h : ∃ ξ : deRhamModule CycleQ2PencilFiberBoundary.F CycleQ2CubicSheetResidue.PairAlgebra 2,
      deRhamDiff CycleQ2PencilFiberBoundary.F CycleQ2CubicSheetResidue.PairAlgebra 2 ξ =
        CycleQ2CubicSheetResidue.translationRemainder) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2CubicSheetResidue.certificate_of_translationRemainder h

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
  let frame := CycleQ2SupportedFrame.frameFromColumns (K := K)
    CycleQ2NativeUpperFrame.upperClass CycleQ2NativeLowerFrame.lowerClass
  have hframe : (eval.comp onW).comp frame = f.comp (frameClass k) :=
    congrArg (fun cols => f.comp cols) (cechPatchEquiv_frame k)
  obtain ⟨hfinite, hdim⟩ := CycleQ2NativeGenericFixedH3Dimension.required_fixed_space coverT
  have := hfinite
  rw [genericFrameKernel, ← restrictClass_comp_frameClass k hk]
  apply CycleQ2SupportedFrame.ker_ne_bot_of_fixed_frame_cup c ambientToField coverP coverT
    i.opensRange W hU covW τ hτ ((hsub.trans inf_le_left).trans inf_le_left)
    ((hsub.trans inf_le_left).trans inf_le_right) (hsub.trans inf_le_right) eval frame
    (f.comp (frameClass k)) z (hz i.opensRange hU hpatch) hframe
    CycleQ2GenericOrbitAction.generator_cube
    CycleQ2NativeFrameResidue.generator_comp_frame ?_ (CycleQ2NativeUpperFrame.upperClass 0)
    CycleQ2MarkedUpperInvariance.marked_upper_fixed tr hcup
  simpa using hdim

end Assembly

/-- The remaining geometric input, isolated.

For some seed-compatible incidence data, the class of the incidence correspondence over the
test open of the parameter curve has a nonzero curve-valued cup trace against the first
upper column: the Künneth pushforward of the cup product along the canonical trace of the
generic threefold is a nonzero class in the first de Rham cohomology of the test open. The
class itself is constructed in `GeometricIncidenceAtlasClass` and the trace in
`SharedNativeTraceLinear`; this statement is the identification and nonvanishing of the
resulting trace class. -/
theorem exists_incidence_cup_trace :
    ∃ (t : Fin 3 → ℂ) (V : CycleQ2IncidenceEtaleParameter.parameterScheme.Opens)
      (C D : Scheme.{0})
      (r : C ⟶ CycleQ2LiteralIncidenceRelativeCompletion.Completion V)
      (c : C ⟶ Spec (CommRingCat.of K))
      (hc : r ≫ CycleQ2LiteralIncidenceRelativeCompletion.structureMap V =
        c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
      (j : D ⟶ C)
      (a : D ⟶ CycleQ2LiteralIncidenceRelativeSpread.Time
        CycleQ2LiteralIncidenceNormalizedSlice.toRaw V)
      (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
      (_ : IsOpenImmersion j) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : D.IsSeparated)
      (hs : SmoothOfRelativeDimension 1 (CycleQ2LiteralIncidenceRelativeSpread.curveMap
        CycleQ2LiteralIncidenceNormalizedSlice.toRaw V t))
      (coverD : Nonempty (FinAffineCover D))
      (coverT : Nonempty (FinAffineCover genericAmbient)),
      kunnethPushforward (KProdData.ofPullback (j ≫ c) ambientToField) coverD coverT
        ⟨(KProdData.ofPullback (j ≫ c) ambientToField).cover (Classical.choice coverD)
          (Classical.choice coverT)⟩ 1 6
        (CycleQ2GenericSharedCanonicalTrace.originalTrace coverT)
        (H_dR_cup (pullback.fst (j ≫ c) ambientToField ≫ (j ≫ c))
          ⟨(KProdData.ofPullback (j ≫ c) ambientToField).cover (Classical.choice coverD)
            (Classical.choice coverT)⟩ 4 3
          (CycleQ2IncidenceAtlasClass.incidenceClass V t r c hc j a ha hs coverD coverT)
          (H_dR_pullback (KProdData.h₂ (KProdData.ofPullback (j ≫ c) ambientToField))
            ⟨(KProdData.ofPullback (j ≫ c) ambientToField).cover (Classical.choice coverD)
              (Classical.choice coverT)⟩ coverT 3
            (CycleQ2NativeUpperFrame.upperClass 0))) ≠ 0 := by
  obtain ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, hD, hT, hI, hnD, hnT,
    hV, ht, reg, seed, v, hv, h⟩ := CycleQ2IncidenceCupGlobal.exists_marked_cup_test
  refine ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, hD, hT, ?_⟩
  suffices hgeo : CycleQ2IncidenceCupGlobal.GenericVertical V t r c hc j a ha ∧
      CycleQ2IncidenceCupGlobal.AtlasPullback V t r c hc j a ha hs v hv
        (AlgebraicClosure (CycleQ2CurveGenericSections.GenericField c)) by
    have hn := h hgeo.1 hgeo.2
    unfold CycleQ2IncidenceCupFormula.theta at hn
    exact hn
  -- Each component must meet the unramified chart, and the pulled
  -- incidence row must agree with an atlas row up to a Čech boundary.
  sorry

/-- A degree-four class on the product of a parameter scheme with the generic threefold that
vanishes over a neighbourhood of the chart function point and has a nonzero averaged
curve-valued cup trace against the first upper column. The class is the incidence class
over the test open of the parameter curve and the functional is the canonical trace of the
generic threefold, which is invariant under the order-three action; the vanishing off the
graph is proved, and the nonvanishing of the trace class is the remaining input
`exists_incidence_cup_trace`. -/
theorem exists_supported_product_class :
    ∃ (P : Scheme) (_ : P.IsSeparated) (c : P ⟶ Spec (CommRingCat.of K))
      (coverP : Nonempty (FinAffineCover P)) (coverT : Nonempty (FinAffineCover genericAmbient))
      (O : genericAmbient.Opens)
      (z : H_dR (pullback.fst c ambientToField ≫ c)
        ⟨(KProdData.ofPullback c ambientToField).cover (Classical.choice coverP)
          (Classical.choice coverT)⟩ 4)
      (tr : H_dR ambientToField coverT 6 →ₗ[K] K),
      Set.range CycleQ2GenericGraphFunctionStalk.functionPoint ⊆ (O : Set genericAmbient) ∧
      (∀ (U : genericAmbient.Opens) (hU : IsAffineOpen U), U ≤ O →
        H_dR_pullback (KProdHom.ofRestrictRight (KProdData.ofPullback c ambientToField) U).hP
          ⟨(KProdData.restrictRight (KProdData.ofPullback c ambientToField) U).cover
            (Classical.choice coverP) (FinAffineCover.ofIsAffineOpen hU)⟩
          ⟨(KProdData.ofPullback c ambientToField).cover (Classical.choice coverP)
            (Classical.choice coverT)⟩ 4 z = 0) ∧
      kunnethPushforward (KProdData.ofPullback c ambientToField) coverP coverT
        ⟨(KProdData.ofPullback c ambientToField).cover (Classical.choice coverP)
          (Classical.choice coverT)⟩ 1 6
        (tr.comp (CycleQ2SupportedFrame.orderThreeAverage
          (H_dR_pullback CycleQ2GenericOrbitAction.generator_over coverT coverT 6)))
        (H_dR_cup (pullback.fst c ambientToField ≫ c)
          ⟨(KProdData.ofPullback c ambientToField).cover (Classical.choice coverP)
            (Classical.choice coverT)⟩ 4 3 z
          (H_dR_pullback (KProdData.h₂ (KProdData.ofPullback c ambientToField))
            ⟨(KProdData.ofPullback c ambientToField).cover (Classical.choice coverP)
              (Classical.choice coverT)⟩ coverT 3
            (CycleQ2NativeUpperFrame.upperClass 0))) ≠ 0 := by
  obtain ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hD, hs, coverD, coverT, hcup⟩ :=
    exists_incidence_cup_trace
  obtain ⟨A, hpoint, hoff⟩ :=
    CycleQ2SeedCompatibleClosureClass.full_product_avoiding V t r c hc j a ha hs
  refine ⟨D, hD, j ≫ c, coverD, coverT, A,
    CycleQ2IncidenceAtlasClass.incidenceClass V t r c hc j a ha hs coverD coverT,
    CycleQ2GenericSharedCanonicalTrace.originalTrace coverT, hpoint,
    fun U hU hUA ↦ CycleQ2IncidenceAtlasClass.incidenceClass_restrict_eq_zero V t r c hc j a ha
      hs coverD coverT A hoff U hU hUA, ?_⟩
  rw [CycleQ2GenericSharedTraceAction.originalTrace_comp_average coverT]
  exact hcup

/-- The 66 global residue classes restrict to the native frame on the common orbit patch.
A supported product class with nonzero curve-valued cup trace gives a relation after
restriction. -/
theorem genericFrameKernel_ne_bot : genericFrameKernel ≠ ⊥ := by
  obtain ⟨P, hP, c, coverP, coverT, O, z, tr, hpoint, hz, hcup⟩ := exists_supported_product_class
  exact genericFrameKernel_ne_bot_of_product_class c coverP coverT O hpoint z hz tr hcup

end NativeFixedSpace

theorem missing_geometric_existence :
    CycleQ2Nonconstructive.AffineResidueFormExact :=
  CycleQ2ArithmeticKernelSimplicity.protected_exact_of_genericFrameKernel_ne_bot
    genericFrameKernel_ne_bot

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2AffineExactness.protected_certificate_of_exact_residueSourceForm
    missing_geometric_existence

end Submission

#print axioms CycleQ2NativeFrameResidue.exists_marked_coefficient
#print axioms CycleQ2NativeFrameResidue.marked_cup_coefficient
#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv
#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv_lowerClass
#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv_upperClass
#print axioms CycleQ2NativeFrameResidue.cechPatchEquiv_frame
#print axioms CycleQ2SupportedFrame.comp_frameFromColumns
#print axioms Submission.certificate_of_weighted_divisor_support
#print axioms Submission.certificate_of_projective_divisor_support
#print axioms Submission.certificate_of_transcendental_pencil_boundary
#print axioms Submission.exists_incidence_cup_trace
#print axioms Submission.genericFrameKernel_ne_bot
#print axioms Submission.certificate
