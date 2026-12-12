import Proposal.GeometricMarkedNativeTrace
import Proposal.NativeStructureTraceLinear

/-!
# The existing native canonical trace on the shared linear de Rham carrier

Elaborated and kernel checked with the pinned toolchain (one statement repaired with
Claude assistance).

The relative volume, all projective overlap identities, the native trace,
and its two boundary cancellations already exist at the pinned commit.
This file does not replace them. It proves scalar compatibility after the
actual ordinary-to-intrinsic section map, then descends the same functional
through the shared total complex. No nonzero graph-cup hypothesis or new
trace-normalization choice is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SharedNativeTraceLinear

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2HodgeCanonicalChartVolumes (affineFrame affineFrame_apply coordinate_affine)
open CycleQ2HodgeCubicIntrinsicForms (face_affine)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2IntrinsicOrdinaryExterior (toSheaf toSheaf_bijective)
open CycleQ2IntrinsicDeRhamSheaves (sheafForms differential)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2MarkedTopClass

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

local instance sectionAlgebra (W : (threefold φ).Opens) : Algebra K Γ(threefold φ,W) :=
  (sectionCoefficients (toBase φ) W).toAlgebra

/-- Scalar compatibility of the actual carrier change from `Sec` to
the original scheme sections. The displayed action is the structural one. -/
private theorem lift_smul (W : (threefold φ).Opens) (a : K)
    (ω : deRhamSec (toBase φ) W 3) (c : Γ(threefold φ,W))
    (v : deRhamModule K Γ(threefold φ,W) 3)
    (hc : CycleQ2NativeCarrierTransport.lift (toBase φ) 3 W ω = c • v) :
    CycleQ2NativeCarrierTransport.lift (toBase φ) 3 W (a • ω) = (a • c) • v := by
  have h := (deRhamMap
    (CycleQ2NativeCarrierTransport.canonicalRingEquiv (toBase φ) W).toAlgHom 3).map_smul a ω
  have hc' : deRhamMap
      (CycleQ2NativeCarrierTransport.canonicalRingEquiv (toBase φ) W).toAlgHom 3 ω = c • v := hc
  rw [hc'] at h
  exact h.trans (smul_assoc a c v).symm

/-- The coefficient of a shared ordinary form in the actual projectively
oriented native frame is linear over the original structural field. -/
def affineCoefficient (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (hW : IsAffineOpen W) :
    deRhamSec (toBase φ) W 3 →ₗ[K] Γ(threefold φ,W) where
  toFun ω := (affineFrame φ hg i W hi hW).symm
    (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 W ω)
  map_add' ω η :=
    ((affineFrame φ hg i W hi hW).symm.toAddMonoidHom.comp
      (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 W)).map_add ω η
  map_smul' a ω := by
    let c := (affineFrame φ hg i W hi hW).symm
      (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 W ω)
    let v := (-1 : Γ(threefold φ,W))^i.val •
      exteriorPullback (CycleQ2HodgeCanonicalChartVolumes.sectionMap φ i W hi) 3
        (volume (polynomial φ i) (hg i))
    have hc : CycleQ2NativeCarrierTransport.lift (toBase φ) 3 W ω = c • v := by
      apply (toSheaf_bijective (toBase φ) 3 3 hW).injective
      change CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 W ω =
        (toSheaf (toBase φ) 3 3).app (op W) (c • v)
      rw [← affineFrame_apply φ hg i W hi hW c]
      exact ((affineFrame φ hg i W hi hW).apply_symm_apply _).symm
    apply (affineFrame φ hg i W hi hW).injective
    rw [AddEquiv.apply_symm_apply,affineFrame_apply]
    change (toSheaf (toBase φ) 3 3).app (op W)
        (CycleQ2NativeCarrierTransport.lift (toBase φ) 3 W (a • ω)) =
      (toSheaf (toBase φ) 3 3).app (op W) ((a • c) • v)
    apply congrArg ((toSheaf (toBase φ) 3 3).app (op W))
    exact lift_smul φ W a ω c v hc

@[simp] theorem affineCoefficient_apply (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (hW : IsAffineOpen W)
    (ω : deRhamSec (toBase φ) W 3) :
    affineCoefficient φ hg i W hi hW ω =
      (affineFrame φ hg i W hi hW).symm
        (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 W ω) := rfl

/-- The common intersection of the four weight-one charts. -/
abbrev Torus := Finset.univ.inf (coordinateOpen φ)

variable (hm : φ vertexCoefficient = 1)

/-- The already published native torus functional, now read on the
actual shared ordinary carrier and bundled as a field-linear map. -/
def torusTrace : deRhamSec (toBase φ) (Torus φ) 3 →ₗ[K] K :=
  (CycleQ2NativeStructureTraceLinear.structureTraceLinear φ (monicUnit φ hm)).comp
    (affineCoefficient φ hg 0 (Torus φ) (Finset.inf_le (Finset.mem_univ 0))
      (face_affine φ 0 Finset.univ (Finset.mem_univ 0)))

/-- This is exactly the original native section trace after the original
ordinary-to-intrinsic map; no alternative detector is substituted. -/
theorem torusTrace_native (ω : deRhamSec (toBase φ) (Torus φ) 3) :
    torusTrace φ hg hm ω =
      CycleQ2HodgeMonicCanonicalTrace.sectionTrace φ hm hg
        (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 (Torus φ) ω) := rfl

theorem torusTrace_differential (ω : deRhamSec (toBase φ) (Torus φ) 2) :
    torusTrace φ hg hm (deRhamDiff K (Sec (toBase φ) (Torus φ)) 2 ω) = 0 := by
  rw [torusTrace_native,← CycleQ2NativeCarrierTransport.sectionMap_diff]
  exact CycleQ2HodgeMonicCanonicalTrace.sectionTrace_differential φ hm hg _

/-- The original four weight-one affine opens, with no chosen refinement. -/
def coordinateCover : FinAffineCover (threefold φ) where
  m := 4
  open_ := coordinateOpen φ
  isAffine := coordinate_affine φ
  covers := coordinateOpens_cover φ (monicUnit φ hm)

/-- The coordinate cover, under the short name used by the trace statements. -/
abbrev V := coordinateCover φ hm

/-- The ordered quadruple of all four charts. -/
abbrev I : Fin 4 → Fin (V φ hm).m := id

/-- The restriction to the native finite-set intersection uses the exact
ordered-to-native map already used by `MarkedTopClass.orderedTrace`. -/
def orderedSectionTrace : deRhamSec (toBase φ) ((V φ hm).inter (I φ hm)) 3 →ₗ[K] K :=
  (torusTrace φ hg hm).comp
    (deRhamSecRes (toBase φ) (top_le_ordered (V φ hm).open_ (I φ hm)) 3)

theorem orderedSectionTrace_native
    (ω : deRhamSec (toBase φ) ((V φ hm).inter (I φ hm)) 3) :
    orderedSectionTrace φ hg hm ω =
      orderedTrace (V φ hm).open_ (I φ hm)
        (CycleQ2HodgeMonicCanonicalTrace.sectionTrace φ hm hg)
        (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3
          ((V φ hm).inter (I φ hm)) ω) := by
  change torusTrace φ hg hm (deRhamSecRes (toBase φ) _ 3 ω) = _
  rw [torusTrace_native]
  exact congrArg (CycleQ2HodgeMonicCanonicalTrace.sectionTrace φ hm hg)
    (CycleQ2NativeCarrierTransport.sectionMap_restrict (toBase φ) 3
      (top_le_ordered (V φ hm).open_ (I φ hm)) 3 ω).symm

theorem orderedSectionTrace_differential
    (ω : deRhamSec (toBase φ) ((V φ hm).inter (I φ hm)) 2) :
    orderedSectionTrace φ hg hm
      (deRhamDiff K (Sec (toBase φ) ((V φ hm).inter (I φ hm))) 2 ω) = 0 := by
  change torusTrace φ hg hm (deRhamSecRes (toBase φ) _ 3
    (deRhamDiff K (Sec (toBase φ) ((V φ hm).inter (I φ hm))) 2 ω)) = 0
  rw [deRhamMap_diff]
  exact torusTrace_differential φ hg hm _

theorem orderedSectionTrace_face (a : Fin 4)
    (ω : deRhamSec (toBase φ) ((V φ hm).inter ((I φ hm) ∘ a.succAbove)) 3) :
    orderedSectionTrace φ hg hm
      (deRhamSecRes (toBase φ) (opensInter_le_face (V φ hm).open_ (I φ hm) a) 3 ω) = 0 := by
  rw [orderedSectionTrace_native]
  rw [← CycleQ2NativeCarrierTransport.sectionMap_restrict]
  exact orderedTrace_restrict (V φ hm).open_ (I φ hm)
    (CycleQ2HodgeMonicCanonicalTrace.sectionTrace φ hm hg)
    (CycleQ2HodgeMonicCanonicalTrace.sectionTrace_boundary φ hm hg) a _

local instance separated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

/-- The total Čech–de Rham complex of the coordinate cover. -/
abbrev C := cechDeRhamComplex (toBase φ) (V φ hm)

/-- Evaluate the actual `(3,3)` coefficient on the ordered tuple `0123`. -/
def totalTrace : (C φ hm).obj 6 →ₗ[K] K where
  toFun z := orderedSectionTrace φ hg hm (z 3 3 ⟨rfl⟩ (I φ hm))
  map_add' x y := (orderedSectionTrace φ hg hm).map_add _ _
  map_smul' a x := (orderedSectionTrace φ hg hm).map_smul a _

theorem totalTrace_boundary (y : (C φ hm).obj 5) :
    totalTrace φ hg hm ((C φ hm).d 5 y) = 0 :=
  trace_top_boundary (toBase φ) (V φ hm) (I φ hm)
    (orderedSectionTrace φ hg hm).toAddMonoidHom
    (orderedSectionTrace_differential φ hg hm)
    (orderedSectionTrace_face φ hg hm) y

private def cycleTrace : (C φ hm).cycles 6 →ₗ[K] K :=
  (totalTrace φ hg hm).comp ((C φ hm).cycles 6).subtype

private theorem cycleTrace_boundary : (C φ hm).boundariesInCycles 6 ≤
    LinearMap.ker (cycleTrace φ hg hm) := by
  intro z hz
  change z.1 ∈ (C φ hm).boundaries 6 at hz
  obtain ⟨y,hy⟩ := hz
  change (C φ hm).d 5 y = z.1 at hy
  change totalTrace φ hg hm z.1 = 0
  rw [← hy]
  exact totalTrace_boundary φ hg hm y

/-- The field-linear trace of the same native coefficient on the
actual shared total-complex cohomology. -/
def coordinateCohomologyTrace : (C φ hm).H 6 →ₗ[K] K :=
  ((C φ hm).boundariesInCycles 6).liftQ
    (cycleTrace φ hg hm) (cycleTrace_boundary φ hg hm)

@[simp] theorem coordinateCohomologyTrace_mkH
    (z : (C φ hm).obj 6) (hz : (C φ hm).d 6 z = 0) :
    coordinateCohomologyTrace φ hg hm ((C φ hm).mkH 6 z hz) =
      totalTrace φ hg hm z := rfl

/-- The same trace on the cover-independent shared `H_dR` carrier. -/
def deRhamTrace (cov : Nonempty (FinAffineCover (threefold φ))) :
    H_dR (toBase φ) cov 6 →ₗ[K] K :=
  (coordinateCohomologyTrace φ hg hm).comp
    (H_dR_equiv (toBase φ) cov (V φ hm) 6).symm.toLinearMap

theorem deRhamTrace_represented (cov : Nonempty (FinAffineCover (threefold φ)))
    (z : (C φ hm).obj 6) (hz : (C φ hm).d 6 z = 0) :
    deRhamTrace φ hg hm cov
      (H_dR_equiv (toBase φ) cov (V φ hm) 6 ((C φ hm).mkH 6 z hz)) =
    orderedTrace (V φ hm).open_ (I φ hm)
      (CycleQ2HodgeMonicCanonicalTrace.sectionTrace φ hm hg)
      (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3
        ((V φ hm).inter (I φ hm)) (z 3 3 ⟨rfl⟩ (I φ hm))) := by
  change coordinateCohomologyTrace φ hg hm
    ((H_dR_equiv (toBase φ) cov (V φ hm) 6).symm
      (H_dR_equiv (toBase φ) cov (V φ hm) 6 ((C φ hm).mkH 6 z hz))) = _
  rw [LinearEquiv.symm_apply_apply,coordinateCohomologyTrace_mkH]
  exact orderedSectionTrace_native φ hg hm _

end CycleQ2SharedNativeTraceLinear

namespace CycleQ2GenericSharedCanonicalTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff explicit_projective_smooth)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)

/-- Smoothness of the monic generic model, under one name for every statement about its trace. -/
local instance modelSmooth : SmoothOfRelativeDimension 3 (toBase coeff) :=
  explicit_projective_smooth

/-- Separatedness of the generic ambient threefold, under one name for every statement about
its trace. -/
local instance ambientSeparated : genericAmbient.IsSeparated := ambient_separated

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

/-- Specialization uses exactly the published generic section trace. -/
theorem modelTorusTrace_native
    (ω : deRhamSec (toBase coeff)
      (Finset.univ.inf (CycleQ2GeometricHodgeThreefold.coordinateOpen coeff)) 3) :
    CycleQ2SharedNativeTraceLinear.torusTrace coeff normalGradient_span genericCoeff_vertex ω =
      CycleQ2GenericHodgeCanonicalTrace.torusSectionTrace
        (CycleQ2NativeCarrierTransport.sectionMap (toBase coeff) 3 3 _ ω) := by
  rw [CycleQ2SharedNativeTraceLinear.torusTrace_native,
    CycleQ2HodgeMonicCanonicalTrace.sectionTrace_eq]
  rfl

/-- The actual four weight-one opens of the actual generic member. -/
def hasCoordinateCover : Nonempty (FinAffineCover (threefold coeff)) :=
  ⟨CycleQ2SharedNativeTraceLinear.coordinateCover coeff genericCoeff_vertex⟩

/-- The actual native coefficient functional on the model's shared
degree-six de Rham group, with its structural coefficient-field linearity. -/
def modelTrace : H_dR (toBase coeff) hasCoordinateCover 6 →ₗ[K] K :=
  CycleQ2SharedNativeTraceLinear.deRhamTrace coeff normalGradient_span
    genericCoeff_vertex hasCoordinateCover

/-- Transport to the exact generic ambient scheme and to any cover carrier
used by `Solution.hgeometry`, using its original coefficient-preserving
scheme isomorphism. -/
def originalTrace (cov : Nonempty (FinAffineCover genericAmbient)) :
    H_dR ambientToField cov 6 →ₗ[K] K :=
  modelTrace.comp (H_dR_pullback genericHodgeIso_over hasCoordinateCover cov 6)

/-- The transported trace as a composite of linear maps. -/
theorem originalTrace_eq (cov : Nonempty (FinAffineCover genericAmbient)) :
    originalTrace cov =
      modelTrace.comp (H_dR_pullback genericHodgeIso_over hasCoordinateCover cov 6) := rfl

theorem originalTrace_model (cov : Nonempty (FinAffineCover genericAmbient))
    (x : H_dR ambientToField cov 6) :
    originalTrace cov x =
      modelTrace (H_dR_pullback genericHodgeIso_over hasCoordinateCover cov 6 x) := rfl

end CycleQ2GenericSharedCanonicalTrace
