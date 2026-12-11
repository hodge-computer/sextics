import Proposal.SharedNativeTraceLinear
import Proposal.NativeActualVolumeAction
import Proposal.NativeStructureTraceAction
import Proposal.GeometricRelativeHodgePullback
import Proposal.GeometricGenericOrbitAction
import Proposal.SchemeIsoFixedDeRham
import Proposal.GeometricSupportedUpperRank

/-!
# Cyclic invariance of the actual shared canonical trace

Elaborated and kernel checked with the pinned toolchain.

The coefficient below is the published affineFrame coefficient after the
original ordinary-to-intrinsic carrier map. Its expansion is proved by the
actual affine frame and the injective ordinary carrier equivalence. Under
the original scheme action the residue contributes z² and the native
structure trace contributes z. Thus the actual trace is invariant because
z³ = 1. Restriction and cohomology use the original shared pullback maps.
No trace-equivariance or coefficient-comparison premise is introduced.

The statements for the generic member are identities of linear functionals. Stated on
classes, they made the kernel unfold the trace itself, because the coefficient field of the
generic member carries its ring structure along a different instance path than the general
statements do; an identity of linear maps is compared argument by argument instead.

Prepared with OpenAI ChatGPT assistance; the linear-map form of the generic statements and
one proof step were written with Claude assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeSharedTraceAction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2HodgeCanonicalChartVolumes (affineFrame affineFrame_apply sectionMap)
open CycleQ2HodgeCubicIntrinsicForms (face_affine)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2IntrinsicOrdinaryExterior (toSheaf toSheaf_bijective)
open CycleQ2NativeRelativeCarrier (canonicalRingEquiv lift lift_bijective)
open CycleQ2NativeActualVolumeAction (sharedVolume sharedVolume_native sharedVolume_pullback)
open CycleQ2SharedNativeTraceLinear
  (affineCoefficient affineCoefficient_apply torusTrace coordinateCover orderedSectionTrace
    totalTrace coordinateCohomologyTrace coordinateCohomologyTrace_mkH deRhamTrace Torus V I C)
open CycleQ2GenericOrbitAction (modelIso model_over model_preimage_coordinate)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  (hm : φ vertexCoefficient = 1)
  [SmoothOfRelativeDimension 3 (toBase φ)]

local instance sectionAlgebra (W : (threefold φ).Opens) : Algebra K Γ(threefold φ,W) :=
  (sectionCoefficients (toBase φ) W).toAlgebra

private theorem lift_smul_sharedVolume (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ 0) (c : Sec (toBase φ) W) :
    lift (toBase φ) 3 W (c • sharedVolume φ (hg 0) W hi) =
      canonicalRingEquiv (toBase φ) W c •
        exteriorPullback (sectionMap φ 0 W hi) 3 (volume (polynomial φ 0) (hg 0)) := by
  change deRhamMap (canonicalRingEquiv (toBase φ) W).toAlgHom 3
      (c • sharedVolume φ (hg 0) W hi) = _
  rw [deRhamMap_smul]
  change canonicalRingEquiv (toBase φ) W c •
    lift (toBase φ) 3 W (sharedVolume φ (hg 0) W hi) = _
  rw [sharedVolume_native]

/-- The actual ordinary form is its actual affine-frame coefficient times
the original chart-zero residue. This uses both published carrier maps. -/
theorem affineCoefficient_expansion (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ 0) (hW : IsAffineOpen W)
    (ω : deRhamSec (toBase φ) W 3) :
    ω = (canonicalRingEquiv (toBase φ) W).symm
        (affineCoefficient φ hg 0 W hi hW ω) • sharedVolume φ (hg 0) W hi := by
  apply (lift_bijective (toBase φ) 3 W).injective
  rw [lift_smul_sharedVolume, AlgEquiv.apply_symm_apply]
  apply (toSheaf_bijective (toBase φ) 3 3 hW).injective
  change CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 W ω =
    (toSheaf (toBase φ) 3 3).app (op W)
      (affineCoefficient φ hg 0 W hi hW ω •
        exteriorPullback (sectionMap φ 0 W hi) 3 (volume (polynomial φ 0) (hg 0)))
  have he := (affineFrame φ hg 0 W hi hW).apply_symm_apply
    (CycleQ2NativeCarrierTransport.sectionMap (toBase φ) 3 3 W ω)
  rw [affineFrame_apply] at he
  simpa only [affineCoefficient_apply, Fin.val_zero, pow_zero, one_smul] using he.symm

/-- Conversely, the same affine coefficient recovers the scalar of an
ordinary multiple of the actual residue. -/
theorem affineCoefficient_smul_sharedVolume (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ 0) (hW : IsAffineOpen W)
    (c : Sec (toBase φ) W) :
    affineCoefficient φ hg 0 W hi hW (c • sharedVolume φ (hg 0) W hi) =
      canonicalRingEquiv (toBase φ) W c := by
  rw [affineCoefficient_apply]
  apply (affineFrame φ hg 0 W hi hW).injective
  rw [AddEquiv.apply_symm_apply, affineFrame_apply]
  change (toSheaf (toBase φ) 3 3).app (op W)
      (lift (toBase φ) 3 W (c • sharedVolume φ (hg 0) W hi)) =
    (toSheaf (toBase φ) 3 3).app (op W)
      (canonicalRingEquiv (toBase φ) W c •
        ((-1 : Γ(threefold φ,W))^(0 : Fin 4).val •
          exteriorPullback (sectionMap φ 0 W hi) 3 (volume (polynomial φ 0) (hg 0))))
  rw [lift_smul_sharedVolume]
  simp only [Fin.val_zero, pow_zero, one_smul]

variable (z : K) (hz : z ^ 3 = 1)

private theorem carrier_pullback (W : (threefold φ).Opens)
    (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W) (c : Γ(threefold φ,W)) :
    canonicalRingEquiv (toBase φ) W
        (secPullback (model_over φ z hz) hτW
          ((canonicalRingEquiv (toBase φ) W).symm c)) =
      ((modelIso φ z hz).hom.appLE W W hτW).hom c := rfl

/-- Covariance of the actual coefficient in the original section ring.
The factor z² is proved from the actual residue pullback, not assumed. -/
theorem affineCoefficient_pullback (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ 0) (hW : IsAffineOpen W)
    (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W)
    (ω : deRhamSec (toBase φ) W 3) :
    affineCoefficient φ hg 0 W hi hW
        (deRhamMap (secPullback (model_over φ z hz) hτW) 3 ω) =
      z ^ 2 • ((modelIso φ z hz).hom.appLE W W hτW).hom
        (affineCoefficient φ hg 0 W hi hW ω) := by
  let c := (canonicalRingEquiv (toBase φ) W).symm
    (affineCoefficient φ hg 0 W hi hW ω)
  let τ := secPullback (model_over φ z hz) hτW
  calc
    _ = affineCoefficient φ hg 0 W hi hW
        (deRhamMap τ 3 (c • sharedVolume φ (hg 0) W hi)) :=
      congrArg (fun η => affineCoefficient φ hg 0 W hi hW (deRhamMap τ 3 η))
        (affineCoefficient_expansion φ hg W hi hW ω)
    _ = affineCoefficient φ hg 0 W hi hW
        (τ c • (z ^ 2 • sharedVolume φ (hg 0) W hi)) := by
      rw [deRhamMap_smul, sharedVolume_pullback]
    _ = z ^ 2 • canonicalRingEquiv (toBase φ) W (τ c) := by
      rw [smul_comm (τ c) (z ^ 2), map_smul, affineCoefficient_smul_sharedVolume]
    _ = _ := by
      exact congrArg (fun a : Γ(threefold φ,W) => z ^ 2 • a)
        (carrier_pullback φ z hz W hτW (affineCoefficient φ hg 0 W hi hW ω))

/-- The coefficient factor z² and the independently computed structure
trace factor z cancel on the actual torus because z³ = 1. -/
theorem torusTrace_pullback (ω : deRhamSec (toBase φ) (Torus φ) 3) :
    torusTrace φ hg hm
        (deRhamMap (secPullback (model_over φ z hz)
          (CycleQ2NativeStructureTraceAction.preimage_face φ z hz Finset.univ).ge) 3 ω) =
      torusTrace φ hg hm ω := by
  change CycleQ2NativeStructureTraceLinear.structureTraceLinear φ (monicUnit φ hm)
      (affineCoefficient φ hg 0 (Torus φ) (Finset.inf_le (Finset.mem_univ 0))
        (face_affine φ 0 Finset.univ (Finset.mem_univ 0))
        (deRhamMap (secPullback (model_over φ z hz)
          (CycleQ2NativeStructureTraceAction.preimage_face φ z hz Finset.univ).ge) 3 ω)) = _
  rw [affineCoefficient_pullback, map_smul]
  change z ^ 2 • CycleQ2HodgeTwistTorusChart.structureTopSectionTrace φ (monicUnit φ hm)
      (CycleQ2NativeStructureTraceAction.facePull φ z hz Finset.univ
        (affineCoefficient φ hg 0 (Torus φ) _ _ ω)) =
    CycleQ2HodgeTwistTorusChart.structureTopSectionTrace φ (monicUnit φ hm)
      (affineCoefficient φ hg 0 (Torus φ) _ _ ω)
  rw [CycleQ2NativeStructureTraceAction.structureTrace_pullback,
    smul_eq_mul, ← mul_assoc, ← pow_succ, hz, one_mul]

private theorem forms_pullback_restrict (U W : (threefold φ).Opens) (h : W ≤ U)
    (hτU : U ≤ (modelIso φ z hz).hom ⁻¹ᵁ U)
    (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W)
    (ω : deRhamSec (toBase φ) U 3) :
    deRhamSecRes (toBase φ) h 3
        (deRhamMap (secPullback (model_over φ z hz) hτU) 3 ω) =
      deRhamMap (secPullback (model_over φ z hz) hτW) 3
        (deRhamSecRes (toBase φ) h 3 ω) := by
  have he : (secRes (toBase φ) h).comp (secPullback (model_over φ z hz) hτU) =
      (secPullback (model_over φ z hz) hτW).comp (secRes (toBase φ) h) := by
    ext s
    exact (CycleQ2ChartSectionPullback.restriction_square (modelIso φ z hz).hom
      h hτU h hτW s).symm
  change ((deRhamMap _ 3).comp (deRhamMap _ 3)) ω =
    ((deRhamMap _ 3).comp (deRhamMap _ 3)) ω
  rw [← deRhamMap_comp, ← deRhamMap_comp, he]

theorem coordinate_stable (i : Fin 4) :
    coordinateOpen φ i ≤ (modelIso φ z hz).hom ⁻¹ᵁ coordinateOpen φ i :=
  (model_preimage_coordinate φ z hz i).ge

theorem ordered_stable :
    (V φ hm).inter (I φ hm) ≤
      (modelIso φ z hz).hom ⁻¹ᵁ (V φ hm).inter (I φ hm) :=
  CycleQ2RelativeHodgePullback.inter_le (V φ hm).open_ (V φ hm).open_ id
    (coordinate_stable φ z hz) (I φ hm)

/-- Restriction to the original native torus commutes with the actual
ordinary pullback on the ordered intersection. -/
theorem orderedSectionTrace_pullback
    (ω : deRhamSec (toBase φ) ((V φ hm).inter (I φ hm)) 3) :
    orderedSectionTrace φ hg hm
        (deRhamMap (secPullback (model_over φ z hz) (ordered_stable φ hm z hz)) 3 ω) =
      orderedSectionTrace φ hg hm ω := by
  change torusTrace φ hg hm
      (deRhamSecRes (toBase φ)
        (CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm)) 3
        (deRhamMap (secPullback (model_over φ z hz) (ordered_stable φ hm z hz)) 3 ω)) = _
  rw [forms_pullback_restrict φ z hz _ _
    (CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm))
    (ordered_stable φ hm z hz)
    (CycleQ2NativeStructureTraceAction.preimage_face φ z hz Finset.univ).ge]
  exact torusTrace_pullback φ hg hm z hz _

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

/-- Invariance on the actual degree-six total cochains, under the original
coordinate-cover instance of pullbackChainMap. -/
theorem totalTrace_pullback (c : (C φ hm).obj 6) :
    totalTrace φ hg hm
        ((pullbackChainMap (model_over φ z hz) (V φ hm) (V φ hm) id
          (coordinate_stable φ z hz)).f 6 c) = totalTrace φ hg hm c := by
  change orderedSectionTrace φ hg hm
    (deRhamMap (secPullback (model_over φ z hz) (ordered_stable φ hm z hz)) 3
      (c 3 3 ⟨rfl⟩ (I φ hm))) = _
  exact orderedSectionTrace_pullback φ hg hm z hz _

/-- Descent through the same quotient already used to define the native
trace on the shared cohomology carrier. -/
theorem coordinateCohomologyTrace_pullback (x : (C φ hm).H 6) :
    coordinateCohomologyTrace φ hg hm
        ((pullbackChainMap (model_over φ z hz) (V φ hm) (V φ hm) id
          (coordinate_stable φ z hz)).mapH 6 x) = coordinateCohomologyTrace φ hg hm x := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change coordinateCohomologyTrace φ hg hm
        ((pullbackChainMap (model_over φ z hz) (V φ hm) (V φ hm) id
          (coordinate_stable φ z hz)).mapH 6 ((C φ hm).mkH 6 c.1 c.2)) =
      coordinateCohomologyTrace φ hg hm ((C φ hm).mkH 6 c.1 c.2)
    refine (congrArg (coordinateCohomologyTrace φ hg hm)
      (KChainMap.mapH_mkH (pullbackChainMap (model_over φ z hz) (V φ hm) (V φ hm) id
        (coordinate_stable φ z hz)) 6 c.1 c.2)).trans ?_
    refine (coordinateCohomologyTrace_mkH φ hg hm _ _).trans ?_
    refine Eq.trans ?_ (coordinateCohomologyTrace_mkH φ hg hm c.1 c.2).symm
    exact totalTrace_pullback φ hg hm z hz c.1

/-- The original cover-independent pullback preserves the actual shared
canonical trace on any cover witness. -/
theorem deRhamTrace_pullback (cov : Nonempty (FinAffineCover (threefold φ)))
    (x : H_dR (toBase φ) cov 6) :
    deRhamTrace φ hg hm cov (H_dR_pullback (model_over φ z hz) cov cov 6 x) =
      deRhamTrace φ hg hm cov x := by
  rw [H_dR_pullback_eq_pullbackChainMap (model_over φ z hz)
    cov cov (V φ hm) (V φ hm) id (coordinate_stable φ z hz) 6]
  change coordinateCohomologyTrace φ hg hm
      ((H_dR_equiv (toBase φ) cov (V φ hm) 6).symm
        ((H_dR_equiv (toBase φ) cov (V φ hm) 6)
          ((pullbackChainMap (model_over φ z hz) (V φ hm) (V φ hm) id
            (coordinate_stable φ z hz)).mapH 6
              ((H_dR_equiv (toBase φ) cov (V φ hm) 6).symm x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact coordinateCohomologyTrace_pullback φ hg hm z hz _

/-- The same invariance as an identity of linear functionals. Statements about the generic
member are derived from this form, in which no functional is applied to a class. -/
theorem deRhamTrace_comp_pullback (cov : Nonempty (FinAffineCover (threefold φ))) :
    (deRhamTrace φ hg hm cov).comp (H_dR_pullback (model_over φ z hz) cov cov 6) =
      deRhamTrace φ hg hm cov :=
  LinearMap.ext fun x ↦
    (LinearMap.comp_apply _ _ x).trans (deRhamTrace_pullback φ hg hm z hz cov x)

end CycleQ2NativeSharedTraceAction

namespace CycleQ2GenericSharedTraceAction

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff explicit_projective_smooth)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2GenericOrbitAction
  (primitive primitive_root modelIso model_over generator generator_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover modelTrace originalTrace)

attribute [local instance] CycleQ2GenericSharedCanonicalTrace.modelSmooth
  CycleQ2GenericSharedCanonicalTrace.ambientSeparated CycleQ2SharedNativeTraceLinear.separated

private theorem action_intertwines :
    genericHodgeIso.hom ≫ generator.hom =
      (modelIso coeff primitive primitive_root.pow_eq_one).hom ≫ genericHodgeIso.hom := by
  change genericHodgeIso.hom ≫ (genericHodgeIso.inv ≫ _ ≫ genericHodgeIso.hom) = _
  rw [Iso.hom_inv_id_assoc]

/-- A functional fixed by an endomorphism is fixed by its order-three average. -/
theorem comp_orderThreeAverage {k : Type} {V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V]
    (g : V →ₗ[k] V) (pair : V →ₗ[k] k) (hf : pair.comp g = pair) :
    pair.comp (CycleQ2SupportedFrame.orderThreeAverage g) = pair :=
  LinearMap.ext fun x ↦
    (LinearMap.comp_apply _ _ x).trans (CycleQ2SupportedFrame.orderThreeAverage_pair g pair hf x)

/-- The model automorphism preserves the trace of the monic generic model. -/
theorem modelTrace_comp_pullback :
    modelTrace.comp (H_dR_pullback (model_over coeff primitive primitive_root.pow_eq_one)
      hasCoordinateCover hasCoordinateCover 6) = modelTrace :=
  CycleQ2NativeSharedTraceAction.deRhamTrace_comp_pullback coeff normalGradient_span
    genericCoeff_vertex primitive primitive_root.pow_eq_one hasCoordinateCover

/-- Pullback along the comparison isomorphism intertwines the original incidence-fiber action
with the model automorphism. The identity is proved for the original scheme maps. -/
theorem pullback_intertwines (cov : Nonempty (FinAffineCover genericAmbient)) :
    (H_dR_pullback genericHodgeIso_over hasCoordinateCover cov 6).comp
        (H_dR_pullback generator_over cov cov 6) =
      (H_dR_pullback (model_over coeff primitive primitive_root.pow_eq_one)
        hasCoordinateCover hasCoordinateCover 6).comp
        (H_dR_pullback genericHodgeIso_over hasCoordinateCover cov 6) := by
  rw [← H_dR_pullback_comp, ← H_dR_pullback_comp]
  exact CycleQ2SchemeIsoFixedDeRham.pullback_congr hasCoordinateCover cov action_intertwines _ _ 6

/-- The original incidence-fiber action preserves the transported trace. -/
theorem originalTrace_comp_pullback (cov : Nonempty (FinAffineCover genericAmbient)) :
    (originalTrace cov).comp (H_dR_pullback generator_over cov cov 6) = originalTrace cov := by
  rw [CycleQ2GenericSharedCanonicalTrace.originalTrace_eq, LinearMap.comp_assoc,
    pullback_intertwines cov, ← LinearMap.comp_assoc, modelTrace_comp_pullback]

/-- The same actual trace evaluates the original order-three average and
the original class equally, with no normalization or invariance premise. -/
theorem originalTrace_comp_average (cov : Nonempty (FinAffineCover genericAmbient)) :
    (originalTrace cov).comp
        (CycleQ2SupportedFrame.orderThreeAverage (H_dR_pullback generator_over cov cov 6)) =
      originalTrace cov :=
  comp_orderThreeAverage _ _ (originalTrace_comp_pullback cov)

end CycleQ2GenericSharedTraceAction

end
