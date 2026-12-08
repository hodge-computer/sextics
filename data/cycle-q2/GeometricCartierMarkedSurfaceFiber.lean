import Proposal.GeometricFirstOrderCurveSeedFiber
import Proposal.GeometricLiteralAmbientProjFiber
import Proposal.GeometricLiteralProjectiveBinding

/-! The projective surface in the signed residue calculation is the closed
fibre of the actual first-order incidence surface. The two curve inclusions
agree over this identification. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierMarkedSurfaceFiber
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter CycleQ2GeometricIncidenceProj CycleQ2IncidenceSeedFiber
  CycleQ2RelativeConstantCurveFiber CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2IncidenceImageLine CycleQ2RelativeCurveSeedMap CycleQ2RelativeCurveSeedProj
  CycleQ2IncidenceChartFiberScheme CycleQ2FirstOrderSurface CycleQ2IncidenceFirstOrder
  CycleQ2GeometricSurfaceAdjunction CycleQ2SpecializedProjectiveCurve CycleQ2FirstOrderCurve
  CycleQ2FirstOrderCurveSeedFiber

private abbrev y := seedPoint (57 : ℂ) Complex.I

local instance : GradedRing (CycleQ2LiteralAmbientProjFiber.Grade (pointEquations incidencePoint)) :=
  surfaceGradedRing incidencePoint
local instance : GradedRing (CycleQ2LiteralAmbientProjFiber.Grade (pointEquations y)) :=
  surfaceGradedRing y

private theorem seed_square : IsPullback seedSurfaceToIncidence (surfaceToBase y)
    (surfaceToBase incidencePoint) seedParameterMorphism := by
  let hI := seed_pointEquations.trans seedIdeal_eq_pointEquations
  have he : CycleQ2LiteralAmbientProjFiberPolynomial.graded seedMap (pointEquations incidencePoint)
      (pointEquations y) hI = seedSurfaceGradedMap := by
    ext z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (seedSurfaceSpecialization_mk p).symm
  have hm : CycleQ2LiteralAmbientProjFiber.projective seedMap (algebraMap ℂ ParameterAlgebra)
      (RingHom.ext seedMap_complex) (pointEquations incidencePoint) (pointEquations y) hI =
      seedSurfaceToIncidence := by
    unfold CycleQ2LiteralAmbientProjFiber.projective seedSurfaceToIncidence
    congr 1
  have h := CycleQ2LiteralAmbientProjFiber.isPullback seedMap (algebraMap ℂ ParameterAlgebra)
    (RingHom.ext seedMap_complex) (pointEquations incidencePoint) (pointEquations y) hI
  rw [hm] at h
  exact h

abbrev closedFibre := pullback firstOrderClosedPoint firstOrderSurfaceToBase

private theorem outer : IsPullback (pullback.fst firstOrderClosedPoint firstOrderSurfaceToBase)
    (pullback.snd firstOrderClosedPoint firstOrderSurfaceToBase ≫ firstOrderSurfaceToSurface)
    seedParameterMorphism (surfaceToBase incidencePoint) := by
  have h := (IsPullback.of_hasPullback firstOrderClosedPoint firstOrderSurfaceToBase).paste_vert
    firstOrderSurface_isPullback.flip
  rw [firstOrderParameterPoint_at_seed] at h
  exact h

def seedIso : surface y ≅ closedFibre := seed_square.flip.isoPullback ≪≫ outer.isoPullback.symm

@[reassoc] theorem seedIso_base : seedIso.hom ≫ pullback.fst firstOrderClosedPoint firstOrderSurfaceToBase =
    surfaceToBase y := by
  simp only [seedIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem seedIso_original :
    seedIso.hom ≫ pullback.snd firstOrderClosedPoint firstOrderSurfaceToBase ≫ firstOrderSurfaceToSurface =
      seedSurfaceToIncidence := by
  simp only [seedIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]

def signedSurfaceIso : CycleQ2CartierProjectiveCover.projectiveSurface 57 1 ≅ closedFibre :=
  literalCartierProjectiveIso.symm ≪≫ seedIso

def seedInclusion : surface y ⟶ firstOrderSurface :=
  seedIso.hom ≫ pullback.snd firstOrderClosedPoint firstOrderSurfaceToBase

/-- The fixed surface used by the signed trace embedded in the moving thickening. -/
def signedInclusion : CycleQ2CartierProjectiveCover.projectiveSurface 57 1 ⟶ firstOrderSurface :=
  signedSurfaceIso.hom ≫ pullback.snd firstOrderClosedPoint firstOrderSurfaceToBase

private instance : IsClosedImmersion firstOrderClosedPoint :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩)

private instance : Surjective firstOrderClosedPoint :=
  ⟨fun x => ⟨default, (CycleQ2FirstOrderNeighborhood.firstOrderPoint_eq_closedPoint x).symm⟩⟩

instance : IsClosedImmersion signedInclusion := by
  unfold signedInclusion
  infer_instance

instance : Surjective signedInclusion := by
  let : Surjective (pullback.snd firstOrderClosedPoint firstOrderSurfaceToBase) :=
    MorphismProperty.pullback_snd _ _ (show Surjective firstOrderClosedPoint by infer_instance)
  unfold signedInclusion
  infer_instance

theorem signed_homeomorph : IsHomeomorph signedInclusion :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨signedInclusion.isClosedEmbedding.isEmbedding, signedInclusion.surjective⟩

theorem curve_square (t : Fin 3 → ℂ) :
    specializedCurveToSurface y t ≫ seedInclusion =
      seedCurveToFirstOrderCurve t ≫ firstOrderCurveToSurface t := by
  apply firstOrderSurface_isPullback.hom_ext
  · simp only [seedInclusion, Category.assoc, seedIso_original, ← firstOrderCurveToSurface_original]
    rw [← Category.assoc, seedCurveToFirstOrderCurve_original]
    exact (seedCurveToRelative_surface_square t).symm
  · simp only [seedInclusion, Category.assoc, ← pullback.condition, seedIso_base_assoc]
    change _ = (seedCurveToFirstOrderCurve t ≫ firstOrderCurveToBase t)
    rw [seedCurveToFirstOrderCurve_overBase]
    rfl

end CycleQ2CartierMarkedSurfaceFiber
end
#print axioms CycleQ2CartierMarkedSurfaceFiber.signedSurfaceIso
#print axioms CycleQ2CartierMarkedSurfaceFiber.curve_square
#print axioms CycleQ2CartierMarkedSurfaceFiber.signed_homeomorph
