import Proposal.GeometricProtectedPencilPoint

/-! Restriction of the projective generic-fiber residue to the protected function field. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace CycleQ2ProtectedProjectiveSupport
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
open CycleQ2ProtectedPencilAtlas
open CycleQ2ProtectedPencilVertex (homogeneousCoords value vertex)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2PencilFiberBoundary (F spatialForm)
open CycleQ2HodgeEuler (chart chartMap dehom conePartial partial_succAbove)
open CycleQ2WeightedChartTransition
open CycleQ2AffineResidueEvaluation (specBase sectionAlg affineClass affineClass_zero_iff_exact)

open CycleQ2ProtectedPencilPoint

local instance : CommSemiring E := (inferInstance : CommRing E).toCommSemiring
local instance : CommSemiring F := (inferInstance : CommRing F).toCommSemiring

private def localVertex (e : MvPolynomial (Fin 5) F) := deRhamMap pullSections 3
  (CycleQ2TriplePoleVertex.poleThreeVertex CycleQ2DoublePoleWeights.sexticWeight (aeval x) e p u 1)

private theorem marked_unfold :
    atlas.pulledVertex p point_over firstPatch in_patch =
      localVertex (CycleQ2GeometricHodgeThreefold.equation coefficients) := rfl

private theorem local_vertex_eq : localVertex f = deRhamMap (sectionAlg F E) 3 vertex :=
  CycleQ2TriplePoleVertex.vertex_map_eq pullSections (sectionAlg F E) CycleQ2DoublePoleWeights.sexticWeight x homogeneousCoords f p u CycleQ2ProtectedPencilVertex.normalInverse 1 pull_coordinates pull_inverse

private theorem marked_vertex :
    atlas.pulledVertex p point_over firstPatch in_patch = deRhamMap (sectionAlg F E) 3 vertex :=
  marked_unfold.trans ((congrArg localVertex equation_eq).trans local_vertex_eq)

def fieldCover : FinAffineCover (Spec (CommRingCat.of E)) :=
  ⟨1, fun _ => ⊤, fun _ => isAffineOpen_top _, by simp⟩
local instance : T.IsSeparated := by change (Proj _).IsSeparated; infer_instance

private theorem vertex_closed : deRhamDiff F E 3 vertex = 0 := by
  rw [CycleQ2ProtectedPencilVertex.vertex_eq,map_smul,CycleQ2ProtectedPencilVertex.spatial_closed,smul_zero]

/-- The ordinary projective class of the homogeneous numerator restricts to the
specific order-two protected residue, with the chart and double-cover factors included. -/
theorem restrict_projective_residue :
    H_dR_pullback point_over ⟨fieldCover⟩ ⟨cover⟩ 3 projectiveResidue =
    affineClass F E fieldCover ⟨fieldCover⟩ 3 ((deRhamComplex F E).mkH 3 vertex vertex_closed) :=
  atlas.pullback_affineClass (CycleQ2GeometricHodgeThreefold.equation_homogeneous coefficients) p numerator_homogeneous point_over firstPatch in_patch fieldCover vertex vertex_closed marked_vertex

section Restriction
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme} [Y.IsSeparated] {s : Y ⟶ Spec (CommRingCat.of k)} {V : FinAffineCover Y}
    {f₀ : MvPolynomial (Fin 5) k} (D : CycleQ2TriplePoleAtlas.Atlas s V f₀)
    (hf₀ : f₀.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 6)
    (p₀ : MvPolynomial (Fin 5) k) (hp : p₀.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 12)
    {j : Spec (CommRingCat.of A) ⟶ Y} (hj : j ≫ s = specBase k A)
    (U₀ : FinAffineCover (Spec (CommRingCat.of A)))

def zeroRestriction : Prop :=
  H_dR_pullback hj ⟨U₀⟩ ⟨V⟩ 3 (D.residueClass hf₀ p₀ hp) = 0

private theorem exact_at_point (i : Fin V.m) (hi : ⊤ ≤ j ⁻¹ᵁ V.open_ i)
    (ω : deRhamModule k A 3) (hω : deRhamDiff k A 3 ω = 0)
    (hv : D.pulledVertex p₀ hj i hi = deRhamMap (sectionAlg k A) 3 ω)
    (h : zeroRestriction D hf₀ p₀ hp hj U₀) :
    ∃ η : deRhamModule k A 2, deRhamDiff k A 2 η = ω := by
  exact (affineClass_zero_iff_exact k A U₀ ⟨U₀⟩ ω hω).mp
    ((D.pullback_affineClass hf₀ p₀ hp hj i hi U₀ ω hω hv).symm.trans h)
end Restriction

def VanishesAtField : Prop := zeroRestriction atlas
  (CycleQ2GeometricHodgeThreefold.equation_homogeneous coefficients) p numerator_homogeneous point_over fieldCover

private theorem vertex_boundary (h : VanishesAtField) :
    ∃ η : deRhamModule F E 2, deRhamDiff F E 2 η = vertex :=
  exact_at_point atlas (CycleQ2GeometricHodgeThreefold.equation_homogeneous coefficients) p numerator_homogeneous
    point_over fieldCover firstPatch in_patch vertex vertex_closed marked_vertex h

private theorem rescale {k M N : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (D : M →ₗ[k] N) {a : k} (ha : a ≠ 0)
    {η : M} {ω : N} (h : D η = a • ω) : D (a⁻¹ • η) = ω := by
  rw [map_smul,h,inv_smul_smul₀ ha]

theorem certificate_of_projective_vanishing (h : VanishesAtField) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨η,hη⟩ := vertex_boundary h
  apply CycleQ2PencilFiberBoundary.certificate_of_fiber_boundary
  exact ⟨(4:F)⁻¹ • η, rescale (deRhamDiff F E 2) (by norm_num : (4:F) ≠ 0)
    (hη.trans CycleQ2ProtectedPencilVertex.vertex_eq)⟩

end CycleQ2ProtectedProjectiveSupport
#print axioms CycleQ2ProtectedProjectiveSupport.restrict_projective_residue
#print axioms CycleQ2ProtectedProjectiveSupport.certificate_of_projective_vanishing
