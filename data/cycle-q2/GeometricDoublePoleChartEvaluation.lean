import Proposal.GeometricGenericDoublePoleResidue
import Proposal.GeometricAffineResidueEvaluation
import Proposal.GeometricWeightedChartPullback
/-! # Affine evaluation of the double-pole Čech residue -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (equation)
open CycleQ2HodgeEuler (chart chartMap dehom F partial_succAbove)
open CycleQ2GenericDoublePoleAtlas
open CycleQ2WeightedChartTransition (affinePoint affinePoint_overBase affinePoint_secPullback evaluateAlg)
open CycleQ2WeightedVertexOrientation (vertexForm vertexForm_map)

namespace CycleQ2DoublePoleChartEvaluation

variable {B : Type} [CommRing B] [Algebra K B]

/-- Evaluate a homogeneous numerator after dehomogenization in the point's frame. -/
def pointPoly (a : Fin 4) (ρ : chart coeff a →ₐ[K] B) :
    MvPolynomial (Fin 5) K →ₐ[K] B :=
  ρ.comp ((chartMap coeff a).comp (dehom a))

variable (i : Fin 16) (ρ : chart coeff (chartIndex i) →ₐ[K] B)

def normal : B := pointPoly (chartIndex i) ρ (pderiv (normalIndex i) (equation coeff))

theorem normal_eq_affine : normal i ρ =
    ρ (chartMap coeff (chartIndex i) (pderiv (indices i).2 (F coeff (chartIndex i)))) :=
  congrArg ρ (partial_succAbove coeff (chartIndex i) (indices i).2)

variable (hu : IsUnit (normal i ρ))

include hu in
theorem factors_gradient : ⊤ ≤ affinePoint coeff (chartIndex i) ρ.toRingHom ⁻¹ᵁ gradientPatch i :=
  CycleQ2WeightedChartTransition.affinePoint_le_gradient coeff (chartIndex i) ρ.toRingHom
    (indices i).2 ((normal_eq_affine i ρ) ▸ hu)

/-- The ordinary form on the input algebra prior to passage to scheme global sections. -/
def pointVertex (p : MvPolynomial (Fin 5) K) : deRhamModule K B 3 :=
  vertexForm K geometricWeight (fun j => pointPoly (chartIndex i) ρ (X j)) (equation coeff) p
    (normalIndex i) (Ring.inverse (normal i ρ))

include hu in
theorem pointVertex_closed (p : MvPolynomial (Fin 5) K) :
    deRhamDiff K B 3 (pointVertex i ρ p) = 0 := by
  apply CycleQ2DoublePoleVertexClosure.oriented_vertex_closed geometricWeight
    (pointPoly (chartIndex i) ρ) p _ (normalIndex i) (chartIndex i).castSucc
    (Fin.succAbove_ne _ _).symm
  · change ρ (chartMap coeff _ (dehom _ (X (chartIndex i).castSucc))) = 1
    rw [CycleQ2HodgeEuler.dehom_X_self, map_one, map_one]
  · change ρ (chartMap coeff _ (F coeff _)) = 0
    rw [CycleQ2HodgeEuler.chartMap_F, map_zero]
  · exact Ring.inverse_mul_cancel _ hu

private theorem map_normal_inverse {P Q : Type} [CommRing P] [CommRing Q] (g : P →+* Q)
    (n : P) (hn : IsUnit n) :
    g (Ring.inverse n) = Ring.inverse (g n) := by
  apply left_inv_eq_right_inv (a := g n)
  · rw [← map_mul, Ring.inverse_mul_cancel _ hn, map_one]
  · exact Ring.mul_inverse_cancel _ (hn.map g)

theorem pullback_normal_inverse :
    (secPullback (affinePoint_overBase coeff (chartIndex i) ρ) (factors_gradient i ρ hu))
      (Ring.inverse (evaluateAlg coeff (chartIndex i) (gradientPatch i) (gradientPatch_le_chart i)
        (pderiv (normalIndex i) (equation coeff)))) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (Ring.inverse (normal i ρ)) := by
  let g := secPullback (affinePoint_overBase coeff (chartIndex i) ρ) (factors_gradient i ρ hu)
  let n := evaluateAlg coeff (chartIndex i) (gradientPatch i) (gradientPatch_le_chart i)
    (pderiv (normalIndex i) (equation coeff))
  have hn : IsUnit n :=
    CycleQ2WeightedChartTransition.evaluate_normal_isUnit coeff (chartIndex i) _
      (indices i).2 le_rfl
  have he : g n = (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (normal i ρ) :=
    affinePoint_secPullback coeff (chartIndex i) ρ _ _ (factors_gradient i ρ hu) _
  exact (map_normal_inverse g.toRingHom n hn).trans
    ((congrArg Ring.inverse he).trans (map_normal_inverse _ _ hu).symm)

open CycleQ2GenericDoublePoleResidue (structureMap chartVertex residueClass coordinates normalInverses)
open CycleQ2AffineResidueEvaluation (sectionAlg affineClass)

theorem pullback_vertex (p : MvPolynomial (Fin 5) K) :
    deRhamMap (secPullback (affinePoint_overBase coeff (chartIndex i) ρ) (factors_gradient i ρ hu)) 3
      (chartVertex p (chartIndex i) (gradientPatch i) (gradientPatch_le_chart i) i) =
      deRhamMap (sectionAlg K B) 3 (pointVertex i ρ p) := by
  let g := secPullback (affinePoint_overBase coeff (chartIndex i) ρ) (factors_gradient i ρ hu)
  have hx : g ∘ coordinates (chartIndex i) (gradientPatch i) (gradientPatch_le_chart i) =
      (sectionAlg K B) ∘ (fun j => pointPoly (chartIndex i) ρ (X j)) := by
    funext j
    exact affinePoint_secPullback coeff (chartIndex i) ρ _ _ (factors_gradient i ρ hu) _
  have hi : g (normalInverses (chartIndex i) (gradientPatch i) (gradientPatch_le_chart i)
    (normalIndex i)) = sectionAlg K B (Ring.inverse (normal i ρ)) :=
    pullback_normal_inverse i ρ hu
  unfold chartVertex pointVertex
  change deRhamMap g 3 _ = _
  rw [vertexForm_map, vertexForm_map, hx, hi]

/-- Pulling the global residue back to an affine point on a normal patch gives
the de Rham class of the ordered weighted vertex evaluated in its coordinate ring. -/
theorem affine_point_residue (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous geometricWeight 6)
    (U : FinAffineCover (Spec (CommRingCat.of B))) :
    H_dR_pullback (affinePoint_overBase coeff (chartIndex i) ρ) ⟨U⟩ ⟨gradientCover⟩ 3
        (residueClass p hp) =
      affineClass K B U ⟨U⟩ 3 ((deRhamComplex K B).mkH 3 (pointVertex i ρ p)
        (pointVertex_closed i ρ hu p)) := by
  refine (CycleQ2GenericDoublePoleResidue.pullback_residueClass p hp
    (affinePoint_overBase coeff (chartIndex i) ρ) U ⟨U⟩ i (factors_gradient i ρ hu)).trans ?_
  refine Eq.trans ?_ (CycleQ2AffineResidueEvaluation.affineClass_mkH K B U ⟨U⟩ 3
    (pointVertex i ρ p) (pointVertex_closed i ρ hu p)).symm
  apply congrArg (H_dR_equiv _ _ U 3)
  apply congrArg ((cechDeRhamAug _ U).mapH 3)
  have eqClass {x y : deRhamModule K (Sec (CycleQ2AffineResidueEvaluation.specBase K B) ⊤) 3}
      (hx : deRhamDiff _ _ 3 x = 0) (hy : deRhamDiff _ _ 3 y = 0) (hxy : x = y) :
      (deRhamComplex _ _).mkH 3 x hx = (deRhamComplex _ _).mkH 3 y hy := by
    subst y
    rfl
  exact eqClass _ _ (pullback_vertex i ρ hu p)

end CycleQ2DoublePoleChartEvaluation

#print axioms CycleQ2DoublePoleChartEvaluation.affine_point_residue
