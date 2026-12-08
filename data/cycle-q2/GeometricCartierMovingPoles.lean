import Proposal.GeometricCartierAffineEdgeDescent
import Proposal.GeometricCartierCommonCover
import Proposal.GeometricCartierContractedEdges

/-! The actual contracted projective pole, written in the original ideal frame on
an affine open of the marked surface. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierMovingPoles
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2ProjectiveColumnFaces CycleQ2CartierFaceEvaluation CycleQ2CartierContractedEdges
  CycleQ2CartierMarkedSurfaceFiber CycleQ2ProjectiveCartierSpecialization CycleQ2CartierCommonCover
  CycleQ2SeedSectionDivisorTransitions CycleQ2SeedSectionAffineInjective CycleQ2LiteralMovingResidueExact
  CycleQ2CechTwoToDerived CycleQ2ThreefoldContractionAlongMap
open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2CartierAffineTime (affineSlot nativeRealize)
open CycleQ2CanonicalResidueSheaf (CanonicalForms)

section Boundary

variable (α : Fin 3 → Fin N) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O) (h : O ≤ overlap α)
private abbrev W := signedInclusion ⁻¹ᵁ O
private abbrev H := signedInclusion.preimage_mono h
variable (t : Fin 3 → ℂ) (reg : ∀ k, ChartRegular t k) (j : FrameData (W (O := O)))

private def closedUnit := Units.map (reduction α (H α h)).toMonoidHom (frameUnit α)

private theorem equation_change :
    reduction α (H α h) (markedEquation α t 1) =
      (closedUnit α h).val * reduction α (H α h) (markedEquation α t 2) :=
  (congrArg (reduction α (H α h)) (markedEquation_change α t)).trans
    (map_mul (reduction α (H α h)) _ _)

/-- The boundary of the three independently divided moving edges gives
the regular inclusion of the contracted face in the actual pole sheaf. -/
theorem poleOn_boundary :
    poleOn α hO h t reg j 1 2 - poleOn α hO h t reg j 0 2 + poleOn α hO h t reg j 0 1 =
    app (residueComplex t).f _ (nativeRealize _ (along 2 (reduction α (H α h)) (affineSlot h hO) (markedFaces α))) := by
  have he := equation_change α h t
  rw [reduced_equation, reduced_equation] at he
  have e := movingPoleMap_change t reg (hO.preimage signedInclusion) j (pivot (α 1)) (withinPivot α (H α h) 1)
    (pivot (α 2)) (withinPivot α (H α h) 2) (closedUnit α h) he (canonicalNumerator α hO h t 0 1)
  exact (congrArg (fun z => poleOn α hO h t reg j 1 2 - poleOn α hO h t reg j 0 2 + z) e).trans
    (terminal_boundary α hO h t reg j)

/-- The three actual pole residues satisfy the cocycle identity on this
affine triple in the original quotient sheaf. -/
theorem poleOn_residue_closed :
    app (residueComplex t).g _ (poleOn α hO h t reg j 1 2) -
      app (residueComplex t).g _ (poleOn α hO h t reg j 0 2) +
      app (residueComplex t).g _ (poleOn α hO h t reg j 0 1) = 0 := by
  rw [← map_sub, ← map_add, poleOn_boundary, app_comp, (residueComplex t).zero, app_zero]

end Boundary

variable (t : Fin 3 → ℂ) (reg : ∀ k, ChartRegular t k)

open TopologicalSpace CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech
  CycleQ2LiteralMovingDivisorChern CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover

/-- The two residues actually disagree in the same quotient sheaf on a
framed affine overlap of the thickening, for a repeated moving chart. -/
theorem exists_affine_residue_mismatch (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens)
    (hV : seedBasePoint ∈ V) :
    ∃ (i k : Index) (_ : i.1 = k.1) (O : firstOrderSurface.Opens) (hO : IsAffineOpen O)
      (h : O ≤ overlap (fun _ => i.1)) (hi : signedInclusion ⁻¹ᵁ O ≤ closedOpen i)
      (hk : signedInclusion ⁻¹ᵁ O ≤ closedOpen k),
      app (residueComplex t).g _ (poleOn (fun _ => i.1) hO h t reg (frameAt k.2 _ (hk.trans inf_le_right)) 0 1) ≠
        graphResidue t reg ht V hV i k _ hi hk := by
  obtain ⟨i,k,U,hi,hk,he,hg⟩ := same_moving_chart_nonzero t reg ht V hV
  let β : Fin 3 → Fin N := fun _ => i.1
  have hb : U ≤ signedInclusion ⁻¹ᵁ overlap β :=
    fun x hx => (mem_opensInter markedAtlas β _).mpr (fun _ => (hi hx).1)
  obtain ⟨O,hO,h,hU,hn⟩ := affine_witness signedInclusion signed_homeomorph (residueComplex t).X₃ hb _ hg
  refine ⟨i,k,he,O,hO,h,hU.trans hi,hU.trans hk,?_⟩
  rw [poleOn_same_chart β hO h t reg (frameAt k.2 _ ((hU.trans hk).trans inf_le_right)) 0 1 rfl, map_zero]
  apply Ne.symm
  refine fun hz => hn ?_
  rw [← signedPole_graphResidue t reg ht V hV] at hz ⊢
  rw [← app_res]
  unfold edgeValue at hz ⊢
  simpa only [res_comp] using hz

end CycleQ2CartierMovingPoles
end
#print axioms CycleQ2CartierMovingPoles.terminal_boundary
#print axioms CycleQ2CartierMovingPoles.poleOn_boundary
#print axioms CycleQ2CartierMovingPoles.poleOn_residue_closed
#print axioms CycleQ2CartierMovingPoles.poleOn_same_chart
#print axioms CycleQ2CartierMovingPoles.exists_affine_residue_mismatch
