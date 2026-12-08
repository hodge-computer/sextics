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

section Frame
open CycleQ2CartierEdgeDivisor (toIncidence)
open CycleQ2RelativeConstantCurve (relativePivotOpen relativeEquationSection)
open CycleQ2IncidenceEtaleParameter (incidencePoint)
open CycleQ2LiteralMovingResiduePole (poleMap)
variable (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i)
    {W : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens} (hW : IsAffineOpen W) (j : FrameData W)
    (p : CycleQ2SegreCech.Chart) (hp : W ≤ toIncidence ⁻¹ᵁ relativePivotOpen incidencePoint p)
local instance : Module Γ(CycleQ2CartierProjectiveCover.projectiveSurface 57 1,W) (CanonicalForms.val.obj (Opposite.op W)) :=
  (CanonicalForms.val.obj (Opposite.op W)).isModule
private abbrev S := CycleQ2CartierProjectiveCover.projectiveSurface 57 1
open Opposite
/-- Change the projective denominator inside the same native pole sheaf. -/
theorem movingPoleMap_change (q : CycleQ2SegreCech.Chart)
    (hq : W ≤ toIncidence ⁻¹ᵁ relativePivotOpen incidencePoint q) (a : Γ(S,W)ˣ)
    (he : toIncidence.appLE _ W hp (relativeEquationSection incidencePoint t p) =
      (a : Γ(S,W)) * toIncidence.appLE _ W hq (relativeEquationSection incidencePoint t q))
    (σ : CanonicalForms.val.obj (op W)) :
    movingPoleMap t reg hW j p hp σ = movingPoleMap t reg hW j q hq ((↑a⁻¹ : Γ(S,W)) • σ) := by
  have eu : movingUnit t reg hW j p hp = a * movingUnit t reg hW j q hq :=
    (moving_equation_unit t reg hW j p hp).unique (movingUnit_eq t reg hW j p hp) (by
      rw [Units.val_mul, mul_assoc, ← movingUnit_eq t reg hW j q hq, he])
  change poleMap t reg j ((↑(movingUnit t reg hW j p hp)⁻¹ : Γ(S,W)) • σ) =
    poleMap t reg j ((↑(movingUnit t reg hW j q hq)⁻¹ : Γ(S,W)) • ((↑a⁻¹ : Γ(S,W)) • σ))
  rw [eu, mul_inv_rev, Units.val_mul, smul_smul]
end Frame

variable (α : Fin 3 → Fin N) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O) (h : O ≤ overlap α)
private abbrev W := signedInclusion ⁻¹ᵁ O
private abbrev H := signedInclusion.preimage_mono h
variable (t : Fin 3 → ℂ) (reg : ∀ k, ChartRegular t k) (j : FrameData (W (O := O)))

private abbrev writePole (k : Fin 3) := movingPoleMap t reg (hO.preimage signedInclusion) j
  (pivot (α k)) (withinPivot α (H α h) k)

/-- The numerator is computed by time contraction before moving from its
projective denominator to the original sheaf of simple poles. -/
def poleOn (a k : Fin 3) := writePole α hO h t reg j k (canonicalNumerator α hO h t a k)

/-- All three numerators in the terminal projective frame give the regular
inclusion of the directly contracted face on this open. -/
theorem terminal_boundary :
    poleOn α hO h t reg j 1 2 - poleOn α hO h t reg j 0 2 +
      writePole α hO h t reg j 2 (reduction α (H α h) ((frameUnit α)⁻¹).val • canonicalNumerator α hO h t 0 1) =
    app (residueComplex t).f _ (nativeRealize _ (along 2 (reduction α (H α h)) (affineSlot h hO) (markedFaces α))) := by
  let P := writePole α hO h t reg j 2
  have e := congrArg P (canonicalNumerator_boundary α hO h t)
  rw [P.map_add, P.map_sub, reduced_equation] at e
  exact e.trans (movingPoleMap_regular t reg (hO.preimage signedInclusion) j _ _ _)

private def closedUnit := Units.map (reduction α (H α h)).toMonoidHom (frameUnit α)

private theorem equation_change :
    reduction α (H α h) (markedEquation α t 1) =
      (closedUnit α h).val * reduction α (H α h) (markedEquation α t 2) := by
  let U := opensInter atlas α
  let i := α 1
  let k := α 2
  let hi : U ≤ atlas i := opensInter_le atlas α 1
  let hk : U ≤ atlas k := opensInter_le atlas α 2
  let g := (reduction α (H α h)).toRingHom.comp
    (CycleQ2RelativeHodgePullback.preimageSections over_coefficients atlas α).toRingHom
  have he : equationOn t i hi = (u i k hi hk).val * equationOn t k hk :=
    CycleQ2ProjectiveCartierTransitions.equation_change CycleQ2IncidenceEtaleParameter.incidencePoint
      CycleQ2ProjectiveCartierTransitions.incidence_minors t _ _ (hi.trans inf_le_right) (hk.trans inf_le_right)
  exact (congrArg g he).trans (map_mul g _ _)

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

end CycleQ2CartierMovingPoles
end
#print axioms CycleQ2CartierMovingPoles.terminal_boundary
#print axioms CycleQ2CartierMovingPoles.poleOn_boundary
