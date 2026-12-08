import Proposal.GeometricCartierContractedEdges
import Proposal.GeometricLiteralMovingResidueExact
import Proposal.GeometricLiteralMovingResidueFaces

/-! The unique frame unit and the actual divided moving poles on an affine
overlap. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2CartierCommonCover
open CategoryTheory Opposite AlgebraicGeometry
open CycleQ2SeedSectionAffineInjective CycleQ2LiteralMovingResiduePole CycleQ2LiteralMovingResidueExact
  CycleQ2SeedSectionSheafCurveBinding CycleQ2LiteralMovingResidueFaces CycleQ2CanonicalResidueSheaf
open CycleQ2CechTwoToDerived (app)

private abbrev S := CycleQ2LiteralNativeDifferentialSections.Surface
variable (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i)
local instance (W : S.Opens) : Module Γ(S,W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

include reg in
private theorem frame_kernel {W : S.Opens} (j : CycleQ2SeedSectionDivisorTransitions.FrameData W) :
    RingHom.ker ((curveToSurface t).app W).hom = Ideal.span {frameEquation t j} := by
  let E := CycleQ2GeometricIntrinsicNormal.kernelIdealSectionEquiv (curveToSurface t) W
  let F := CycleQ2LiteralMovingResiduePole.frame t reg j
  have coord (r : Γ(S,W)) : (E (F r) : Γ(S,W)) = r * frameEquation t j :=
    CycleQ2SeedSectionDivisorFrames.curveIdealFrame_coordinate t reg j.chart W j.within j.pivot j.pivotUnit j.pivot_eq r
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := (F.trans E).surjective ⟨x,hx⟩
    apply Ideal.mem_span_singleton.mpr
    exact ⟨a, (congrArg Subtype.val ha).symm.trans ((coord a).trans (mul_comm _ _))⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h := (E (F 1)).property
    rwa [coord, one_mul] at h

private theorem unique_unit_of_span {R : Type} [CommRing R] (a b : R)
    (hb : IsSMulRegular R b) (hs : Ideal.span {a} = Ideal.span {b}) :
    ∃! u : Rˣ, a = (u : R) * b := by
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (hs.le (Ideal.subset_span (Set.mem_singleton a)))
  obtain ⟨s,hs'⟩ := Ideal.mem_span_singleton.mp (hs.ge (Ideal.subset_span (Set.mem_singleton b)))
  have h1 : r * s = 1 := by
    apply hb
    change b * (r * s) = b * 1
    rw [← mul_assoc, ← hr, ← hs', mul_one]
  let u : Rˣ := ⟨r,s,h1,(mul_comm s r).trans h1⟩
  refine ⟨u, hr.trans (mul_comm _ _), ?_⟩
  intro v hv
  apply Units.ext
  apply hb
  change b * (v : R) = b * r
  rw [mul_comm b (v : R), ← hv, hr]

include reg in
/-- The actual specialized moving equation and the original marked frame differ
by a unique unit on every affine common subopen. -/
theorem moving_equation_unit {W : S.Opens} (hW : IsAffineOpen W)
    (j : CycleQ2SeedSectionDivisorTransitions.FrameData W) (p : CycleQ2SegreCech.Chart)
    (hp : W ≤ CycleQ2CartierEdgeDivisor.toIncidence ⁻¹ᵁ
      CycleQ2RelativeConstantCurve.relativePivotOpen CycleQ2IncidenceEtaleParameter.incidencePoint p) :
    ∃! u : Γ(S,W)ˣ, CycleQ2CartierEdgeDivisor.toIncidence.appLE _ W hp
      (CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t p) =
      (u : Γ(S,W)) * frameEquation t j := by
  apply unique_unit_of_span
  · exact CycleQ2SeedSectionDivisorFrames.curveEquation_regular_on_pivot t reg j.chart W j.within
      j.pivot j.pivotUnit j.pivot_eq
  · exact (CycleQ2CartierEdgeDivisor.marked_kernel t p hW hp).symm.trans (frame_kernel t reg j)

section MovingFrame
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2CartierEdgeDivisor (toIncidence)
open CycleQ2RelativeConstantCurve (relativePivotOpen relativeEquationSection)
open CycleQ2IncidenceEtaleParameter (incidencePoint)

variable {W : S.Opens} (hW : IsAffineOpen W) (j : FrameData W) (p : CycleQ2SegreCech.Chart)
    (hp : W ≤ toIncidence ⁻¹ᵁ relativePivotOpen incidencePoint p)

/-- The unique scalar converting the moving generator into the native ideal frame. -/
def movingUnit : Γ(S,W)ˣ := (moving_equation_unit t reg hW j p hp).exists.choose

theorem movingUnit_eq : toIncidence.appLE _ W hp (relativeEquationSection incidencePoint t p) =
    (movingUnit t reg hW j p hp : Γ(S,W)) * frameEquation t j :=
  (moving_equation_unit t reg hW j p hp).exists.choose_spec

/-- Interpret a canonical numerator written with the actual moving denominator
as a pole of the original marked curve. -/
def movingPoleMap : CanonicalForms.val.obj (op W) →+ (residueComplex t).X₂.obj.obj (op W) :=
  (poleMap t reg j).comp
    (DistribSMul.toAddMonoidHom _ ((movingUnit t reg hW j p hp)⁻¹ : Γ(S,W)ˣ).val)

/-- Division by the pulled moving equation sends a multiple of that equation
to precisely the original regular inclusion. -/
theorem movingPoleMap_regular (z : CanonicalForms.val.obj (op W)) :
    movingPoleMap t reg hW j p hp (toIncidence.appLE _ W hp (relativeEquationSection incidencePoint t p) • z) =
      app (residueComplex t).f W z := by
  change poleMap t reg j (((movingUnit t reg hW j p hp)⁻¹ : Γ(S,W)ˣ).val •
    (toIncidence.appLE _ W hp (relativeEquationSection incidencePoint t p) • z)) = _
  rw [movingUnit_eq t reg hW j p hp, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
  exact (regular_eq_poleOfNumerator t reg j z).symm

end MovingFrame

end CycleQ2CartierCommonCover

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

/-- If the moving chart repeats, the actual divided pole vanishes even when
the vertices carry different native charts on the common refinement. -/
theorem poleOn_same_chart (a k : Fin 3) (he : α a = α k) :
    poleOn α hO h t reg j a k = 0 := by
  have hz (i l : Fin N) (e : i = l) {U : T.Opens} (hi : U ≤ atlas i) (hl : U ≤ atlas l) :
      CycleQ2ProjectiveColumnFaces.pole t i l hi hl = 0 := by
    subst l
    unfold CycleQ2ProjectiveColumnFaces.pole
    rw [CycleQ2CartierCechCup.edge_diagonal base atlas column column_closed, map_zero]
  unfold poleOn canonicalNumerator affineNumerator contractedNumerator
  rw [hz _ _ he, map_zero, map_zero, map_zero, map_zero]

end CycleQ2CartierMovingPoles
end

#print axioms CycleQ2CartierCommonCover.movingPoleMap_regular
#print axioms CycleQ2CartierMovingPoles.terminal_boundary
#print axioms CycleQ2CartierMovingPoles.poleOn_same_chart
