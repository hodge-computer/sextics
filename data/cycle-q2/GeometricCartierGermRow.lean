import Proposal.GeometricCartierCurveVelocity
import Proposal.GeometricCartierColumnRestriction
import Proposal.GeometricNativeTwoRealization
import Proposal.GeometricCechBoundaryRealization

/-! Restriction of the moving surface edge to the original projective column
on the first-order curve. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2CartierGermEdge
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FirstOrderCurve CycleQ2FirstOrderSurface
open CycleQ2ProjectiveColumnFaces (φ ambient N grad atlas column base)
open CycleQ2ProjectiveCartierSpecialization (mark markedBase over_coefficients)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure)
open CycleQ2CartierCurveVelocity (germOpen)
open CycleQ2CartierFaceEvaluation (overlap markedEdge)
open CycleQ2CartierContractedEdges (affineEdge)
open CycleQ2RelativeConstantCurve (relativePivotOpen)
open CycleQ2IncidenceEtaleParameter (incidencePoint)
open CycleQ2ProjectiveColumnFaces (pivot)
variable (t : Fin 3 → ℂ)

theorem over_germ : firstOrderCurveToSurface t ≫ markedBase = germStructure t :=
  CycleQ2CartierCurveVelocity.over_germ t

/-- The map used by the contracted pole itself, before reducing the curve. -/
abbrev projection := (firstOrderCurveToSurface t ≫ firstOrderSurfaceToSurface) ≫ ambient

theorem projection_over : projection t ≫ toBase φ =
    germStructure t ≫ Spec.map (CommRingCat.ofHom mark) := by
  calc
    _ = firstOrderCurveToSurface t ≫ (firstOrderSurfaceToSurface ≫ base) := by
      simp only [projection, base, Category.assoc]
    _ = _ := (congrArg (firstOrderCurveToSurface t ≫ ·) over_coefficients).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (over_germ t)))

/-- The pulled moving edge is the normalized projective row on the thick
curve for any other expression for its projection and its ordered indices. -/
abbrev pull_affine_native_row := compareOnRefinement (n := N) (R := CycleQ2IncidenceTimeCurve.SexticRing) (A := ℂ) φ mark (firstOrderCurveToSurface t)
  firstOrderSurfaceToSurface ambient (germStructure t) markedBase (over_germ t) over_coefficients
  grad (fun i => relativePivotOpen incidencePoint (pivot i))

/-- Equality on every subopen of the prescribed triple for the actual projection. -/
abbrev affineEdge_on_curve := nativeOnRefinement (n := N) (R := CycleQ2IncidenceTimeCurve.SexticRing) (A := ℂ) φ mark (firstOrderCurveToSurface t)
  firstOrderSurfaceToSurface ambient (germStructure t) markedBase (over_germ t) over_coefficients
  grad (fun i => relativePivotOpen incidencePoint (pivot i)) (projection_over t)

open CycleQ2ProjectiveColumnFaces (atlas_le_gradient)
open CycleQ2RelativeColumn (patch fiberRow)

abbrev surfacePull {O : firstOrderSurface.Opens} (ω : deRhamSec markedBase O 2) :=
  deRhamMap (secPullback (f := firstOrderCurveToSurface t) (CycleQ2CartierCurveVelocity.over_germ t)
    (U := O) le_rfl) 2 ω

private theorem affine_column (α : Fin 3 → Fin N) {O : firstOrderSurface.Opens} (h : O ≤ overlap α) (a k : Fin 3) :
    affineEdge α h a k = columnSection mark firstOrderSurfaceToSurface (ambient ≫ toBase φ) markedBase over_coefficients
      atlas column α h a k := rfl

private abbrev on_surface_columns :=
  compareNamedOnRefinement (n := N) (R := CycleQ2IncidenceTimeCurve.SexticRing) (A := ℂ) φ mark
    (firstOrderCurveToSurface t) firstOrderSurfaceToSurface ambient (germStructure t) markedBase
    (CycleQ2CartierCurveVelocity.over_germ t) grad (fun i => relativePivotOpen incidencePoint (pivot i))

/-- Restriction of the original named affine edge, before time evaluation. -/
abbrev pull_affine_named_row (α : Fin 3 → Fin N) {O : firstOrderSurface.Opens} (h : O ≤ overlap α) (a k : Fin 3)
    {π : firstOrderCurve t ⟶ threefold φ} (e : (firstOrderCurveToSurface t ≫ firstOrderSurfaceToSurface) ≫ ambient = π)
    (hb : π ≫ toBase φ = germStructure t ≫ Spec.map (CommRingCat.ofHom mark))
    (β : Fin 2 → Fin 16) (hβ : grad ∘ ![α a, α k] = β) (hp : germOpen t O ≤ opensInter (fun i => π ⁻¹ᵁ patch φ i) β) :=
  on_surface_columns t α h a k (ambient ≫ toBase φ) rfl over_coefficients column
    CycleQ2ProjectiveColumnFaces.column.eq_def (affineEdge α h a k) (affine_column α h a k) e hb β hβ hp

/-- Realization of a native germ row commutes with restriction to each ordered edge. -/
theorem realized_native_edge {m : ℕ} (U : Fin m → (firstOrderCurve t).Opens)
    (c : cechObj (germStructure t) U 2 1) (i j : Fin m) (Z : (firstOrderCurve t).Opens)
    (hi : Z ≤ U i) (hj : Z ≤ U j) (hp : Z ≤ opensInter U ![i,j]) :
    CycleQ2FiniteInjectiveCech.edgeValue _ U (CycleQ2RelativeColumn.realizedRow (germStructure t) U 2
      _ (CycleQ2RelativeColumn.nativeTwoRealization (germStructure t)) c) i j Z hi hj =
      CycleQ2RelativeColumn.nativeTwoRealization (germStructure t) Z (deRhamSecRes (germStructure t) hp 2 (c ![i,j])) := by
  unfold CycleQ2FiniteInjectiveCech.edgeValue CycleQ2RelativeColumn.realizedRow
  rw [CycleQ2GeometricSheafLocalIso.res_comp, CycleQ2RelativeColumn.nativeTwoRealization_restrict]
  rfl

end CycleQ2CartierGermEdge
end

#print axioms CycleQ2CartierGermEdge.pull_affine_native_row

#print axioms CycleQ2CartierGermEdge.affineEdge_on_curve
#print axioms CycleQ2CartierGermEdge.realized_native_edge
