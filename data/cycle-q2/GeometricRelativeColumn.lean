import Proposal.GeometricRelativeCoefficientQuotient
import Proposal.GeometricRelativeGradientRow
import Proposal.GeometricMarkedFilteredPullback
import Proposal.GeometricGenericDoublePoleResidue
import Proposal.GeometricMarkedColumnSpread
import Proposal.GeometricMonicIncidenceCorrespondence
import Proposal.GeometricHodgeThreefoldIncidence

/-! The relative two-form row of each native upper column and its pullback to the moving incidence family. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MarkedColumnSpread (sections sections_eq upper_generic)

/-- At the generic coefficient point this is the actual edge row of the native residue lift. -/
theorem generic_row (n : Fin 33) : row coeff n = (sections n).edges := by
  rw [sections_eq]
  funext α
  change edge coeff n _ _ _ _ _ = _
  unfold edge
  rw [show numerator coeff n = _ from upper_generic n]
  rfl

open CycleQ2LiteralIncidenceCylinderMap (universalPoint originalToAmbient)
open CycleQ2GeometricHodgeThreefoldIncidence (sexticEval nativeIso nativeIso_overBase)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Surface curveMap timeMap)
open CycleQ2LiteralIncidenceRelativeCylinder (toOriginal over_coefficients)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2RelativeHodgePullback (pull differential)

abbrev coefficients := sexticEval universalPoint
variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ)

def projection := (toOriginal toRaw V t ≫ originalToAmbient t) ≫ (nativeIso universalPoint).inv

abbrev structureMap := (curveMap toRaw V t ≫ timeMap toRaw V) ≫ toRaw

theorem projection_over : projection V t ≫ toBase coefficients = structureMap V t := by
  rw [projection, ← nativeIso_overBase universalPoint, Category.assoc, Iso.inv_hom_id_assoc]
  exact (over_coefficients toRaw V t).symm

abbrev surfaceOpen (i : Fin 16) := (projection V t) ⁻¹ᵁ patch coefficients i

def surfaceRow (n : Fin 33) : cechObj (structureMap V t) (surfaceOpen V t) 2 1 :=
  pull (projection_over V t) (surfaceOpen V t) (patch coefficients) id (fun _ => le_rfl) 2 1 (row coefficients n)

theorem surface_closed (n : Fin 33) : cechDiff (structureMap V t) (surfaceOpen V t) 2 1 (surfaceRow V t n) = 0 := by
  rw [surfaceRow, differential, closed, map_zero]

/-- Pullback of the coherent row to the preimages of the gradient patches on the moving surface. -/
def surfaceClass (n : Fin 33) :=
  (cechCohomComplex (structureMap V t) (surfaceOpen V t) 2).mkH 1 (surfaceRow V t n) (surface_closed V t n)

open CycleQ2LiteralIncidenceNormalizedSlice (rawToMonic rawToMonic_surjective)
open CycleQ2RelativeCoefficientQuotient (quotientRow quotientRow_differential quotientRow_boundary_iff)

abbrev monicStructureMap := curveMap toRaw V t ≫ timeMap toRaw V

def monicSurfaceRow (n : Fin 33) :
    cechObj (monicStructureMap V t) (surfaceOpen V t) 2 1 :=
  quotientRow rawToMonic (monicStructureMap V t) (surfaceOpen V t) rawToMonic_surjective 2 1
    (surfaceRow V t n)

theorem monicSurface_closed (n : Fin 33) :
    cechDiff (monicStructureMap V t) (surfaceOpen V t) 2 1 (monicSurfaceRow V t n) = 0 := by
  rw [monicSurfaceRow, quotientRow_differential]
  apply Eq.trans (congrArg (quotientRow rawToMonic (monicStructureMap V t)
    (surfaceOpen V t) rawToMonic_surjective 2 2) (surface_closed V t n))
  funext α
  exact map_zero (CycleQ2RelativeCoefficientQuotient.quotientForms rawToMonic (monicStructureMap V t)
    (opensInter _ α) rawToMonic_surjective 2)

/-- The moving incidence class in differentials relative to the monic coefficient base.
The time direction is retained. -/
def monicSurfaceClass (n : Fin 33) :=
  (cechCohomComplex (monicStructureMap V t) (surfaceOpen V t) 2).mkH 1
    (monicSurfaceRow V t n) (monicSurface_closed V t n)

/-- The passage to monic-relative differentials preserves and reflects vanishing
of the actual incidence class, including all Čech coboundaries. -/
theorem monicSurfaceClass_eq_zero_iff (n : Fin 33) :
    monicSurfaceClass V t n = 0 ↔ surfaceClass V t n = 0 := by
  simp only [monicSurfaceClass, surfaceClass, KComplex.mkH_eq_zero_iff, KComplex.mem_boundaries_iff]
  exact quotientRow_boundary_iff rawToMonic (monicStructureMap V t) (surfaceOpen V t)
    rawToMonic_surjective 2 0 (surfaceRow V t n)

private theorem projection_over_monic : projection V t ≫ toBase coefficients =
    monicStructureMap V t ≫ Spec.map (CommRingCat.ofHom rawToMonic) :=
  projection_over V t

private abbrev evaluatedMonicRow (n : Fin 33) (α : Fin 2 → Fin 16) :=
  pull_row_over_quotient coefficients n α rawToMonic rawToMonic_surjective
    (monicStructureMap V t) (projection V t) (projection_over_monic V t)

/-- On each ordered overlap of the moving incidence surface, the pulled-back
row over the monic coefficients is the residue of the native numerator
evaluated at the five pulled-back weighted coordinates. -/
theorem monicSurfaceRow_value (n : Fin 33) (α : Fin 2 → Fin 16) :
    type_of% (evaluatedMonicRow V t n α) := evaluatedMonicRow V t n α

section Marked
open CycleQ2MarkedHomogeneousLifts CycleQ2MarkedGradientCover
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
open CycleQ2IncidenceChartDerivatives CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldLiftDifference
open CycleQ2MarkedColumnSpread (seedCoefficients positive)
attribute [local instance] complexOn sourceFixedAlgebra sourceFixedTower

/-- In the marked frame the very same coefficient-relative expression gives
the ordered value used to define the traced coherent class. -/
theorem marked_value (u v : Vertex) (h : u.1 ≤ v.1) (W : Threefold.Opens)
    (hu : W ≤ CycleQ2MarkedGradientCover.patch u) (hv : W ≤ CycleQ2MarkedGradientCover.patch v) :
    positive u v h W hu hv = realize W (chartEdge seedCoefficients.toRingHom
      (fun l => physical v.1 (point v W hv) (X l)) 0 (idx u) (idx v)) := by
  unfold positive CycleQ2MarkedColumnSpread.markedPoint
  exact congrArg (realize W) (chart_on_fiber _ _ _ _ _ _ _ 0)

open CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech CycleQ2FiniteCechHOne
local instance : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf (show TopCat from Threefold)) := HasExt.standard _

private def evaluated (u v : Vertex) (W : Threefold.Opens) (hv : W ≤ CycleQ2MarkedGradientCover.patch v) :=
  realize W (chartEdge seedCoefficients.toRingHom (fun l => physical v.1 (point v W hv) (X l))
    0 (idx u) (idx v))

def markedEdges : One HodgeSheaf CycleQ2MarkedGradientCover.patch := fun u v =>
  if v.1 < u.1 then -evaluated v u _ inf_le_left else evaluated u v _ inf_le_right

theorem markedEdges_eq : markedEdges = CycleQ2MarkedColumnSpread.markedCochain := by
  funext u v
  unfold markedEdges CycleQ2MarkedColumnSpread.markedCochain
  split_ifs with h
  · exact congrArg Neg.neg (marked_value v u h.le _ inf_le_right inf_le_left).symm
  · exact (marked_value u v (le_of_not_gt h) _ inf_le_left inf_le_right).symm

def markedHodgeClass : Hodge21 :=
  cechOneClass CycleQ2MarkedGradientCover.patch CycleQ2MarkedGradientCover.cover markedEdges
    (markedEdges_eq.symm ▸ CycleQ2MarkedColumnSpread.marked_closed)

theorem markedHodgeClass_eq : markedHodgeClass = CycleQ2MarkedColumnSpread.markedClass := by
  unfold markedHodgeClass CycleQ2MarkedColumnSpread.markedClass
  congr 1
  exact markedEdges_eq

open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections

/-- The marked specialization of the relative chart formula evaluates to a
nonzero trace after pullback to the actual first-order family. -/
theorem marked_trace (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    differentialTrace t hreg (timeHodge t ht V hV (qHodge V t markedHodgeClass)) ≠ 0 := by
  rw [markedHodgeClass_eq]
  exact (CycleQ2MarkedColumnSpread.marked_trace t ht V hV hreg).2

end Marked

section GenericSurface
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_inv_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2MarkedColumnSpread (generic_class)
open CycleQ2DoublePoleCech (cochain)
attribute [local instance] CycleQ2MarkedColumnSpread.nativeSeparated

variable {S : Scheme} [S.IsSeparated] {s : S ⟶ Spec (CommRingCat.of K)}
  [SmoothOfRelativeDimension 2 s] (f : S ⟶ genericAmbient) (hf : f ≫ ambientToField = s)

omit [S.IsSeparated] [SmoothOfRelativeDimension 2 s] in
include hf in
private theorem model_over :
    (f ≫ genericHodgeIso.inv) ≫ CycleQ2GenericDoublePoleResidue.structureMap = s := by
  rw [Category.assoc, genericHodgeIso_inv_over, hf]

/-- On every smooth separated surface over the generic field, a single
subordinate cover computes all 33 ordinary pullbacks from their relative edges. -/
theorem surface_representatives (cov : Nonempty (FinAffineCover S)) :
    ∃ (U : FinAffineCover S) (ρ : Fin U.m → Fin 16)
      (hρ : ∀ i, U.open_ i ≤ (f ≫ genericHodgeIso.inv) ⁻¹ᵁ gradientCover.open_ (ρ i)),
      ∀ n : Fin 33,
        let z := cochain s U 0
          (pull (model_over f hf) U.open_ gradientCover.open_ ρ hρ 2 1 (row coeff n))
        ∃ hz : (cechDeRhamComplex s U).d 3 z = 0,
          H_dR_pullback hf cov hasCover 3 (upperClass n) =
            H_dR_equiv s cov U 3 ((cechDeRhamComplex s U).mkH 3 z hz) := by
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage cov (f ≫ genericHodgeIso.inv) gradientCover
  refine ⟨U, ρ, hρ, ?_⟩
  intro n
  have h := LinearMap.congr_fun
    (H_dR_pullback_comp hf genericHodgeIso_inv_over cov hasCover ⟨gradientCover⟩ 3)
    ((sections n).cohomologyClass ⟨gradientCover⟩)
  rw [LinearMap.comp_apply, generic_class] at h
  rw [generic_row, ← h]
  exact CycleQ2MarkedFilteredPullback.surface_pullback (model_over f hf) U gradientCover ρ hρ
    cov ⟨gradientCover⟩ (sections n)

end GenericSurface

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.surfaceClass
#print axioms CycleQ2RelativeColumn.generic_row
#print axioms CycleQ2RelativeColumn.marked_value
#print axioms CycleQ2RelativeColumn.surface_representatives
#print axioms CycleQ2RelativeColumn.marked_trace
#print axioms CycleQ2RelativeColumn.monicSurfaceClass_eq_zero_iff
#print axioms CycleQ2RelativeColumn.monicSurfaceRow_value
