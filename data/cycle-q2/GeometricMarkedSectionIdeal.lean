import Proposal.GeometricSurfaceBindings
import Proposal.IncidenceBasepointCharts

/-! The graded ideal and projective curve of the literal incidence matrix
after specializing its three section coefficients. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open AlgebraicGeometry MvPolynomial
open CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations CycleQ2IncidenceUniversalChart
  CycleQ2IncidenceBasepointOpen CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj

namespace CycleQ2UniversalCurveCartier
variable {S : Type} [CommRing S] [Algebra ℂ S]

abbrev basePivot (y : ParameterIndex → S) (p : CycleQ2SegreCech.Chart) : PointSurface y :=
  CycleQ2IncidenceBasepointOpen.curveMatrix (pointMap y) p.1 p.2

end CycleQ2UniversalCurveCartier

open CycleQ2UniversalCurveCartier
namespace CycleQ2RegularSeedSection
variable (y : ParameterIndex → ℂ)
local instance : CommRing (PointSurface y) := inferInstance

theorem basePivot_homogeneous (p : CycleQ2SegreCech.Chart) :
    basePivot y p ∈ surfaceGrade y 14 := by
  refine ⟨_,?_,rfl⟩
  intro e he
  apply homogeneous_of_character (incidenceMatrix_homogeneous (57 : Coeff) rawMatrixCoefficient p.1 p.2)
  intro hz
  apply he
  change (map (pointMap y) (familyMatrix p.1 p.2)).coeff e = 0
  rw [coeff_map]
  exact (congrArg (pointMap y) hz).trans (map_zero _)

/-- The original row of `M*T` after a constant complex specialization. -/
def constantEquation (t : Fin 3 → ℂ) (i : Fin 3) : PointSurface y :=
  ∑ j, t j • basePivot y (i, j)

theorem constantEquation_homogeneous (t : Fin 3 → ℂ) (i : Fin 3) :
    constantEquation y t i ∈ surfaceGrade y 14 := by
  apply (surfaceGrade y 14).sum_mem
  intro j _
  exact (surfaceGrade y 14).smul_mem (t j) (basePivot_homogeneous y (i, j))

end CycleQ2RegularSeedSection

open CycleQ2RegularSeedSection
namespace CycleQ2SpecializedSectionIdeal
variable (y : ParameterIndex → ℂ)
local instance : CommRing (PointSurface y) := inferInstance

/-- The ideal of the same three rows after fixing the section coefficients. -/
def specializedSectionIdeal (t : Fin 3 → ℂ) : Ideal (PointSurface y) :=
  Ideal.span (Set.range (constantEquation y t))

theorem specializedSectionIdeal_homogeneous (t : Fin 3 → ℂ) :
    (specializedSectionIdeal y t).IsHomogeneous (surfaceGrade y) := by
  apply Ideal.homogeneous_span
  rintro a ⟨i, rfl⟩
  exact ⟨14, constantEquation_homogeneous y t i⟩

end CycleQ2SpecializedSectionIdeal

open CycleQ2SpecializedSectionIdeal
namespace CycleQ2SpecializedProjectiveCurve
variable (y : ParameterIndex → ℂ) (t : Fin 3 → ℂ)
local instance : CommRing (PointSurface y) := inferInstance

abbrev SpecializedCurveRing := PointSurface y ⧸ specializedSectionIdeal y t

local instance : CommRing (SpecializedCurveRing y t) := inferInstance

abbrev specializedCurveGrade (d : ℕ) : Submodule ℂ (SpecializedCurveRing y t) :=
  CycleQ2GeometricProjectiveCurve.HomogeneousQuotient.grade
    (surfaceGrade y) (specializedSectionIdeal y t) d

instance specializedCurveGradedRing : GradedRing (specializedCurveGrade y t) :=
  CycleQ2GeometricProjectiveCurve.HomogeneousQuotient.gradedRing
    (surfaceGrade y) (specializedSectionIdeal y t)
    (specializedSectionIdeal_homogeneous y t)

/-- The actual projective zero locus in the original surface. -/
def specializedCurve : Scheme := Proj (specializedCurveGrade y t)

end CycleQ2SpecializedProjectiveCurve
