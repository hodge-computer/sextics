import Proposal.ActualMovingQuotientTrace
import Proposal.ModuleCokernelScalars
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Structural linearity and dimension of the actual moving residue quotient

The coefficient action comes from the original module-sheaf multiplication
and its induced map on the actual additive cokernel. Naturality of the
existing connecting map makes the existing residue trace complex-linear.
Its independently proved injectivity then bounds the actual quotient
cohomology by one. This does not yet identify it with curve differentials
or construct the relative incidence-family trace.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ActualMovingQuotientTraceLinear

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2SeedProjectiveImageCocycle (Surface)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SurfaceCoordinateFrames (CanonicalForms)
open CycleQ2SurfaceCechTwoScalar (surfaceGlobalCoefficient)
open CycleQ2LiteralMovingResidueExact
open CycleQ2LiteralMovingQuotientTrace (residueTrace)
open CycleQ2LiteralCotangentTrace (algebraicTrace)

local instance : CategoryTheory.HasExt.{1}
    (CycleQ2GeometricSheafLocalIso.AddSheaf Surface) := CategoryTheory.HasExt.standard _

private abbrev regularMap (t : Fin 3 → ℂ) :=
  CycleQ2LocalHomFrame.idealRegularInclusion (curveToSurface t) CanonicalForms

/-- The structural scalar action induced by the actual pole quotient. -/
instance residueCohomologyModule (t : Fin 3 → ℂ) (n : ℕ) (U : Surface.Opens) :
    Module ℂ ((residueQuotient t).H' n U) :=
  CycleQ2ModuleCokernelScalars.cohomologyModule Surface.sheaf
    (surfaceGlobalCoefficient 57 1) (regularMap t) n U

/-- Multiplication on the unchanged residue short complex. -/
def scalarComplexEnd (t : Fin 3 → ℂ) (z : ℂ) :
    residueComplex t ⟶ residueComplex t :=
  CycleQ2ModuleCokernelScalars.scalarComplexEnd Surface.sheaf
    (surfaceGlobalCoefficient 57 1) (regularMap t) z

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)

theorem residueConnecting_smul (z : ℂ) (x : (residueQuotient t).H' 1 ⊤) :
    residueConnecting t ht ⊤ (z • x) = z • residueConnecting t ht ⊤ x :=
  CycleQ2GeometricIntrinsicCartierCohomology.openConnecting_naturality
    (residueShortExact t ht) (residueShortExact t ht) (scalarComplexEnd t z) 1 ⊤ x

/-- The published residue trace, for its structural complex scalar action. -/
def residueTraceLinear : (residueQuotient t).H' 1 ⊤ →ₗ[ℂ] ℂ :=
  { residueTrace t ht with
    map_smul' := fun z x => by
      change algebraicTrace (residueConnecting t ht ⊤ (z • x)) =
        z • algebraicTrace (residueConnecting t ht ⊤ x)
      rw [residueConnecting_smul, map_smul] }

theorem residueTraceLinear_injective : Function.Injective (residueTraceLinear t ht) :=
  CycleQ2ActualMovingPoleVanishing.residueTrace_injective t ht

/-- Finite dimensionality and the bound use the actual structural scalar action. -/
theorem finite_and_finrank_le_one :
    Module.Finite ℂ ((residueQuotient t).H' 1 ⊤) ∧
      Module.finrank ℂ ((residueQuotient t).H' 1 ⊤) ≤ 1 := by
  constructor
  · exact Module.Finite.of_injective (residueTraceLinear t ht)
      (residueTraceLinear_injective t ht)
  · simpa using LinearMap.finrank_le_finrank_of_injective
      (residueTraceLinear_injective t ht)

end CycleQ2ActualMovingQuotientTraceLinear
end

#print axioms CycleQ2ActualMovingQuotientTraceLinear.residueTraceLinear
#print axioms CycleQ2ActualMovingQuotientTraceLinear.finite_and_finrank_le_one
