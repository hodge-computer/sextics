import Proposal.ActualSurfaceOrdinaryFrames
import Proposal.PrincipalSmoothAdjunction
import Proposal.ActualMovingResidueNumerators
import Proposal.GeometricLiteralMovingResidueAffineCurve
import Proposal.GeometricMarkedChartDifferentials
import Proposal.GeometricLiteralAbelJacobiSeedLiftDimension

/-!
# The original moving adjunction on actual affine surface charts

The quotient's formal smoothness is deduced from the published Jacobian
cover of the actual moving curve. The ambient cotangent basis and top-form
comparison come from the full augmented surface cover. Quotienting that
actual top-form equivalence identifies ordinary principal adjunction with
the original `chartAdjunction`, retaining its normal-first convention.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ActualMovingAdjunction

open CategoryTheory AlgebraicGeometry Opposite Module
open CycleQ2SeedProjectiveImageCocycle (Surface)
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2CanonicalResidueSheaf (CanonicalForms)
open CycleQ2LiteralNativeDifferentialSections (globalCoefficient)
open CycleQ2GeometricSectionDifferentials
open CycleQ2OrdinaryExteriorSections
open CycleQ2GeometricSurfaceAdjunction (SurfacePoly)
open CycleQ2FullSurfaceResidueCover (patchOpen)
open CycleQ2LiteralMovingResidueFaces (frameEquation poleNumerator)
open CycleQ2LiteralMovingResidueAdjunction
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open CycleQ2LiteralAbelJacobiSeedLift (SeedMinorCover)

attribute [local instance] AffineFrame.surfaceAlgebra AffineFrame.curveAlgebra

local instance canonicalSectionModule (W : Surface.Opens) :
    Module (SectionRing Surface.sheaf W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

local instance canonicalComplexModule (W : Surface.Opens) :
    Module ℂ (CanonicalForms.val.obj (op W)) :=
  Module.compHom _ (algebraMap ℂ (SectionRing Surface.sheaf W))

local instance canonicalComplexTower (W : Surface.Opens) :
    IsScalarTower ℂ (SectionRing Surface.sheaf W) (CanonicalForms.val.obj (op W)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {W : Surface.Opens}

/-- The actual quotient by the framed moving equation is formally smooth. -/
theorem quotient_formallySmooth (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) (j : FrameData W) (hW : IsAffineOpen W) :
    Algebra.FormallySmooth ℂ
      ((SectionRing Surface.sheaf W) ⧸ eqIdeal (frameEquation t j)) := by
  let : Smooth (curveToSurface t ≫ CycleQ2ActualSurfaceOrdinaryFrames.structural) := by
    rw [CycleQ2LiteralAbelJacobiEvaluationSeedForms.curve_structure]
    let := CycleQ2LiteralAbelJacobiSeedLiftDimension.smooth_seed_of_seedMinorCover t hs
    infer_instance
  let : Algebra.Smooth ℂ (CurveRing t W) :=
    CycleQ2ActualSurfaceOrdinaryFrames.section_smooth
      (curveToSurface t ≫ CycleQ2ActualSurfaceOrdinaryFrames.structural)
      ((curveToSurface t) ⁻¹ᵁ W) (hW.preimage (curveToSurface t))
  exact Algebra.FormallySmooth.of_equiv (curveQuotientAlgEquiv hW t ht j).symm

private def topFormEquiv (i : Fin 3) (n s : SurfacePoly)
    (hWP : W ≤ patchOpen (i,n,s)) (hW : IsAffineOpen W) :
    CycleQ2PrincipalSmoothAdjunction.TwoForms (R := SectionRing Surface.sheaf W)
      ≃ₗ[SectionRing Surface.sheaf W] CanonicalForms.val.obj (op W) :=
  LinearEquiv.ofBijective (toExterior Surface.sheaf globalCoefficient W 2)
    (CycleQ2ActualSurfaceOrdinaryFrames.ordinarySurfaceExterior_bijective i n s W hWP hW)

/-- The quotient of the original ordinary-to-sheaf top-form equivalence. -/
private def numeratorEquiv (t : Fin 3 → ℂ) (j : FrameData W)
    (i : Fin 3) (n s : SurfacePoly) (hWP : W ≤ patchOpen (i,n,s))
    (hW : IsAffineOpen W) :
    Numerators (M := CycleQ2PrincipalSmoothAdjunction.TwoForms
      (R := SectionRing Surface.sheaf W)) (frameEquation t j)
      ≃ₗ[SectionRing Surface.sheaf W]
    Numerators (M := CanonicalForms.val.obj (op W)) (frameEquation t j) := by
  let E := topFormEquiv i n s hWP hW
  apply Submodule.Quotient.equiv _ _ E
  rw [eqModule, eqModule, Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr E.surjective]

/-- Both maps are the same normal-first conormal wedge, on all ordinary
curve forms, not just on polynomial differential generators. -/
private theorem numeratorEquiv_adjunction (t : Fin 3 → ℂ) (j : FrameData W)
    (i : Fin 3) (n s : SurfacePoly) (hWP : W ≤ patchOpen (i,n,s))
    (hW : IsAffineOpen W)
    (ω : KaehlerDifferential ℂ
      ((SectionRing Surface.sheaf W) ⧸ eqIdeal (frameEquation t j))) :
    numeratorEquiv t j i n s hWP hW
      (CycleQ2PrincipalSmoothAdjunction.adjunction (frameEquation t j) ω) =
      chartAdjunction t j ω := by
  obtain ⟨β, rfl⟩ := KaehlerDifferential.map_surjective_of_surjective
    ℂ ℂ (SectionRing Surface.sheaf W)
    ((SectionRing Surface.sheaf W) ⧸ eqIdeal (frameEquation t j))
    Ideal.Quotient.mk_surjective ω
  rw [CycleQ2PrincipalSmoothAdjunction.adjunction_map, chartAdjunction_map]
  change (eqModule (M := CanonicalForms.val.obj (op W)) (frameEquation t j)).mkQ
      (toExterior Surface.sheaf globalCoefficient W 2
        (exteriorPower.ιMulti (SectionRing Surface.sheaf W) 2
          ![KaehlerDifferential.D ℂ (SectionRing Surface.sheaf W) (frameEquation t j), β])) =
    (eqModule (M := CanonicalForms.val.obj (op W)) (frameEquation t j)).mkQ
      (poleNumerator t j (toSheaf Surface.sheaf globalCoefficient W β))
  congr 1
  rw [toExterior_wedge]
  rfl

/-- Bijectivity of the original moving conormal map, using only the actual
Jacobian smoothness and the actual Cartier equation's established regularity. -/
theorem chartAdjunction_bijective (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) (j : FrameData W) (i : Fin 3) (n s : SurfacePoly)
    (hWP : W ≤ patchOpen (i,n,s)) (hW : IsAffineOpen W) :
    Function.Bijective (chartAdjunction t j) := by
  let := quotient_formallySmooth t ht hs j hW
  have hf : IsSMulRegular (SectionRing Surface.sheaf W) (frameEquation t j) :=
    CycleQ2SeedSectionDivisorFrames.curveEquation_regular_on_pivot t ht
      j.chart W j.within j.pivot j.pivotUnit j.pivot_eq
  let b := CycleQ2ActualSurfaceOrdinaryFrames.ordinarySurfaceBasis i n s W hWP hW
  have h : (fun ω => numeratorEquiv t j i n s hWP hW
      (CycleQ2PrincipalSmoothAdjunction.adjunction (frameEquation t j) ω)) =
      chartAdjunction t j :=
    funext (numeratorEquiv_adjunction t j i n s hWP hW)
  rw [← h]
  exact (numeratorEquiv t j i n s hWP hW).bijective.comp
    (CycleQ2PrincipalSmoothAdjunction.adjunction_bijective (frameEquation t j) hf b)

/-- The published local curve-to-residue map is bijective on actual affine
opens refining both the moving Cartier frame and the full surface cover. -/
theorem curveAdjunction_bijective (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) (j : FrameData W) (i : Fin 3) (n s : SurfacePoly)
    (hWP : W ≤ patchOpen (i,n,s)) (hW : IsAffineOpen W) :
    Function.Bijective (curveAdjunction hW t ht j) := by
  exact (CycleQ2ActualMovingResidueNumerators.numeratorResidueEquiv t ht j hW).bijective.comp
    ((chartAdjunction_bijective t ht hs j i n s hWP hW).comp
      (CycleQ2GeometricAffineOverlap.differentialEquiv
        (curveQuotientAlgEquiv hW t ht j)).symm.bijective)

end CycleQ2ActualMovingAdjunction
end

#print axioms CycleQ2ActualMovingAdjunction.quotient_formallySmooth
#print axioms CycleQ2ActualMovingAdjunction.chartAdjunction_bijective
#print axioms CycleQ2ActualMovingAdjunction.curveAdjunction_bijective
