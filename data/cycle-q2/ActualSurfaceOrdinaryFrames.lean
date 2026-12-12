import Proposal.GeometricSurfaceCoordinateFrames
import Proposal.GeometricAffineOpenOrdinaryDifferentials
import Proposal.GeometricOrdinaryExteriorSections
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Ordinary forms on the actual augmented surface charts

The full augmented-Jacobian cover supplies actual rank-two Kähler bases.
On every affine subopen, the existing ordinary-to-sheaf map transports
those bases to the ordinary section ring. The original exterior-section
map is bijective because its composite with the genuine residue frame is
the existing residue-coordinate equivalence.

This file binds the original maps; it does not assume their bijectivity.
Development elaboration and independent kernel replay are recorded separately.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2ActualSurfaceOrdinaryFrames

open AlgebraicGeometry CategoryTheory Opposite Module
open CycleQ2GeometricSectionDifferentials
open CycleQ2GeometricDifferentialSheaf
open CycleQ2GeometricSheafKaehlerMap
open CycleQ2GeometricExteriorSheaf
open CycleQ2OrdinaryExteriorSections
open CycleQ2AffineOpenOrdinaryDifferentials
open CycleQ2GeometricAffineChartSections
open CycleQ2GeometricDifferentialChartTransport
open CycleQ2GeometricFunctionalDifferentials
open CycleQ2GeometricSurfaceExteriorSections
open CycleQ2GeometricSurfaceAdjunction
open CycleQ2GeometricExteriorLocalFrames

local instance sectionModule {X : Scheme.{0}} (M : X.Modules) (W : X.Opens) :
    Module (SectionRing X.sheaf W) (M.val.obj (op W)) :=
  (M.val.obj (op W)).isModule

local instance differentialModule {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (W : X.Opens) :
    Module (SectionRing X.sheaf W)
      ((differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W)) :=
  ((differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W)).isModule

local instance exteriorModule {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) (W : X.Opens) :
    Module (SectionRing X.sheaf W)
      ((exteriorSheaf X.sheaf
        (differentialSheaf X.sheaf (schemeCoefficient f)).val n).val.obj (op W)) :=
  ((exteriorSheaf X.sheaf
    (differentialSheaf X.sheaf (schemeCoefficient f)).val n).val.obj (op W)).isModule

section Ordinary

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- Smoothness of an affine section algebra uses its actual structural
complex coefficient map. -/
theorem section_smooth [Smooth f] (W : X.Opens) (hW : IsAffineOpen W) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
    Algebra.Smooth ℂ (SectionRing X.sheaf W) := by
  let := sectionAlgebra X.sheaf (schemeCoefficient f) W
  apply RingHom.smooth_algebraMap.mp
  change ((f.appLE ⊤ W (by simp)).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).Smooth
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (f.smooth_appLE (isAffineOpen_top _) hW (by simp))

/-- The existing ordinary Kähler-to-sheaf map, now as its proved equivalence. -/
def oneFormIso (W : X.Opens) (hW : IsAffineOpen W) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
    SectionForms X.sheaf (schemeCoefficient f) W ≃ₗ[SectionRing X.sheaf W]
      (differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
  exact LinearEquiv.ofBijective (toSheaf X.sheaf (schemeCoefficient f) W)
    (toSheaf_bijective_of_isAffineOpen (schemeCoefficient f) W hW)

private def ordinaryExteriorMap (W : X.Opens) (hW : IsAffineOpen W) (n : ℕ) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
    (⋀[SectionRing X.sheaf W]^n (SectionForms X.sheaf (schemeCoefficient f) W))
      →ₗ[SectionRing X.sheaf W]
    (⋀[SectionRing X.sheaf W]^n
      ((differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W))) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
  exact exteriorPower.map n (oneFormIso f W hW).toLinearMap

private theorem ordinaryExteriorMap_bijective (W : X.Opens)
    (hW : IsAffineOpen W) (n : ℕ) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
    Function.Bijective (ordinaryExteriorMap f W hW n) := by
  let := sectionAlgebra X.sheaf (schemeCoefficient f) W
  let e := oneFormIso f W hW
  let L := exteriorPower.map n e.symm.toLinearMap
  have hLeft : Function.LeftInverse L (ordinaryExteriorMap f W hW n) := by
    intro ω
    change exteriorPower.map n e.symm.toLinearMap
      (exteriorPower.map n e.toLinearMap ω) = ω
    erw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.symm_comp,
      exteriorPower.map_id, LinearMap.id_apply]
  have hRight : Function.RightInverse L (ordinaryExteriorMap f W hW n) := by
    intro ω
    change exteriorPower.map n e.toLinearMap
      (exteriorPower.map n e.symm.toLinearMap ω) = ω
    erw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.comp_symm,
      exteriorPower.map_id, LinearMap.id_apply]
  exact ⟨hLeft.injective, hRight.surjective⟩

/-- Both routes use the original exterior sheafification unit. -/
theorem toExterior_factor (W : X.Opens) (hW : IsAffineOpen W) (n : ℕ) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
    toExterior X.sheaf (schemeCoefficient f) W n =
      (exteriorSection X.sheaf
        (differentialSheaf X.sheaf (schemeCoefficient f)).val n W).comp
          (ordinaryExteriorMap f W hW n) := by
  let := sectionAlgebra X.sheaf (schemeCoefficient f) W
  apply exteriorPower.linearMap_ext
  ext ω
  change toExterior X.sheaf (schemeCoefficient f) W n
    (exteriorPower.ιMulti (SectionRing X.sheaf W) n ω) = _
  erw [toExterior_wedge]
  change _ = exteriorSection X.sheaf
    (differentialSheaf X.sheaf (schemeCoefficient f)).val n W
      (exteriorPower.map n (oneFormIso f W hW).toLinearMap
        (exteriorPower.ιMulti (SectionRing X.sheaf W) n ω))
  erw [exteriorPower.map_apply_ιMulti]
  rfl

end Ordinary

section AugmentedChart

variable {X : Scheme.{0}} {U : X.Opens}
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    (v : Fin 2 → SurfacePoly) (n t : SurfacePoly)
    (e : U.toScheme ≅ Spec (CommRingCat.of (AdjunctionPatch v n t)))
    (he : e.inv ≫ U.ι ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (AdjunctionPatch v n t))))

/-- Ordinary rank two on every affine subopen of an actual augmented chart. -/
def chartOrdinaryBasis (W : X.Opens) (hWU : W ≤ U) (hW : IsAffineOpen W) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
    Basis (Fin 2) (SectionRing X.sheaf W)
      (SectionForms X.sheaf (schemeCoefficient f) W) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
  let b : Basis (Fin 2) (SectionRing X.sheaf W)
      ((differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W)) :=
    chartSectionBasis e f he (localSurfaceKaehlerBasis v n t)
      (Over.mk (homOfLE hWU))
  let eΩ : ((differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W))
      ≃ₗ[SectionRing X.sheaf W] SectionForms X.sheaf (schemeCoefficient f) W :=
    (oneFormIso f W hW).symm
  exact b.map eΩ

include he

/-- The original exterior-section map is an equivalence on the entire patch,
including non-polynomial sections on arbitrary subopens. -/
theorem chartExteriorSection_bijective (W : X.Opens) (hWU : W ≤ U) :
    Function.Bijective (exteriorSection X.sheaf
      (differentialSheaf X.sheaf (schemeCoefficient f)).val 2 W) := by
  let C : (⋀[SectionRing X.sheaf W]^2
      ((differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W)))
      ≃ₗ[SectionRing X.sheaf W] SectionRing X.sheaf W :=
    chartResidueCoordinate f v n t e he (Over.mk (homOfLE hWU))
  let F : ((exteriorSheaf X.sheaf
      (differentialSheaf X.sheaf (schemeCoefficient f)).val 2).val.obj (op W))
      ≃ₗ[SectionRing X.sheaf W] SectionRing X.sheaf W :=
    (chartResidueLocalFrame f v n t e he).app W hWU
  have hc (ω : ⋀[SectionRing X.sheaf W]^2
      ((differentialSheaf X.sheaf (schemeCoefficient f)).val.obj (op W))) :
      F (exteriorSection X.sheaf
        (differentialSheaf X.sheaf (schemeCoefficient f)).val 2 W ω) = C ω :=
    chartResidueLocalFrame_exteriorSection f v n t e he W hWU ω
  constructor
  · intro α β hαβ
    apply C.injective
    exact (hc α).symm.trans ((congrArg F hαβ).trans (hc β))
  · intro s
    refine ⟨C.symm (F s), ?_⟩
    apply F.injective
    exact (hc _).trans (C.apply_symm_apply _)

/-- The actual map from ordinary top forms to the canonical-form sheaf is
bijective on every affine subopen of the augmented chart. -/
theorem chartOrdinaryExterior_bijective (W : X.Opens) (hWU : W ≤ U)
    (hW : IsAffineOpen W) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W
    Function.Bijective (toExterior X.sheaf (schemeCoefficient f) W 2) := by
  let := sectionAlgebra X.sheaf (schemeCoefficient f) W
  rw [toExterior_factor f W hW 2]
  exact (chartExteriorSection_bijective f v n t e he W hWU).comp
    (ordinaryExteriorMap_bijective f W hW 2)

end AugmentedChart

section ActualSurface

open CycleQ2CartierProjectiveCover CycleQ2GeometricSurfaceDehomogenizedCharts
open CycleQ2GeometricSurfaceJacobianCharts CycleQ2GeometricSurfaceCoefficients
open CycleQ2GeometricCanonicalGluing CycleQ2ThirdSurfaceChart
open CycleQ2SurfaceCommonOpen CycleQ2SurfaceResidueSheafOverlap
open CycleQ2FullSurfaceResidueCover

abbrev Surface := projectiveSurface (57 : ℂ) 1
abbrev structural := CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1
abbrev coefficient := schemeCoefficient structural

/-- The actual ordinary cotangent basis on every affine augmented-patch
subopen of the fixed surface. The full surface cover is the published one. -/
def ordinarySurfaceBasis (i : Fin 3) (n t : SurfacePoly) (W : Surface.Opens)
    (hWP : W ≤ patchOpen (i,n,t)) (hW : IsAffineOpen W) :
    letI := sectionAlgebra Surface.sheaf coefficient W
    Basis (Fin 2) (SectionRing Surface.sheaf W)
      (SectionForms Surface.sheaf coefficient W) := by
  letI := sectionAlgebra Surface.sheaf coefficient W
  exact match i, hWP with
    | 0, h => chartOrdinaryBasis structural (firstEquations 57 1) n t
        (firstPatchChart 57 1 n t) (firstPatchChart_overComplex 57 1 n t) W h hW
    | 1, h => chartOrdinaryBasis structural (secondEquations 57 1) n t
        (secondPatchChart 57 1 n t) (secondPatchChart_overComplex 57 1 n t) W h hW
    | 2, h => chartOrdinaryBasis structural (thirdEquations 57 1) n t
        (thirdPatchChart 57 1 n t) (thirdPatchChart_overComplex 57 1 n t) W h hW

/-- Bijectivity of the original ordinary-to-canonical-form map on actual
affine subopens of the full augmented surface cover. -/
theorem ordinarySurfaceExterior_bijective (i : Fin 3) (n t : SurfacePoly)
    (W : Surface.Opens) (hWP : W ≤ patchOpen (i,n,t)) (hW : IsAffineOpen W) :
    letI := sectionAlgebra Surface.sheaf coefficient W
    Function.Bijective (toExterior Surface.sheaf coefficient W 2) := by
  let := sectionAlgebra Surface.sheaf coefficient W
  fin_cases i
  · exact chartOrdinaryExterior_bijective structural
      (firstEquations 57 1) n t (firstPatchChart 57 1 n t)
      (firstPatchChart_overComplex 57 1 n t) W hWP hW
  · exact chartOrdinaryExterior_bijective structural
      (secondEquations 57 1) n t (secondPatchChart 57 1 n t)
      (secondPatchChart_overComplex 57 1 n t) W hWP hW
  · exact chartOrdinaryExterior_bijective structural
      (thirdEquations 57 1) n t (thirdPatchChart 57 1 n t)
      (thirdPatchChart_overComplex 57 1 n t) W hWP hW

end ActualSurface
end CycleQ2ActualSurfaceOrdinaryFrames

#print axioms CycleQ2ActualSurfaceOrdinaryFrames.ordinarySurfaceBasis
#print axioms CycleQ2ActualSurfaceOrdinaryFrames.ordinarySurfaceExterior_bijective
