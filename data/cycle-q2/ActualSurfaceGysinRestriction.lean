import Proposal.SupportedProductRestriction

/-! The published surface Gysin map is natural on genuine affine chart
refinements. Its source is the ordinary two-forms on the actual closed
surface, rather than an assumed presentation or a chosen ambient lift.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ActualSurfaceGysinRestriction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2FiniteExactAffineAtlas (hasFrame_of_affine_le)
open CycleQ2SmoothSurfaceGysin (Chart)
open CycleQ2SmoothTwoChartAgreement (locus_of_span)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2LocalPrincipalRestriction (res)
open CycleQ2LocalGysinProjection (surfaceRestriction)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2AffineDeRhamFunctorial (exteriorPullback_comp)
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2DoubleGysinTwoDeRham (graphGysinTwo_projection)
open CycleQ2GraphSurfaceProjection
  (surfaceGysinTwo surfaceGysinTwo_pullback orderedProduct)
open CycleQ2SupportedProductRestriction (graphGysinTwo_projection_restrict)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (i : Z ⟶ X) [IsClosedImmersion i]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance (O : Z.Opens) : Algebra k Γ(Z,O) :=
  (sectionCoefficients (i ≫ p) O).toAlgebra
local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  HasDerivedCategory.standard _

private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0

variable (C : Chart p i) (V : X.affineOpens) (e : V.1 ≤ C.U.1)

/-- The original equation chart restricted to a smaller actual affine
open. The ideal equality is obtained from restriction of the genuine
closed-immersion ideal sheaf. -/
def restrictChart : Chart p i where
  U := V
  f := res e C.f
  g := res e C.g
  frame := hasFrame_of_affine_le p 4 e C.U.2 V.2 C.frame
  equations := by
    rw [← i.ker.map_ideal (U := V) (V := C.U) e, ← C.equations, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl

/-- The square is the original naturality square of the surface
immersion, bundled with its actual structural field maps. -/
theorem surfaceRestriction_restrict :
    (restrict (i ≫ p) (i.preimage_mono e)).comp (surfaceRestriction p i C.U.1) =
      (surfaceRestriction p i V.1).comp (restrict p e) := by
  ext a
  exact (ConcreteCategory.congr_hom (i.naturality (homOfLE e).op) a).symm

/-- Refining an equation chart commutes with the actual surface two-form
Gysin map and its original graph-support restriction. This applies to all
ordinary two-forms on the actual closed surface; the ambient lift is
constructed from affine closed-immersion surjectivity within the proof. -/
theorem surfaceGysinTwo_restrict (η : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2) :
    E.map (supportMap
        (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
        (show C.U.1 ⊓ complement i ≤ C.U.1 from inf_le_left)
        (inf_le_inf e le_rfl) e).τ₃ ≫ surfaceGysinTwo p i C η =
      surfaceGysinTwo p i (restrictChart p i C V e)
        (exteriorPullback (restrict (i ≫ p) (i.preimage_mono e)) 2 η) := by
  obtain ⟨ω, rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (surfaceRestriction p i C.U.1) (i.app_surjective C.U.1 C.U.2) 2 η
  rw [← exteriorPullback_comp, surfaceRestriction_restrict p i C V e,
    exteriorPullback_comp, surfaceGysinTwo_pullback p i C,
    surfaceGysinTwo_pullback p i (restrictChart p i C V e)]
  let W₀ : FramedOpen p 4 := ⟨C.U.1, C.U.2, C.frame⟩
  let W₁ : FramedOpen p 4 :=
    ⟨V.1, V.2, hasFrame_of_affine_le p 4 e C.U.2 V.2 C.frame⟩
  have h := graphGysinTwo_projection_restrict p (W := W₀) (V := W₁) e C.f C.g i
    (locus_of_span i C.U C.f C.g C.equations) ω
  rw [graphGysinTwo_projection, graphGysinTwo_projection] at h
  exact h

end CycleQ2ActualSurfaceGysinRestriction
end

#print axioms CycleQ2ActualSurfaceGysinRestriction.surfaceRestriction_restrict
#print axioms CycleQ2ActualSurfaceGysinRestriction.surfaceGysinTwo_restrict
