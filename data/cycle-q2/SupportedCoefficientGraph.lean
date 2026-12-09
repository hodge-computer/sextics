import Proposal.SupportedProductRestriction

/-! The coefficient morphism already inside the published graph Gysin map,
with its actual source and refinement compatibility retained explicitly.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2SupportedCoefficientGraph

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2AffineDeRhamFunctorial (exteriorPullback_comp)
open CycleQ2LocalPrincipalGysin (locus union_le)
open CycleQ2LocalPrincipalRestriction (res basic_le)
open CycleQ2ClosedGraphSupport (support complement)
open CycleQ2ClosedGraphRestriction (locus_restrict)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2DoubleGysinCotangent (ideal intersectionRing)
open CycleQ2DoubleGysinTwoSupported (supportedGysinTwo)
open CycleQ2DoubleGysinTwoDeRham (graphSourceMap graphGysinTwo)
open CycleQ2SupportedProductRestriction
  (quotientRestrict quotientRestrict_comp graphSourceMap_restrict supportedGysinTwo_restrict)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

variable (W : FramedOpen p 4) (f g : Γ(X,W.1))
  {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (he : locus f g = (W.1 : Set X) ∩ Set.range i)

/-- The original graph-source precomposition of the original coefficient
Gysin map. This is exactly the map to which graphGysinTwo applies topPost. -/
def gysin : Form k (intersectionRing f g) 2 →+
    Ext (support i W.1) (term p 4 4) 2 :=
  ((Ext.mk₀ (graphSourceMap p W f g i he)).precomp (term p 4 4) (zero_add 2)).comp
    (supportedGysinTwo p W f g)

theorem topPost_gysin (η : Form k (intersectionRing f g) 2) :
    CycleQ2FourfoldTopSupport.topPost p (support i W.1) 2 (gysin p W f g i he η) =
      graphGysinTwo p W f g i he η := rfl

variable {V : FramedOpen p 4} (e : V.1 ≤ W.1)

/-- The actual graph coefficient morphism commutes with every affine
refinement and every ordinary surface two-form. -/
theorem gysin_restrict (η : Form k (intersectionRing f g) 2) :
    (Ext.mk₀ (supportMap
        (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
        (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
        (inf_le_inf e le_rfl) e).τ₃).comp
        (gysin p W f g i he η) (zero_add 2) =
      gysin p V (res e f) (res e g) i (locus_restrict i e f g he)
        (exteriorPullback (quotientRestrict p e f g) 2 η) := by
  change (Ext.mk₀ (supportMap
      (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
      (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
      (inf_le_inf e le_rfl) e).τ₃).comp
      ((Ext.mk₀ (graphSourceMap p W f g i he)).comp
        (supportedGysinTwo p W f g η) (zero_add 2)) (zero_add 2) =
    (Ext.mk₀ (graphSourceMap p V (res e f) (res e g) i (locus_restrict i e f g he))).comp
      (supportedGysinTwo p V (res e f) (res e g)
        (exteriorPullback (quotientRestrict p e f g) 2 η)) (zero_add 2)
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    graphSourceMap_restrict, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun c =>
    (Ext.mk₀ (graphSourceMap p V (res e f) (res e g) i (locus_restrict i e f g he))).comp c
      (zero_add 2)) (supportedGysinTwo_restrict p e f g η)

theorem gysin_projection_restrict (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (supportMap
        (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
        (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
        (inf_le_inf e le_rfl) e).τ₃).comp
        (gysin p W f g i he
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      gysin p V (res e f) (res e g) i (locus_restrict i e f g he)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (res e f) (res e g))) 2
          (exteriorPullback (restrict p e) 2 ω)) := by
  rw [gysin_restrict, ← exteriorPullback_comp, quotientRestrict_comp, exteriorPullback_comp]

end CycleQ2SupportedCoefficientGraph

namespace CycleQ2ActualSurfaceCoefficientGysin

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SmoothSurfaceGysin (Chart)
open CycleQ2SmoothTwoChartAgreement (locus_of_span)
open CycleQ2ClosedGraphSupport (support)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2LocalGysinProjection (surfaceRestriction)
open CycleQ2DoubleGysinCotangent (ideal)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (i : Z ⟶ X) [IsClosedImmersion i] (C : Chart p i)

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance (O : Z.Opens) : Algebra k Γ(Z,O) :=
  (sectionCoefficients (i ≫ p) O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

/-- The coefficient part of the unchanged published surface Gysin map. -/
def onSurface : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2 →+
    Ext (support i C.U.1) (term p 4 4) 2 :=
  CycleQ2GraphSurfaceSections.onSurface p i C.U C.f C.g C.equations 2
    (CycleQ2SupportedCoefficientGraph.gysin p
      (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i
        (locus_of_span i C.U C.f C.g C.equations))

/-- This is the actual affine quotient comparison already used by the
published surface Gysin map, before applying topPost. -/
theorem onSurface_pullback (ω : Form k Γ(X,C.U.1) 2) :
    onSurface p i C (exteriorPullback (surfaceRestriction p i C.U.1) 2 ω) =
      CycleQ2SupportedCoefficientGraph.gysin p
        (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i
          (locus_of_span i C.U C.f C.g C.equations)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal C.f C.g)) 2 ω) :=
  CycleQ2GraphSurfaceSections.onSurface_pullback p i C.U C.f C.g C.equations 2 _ ω

theorem topPost_onSurface (η : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2) :
    CycleQ2FourfoldTopSupport.topPost p (support i C.U.1) 2 (onSurface p i C η) =
      CycleQ2GraphSurfaceProjection.surfaceGysinTwo p i C η := rfl

end CycleQ2ActualSurfaceCoefficientGysin
end

#print axioms CycleQ2SupportedCoefficientGraph.gysin_restrict
#print axioms CycleQ2ActualSurfaceCoefficientGysin.topPost_onSurface
