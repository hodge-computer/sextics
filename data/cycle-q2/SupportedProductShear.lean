import Proposal.SupportedProductRestriction

/-! A genuine equation change for the supported two-form Gysin product.

The existing closed correction for the shear (f,g) ↦ (f,g+a*f) is
multiplied by the actual ambient two-form. Its product is an ordinary
top-form section on the single right open, so its contribution is an
actual first-minus-second Čech boundary. The conclusion is an equality
of coefficient Ext classes before any de Rham postcomposition.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2SupportedTopProduct

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (Sections)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term coordinates coordinates_restrict)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback onePullback)
open CycleQ2AffineDeRhamFunctorial (exteriorPullback_comp)
open CycleQ2IntrinsicLogSupportClass (ordinaryRestrict)
open CycleQ2LocalGysinProjection (cup22 exteriorMap_cup22)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra

private def cupRight {R : Type} [CommRing R] {M : Type}
    [AddCommGroup M] [Module R M] (β : ⋀[R]^2 M) :
    (⋀[R]^2 M) →+ (⋀[R]^4 M) where
  toFun α := cup22 α β
  map_zero' := Subtype.ext (zero_mul _)
  map_add' α γ := Subtype.ext (add_mul _ _ _)

/-- Multiplication by the restricted actual ambient two-form, followed
by the original framed ordinary-to-intrinsic section equivalence. -/
def multiplySection (W B : FramedOpen p 4) (hB : B.1 ≤ W.1)
    (ω : Form k Γ(X,W.1) 2) : Form k Γ(X,B.1) 2 →+ Sections (term p 4 4) B.1 :=
  (coordinates p 4 B 4).symm.toAddMonoidHom.comp
    (cupRight (exteriorPullback (restrict p hB) 2 ω))

/-- Restriction commutes with the actual top product. The test two-form
need not be closed, since only the top form term is used. -/
theorem multiplySection_restrict (W B C : FramedOpen p 4)
    (hB : B.1 ≤ W.1) (j : C.1 ≤ B.1) (ω : Form k Γ(X,W.1) 2)
    (α : Form k Γ(X,B.1) 2) :
    (term p 4 4).obj.map (homOfLE j).op (multiplySection p W B hB ω α) =
      multiplySection p W C (j.trans hB) ω
        (ordinaryRestrict p 4 B (homOfLE j) α) := by
  apply (coordinates p 4 C 4).injective
  rw [coordinates_restrict p 4 (show C ⟶ B from homOfLE j) 4]
  change exteriorPullback (restrict p j) 4
      ((coordinates p 4 B 4) ((coordinates p 4 B 4).symm
        (cup22 α (exteriorPullback (restrict p hB) 2 ω)))) =
    (coordinates p 4 C 4) ((coordinates p 4 C 4).symm
      (cup22 (exteriorPullback (restrict p j) 2 α)
        (exteriorPullback (restrict p (j.trans hB)) 2 ω)))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  refine (exteriorMap_cup22 (restrict p j).toRingHom (onePullback (restrict p j))
    α (exteriorPullback (restrict p hB) 2 ω)).trans ?_
  rw [CycleQ2FramedAffineSite.restrict_comp, exteriorPullback_comp]

end CycleQ2SupportedTopProduct

namespace CycleQ2SupportedProductShear

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term singleOpen intersection first)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2IntrinsicLogSupportClass (ordinaryRestrict)
open CycleQ2LocalPrincipalGysin (cover union_le)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2DoubleGysinTwoSupported (supportedGysinTwo supportedGysinTwo_projection)
open CycleQ2DoubleGysinTwoDeRham (productSection)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SupportedCechExt (doubleConnecting overlapBoundary ker_connecting)
open CycleQ2SupportedDoubleConnectingRestriction (doubleConnecting_restrict)
open CycleQ2SupportedTopProduct (multiplySection multiplySection_restrict)
open CycleQ2RelativeNativeShearCorrection

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (W : FramedOpen p 4) (f g a : Γ(X,W.1))

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

def commonLe : left f ⊔ commonRight f g a ≤ W.1 :=
  sup_le (X.basicOpen_le f) (inf_le_left.trans (X.basicOpen_le g))

private theorem overlap_allowed : allowed p 4 (commonOverlap f g a) := by
  change IsAffineOpen (X.basicOpen f ⊓ (X.basicOpen g ⊓ X.basicOpen (g+a*f))) ∧
    CycleQ2FiniteExactAffineAtlas.HasFrame p 4
      (X.basicOpen f ⊓ (X.basicOpen g ⊓ X.basicOpen (g+a*f)))
  rw [← X.basicOpen_mul, ← X.basicOpen_mul]
  exact (singleOpen p 4 W (f*(g*(g+a*f)))).2

/-- Multiplying the published shear correction by an arbitrary ambient
test gives an actual top-form Čech boundary on the common cover. -/
theorem product_difference_is_boundary (ω : Form k Γ(X,W.1) 2) :
    (term p 4 4).obj.map (homOfLE (left_new f g a)).op
        (productSection p W f (g+a*f) ω) -
      (term p 4 4).obj.map (homOfLE (left_old f g a)).op
        (productSection p W f g ω) ∈
      (overlapBoundary (Opens.mayerVietorisSquare (left f) (commonRight f g a))
        (term p 4 4)).range := by
  let B := intersection p 4 W f g
  let N := intersection p 4 W f (g+a*f)
  let R := intersection p 4 W g (g+a*f)
  let T : FramedOpen p 4 := ⟨commonOverlap f g a, overlap_allowed p W f g a⟩
  let hB : B.1 ≤ W.1 := (first p 4 W f g).le.trans (X.basicOpen_le f)
  let hN : N.1 ≤ W.1 := (first p 4 W f (g+a*f)).le.trans (X.basicOpen_le f)
  let hR : R.1 ≤ W.1 := (first p 4 W g (g+a*f)).le.trans (X.basicOpen_le g)
  let hT : T.1 ≤ W.1 := inf_le_left.trans (X.basicOpen_le f)
  obtain ⟨η, _, hc⟩ := exists_correction p 4 f g a B.2 N.2 R.2 T.2
  let c := multiplySection p W R hR ω η
  have hd :
      (term p 4 4).obj.map (homOfLE (left_new f g a)).op
          (productSection p W f (g+a*f) ω) -
        (term p 4 4).obj.map (homOfLE (left_old f g a)).op
          (productSection p W f g ω) =
        (term p 4 4).obj.map
          (homOfLE (show T.1 ≤ R.1 from inf_le_right)).op c := by
    change (term p 4 4).obj.map (homOfLE (left_new f g a)).op
        (multiplySection p W N hN ω (newLog p 4 f g a N.2)) -
      (term p 4 4).obj.map (homOfLE (left_old f g a)).op
        (multiplySection p W B hB ω (oldLog p 4 f g B.2)) =
      (term p 4 4).obj.map (homOfLE (show T.1 ≤ R.1 from inf_le_right)).op
        (multiplySection p W R hR ω η)
    rw [multiplySection_restrict p W N T hN (left_new f g a),
      multiplySection_restrict p W B T hB (left_old f g a),
      multiplySection_restrict p W R T hR (show T.1 ≤ R.1 from inf_le_right)]
    change multiplySection p W T hT ω
        (ordinaryRestrict p 4 N (homOfLE (left_new f g a)) (newLog p 4 f g a N.2)) -
      multiplySection p W T hT ω
        (ordinaryRestrict p 4 B (homOfLE (left_old f g a)) (oldLog p 4 f g B.2)) =
      multiplySection p W T hT ω
        (ordinaryRestrict p 4 R (homOfLE (show T.1 ≤ R.1 from inf_le_right)) η)
    rw [← map_sub]
    exact congrArg (multiplySection p W T hT ω) hc.symm
  refine ⟨(0,-c), ?_⟩
  change (term p 4 4).obj.map _ 0 - (term p 4 4).obj.map _ (-c) = _
  rw [map_zero, map_neg, zero_sub, neg_neg]
  exact hd.symm

/-- The original surface two-form Gysin products for the sheared pair
agree after restriction to the original common support cover. This is
an equality in the coefficient Ext group, with no trace hypothesis. -/
theorem supportedGysinTwo_shear (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (supportMap (commonLe p W f g a) (union_le f (g+a*f))
        (sup_le_sup le_rfl inf_le_right) le_rfl).τ₃).comp
        (supportedGysinTwo p W f (g+a*f)
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f (g+a*f))) 2 ω)) (zero_add 2) =
      (Ext.mk₀ (supportMap (commonLe p W f g a) (union_le f g)
        (sup_le_sup le_rfl inf_le_left) le_rfl).τ₃).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) := by
  rw [supportedGysinTwo_projection, supportedGysinTwo_projection]
  change (Ext.mk₀ (supportMap (commonLe p W f g a) (union_le f (g+a*f))
      (sup_le_sup le_rfl inf_le_right) le_rfl).τ₃).comp
      (doubleConnecting (cover f (g+a*f)) (union_le f (g+a*f)) (term p 4 4)
        (productSection p W f (g+a*f) ω)) (zero_add 2) =
    (Ext.mk₀ (supportMap (commonLe p W f g a) (union_le f g)
      (sup_le_sup le_rfl inf_le_left) le_rfl).τ₃).comp
      (doubleConnecting (cover f g) (union_le f g) (term p 4 4)
        (productSection p W f g ω)) (zero_add 2)
  rw [doubleConnecting_restrict, doubleConnecting_restrict]
  apply sub_eq_zero.mp
  rw [← map_sub]
  change _ ∈ (doubleConnecting
    (Opens.mayerVietorisSquare (left f) (commonRight f g a))
    (commonLe p W f g a) (term p 4 4)).ker
  rw [ker_connecting _ _ _ (CycleQ2FramedOpenFormCoefficients.term_acyclic p 4 W 4 0)]
  exact product_difference_is_boundary p W f g a ω

open CycleQ2ClosedGraphSupport (support complement union_eq_complement)
open CycleQ2LocalPrincipalGysin (locus)
open CycleQ2DoubleGysinTwoDeRham (graphSourceMap graphGysinTwo)
open CycleQ2ClosedGraphShear (shear_locus)
open CycleQ2PrincipalLogSupportClass (shear_refined_cover)
open CycleQ2RelativeSupportComposition (supportMap_comp)

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (he : locus f g = (W.1 : Set X) ∩ Set.range i)

/-- The coefficient comparison has the unchanged actual closed-graph
support as source after the two common-cover maps are composed. -/
theorem graphSupportedProduct_shear (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (graphSourceMap p W f (g+a*f) i (shear_locus i f g a he))).comp
        (supportedGysinTwo p W f (g+a*f)
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f (g+a*f))) 2 ω)) (zero_add 2) =
      (Ext.mk₀ (graphSourceMap p W f g i he)).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) := by
  let hZ : W.1 ⊓ complement i ≤ W.1 := inf_le_left
  let hT := commonLe p W f g a
  have ht : W.1 ⊓ complement i ≤ left f ⊔ commonRight f g a :=
    ((shear_refined_cover f g a).trans (union_eq_complement i f g he)).ge
  let m := (supportMap hZ hT ht (show W.1 ≤ W.1 from le_rfl)).τ₃
  let toOld : left f ⊔ commonRight f g a ≤ (cover f g).X₄ :=
    sup_le_sup le_rfl inf_le_left
  let toNew : left f ⊔ commonRight f g a ≤ (cover f (g+a*f)).X₄ :=
    sup_le_sup le_rfl inf_le_right
  let mO := (supportMap hT (union_le f g) toOld (show W.1 ≤ W.1 from le_rfl)).τ₃
  let mN := (supportMap hT (union_le f (g+a*f)) toNew
    (show W.1 ≤ W.1 from le_rfl)).τ₃
  have hcO : m ≫ mO = graphSourceMap p W f g i he :=
    supportMap_comp hZ hT (union_le f g) ht toOld le_rfl le_rfl
  have hcN : m ≫ mN = graphSourceMap p W f (g+a*f) i (shear_locus i f g a he) :=
    supportMap_comp hZ hT (union_le f (g+a*f)) ht toNew le_rfl le_rfl
  let lO := supportedGysinTwo p W f g
    (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)
  let lN := supportedGysinTwo p W f (g+a*f)
    (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f (g+a*f))) 2 ω)
  have hn : (Ext.mk₀ mN).comp lN (zero_add 2) =
      (Ext.mk₀ mO).comp lO (zero_add 2) := supportedGysinTwo_shear p W f g a ω
  change (Ext.mk₀ (graphSourceMap p W f (g+a*f) i (shear_locus i f g a he))).comp lN
      (zero_add 2) = (Ext.mk₀ (graphSourceMap p W f g i he)).comp lO (zero_add 2)
  calc
    _ = (Ext.mk₀ m).comp ((Ext.mk₀ mN).comp lN (zero_add 2)) (zero_add 2) := by
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hcN]
    _ = (Ext.mk₀ m).comp ((Ext.mk₀ mO).comp lO (zero_add 2)) (zero_add 2) :=
      congrArg (fun c => (Ext.mk₀ m).comp c (zero_add 2)) hn
    _ = _ := by
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hcO]

/-- Passing through the existing top-term inclusion gives the same
equation-change equality for the original supported de Rham map. -/
theorem graphGysinTwo_shear_projection (ω : Form k Γ(X,W.1) 2) :
    graphGysinTwo p W f (g+a*f) i (shear_locus i f g a he)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f (g+a*f))) 2 ω) =
      graphGysinTwo p W f g i he
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω) :=
  congrArg (CycleQ2FourfoldTopSupport.topPost p (support i W.1) 2)
    (graphSupportedProduct_shear p W f g a i he ω)

end CycleQ2SupportedProductShear

namespace CycleQ2ActualSurfaceGysinShear

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SmoothSurfaceGysin (Chart)
open CycleQ2SmoothTwoChartAgreement (locus_of_span)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2LocalGysinProjection (surfaceRestriction)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2GraphSurfaceProjection (surfaceGysinTwo)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (i : Z ⟶ X) [IsClosedImmersion i] (C : Chart p i) (a : Γ(X,C.U.1))

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance (O : Z.Opens) : Algebra k Γ(Z,O) :=
  (sectionCoefficients (i ≫ p) O).toAlgebra

/-- The same actual closed surface chart with its second equation sheared. -/
def shearChart : Chart p i where
  U := C.U
  f := C.f
  g := C.g + a*C.f
  frame := C.frame
  equations := (Ideal.span_pair_add_mul_left C.f C.g a).trans C.equations

/-- The original surface Gysin map is unchanged by this actual equation
change, on every two-form of the actual closed surface. -/
theorem surfaceGysinTwo_shear (η : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2) :
    surfaceGysinTwo p i (shearChart p i C a) η = surfaceGysinTwo p i C η := by
  obtain ⟨ω, rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (surfaceRestriction p i C.U.1) (i.app_surjective C.U.1 C.U.2) 2 η
  change CycleQ2GraphSurfaceSections.onSurface p i C.U C.f (C.g+a*C.f)
      (shearChart p i C a).equations 2 _
        (exteriorPullback (surfaceRestriction p i C.U.1) 2 ω) =
    CycleQ2GraphSurfaceSections.onSurface p i C.U C.f C.g C.equations 2 _
      (exteriorPullback (surfaceRestriction p i C.U.1) 2 ω)
  rw [CycleQ2GraphSurfaceSections.onSurface_pullback,
    CycleQ2GraphSurfaceSections.onSurface_pullback]
  exact CycleQ2SupportedProductShear.graphGysinTwo_shear_projection p
    (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g a i
    (locus_of_span i C.U C.f C.g C.equations) ω

end CycleQ2ActualSurfaceGysinShear
end

#print axioms CycleQ2SupportedTopProduct.multiplySection_restrict
#print axioms CycleQ2SupportedProductShear.product_difference_is_boundary
#print axioms CycleQ2SupportedProductShear.supportedGysinTwo_shear
#print axioms CycleQ2SupportedProductShear.graphSupportedProduct_shear
#print axioms CycleQ2ActualSurfaceGysinShear.surfaceGysinTwo_shear
