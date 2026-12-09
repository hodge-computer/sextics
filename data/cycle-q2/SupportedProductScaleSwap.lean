import Proposal.SupportedProductShear

/-! Unit scaling and interchange for the actual supported top product.

The source maps are the original graph support refinements. The interchange
uses the negative intersection map in the original Mayer--Vietoris swap
sequence; this cancels the negative sign of the two-log form.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SupportedDoubleConnectingSwap

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf Sections freeOpenMap freeOpenSections)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SupportedCechExt (doubleConnecting)
open CycleQ2DerivedSupportSwap (overlapLE unionLE swapSequence)
open CycleQ2SupportedDoubleConnectingRestriction (doubleConnecting_natural_source)

variable {X : TopCat.{0}}
local instance : HasExt.{1} (AbSheaf X) := HasExt.standard _

theorem doubleConnecting_swap (U V : Opens X) {W : Opens X}
    (h : U ⊔ V ≤ W) (h' : V ⊔ U ≤ W) (F : AbSheaf X)
    (s : Sections F (U ⊓ V)) (s' : Sections F (V ⊓ U))
    (hs : s' = -(F.obj.map (homOfLE (overlapLE U V)).op s)) :
    (Ext.mk₀ (supportMap h' h (unionLE U V) le_rfl).τ₃).comp
        (doubleConnecting (Opens.mayerVietorisSquare U V) h F s) (zero_add 2) =
      doubleConnecting (Opens.mayerVietorisSquare V U) h' F s' := by
  apply doubleConnecting_natural_source
    (Opens.mayerVietorisSquare V U) (Opens.mayerVietorisSquare U V)
    h' h (unionLE U V) le_rfl (swapSequence U V) rfl F s s'
  apply (freeOpenSections F (V ⊓ U)).injective
  change freeOpenSections F (V ⊓ U)
      ((-freeOpenMap (overlapLE U V)) ≫ (freeOpenSections F (U ⊓ V)).symm s) =
    freeOpenSections F (V ⊓ U) ((freeOpenSections F (V ⊓ U)).symm s')
  simp only [Preadditive.neg_comp, map_neg,
    CycleQ2InjectiveCech.freeOpenSections_naturality,
    AddEquiv.apply_symm_apply, hs]

end CycleQ2SupportedDoubleConnectingSwap

namespace CycleQ2SupportedProductGraphChanges

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2DoubleGysinTwoSupported (supportedGysinTwo)
open CycleQ2DoubleGysinTwoDeRham (graphSourceMap)
open CycleQ2LocalPrincipalGysin (cover locus union_le)
open CycleQ2ClosedGraphSupport (complement union_eq_complement)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComposition (supportMap_comp)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (W : FramedOpen p 4) (f g f' g' : Γ(X,W.1))
  {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (he : locus f g = (W.1 : Set X) ∩ Set.range i)
  (he' : locus f' g' = (W.1 : Set X) ∩ Set.range i)

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

/-- Composing a comparison on the actual principal support sources with
the original graph-source refinements retains the same coefficient class. -/
theorem graphSupportedProduct_eq (ω : Form k Γ(X,W.1) 2)
    (u : (cover f' g').X₄ ≤ (cover f g).X₄)
    (ht : (Ext.mk₀ (supportMap (union_le f' g') (union_le f g) u le_rfl).τ₃).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      supportedGysinTwo p W f' g'
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f' g')) 2 ω)) :
    (Ext.mk₀ (graphSourceMap p W f g i he)).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      (Ext.mk₀ (graphSourceMap p W f' g' i he')).comp
        (supportedGysinTwo p W f' g'
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f' g')) 2 ω)) (zero_add 2) := by
  let m := (supportMap (union_le f' g') (union_le f g) u
    (show W.1 ≤ W.1 from le_rfl)).τ₃
  have hc : graphSourceMap p W f' g' i he' ≫ m = graphSourceMap p W f g i he :=
    supportMap_comp
      (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
      (union_le f' g') (union_le f g)
      (union_eq_complement i f' g' he').ge u le_rfl le_rfl
  rw [← hc, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun c => (Ext.mk₀ (graphSourceMap p W f' g' i he')).comp c
    (zero_add 2)) ht

end CycleQ2SupportedProductGraphChanges

namespace CycleQ2SupportedProductSwap

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term intersection first second)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2IntrinsicLogSupportClass (ordinaryRestrict logForm)
open CycleQ2IntrinsicPrincipalScale (log_restrict)
open CycleQ2PrincipalLogRestriction (unit_restrict)
open CycleQ2PrincipalLogSupportClass (restrictionUnit)
open CycleQ2DerivedSupportSwap (overlapLE unionLE)
open CycleQ2SupportedTopProduct (multiplySection multiplySection_restrict)
open CycleQ2LocalPrincipalGysin (cover locus union_le)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2DoubleGysinTwoSupported (supportedGysinTwo supportedGysinTwo_projection)
open CycleQ2DoubleGysinTwoDeRham (productSection graphSourceMap graphGysinTwo)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SupportedCechExt (doubleConnecting)
open CycleQ2SupportedDoubleConnectingSwap (doubleConnecting_swap)
open CycleQ2ClosedGraphGeneratorChanges (swap_locus)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (W : FramedOpen p 4) (f g : Γ(X,W.1))

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

private theorem unit_algRestrict {T O : X.Opens} (t : Γ(X,W.1))
    (h : O ≤ X.basicOpen t) (j : T ≤ O) :
    Units.map (restrict p j).toRingHom (restrictionUnit t h) =
      restrictionUnit t (j.trans h) := unit_restrict t h j

theorem productSection_swap (ω : Form k Γ(X,W.1) 2) :
    productSection p W g f ω =
      -((term p 4 4).obj.map
        (homOfLE (overlapLE (X.basicOpen f) (X.basicOpen g))).op
        (productSection p W f g ω)) := by
  let B := intersection p 4 W f g
  let N := intersection p 4 W g f
  let j : N.1 ≤ B.1 := overlapLE (X.basicOpen f) (X.basicOpen g)
  let hB : B.1 ≤ W.1 := (first p 4 W f g).le.trans (X.basicOpen_le f)
  let hN : N.1 ≤ W.1 := (first p 4 W g f).le.trans (X.basicOpen_le g)
  let old := logForm p 4 B (restrictionUnit f inf_le_left) (restrictionUnit g inf_le_right)
  let new := logForm p 4 N (restrictionUnit g inf_le_left) (restrictionUnit f inf_le_right)
  have hl : new = -ordinaryRestrict p 4 B (homOfLE j) old := by
    dsimp only [old]
    rw [log_restrict, unit_algRestrict, unit_algRestrict]
    exact CycleQ2DoubleLogarithmicClass.twoLog_swap (K := k)
      (restrictionUnit f (show N.1 ≤ X.basicOpen f from inf_le_right))
      (restrictionUnit g (show N.1 ≤ X.basicOpen g from inf_le_left))
  change multiplySection p W N hN ω new =
    -((term p 4 4).obj.map (homOfLE j).op (multiplySection p W B hB ω old))
  rw [multiplySection_restrict p W B N hB j]
  change multiplySection p W N hN ω new =
    -(multiplySection p W N hN ω (ordinaryRestrict p 4 B (homOfLE j) old))
  rw [← map_neg]
  exact congrArg (multiplySection p W N hN ω) hl

theorem supportedGysinTwo_swap (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (supportMap (union_le g f) (union_le f g)
        (unionLE (X.basicOpen f) (X.basicOpen g)) le_rfl).τ₃).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      supportedGysinTwo p W g f
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal g f)) 2 ω) := by
  rw [supportedGysinTwo_projection, supportedGysinTwo_projection]
  exact doubleConnecting_swap (X.basicOpen f) (X.basicOpen g)
    (union_le f g) (union_le g f) (term p 4 4)
    (productSection p W f g ω) (productSection p W g f ω)
    (productSection_swap p W f g ω)

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (he : locus f g = (W.1 : Set X) ∩ Set.range i)

theorem graphSupportedProduct_swap (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (graphSourceMap p W f g i he)).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      (Ext.mk₀ (graphSourceMap p W g f i ((swap_locus f g).trans he))).comp
        (supportedGysinTwo p W g f
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal g f)) 2 ω)) (zero_add 2) :=
  CycleQ2SupportedProductGraphChanges.graphSupportedProduct_eq p W f g g f i he _ ω
    (unionLE (X.basicOpen f) (X.basicOpen g)) (supportedGysinTwo_swap p W f g ω)

theorem graphGysinTwo_swap_projection (ω : Form k Γ(X,W.1) 2) :
    graphGysinTwo p W f g i he
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω) =
      graphGysinTwo p W g f i ((swap_locus f g).trans he)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal g f)) 2 ω) :=
  congrArg (CycleQ2FourfoldTopSupport.topPost p (CycleQ2ClosedGraphSupport.support i W.1) 2)
    (graphSupportedProduct_swap p W f g i he ω)

end CycleQ2SupportedProductSwap

namespace CycleQ2SupportedProductScale

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term intersection first singleOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2IntrinsicLogSupportClass (ordinaryRestrict logForm)
open CycleQ2IntrinsicPrincipalScale (log_restrict)
open CycleQ2PrincipalLogRestriction (unit_restrict)
open CycleQ2PrincipalLogSupportClass (restrictionUnit restrictionUnit_val)
open CycleQ2LocalPrincipalScaleInvariant (scaled refineLeft)
open CycleQ2SupportedTopProduct (multiplySection multiplySection_restrict)
open CycleQ2LocalPrincipalGysin (cover locus union_le)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2DoubleGysinTwoSupported (supportedGysinTwo supportedGysinTwo_projection)
open CycleQ2DoubleGysinTwoDeRham (productSection graphSourceMap graphGysinTwo)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SupportedCechExt (doubleConnecting overlapBoundary ker_connecting)
open CycleQ2SupportedDoubleConnectingRestriction (doubleConnecting_restrict)
open CycleQ2ClosedGraphGeneratorChanges (scale_locus)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (W : FramedOpen p 4) (f g : Γ(X,W.1)) (r : Γ(X,W.1)ˣ)

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

private def restrictedUnit {O : X.Opens} (hO : O ≤ W.1) : Γ(X,O)ˣ :=
  Units.map (restrict p hO).toRingHom r

private theorem restrictedUnit_restrict {O T : X.Opens} (hO : O ≤ W.1) (j : T ≤ O) :
    Units.map (restrict p j).toRingHom (restrictedUnit p W r hO) =
      restrictedUnit p W r (j.trans hO) := by
  apply Units.ext
  change restrict p j (restrict p hO (r : Γ(X,W.1))) =
    restrict p (j.trans hO) (r : Γ(X,W.1))
  exact (AlgHom.congr_fun (CycleQ2FramedAffineSite.restrict_comp p hO j) r).symm

private theorem unit_algRestrict {O T : X.Opens} (t : Γ(X,W.1))
    (h : O ≤ X.basicOpen t) (j : T ≤ O) :
    Units.map (restrict p j).toRingHom (restrictionUnit t h) =
      restrictionUnit t (j.trans h) := unit_restrict t h j

private theorem restrictionUnit_scaled {O : X.Opens} (h : O ≤ X.basicOpen (scaled f r)) :
    restrictionUnit (scaled f r) h =
      restrictedUnit p W r (h.trans (X.basicOpen_le (scaled f r))) *
        restrictionUnit f (h.trans (refineLeft f r)) := by
  apply Units.ext
  rw [restrictionUnit_val, Units.val_mul, restrictionUnit_val]
  let ρ := (X.presheaf.map
    (homOfLE (h.trans (X.basicOpen_le (scaled f r)))).op).hom
  change ρ ((r : Γ(X,W.1))*f) = ρ r * ρ f
  exact map_mul ρ _ _

/-- The extra unit logarithm, multiplied by the actual test form,
extends to the single second principal open. -/
theorem product_difference_is_boundary (ω : Form k Γ(X,W.1) 2) :
    productSection p W (scaled f r) g ω -
      (term p 4 4).obj.map
        (homOfLE (inf_le_inf (refineLeft f r) (show X.basicOpen g ≤ X.basicOpen g from le_rfl))).op
        (productSection p W f g ω) ∈
      (overlapBoundary (cover (scaled f r) g) (term p 4 4)).range := by
  let B := intersection p 4 W f g
  let N := intersection p 4 W (scaled f r) g
  let R := singleOpen p 4 W g
  let j : N.1 ≤ B.1 := inf_le_inf (refineLeft f r) le_rfl
  let q : N.1 ≤ R.1 := inf_le_right
  let hB : B.1 ≤ W.1 := (first p 4 W f g).le.trans (X.basicOpen_le f)
  let hN : N.1 ≤ W.1 := (first p 4 W (scaled f r) g).le.trans (X.basicOpen_le (scaled f r))
  let hR : R.1 ≤ W.1 := X.basicOpen_le g
  let old := logForm p 4 B (restrictionUnit f inf_le_left) (restrictionUnit g inf_le_right)
  let new := logForm p 4 N (restrictionUnit (scaled f r) inf_le_left)
    (restrictionUnit g inf_le_right)
  let correction := logForm p 4 R (restrictedUnit p W r hR) (restrictionUnit g le_rfl)
  have hl : new = ordinaryRestrict p 4 B (homOfLE j) old +
      ordinaryRestrict p 4 R (homOfLE q) correction := by
    rw [old, correction, log_restrict, log_restrict,
      unit_algRestrict, unit_algRestrict, unit_algRestrict, restrictedUnit_restrict]
    rw [new, restrictionUnit_scaled]
    exact (CycleQ2DoubleLogarithmicClass.twoLog_mul_left (K := k)
      (restrictedUnit p W r (q.trans hR))
      (restrictionUnit f (show N.1 ≤ X.basicOpen f from inf_le_left.trans (refineLeft f r)))
      (restrictionUnit g (show N.1 ≤ X.basicOpen g from inf_le_right))).trans (add_comm _ _)
  let c := multiplySection p W R hR ω correction
  have hd : productSection p W (scaled f r) g ω -
      (term p 4 4).obj.map (homOfLE j).op (productSection p W f g ω) =
      (term p 4 4).obj.map (homOfLE q).op c := by
    change multiplySection p W N hN ω new -
      (term p 4 4).obj.map (homOfLE j).op (multiplySection p W B hB ω old) =
      (term p 4 4).obj.map (homOfLE q).op (multiplySection p W R hR ω correction)
    rw [multiplySection_restrict p W B N hB j,
      multiplySection_restrict p W R N hR q]
    change multiplySection p W N hN ω new -
      multiplySection p W N hN ω (ordinaryRestrict p 4 B (homOfLE j) old) =
      multiplySection p W N hN ω (ordinaryRestrict p 4 R (homOfLE q) correction)
    rw [hl, map_add]
    abel
  refine ⟨(0,-c), ?_⟩
  change (term p 4 4).obj.map _ 0 - (term p 4 4).obj.map _ (-c) = _
  rw [map_zero, map_neg, zero_sub, neg_neg]
  exact hd.symm

theorem supportedGysinTwo_scale (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (supportMap (union_le (scaled f r) g) (union_le f g)
        (sup_le_sup (refineLeft f r) le_rfl) le_rfl).τ₃).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      supportedGysinTwo p W (scaled f r) g
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (scaled f r) g)) 2 ω) := by
  rw [supportedGysinTwo_projection, supportedGysinTwo_projection]
  change (Ext.mk₀ (supportMap (union_le (scaled f r) g) (union_le f g)
      (sup_le_sup (refineLeft f r) le_rfl) le_rfl).τ₃).comp
      (doubleConnecting (cover f g) (union_le f g) (term p 4 4)
        (productSection p W f g ω)) (zero_add 2) =
    doubleConnecting (cover (scaled f r) g) (union_le (scaled f r) g) (term p 4 4)
      (productSection p W (scaled f r) g ω)
  rw [doubleConnecting_restrict]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  change _ ∈ (doubleConnecting (cover (scaled f r) g)
    (union_le (scaled f r) g) (term p 4 4)).ker
  rw [ker_connecting _ _ _ (CycleQ2FramedOpenFormCoefficients.term_acyclic p 4 W 4 0)]
  exact product_difference_is_boundary p W f g r ω

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (he : locus f g = (W.1 : Set X) ∩ Set.range i)

theorem graphSupportedProduct_scale (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (graphSourceMap p W f g i he)).comp
        (supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      (Ext.mk₀ (graphSourceMap p W (scaled f r) g i ((scale_locus f g r).trans he))).comp
        (supportedGysinTwo p W (scaled f r) g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (scaled f r) g)) 2 ω)) (zero_add 2) :=
  CycleQ2SupportedProductGraphChanges.graphSupportedProduct_eq p W f g (scaled f r) g
    i he _ ω (sup_le_sup (refineLeft f r) le_rfl) (supportedGysinTwo_scale p W f g r ω)

theorem graphGysinTwo_scale_projection (ω : Form k Γ(X,W.1) 2) :
    graphGysinTwo p W f g i he
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω) =
      graphGysinTwo p W (scaled f r) g i ((scale_locus f g r).trans he)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (scaled f r) g)) 2 ω) :=
  congrArg (CycleQ2FourfoldTopSupport.topPost p (CycleQ2ClosedGraphSupport.support i W.1) 2)
    (graphSupportedProduct_scale p W f g r i he ω)

end CycleQ2SupportedProductScale

namespace CycleQ2ActualSurfaceGysinScaleSwap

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
  (i : Z ⟶ X) [IsClosedImmersion i] (C : Chart p i)

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance (O : Z.Opens) : Algebra k Γ(Z,O) :=
  (sectionCoefficients (i ≫ p) O).toAlgebra

def swapChart : Chart p i where
  U := C.U
  f := C.g
  g := C.f
  frame := C.frame
  equations := (Ideal.span_pair_comm C.g C.f).trans C.equations

def scaleChart (r : Γ(X,C.U.1)ˣ) : Chart p i where
  U := C.U
  f := (r : Γ(X,C.U.1))*C.f
  g := C.g
  frame := C.frame
  equations := by
    rw [Ideal.span_insert, Ideal.span_singleton_mul_left_unit r.isUnit,
      ← Ideal.span_insert]
    exact C.equations

theorem surfaceGysinTwo_swap (η : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2) :
    surfaceGysinTwo p i (swapChart p i C) η = surfaceGysinTwo p i C η := by
  obtain ⟨ω, rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (surfaceRestriction p i C.U.1) (i.app_surjective C.U.1 C.U.2) 2 η
  change CycleQ2GraphSurfaceSections.onSurface p i C.U C.g C.f
      (swapChart p i C).equations 2 _
        (exteriorPullback (surfaceRestriction p i C.U.1) 2 ω) =
    CycleQ2GraphSurfaceSections.onSurface p i C.U C.f C.g C.equations 2 _
      (exteriorPullback (surfaceRestriction p i C.U.1) 2 ω)
  rw [CycleQ2GraphSurfaceSections.onSurface_pullback,
    CycleQ2GraphSurfaceSections.onSurface_pullback]
  exact (CycleQ2SupportedProductSwap.graphGysinTwo_swap_projection p
    (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i
    (locus_of_span i C.U C.f C.g C.equations) ω).symm

theorem surfaceGysinTwo_scale (r : Γ(X,C.U.1)ˣ)
    (η : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2) :
    surfaceGysinTwo p i (scaleChart p i C r) η = surfaceGysinTwo p i C η := by
  obtain ⟨ω, rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (surfaceRestriction p i C.U.1) (i.app_surjective C.U.1 C.U.2) 2 η
  change CycleQ2GraphSurfaceSections.onSurface p i C.U ((r : Γ(X,C.U.1))*C.f) C.g
      (scaleChart p i C r).equations 2 _
        (exteriorPullback (surfaceRestriction p i C.U.1) 2 ω) =
    CycleQ2GraphSurfaceSections.onSurface p i C.U C.f C.g C.equations 2 _
      (exteriorPullback (surfaceRestriction p i C.U.1) 2 ω)
  rw [CycleQ2GraphSurfaceSections.onSurface_pullback,
    CycleQ2GraphSurfaceSections.onSurface_pullback]
  exact (CycleQ2SupportedProductScale.graphGysinTwo_scale_projection p
    (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g r i
    (locus_of_span i C.U C.f C.g C.equations) ω).symm

end CycleQ2ActualSurfaceGysinScaleSwap

end

#print axioms CycleQ2SupportedDoubleConnectingSwap.doubleConnecting_swap
#print axioms CycleQ2SupportedProductSwap.supportedGysinTwo_swap
#print axioms CycleQ2SupportedProductSwap.graphSupportedProduct_swap
#print axioms CycleQ2SupportedProductScale.supportedGysinTwo_scale
#print axioms CycleQ2SupportedProductScale.graphSupportedProduct_scale
#print axioms CycleQ2ActualSurfaceGysinScaleSwap.surfaceGysinTwo_swap
#print axioms CycleQ2ActualSurfaceGysinScaleSwap.surfaceGysinTwo_scale
