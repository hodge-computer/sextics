import Proposal.GeometricLiteralNativeGaugeSections

/-!
# The refined scalar cup and its nonzero derived class

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Actual refined scalar cohomology and the explicit gauge coboundary

The original projected cup is restricted to the actual twelve-open cover
using the existing finite-cover Cech-to-derived comparison. Subtracting
the constructed alternating gauge boundary preserves the same genuine
derived scalar class. Identification of its increasing face values with
the actual native contraction is a separate representative binding.
-/

noncomputable section

namespace CycleQ2LiteralGaugeAdjustedCohomology

open AlgebraicGeometry CategoryTheory TopologicalSpace
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2FiniteCechDescent CycleQ2CartierProjectiveCover CycleQ2LiteralCartierProjectedCup
  CycleQ2LiteralNativeGaugeSections

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

def oldFiniteCup : Two coefficientSheaf (coverFamily 57 1) :=
  CycleQ2FourToFiniteCech.extendTwo (coverFamily 57 1) projectedCup

theorem oldFiniteCup_normalized : NormalizedTwo coefficientSheaf (coverFamily 57 1) oldFiniteCup :=
  CycleQ2FourToFiniteCech.extendTwo_normalized (coverFamily 57 1) projectedCup

theorem oldFiniteCup_closed : IsTwoCocycle coefficientSheaf (coverFamily 57 1) oldFiniteCup :=
  CycleQ2FourToFiniteCech.extendTwo_closed (coverFamily 57 1)
    CycleQ2ProjectiveCartierIntersections.literal_cover projectedCup projectedCup_closed

def refinedOriginalCup : Two coefficientSheaf cover :=
  CycleQ2FiniteCechRefinement.restrictTwo (coverFamily 57 1) cover Prod.fst cover_first oldFiniteCup

theorem refinedOriginalCup_normalized : NormalizedTwo coefficientSheaf cover refinedOriginalCup :=
  CycleQ2FiniteCechRefinement.restrictTwo_normalized (coverFamily 57 1) cover Prod.fst cover_first
    oldFiniteCup oldFiniteCup_normalized

theorem refinedOriginalCup_closed : IsTwoCocycle coefficientSheaf cover refinedOriginalCup :=
  CycleQ2FiniteCechRefinement.restrictTwo_closed (coverFamily 57 1) cover Prod.fst cover_first
    oldFiniteCup oldFiniteCup_closed

theorem refinedOriginalCup_class :
    cechTwoClass cover cover_covers refinedOriginalCup refinedOriginalCup_normalized refinedOriginalCup_closed =
      projectedDerivedClass := by
  calc
    _ = cechTwoClass (coverFamily 57 1) CycleQ2ProjectiveCartierIntersections.literal_cover
        oldFiniteCup oldFiniteCup_normalized oldFiniteCup_closed :=
      CycleQ2FiniteCechRefinement.cechTwoClass_refinement (coverFamily 57 1) cover Prod.fst cover_first
        CycleQ2ProjectiveCartierIntersections.literal_cover cover_covers oldFiniteCup oldFiniteCup_normalized oldFiniteCup_closed
    _ = projectedDerivedClass := CycleQ2FourToFiniteCech.finiteClass_eq_fourClass (coverFamily 57 1)
      CycleQ2ProjectiveCartierIntersections.literal_cover projectedCup projectedCup_closed

def gaugeAdjustedCup : Two coefficientSheaf cover := refinedOriginalCup - gaugeBoundary

theorem faceValue_sub (c d : Two coefficientSheaf cover)
    (u v w : CycleQ2LiteralProjectiveIntersections.Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) :
    faceValue coefficientSheaf cover (c - d) u v w W hu hv hw =
      faceValue coefficientSheaf cover c u v w W hu hv hw -
        faceValue coefficientSheaf cover d u v w W hu hv hw := map_sub _ _ _

theorem gaugeAdjustedCup_normalized : NormalizedTwo coefficientSheaf cover gaugeAdjustedCup where
  repeat12 u w W hu hw := by
    rw [gaugeAdjustedCup, faceValue_sub, refinedOriginalCup_normalized.repeat12,
      gaugeBoundary_normalized.repeat12, sub_self]
  repeat23 u v W hu hv := by
    rw [gaugeAdjustedCup, faceValue_sub, refinedOriginalCup_normalized.repeat23,
      gaugeBoundary_normalized.repeat23, sub_self]
  swap12 u v w W hu hv hw := by
    rw [gaugeAdjustedCup, faceValue_sub, faceValue_sub, refinedOriginalCup_normalized.swap12,
      gaugeBoundary_normalized.swap12]
    abel
  swap23 u v w W hu hv hw := by
    rw [gaugeAdjustedCup, faceValue_sub, faceValue_sub, refinedOriginalCup_normalized.swap23,
      gaugeBoundary_normalized.swap23]
    abel

theorem gaugeAdjustedCup_closed : IsTwoCocycle coefficientSheaf cover gaugeAdjustedCup := by
  intro u v w z W hu hv hw hz
  have h0 := refinedOriginalCup_closed u v w z W hu hv hw hz
  have h1 := gaugeBoundary_closed u v w z W hu hv hw hz
  change faceValue coefficientSheaf cover (refinedOriginalCup - gaugeBoundary) v w z W hv hw hz -
    faceValue coefficientSheaf cover (refinedOriginalCup - gaugeBoundary) u w z W hu hw hz +
    faceValue coefficientSheaf cover (refinedOriginalCup - gaugeBoundary) u v z W hu hv hz -
    faceValue coefficientSheaf cover (refinedOriginalCup - gaugeBoundary) u v w W hu hv hw = 0
  simp only [faceValue_sub]
  linear_combination (norm := abel) h0 - h1

theorem gaugeAdjustedCup_class :
    cechTwoClass cover cover_covers gaugeAdjustedCup gaugeAdjustedCup_normalized gaugeAdjustedCup_closed =
      projectedDerivedClass := by
  rw [← refinedOriginalCup_class]
  apply cechTwoClass_eq_of_difference_boundary cover cover_covers gaugeAdjustedCup refinedOriginalCup
    gaugeAdjustedCup_normalized refinedOriginalCup_normalized gaugeAdjustedCup_closed refinedOriginalCup_closed (-gaugeOne)
  intro u v w W hu hv hw
  have hb := faceValue_gaugeBoundary u v w W hu hv hw
  change boundaryValue coefficientSheaf cover (-gaugeOne) u v w W hu hv hw =
    faceValue coefficientSheaf cover (gaugeAdjustedCup - refinedOriginalCup) u v w W hu hv hw
  rw [faceValue_sub, gaugeAdjustedCup, faceValue_sub]
  unfold boundaryValue edgeValue at *
  simp only [Pi.neg_apply, map_neg] at *
  linear_combination (norm := abel) hb

def gaugeAdjustedClass : coefficientSheaf.H' 2 ⊤ :=
  cechTwoClass cover cover_covers gaugeAdjustedCup gaugeAdjustedCup_normalized gaugeAdjustedCup_closed

theorem gaugeAdjustedClass_eq_original : gaugeAdjustedClass = projectedDerivedClass := gaugeAdjustedCup_class

theorem gaugeAdjustedClass_ne_zero : gaugeAdjustedClass ≠ 0 := by
  rw [gaugeAdjustedClass_eq_original]
  exact projectedDerivedClass_ne_zero

end CycleQ2LiteralGaugeAdjustedCohomology

end

/-!
## Actual section values of the native cup and the frame gauge

All values live in the original additive structure sheaf on common
opens. The actual native restriction laws identify pair gauge sections
with their values on the genuine triple intersection. On increasing
vertices the existing finite Cech gauge boundary is precisely the local
frameGaugeBoundary, with no antisymmetry imposed on raw native cups.
-/

noncomputable section

namespace CycleQ2LiteralNativeCupSectionValues

open AlgebraicGeometry CategoryTheory TopologicalSpace
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2CartierProjectiveCover CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionRestrictions CycleQ2LiteralNativeFrameGauge
  CycleQ2LiteralNativeCupFrameGauge CycleQ2LiteralNativeGaugeNaturality
  CycleQ2LiteralNativeGaugeSections CycleQ2LiteralCartierProjectionBinding

def intersectionValue (s : Finset Vertex) (hs : s.Nonempty) (W : Opens (projectiveSurface 57 1))
    (hW : W ≤ closedOpen s) : ClosedRing s →+ Sections coefficientSheaf W :=
  (res coefficientSheaf hW).comp (closedSectionsEquiv s hs).toAddEquiv.toAddMonoidHom

theorem intersectionValue_restrict {s t : Finset Vertex} (hst : s ⊆ t) (hs : s.Nonempty) (ht : t.Nonempty)
    (W : Opens (projectiveSurface 57 1)) (hW : W ≤ closedOpen t) (x : ClosedRing s) :
    intersectionValue t ht W hW (closedRestriction hst x) =
      intersectionValue s hs W (hW.trans (closedOpen_mono hst)) x := by
  change res coefficientSheaf hW (closedSectionsEquiv t ht (closedRestriction hst x)) = _
  rw [← closedSectionsEquiv_restrict hs ht hst x]
  exact res_comp coefficientSheaf _ _ _

theorem rawGaugeValue_common (s : Finset Vertex) (hs : s.Nonempty) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (W : Opens (projectiveSurface 57 1)) (hW : W ≤ closedOpen s)
    (hU : W ≤ cover u) (hV : W ≤ cover v) :
    rawGaugeValue u v W hU hV = intersectionValue s hs W hW (frameGauge s u v hu hv) := by
  have hpair : ({u,v} : Finset Vertex) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  rw [← frameGauge_restrict hpair u v (by simp) (by simp)]
  exact (intersectionValue_restrict hpair (by simp) hs W hW _).symm

theorem common_le_triple (u v w : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) : W ≤ closedOpen {u,v,w} := by
  rw [closedOpen_eq]
  refine le_iInf (fun x => le_iInf (fun hx => ?_))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hu
  · exact hv
  · exact hw

def nativeCupValue (u v w : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) : Sections coefficientSheaf W :=
  intersectionValue {u,v,w} (by simp) W (common_le_triple u v w W hu hv hw)
    (nativeCup {u,v,w} u v w (by simp) (by simp) (by simp))

def coneCupValue (u v w : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) : Sections coefficientSheaf W :=
  intersectionValue {u,v,w} (by simp) W (common_le_triple u v w W hu hv hw)
    (projectedConeCup {u,v,w} u v w (by simp) (by simp) (by simp))

def gaugeBoundaryValue (u v w : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) : Sections coefficientSheaf W :=
  intersectionValue {u,v,w} (by simp) W (common_le_triple u v w W hu hv hw)
    (frameGaugeBoundary {u,v,w} u v w (by simp) (by simp) (by simp))

theorem nativeCupValue_eq_cone_sub_boundary (u v w : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) :
    nativeCupValue u v w W hu hv hw = coneCupValue u v w W hu hv hw - gaugeBoundaryValue u v w W hu hv hw := by
  change intersectionValue _ _ _ _ (nativeCup _ _ _ _ _ _ _) = _
  rw [nativeCup_eq_projectedConeCup_sub_boundary, map_sub]
  rfl

theorem gaugeBoundaryValue_increasing (u v w : Vertex) (huv : rank u < rank v) (hvw : rank v < rank w)
    (W : Opens (projectiveSurface 57 1)) (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) :
    boundaryValue coefficientSheaf cover gaugeOne u v w W hu hv hw = gaugeBoundaryValue u v w W hu hv hw := by
  have huw := lt_trans huv hvw
  unfold boundaryValue
  rw [edgeValue_gaugeOne, edgeValue_gaugeOne, edgeValue_gaugeOne,
    if_pos hvw, if_pos huw, if_pos huv]
  rw [rawGaugeValue_common {u,v,w} (by simp) v w (by simp) (by simp) W (common_le_triple u v w W hu hv hw),
    rawGaugeValue_common {u,v,w} (by simp) u w (by simp) (by simp) W (common_le_triple u v w W hu hv hw),
    rawGaugeValue_common {u,v,w} (by simp) u v (by simp) (by simp) W (common_le_triple u v w W hu hv hw)]
  change intersectionValue _ _ _ _ _ - intersectionValue _ _ _ _ _ + intersectionValue _ _ _ _ _ =
    intersectionValue {u,v,w} (by simp) W (common_le_triple u v w W hu hv hw)
      (frameGauge {u,v,w} v w (by simp) (by simp) - frameGauge {u,v,w} u w (by simp) (by simp) +
        frameGauge {u,v,w} u v (by simp) (by simp))
  rw [map_add, map_sub]

theorem intersectionValue_projectSection (s : Finset Vertex) (t : Finset (Fin 4))
    (ht : CycleQ2LiteralConeIntersectionTransport.Admits s t) (hs : s.Nonempty) (hnt : t.Nonempty)
    (W : Opens (projectiveSurface 57 1)) (hW : W ≤ closedOpen s)
    (x : CycleQ2LiteralConeIntersectionTransport.OldClosed t) :
    intersectionValue s hs W hW (CycleQ2LiteralProjectiveIntersectionProjection.closedProjection s
      (CycleQ2LiteralConeIntersectionTransport.closedMap s t ht x)) =
      res coefficientSheaf (hW.trans (closedOpen_le_coverPatch s t ht))
        (CycleQ2LiteralCartierProjectedCup.projectSection t hnt
          (CycleQ2LiteralCartierSplittings.closedRingEquiv t x)) := by
  change res coefficientSheaf hW (closedSectionsEquiv s hs _) = _
  rw [projectSection_closedMap s t ht hs hnt x]
  exact res_comp coefficientSheaf _ _ _

end CycleQ2LiteralNativeCupSectionValues

end

/-!
## The original projected cup on increasing refined faces

The actual section values of the transported cone cup are the original
four projective cup faces restricted to the twelve-open cover. On
nondecreasing original Cartier indices, repeated indices give the
correct zero values and the four strict faces retain their original
representatives. All equality-of-open transports are actual sheaf maps.
-/

noncomputable section

namespace CycleQ2LiteralNativeConeSectionFaces

open AlgebraicGeometry CategoryTheory TopologicalSpace
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2CartierProjectiveCover CycleQ2ProjectiveCartierIntersections
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralNativeCupFrameGauge
  CycleQ2LiteralNativeCupOriginalFaces CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralGaugeAdjustedCohomology CycleQ2LiteralNativeCupSectionValues
  CycleQ2LiteralCartierProjectedCup CycleQ2LiteralCartierCupClass

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

theorem refinedOriginalCup_faceValue (u v w : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) :
    faceValue coefficientSheaf cover refinedOriginalCup u v w W hu hv hw =
      CycleQ2FourToFiniteCech.faceAt (coverFamily 57 1) projectedCup u.1 v.1 w.1 W
        (hu.trans (cover_first u)) (hv.trans (cover_first v)) (hw.trans (cover_first w)) := by
  rw [refinedOriginalCup, CycleQ2FiniteCechRefinement.faceValue_restrictTwo]
  exact CycleQ2FourToFiniteCech.faceValue_extendTwo (coverFamily 57 1) projectedCup u.1 v.1 w.1 W _ _ _

theorem coneCupValue_original012 (l m n : Fin 3) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover (0,l)) (hv : W ≤ cover (1,m)) (hw : W ≤ cover (2,n)) :
    coneCupValue (0,l) (1,m) (2,n) W hu hv hw =
      faceValue coefficientSheaf cover refinedOriginalCup (0,l) (1,m) (2,n) W hu hv hw := by
  rw [refinedOriginalCup_faceValue]
  unfold coneCupValue
  rw [projectedConeCup_original012, intersectionValue_projectSection]
  change res coefficientSheaf _ (projectSection {0,1,2} (by simp) cupRepresentative.1.1) =
    res coefficientSheaf _ (tripleSectionsEquiv 57 1 0 1 2
      (projectSection {0,1,2} (by simp) cupRepresentative.1.1))
  change res coefficientSheaf _ (projectSection {0,1,2} (by simp) cupRepresentative.1.1) =
    res coefficientSheaf _ (res coefficientSheaf _ (projectSection {0,1,2} (by simp) cupRepresentative.1.1))
  rw [res_comp]

theorem coneCupValue_original013 (l m n : Fin 3) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover (0,l)) (hv : W ≤ cover (1,m)) (hw : W ≤ cover (3,n)) :
    coneCupValue (0,l) (1,m) (3,n) W hu hv hw =
      faceValue coefficientSheaf cover refinedOriginalCup (0,l) (1,m) (3,n) W hu hv hw := by
  rw [refinedOriginalCup_faceValue]
  unfold coneCupValue
  rw [projectedConeCup_original013, intersectionValue_projectSection]
  change res coefficientSheaf _ (projectSection {0,1,3} (by simp) cupRepresentative.1.2) =
    res coefficientSheaf _ (tripleSectionsEquiv 57 1 0 1 3
      (projectSection {0,1,3} (by simp) cupRepresentative.1.2))
  change res coefficientSheaf _ (projectSection {0,1,3} (by simp) cupRepresentative.1.2) =
    res coefficientSheaf _ (res coefficientSheaf _ (projectSection {0,1,3} (by simp) cupRepresentative.1.2))
  rw [res_comp]

theorem coneCupValue_original023 (l m n : Fin 3) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover (0,l)) (hv : W ≤ cover (2,m)) (hw : W ≤ cover (3,n)) :
    coneCupValue (0,l) (2,m) (3,n) W hu hv hw =
      faceValue coefficientSheaf cover refinedOriginalCup (0,l) (2,m) (3,n) W hu hv hw := by
  rw [refinedOriginalCup_faceValue]
  unfold coneCupValue
  rw [projectedConeCup_original023, map_zero]
  change 0 = res coefficientSheaf _ (tripleSectionsEquiv 57 1 0 2 3
    (projectSection {0,2,3} (by simp) cupRepresentative.2.1))
  simp only [cupRepresentative023, map_zero]

theorem coneCupValue_original123 (l m n : Fin 3) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover (1,l)) (hv : W ≤ cover (2,m)) (hw : W ≤ cover (3,n)) :
    coneCupValue (1,l) (2,m) (3,n) W hu hv hw =
      faceValue coefficientSheaf cover refinedOriginalCup (1,l) (2,m) (3,n) W hu hv hw := by
  rw [refinedOriginalCup_faceValue]
  unfold coneCupValue
  rw [projectedConeCup_original123, map_zero]
  change 0 = res coefficientSheaf _ (tripleSectionsEquiv 57 1 1 2 3
    (projectSection {1,2,3} (by simp) cupRepresentative.2.2))
  simp only [cupRepresentative123, map_zero]

theorem projectedConeCup_sameFirstCartier (s : Finset Vertex) (a : Fin 4) (l m : Fin 3) (w : Vertex)
    (hu : (a,l) ∈ s) (hv : (a,m) ∈ s) (hw : w ∈ s) :
    projectedConeCup s (a,l) (a,m) w hu hv hw = 0 := by
  rw [projectedConeCup_corrections]
  exact sub_self _

theorem coneCupValue_refined_repeatFirst (a : Fin 4) (l m : Fin 3) (w : Vertex)
    (W : Opens (projectiveSurface 57 1)) (hu : W ≤ cover (a,l)) (hv : W ≤ cover (a,m)) (hw : W ≤ cover w) :
    coneCupValue (a,l) (a,m) w W hu hv hw =
      faceValue coefficientSheaf cover refinedOriginalCup (a,l) (a,m) w W hu hv hw := by
  unfold coneCupValue
  rw [projectedConeCup_sameFirstCartier, map_zero]
  rw [refinedOriginalCup, CycleQ2FiniteCechRefinement.faceValue_restrictTwo]
  exact (oldFiniteCup_normalized.repeat12 a w.1 W (hu.trans (cover_first (a,l))) (hw.trans (cover_first w))).symm

theorem coneCupValue_refined_repeatLast (u : Vertex) (a : Fin 4) (m n : Fin 3)
    (W : Opens (projectiveSurface 57 1)) (hu : W ≤ cover u) (hv : W ≤ cover (a,m)) (hw : W ≤ cover (a,n)) :
    coneCupValue u (a,m) (a,n) W hu hv hw =
      faceValue coefficientSheaf cover refinedOriginalCup u (a,m) (a,n) W hu hv hw := by
  unfold coneCupValue
  rw [projectedConeCup_sameLastCartier, map_zero]
  rw [refinedOriginalCup, CycleQ2FiniteCechRefinement.faceValue_restrictTwo]
  exact (oldFiniteCup_normalized.repeat23 u.1 a W (hu.trans (cover_first u)) (hv.trans (cover_first (a,m)))).symm

theorem coneCupValue_refined_nondecreasing (u v w : Vertex) (huv : u.1 ≤ v.1) (hvw : v.1 ≤ w.1)
    (W : Opens (projectiveSurface 57 1)) (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) :
    coneCupValue u v w W hu hv hw = faceValue coefficientSheaf cover refinedOriginalCup u v w W hu hv hw := by
  rcases u with ⟨a,l⟩
  rcases v with ⟨b,m⟩
  rcases w with ⟨c,n⟩
  by_cases hab : a = b
  · subst b
    exact coneCupValue_refined_repeatFirst a l m (c,n) W hu hv hw
  by_cases hbc : b = c
  · subst c
    exact coneCupValue_refined_repeatLast (a,l) b m n W hu hv hw
  have hab' : a.val < b.val := by
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    change a.val ≤ b.val at huv
    omega
  have hbc' : b.val < c.val := by
    have hne : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    change b.val ≤ c.val at hvw
    omega
  have hcases : (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
      (a.val = 0 ∧ b.val = 1 ∧ c.val = 3) ∨
      (a.val = 0 ∧ b.val = 2 ∧ c.val = 3) ∨
      (a.val = 1 ∧ b.val = 2 ∧ c.val = 3) := by
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    omega
  rcases hcases with h | h | h | h
  · rcases h with ⟨ha,hb,hc⟩
    have ha' : a = 0 := Fin.ext ha
    have hb' : b = 1 := Fin.ext hb
    have hc' : c = 2 := Fin.ext hc
    subst a
    subst b
    subst c
    exact coneCupValue_original012 l m n W hu hv hw
  · rcases h with ⟨ha,hb,hc⟩
    have ha' : a = 0 := Fin.ext ha
    have hb' : b = 1 := Fin.ext hb
    have hc' : c = 3 := Fin.ext hc
    subst a
    subst b
    subst c
    exact coneCupValue_original013 l m n W hu hv hw
  · rcases h with ⟨ha,hb,hc⟩
    have ha' : a = 0 := Fin.ext ha
    have hb' : b = 2 := Fin.ext hb
    have hc' : c = 3 := Fin.ext hc
    subst a
    subst b
    subst c
    exact coneCupValue_original023 l m n W hu hv hw
  · rcases h with ⟨ha,hb,hc⟩
    have ha' : a = 1 := Fin.ext ha
    have hb' : b = 2 := Fin.ext hb
    have hc' : c = 3 := Fin.ext hc
    subst a
    subst b
    subst c
    exact coneCupValue_original123 l m n W hu hv hw

end CycleQ2LiteralNativeConeSectionFaces

end

/-!
## The actual native scalar cup represents the original nonzero derived class

The cochain below is defined directly from the actual native contraction
on increasing vertices, with the six alternating extensions and zero
repeated vertices. The proved projection and frame-gauge identities
identify it with the original refined projected cup minus the explicit
gauge boundary. Its actual derived scalar class is therefore the earlier
nonzero class, in the original additive structure sheaf.

Identification with a cup of the actual differential-sheaf Chern and KS
classes remains a further factor comparison.
-/

noncomputable section

namespace CycleQ2LiteralNativeCupDerivedClass

open AlgebraicGeometry CategoryTheory TopologicalSpace
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent
  CycleQ2CartierProjectiveCover CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralNativeGaugeSections CycleQ2LiteralGaugeAdjustedCohomology
  CycleQ2LiteralNativeCupSectionValues CycleQ2LiteralNativeConeSectionFaces

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

theorem gaugeAdjustedCup_increasing (u v w : Vertex) (huv : rank u < rank v) (hvw : rank v < rank w)
    (W : Opens (projectiveSurface 57 1)) (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) :
    faceValue coefficientSheaf cover gaugeAdjustedCup u v w W hu hv hw = nativeCupValue u v w W hu hv hw := by
  rw [gaugeAdjustedCup, CycleQ2LiteralGaugeAdjustedCohomology.faceValue_sub, faceValue_gaugeBoundary,
    ← coneCupValue_refined_nondecreasing u v w (rank_first_mono (Nat.le_of_lt huv))
      (rank_first_mono (Nat.le_of_lt hvw)) W hu hv hw,
    gaugeBoundaryValue_increasing u v w huv hvw]
  exact (nativeCupValue_eq_cone_sub_boundary u v w W hu hv hw).symm

/-- Direct alternating extension of the actual native contraction on
increasing vertices of the original twelve-open atlas. -/
def nativeCupCocycle : Two coefficientSheaf cover := fun u v w =>
  let W := (cover u ⊓ cover v) ⊓ cover w
  let hu : W ≤ cover u := inf_le_left.trans inf_le_left
  let hv : W ≤ cover v := inf_le_left.trans inf_le_right
  let hw : W ≤ cover w := inf_le_right
  if rank u < rank v ∧ rank v < rank w then nativeCupValue u v w W hu hv hw
  else if rank u < rank w ∧ rank w < rank v then -nativeCupValue u w v W hu hw hv
  else if rank v < rank u ∧ rank u < rank w then -nativeCupValue v u w W hv hu hw
  else if rank v < rank w ∧ rank w < rank u then nativeCupValue v w u W hv hw hu
  else if rank w < rank u ∧ rank u < rank v then nativeCupValue w u v W hw hu hv
  else if rank w < rank v ∧ rank v < rank u then -nativeCupValue w v u W hw hv hu
  else 0

theorem nativeCupCocycle_increasing (u v w : Vertex) (huv : rank u < rank v) (hvw : rank v < rank w) :
    nativeCupCocycle u v w = nativeCupValue u v w ((cover u ⊓ cover v) ⊓ cover w)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right := by
  dsimp only [nativeCupCocycle]
  rw [if_pos ⟨huv,hvw⟩]

theorem nativeCupCocycle_eq_gaugeAdjusted : nativeCupCocycle = gaugeAdjustedCup := by
  funext u v w
  let W := (cover u ⊓ cover v) ⊓ cover w
  have hu : W ≤ cover u := inf_le_left.trans inf_le_left
  have hv : W ≤ cover v := inf_le_left.trans inf_le_right
  have hw : W ≤ cover w := inf_le_right
  have hself : faceValue coefficientSheaf cover gaugeAdjustedCup u v w W hu hv hw = gaugeAdjustedCup u v w :=
    res_self coefficientSheaf W _
  rw [← hself]
  dsimp only [nativeCupCocycle]
  split_ifs with h012 h021 h102 h120 h201 h210
  · exact (gaugeAdjustedCup_increasing u v w h012.1 h012.2 W hu hv hw).symm
  · rw [gaugeAdjustedCup_normalized.swap23 u v w W hu hv hw,
      gaugeAdjustedCup_increasing u w v h021.1 h021.2 W hu hw hv]
  · rw [gaugeAdjustedCup_normalized.swap12 u v w W hu hv hw,
      gaugeAdjustedCup_increasing v u w h102.1 h102.2 W hv hu hw]
  · rw [gaugeAdjustedCup_normalized.rotate v w u W hv hw hu,
      gaugeAdjustedCup_increasing v w u h120.1 h120.2 W hv hw hu]
  · rw [← gaugeAdjustedCup_normalized.rotate u v w W hu hv hw,
      gaugeAdjustedCup_increasing w u v h201.1 h201.2 W hw hu hv]
  · rw [gaugeAdjustedCup_normalized.swap12 u v w W hu hv hw,
      ← gaugeAdjustedCup_normalized.rotate v u w W hv hu hw,
      gaugeAdjustedCup_increasing w v u h210.1 h210.2 W hw hv hu]
  · have hrep : rank u = rank v ∨ rank v = rank w ∨ rank u = rank w := by omega
    rcases hrep with h | h | h
    · have he := rank_injective h
      subst v
      exact (gaugeAdjustedCup_normalized.repeat12 u w W hu hw).symm
    · have he := rank_injective h
      subst w
      exact (gaugeAdjustedCup_normalized.repeat23 u v W hu hv).symm
    · have he := rank_injective h
      subst w
      exact (gaugeAdjustedCup_normalized.repeat13 u v W hu hv).symm

theorem nativeCupCocycle_normalized : NormalizedTwo coefficientSheaf cover nativeCupCocycle := by
  rw [nativeCupCocycle_eq_gaugeAdjusted]
  exact gaugeAdjustedCup_normalized

theorem nativeCupCocycle_closed : IsTwoCocycle coefficientSheaf cover nativeCupCocycle := by
  rw [nativeCupCocycle_eq_gaugeAdjusted]
  exact gaugeAdjustedCup_closed

def nativeCupDerivedClass : coefficientSheaf.H' 2 ⊤ :=
  cechTwoClass cover cover_covers nativeCupCocycle nativeCupCocycle_normalized nativeCupCocycle_closed

theorem nativeCupDerivedClass_eq_original :
    nativeCupDerivedClass = CycleQ2LiteralCartierProjectedCup.projectedDerivedClass := by
  unfold nativeCupDerivedClass
  simpa only [nativeCupCocycle_eq_gaugeAdjusted] using gaugeAdjustedCup_class

theorem nativeCupDerivedClass_ne_zero : nativeCupDerivedClass ≠ 0 := by
  rw [nativeCupDerivedClass_eq_original]
  exact CycleQ2LiteralCartierProjectedCup.projectedDerivedClass_ne_zero

end CycleQ2LiteralNativeCupDerivedClass

end
