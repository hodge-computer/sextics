import Proposal.GeometricLiteralOrbitAction
import Proposal.GeometricSeedProjectiveImageCocycle
import Proposal.GeometricChartSectionPullback
import Proposal.GeometricLiteralMovingDivisorCoordinate
import Proposal.GeometricLiteralMovingDivisorOrbitPrincipal
import Proposal.GeometricLiteralOrbitChern
import Proposal.GeometricLiteralMovingDivisorOrbitFrames
import Proposal.GeometricLiteralHyperplaneCotangent
import Proposal.GeometricLiteralMovingDivisorChern
import Proposal.GeometricFiniteCechHOneRefinement
import Proposal.GeometricLiteralChernGauge
import Proposal.GeometricLiteralOrbitChernResidue

/-!
# The Chern trace of the moving divisor via the cyclic orbit

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Pullback of the original dehomogenized equations by the projective action

A homogeneous numerator of degree n transforms by polynomial substitution and
the inverse nth power of the scalar acting on its chart denominator. The
formula holds in the actual structure sheaf on arbitrary subopens.
-/

noncomputable section

namespace CycleQ2LiteralMovingDivisorOrbitPullback

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
  CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2GeometricSeedNormalIdeals
  CycleQ2GeometricCartierNormalLift CycleQ2CartierSurfaceGrading
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2GeometricSurfaceOverlap
  CycleQ2SeedCyclicAction CycleQ2SurfaceCoordinateSections
  CycleQ2SeedProjectiveImageCocycle CycleQ2LiteralOrbitAction

/-- Scalar of the action on the three weight-one coordinates used in the cover. -/
def coordinateScale (z : ℂ) : Fin 3 → ℂ := ![z^2, z, 1]

theorem coordinateScale_ne_zero (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 3) :
    coordinateScale z i ≠ 0 := by
  have h : z ≠ 0 := by rintro rfl; norm_num at hz
  fin_cases i <;> simp [coordinateScale, h]

theorem action_coordinateDen (z : ℂ) (hz : z^3 = 1) (i : Fin 3) :
    surfaceGradedAction z hz (coordinateDen 57 1 i.succ) =
      coordinateDen 57 1 i.succ * surfaceQuotient 57 1 (C (coordinateScale z i)) := by
  change surfaceAction z hz (surfaceQuotient 57 1 (X i.succ.castSucc)) = _
  rw [surfaceAction_polynomial, polynomialAction_X, ← map_mul]
  apply congrArg (surfaceQuotient 57 1)
  fin_cases i <;> simp [actionValues, coordinateScale, mul_comm]

theorem preimage_patch_le (z : ℂ) (hz : z^3 = 1) (i : Fin 3) :
    (closedProjectiveAction z hz).hom ⁻¹ᵁ Patch i ≤ Patch i :=
  Proj.basicOpen_mono (surfaceGrade 57 1) _ _ ⟨_, action_coordinateDen z hz i⟩

theorem preimage_patch (z : ℂ) (hz : z^3 = 1) (i : Fin 3) :
    (closedProjectiveAction z hz).hom ⁻¹ᵁ Patch i = Patch i := by
  apply le_antisymm (preimage_patch_le z hz i)
  apply Proj.basicOpen_mono (surfaceGrade 57 1)
  refine ⟨surfaceQuotient 57 1 (C (coordinateScale z i)⁻¹), ?_⟩
  rw [action_coordinateDen, mul_assoc]
  have hc : C (coordinateScale z i) * C (coordinateScale z i)⁻¹ = (1 : WeightedPoly) := by
    rw [← map_mul, mul_inv_cancel₀ (coordinateScale_ne_zero z hz i), map_one]
  rw [← map_mul, hc, map_one, mul_one]

theorem polynomialSection_pullback (z : ℂ) (hz : z^3 = 1) (i : Fin 3)
    (V W : Surface.Opens) (hi : V ≤ Patch i)
    (hW : W ≤ (closedProjectiveAction z hz).hom ⁻¹ᵁ V)
    (n : ℕ) (p : WeightedPoly) (hp : p.IsWeightedHomogeneous weight n) :
    (closedProjectiveAction z hz).hom.appLE V W hW (polynomialSection i V hi p) =
      polynomialSection i W
        ((hW.trans ((closedProjectiveAction z hz).hom.preimage_mono hi)).trans
          (preimage_patch_le z hz i))
        (C ((coordinateScale z i)⁻¹ ^ n) * polynomialAction z p) := by
  let f := surfaceGradedAction z hz
  let j := (closedProjectiveAction z hz).hom
  let a := coordinateDen 57 1 i.succ
  let c := coordinateScale z i
  let q := C (c⁻¹ ^ n) * polynomialAction z p
  have hq : q.IsWeightedHomogeneous weight n := by
    simpa only [zero_add] using (isWeightedHomogeneous_C weight (c⁻¹ ^ n)).mul (polynomialAction_weighted z hp)
  have hc : surfaceQuotient 57 1 (C c) ∈ surfaceGrade 57 1 0 :=
    surfaceQuotient_mem_grade 57 1 (isWeightedHomogeneous_C weight c)
  have he : f a = a * surfaceQuotient 57 1 (C c) := action_coordinateDen z hz i
  let x := homogeneousFraction 57 1 i.succ n p hp
  let y := homogeneousFraction 57 1 i.succ n q hq
  have hm : Away.map f a x = awayMap (surfaceGrade 57 1) hc he y := by
    apply HomogeneousLocalization.val_injective
    simp only [x, y, homogeneousFraction, Away.map_mk, awayMap_mk, Away.val_mk]
    have hnum : f (surfaceQuotient 57 1 p) =
        surfaceQuotient 57 1 q * surfaceQuotient 57 1 (C c) ^ n := by
      change surfaceAction z hz (surfaceQuotient 57 1 p) = _
      rw [surfaceAction_polynomial, ← map_pow, ← map_mul]
      apply congrArg (surfaceQuotient 57 1)
      dsimp only [q]
      rw [← map_pow, mul_right_comm, ← map_mul, ← mul_pow,
        inv_mul_cancel₀ (coordinateScale_ne_zero z hz i), one_pow, map_one, one_mul]
    rw [hnum]
  have ht := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE f
    (cyclic_irrelevant_le_map f (surfaceAction_cube z hz)) (coordinate_mem_grade 57 1 i.succ)) x
  change j.appLE (Patch i) (j ⁻¹ᵁ Patch i) le_rfl ((Proj.awayToSection _ a) x) =
    (Proj.awayToSection _ (f a)) (Away.map f a x) at ht
  rw [hm] at ht
  have hr := ConcreteCategory.congr_hom (Proj.awayMap_awayToSection (surfaceGrade 57 1) hc he) y
  let hWV : W ≤ j ⁻¹ᵁ Patch i := hW.trans (j.preimage_mono hi)
  change j.appLE V W hW (coordinatePolynomialSection 57 1 i.succ V hi p) =
    coordinatePolynomialSection 57 1 i.succ W _ q
  rw [coordinatePolynomialSection_fraction 57 1 i.succ V hi n p hp,
    coordinatePolynomialSection_fraction 57 1 i.succ W _ n q hq]
  change j.appLE V W hW (Surface.presheaf.map (homOfLE hi).op ((Proj.awayToSection _ a) x)) = _
  rw [CycleQ2ChartSectionPullback.restriction_square j hi (le_refl _) hWV hW, ht]
  change Surface.presheaf.map (homOfLE hWV).op
    ((Proj.awayToSection _ (f a)) (awayMap _ hc he y)) = _
  rw [show (Proj.awayToSection _ (f a)) (awayMap _ hc he y) =
      Surface.presheaf.map (homOfLE (preimage_patch_le z hz i)).op ((Proj.awayToSection _ a) y) from hr]
  change (Surface.presheaf.map (homOfLE (preimage_patch_le z hz i)).op ≫
    Surface.presheaf.map (homOfLE hWV).op) ((Proj.awayToSection _ a) y) = _
  rw [← Functor.map_comp]
  rfl

end CycleQ2LiteralMovingDivisorOrbitPullback

end

/-!
## Geometric translates of the original curve ideal on a common chart

The pullback of the native Cartier equation generates the two acted-on
homogeneous equations on every coordinate patch meeting a translated
Cartier open. Both numerators have degree two, so changing the coordinate
denominator multiplies both sections by the same unit.
-/

noncomputable section

namespace CycleQ2LiteralMovingDivisorOrbitPullback

open CategoryTheory AlgebraicGeometry MvPolynomial
  CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2GeometricSeedNormalIdeals
  CycleQ2GeometricCartierNormalLift CycleQ2CartierSurfaceGrading
  CycleQ2SeedCyclicAction CycleQ2SeedProjectiveImageCocycle CycleQ2LiteralOrbitAction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionRestrictions CycleQ2LiteralNativeCartierFrames CycleQ2LiteralNativeGaugeSections CycleQ2LiteralOrbitChern
  CycleQ2LiteralMovingDivisorCoordinate CycleQ2LiteralMovingDivisorOrbitPrincipal

private theorem span_pair_unit_mul {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) (a b : R) :
    Ideal.span {u * a, u * b} = Ideal.span {a,b} := by
  rw [Ideal.span_insert, Ideal.span_insert a,
    ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr hu, Ideal.top_mul, Ideal.top_mul]

private theorem nativeSection₁ (s : Finset Vertex) (hs : s.Nonempty) (v : Vertex) (hv : v ∈ s) :
    closedSectionsEquiv s hs (normalizedEquation s v hv 2) =
      polynomialSection v.2 (closedOpen s) (closedOpen_le_patch s v hv) (originalF1 57) :=
  normalized_polynomialSection s hs v hv 2 (cartierElement 2) (cartierElement_homogeneous 2)
    (originalF1 57) (originalF1_homogeneous 57) (reduction_cartierElement 2)

private theorem nativeSection₂ (s : Finset Vertex) (hs : s.Nonempty) (v : Vertex) (hv : v ∈ s) :
    closedSectionsEquiv s hs (normalizedEquation s v hv 3) =
      polynomialSection v.2 (closedOpen s) (closedOpen_le_patch s v hv) originalF2 :=
  normalized_polynomialSection s hs v hv 2 (cartierElement 3) (cartierElement_homogeneous 3)
    originalF2 originalF2_homogeneous (reduction_cartierElement 3)

private theorem pullback_span_pair (z : ℂ) (hz : z^3 = 1) (a i : Fin 3)
    (V W : Surface.Opens) (hV : V ≤ Patch a) (hi : W ≤ Patch i)
    (hW : W ≤ (closedProjectiveAction z hz).hom ⁻¹ᵁ V) (n : ℕ) (p q : WeightedPoly)
    (hp : p.IsWeightedHomogeneous weight n) (hq : q.IsWeightedHomogeneous weight n) :
    Ideal.span {((closedProjectiveAction z hz).hom.appLE V W hW) (polynomialSection a V hV p),
      ((closedProjectiveAction z hz).hom.appLE V W hW) (polynomialSection a V hV q)} =
      Ideal.span {polynomialSection i W hi (polynomialAction z p),
        polynomialSection i W hi (polynomialAction z q)} := by
  let ha := (hW.trans ((closedProjectiveAction z hz).hom.preimage_mono hV)).trans
    (preimage_patch_le z hz a)
  let c := (coordinateScale z a)⁻¹ ^ n
  let t := transitionUnit i a W hi ha ^ n
  have hc : IsUnit (polynomialSection a W ha (C c)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero n (inv_ne_zero (coordinateScale_ne_zero z hz a)))).map
      ((polynomialSection a W ha).comp C)
  rw [polynomialSection_pullback z hz a V W hV hW n p hp,
    polynomialSection_pullback z hz a V W hV hW n q hq, map_mul, map_mul,
    polynomialSection_change i a W hi ha n _ (polynomialAction_weighted z hp), polynomialSection_change i a W hi ha n _ (polynomialAction_weighted z hq)]
  change Ideal.span {polynomialSection a W ha (C c) * ((t : Γ(Surface,W)) * _),
    polynomialSection a W ha (C c) * ((t : Γ(Surface,W)) * _)} = _
  rw [span_pair_unit_mul hc, span_pair_unit_mul t.isUnit]

/-- The chosen native Cartier generator pulls back to a generator of the
ideal of the two acted-on equations, in any common affine chart. -/
theorem edgeGenerator_span_pair (z : ℂ) (hz : z^3 = 1) (i : Fin 3)
    (W : Surface.Opens) (hi : W ≤ Patch i) (v : Vertex)
    (hv : W ≤ (closedProjectiveAction z hz).hom ⁻¹ᵁ cover v) :
    Ideal.span {edgeGenerator (closedProjectiveAction z hz).hom v W hv} =
      Ideal.span {polynomialSection i W hi (polynomialAction z (originalF1 57)),
        polynomialSection i W hi (polynomialAction z originalF2)} := by
  let j := (closedProjectiveAction z hz).hom
  let s : Finset Vertex := {v}
  have hsv : v ∈ s := Finset.mem_singleton_self v
  have hvc : cover v ≤ closedOpen s := by
    rw [closedOpen_eq]
    refine le_iInf (fun w => le_iInf (fun hw => ?_))
    have he : w = v := Finset.mem_singleton.mp hw
    subst w
    exact le_rfl
  let hw := hv.trans (j.preimage_mono hvc)
  let hs : s.Nonempty := ⟨v,hsv⟩
  change Ideal.span {chartMap j s hs W hw (generator s v hsv)} = _
  rw [← nativeGenerator_map_span s v hsv (chartMap j s hs W hw)]
  change Ideal.span {j.appLE (closedOpen s) W hw (closedSectionsEquiv s hs (normalizedEquation s v hsv 2)),
    j.appLE (closedOpen s) W hw (closedSectionsEquiv s hs (normalizedEquation s v hsv 3))} = _
  rw [nativeSection₁, nativeSection₂]
  exact pullback_span_pair z hz v.2 i (closedOpen s) W (closedOpen_le_patch s v hsv) hi hw
    2 (originalF1 57) originalF2 (originalF1_homogeneous 57) originalF2_homogeneous

/-- The scheme-theoretic pullback of the chosen original Cartier generator
generates the translated seed ideal on the simultaneous open. -/
theorem edgeGenerator_span (z : ℂ) (hz : z^3 = 1) (i : Fin 3)
    (W : Surface.Opens) (hi : W ≤ Patch i) (v : Vertex)
    (hv : W ≤ (closedProjectiveAction z hz).hom ⁻¹ᵁ cover v) :
    Ideal.span {edgeGenerator (closedProjectiveAction z hz).hom v W hv} =
      CycleQ2LiteralMovingDivisorOrbitFrames.translateIdeal i W hi z :=
  (edgeGenerator_span_pair z hz i W hi v hv).trans
    (CycleQ2LiteralMovingDivisorOrbitFrames.translateIdeal_eq_pair i W hi z hz).symm

end CycleQ2LiteralMovingDivisorOrbitPullback

end

/-!
## The literal three translated Cartier frames generate the orbit ideal

This comparison holds on every simultaneous matrix-pivot and translated
Cartier open. Each factor is the original curve ideal pulled back by the
corresponding projective automorphism of the given surface.
-/

noncomputable section

namespace CycleQ2LiteralMovingDivisorOrbitProduct

open CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionDivisorTransitions
  CycleQ2LinkageComponentAlgebra CycleQ2LiteralOrbitAction CycleQ2LiteralOrbitChern
  CycleQ2LiteralMovingDivisorOrbitPullback CycleQ2LiteralMovingDivisorOrbitFrames

abbrev action : Surface ⟶ Surface := (closedProjectiveAction complexRoot complexRoot_cube).hom

private theorem action_sq : action ≫ action =
    (closedProjectiveAction (complexRoot^2) (by rw [← pow_mul, Nat.mul_comm, pow_mul, complexRoot_cube, one_pow])).hom := by
  simpa only [pow_two] using
    closedProjectiveAction_hom_comp complexRoot complexRoot complexRoot_cube complexRoot_cube

theorem productGenerator_span {W : Surface.Opens} (f : FrameData W)
    (i : CycleQ2LiteralOrbitChern.Index)
    (hi : W ≤ commonCover (𝟙 Surface) action (action ≫ action) i) :
    Ideal.span {productGenerator (𝟙 Surface) action (action ≫ action) i W hi} =
      Ideal.span {pivotEquation f} := by
  have factor (z : ℂ) (hz : z^3 = 1) (j : Surface ⟶ Surface)
      (hj : (closedProjectiveAction z hz).hom = j) (v : CycleQ2LiteralProjectiveIntersections.Vertex)
      (hv : W ≤ j ⁻¹ᵁ CycleQ2LiteralNativeGaugeSections.cover v) :
      Ideal.span {edgeGenerator j v W hv} = translateIdeal f.chart W f.within z := by
    subst j
    exact edgeGenerator_span z hz f.chart W f.within v hv
  rw [pivotEquation_span_product, productGenerator, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (factor 1 (one_pow 3) _ closedProjectiveAction_hom_one _ _)
    (factor complexRoot complexRoot_cube _ rfl _ _))
    (factor (complexRoot^2) _ _ action_sq.symm _ _)

end CycleQ2LiteralMovingDivisorOrbitProduct

end

/-!
## The coordinate twist of the moving divisor in sheaf cohomology

On every subopen of a pair of the twelve original opens, the actual lifted
hyperplane cocycle restricts to the logarithmic differential of the inverse
seed chart transition raised to the given power.
-/

noncomputable section

namespace CycleQ2LiteralMovingDivisorHyperplane

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite TopologicalSpace
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2FiniteCechDescent CycleQ2FiniteCechHOne CycleQ2FiniteCechRefinement
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralNativeCupSectionValues CycleQ2LiteralNativeCupDerivedClass
  CycleQ2LiteralNativeChernCocycle CycleQ2LiteralNativeDifferentialSections
  CycleQ2LiteralHyperplaneCotangent CycleQ2LiteralMovingDivisorCoordinate
  CycleQ2LiteralMovingDivisorChern CycleQ2LiteralCotangentShortExact

local instance additiveHasExt : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0}
    (CycleQ2LiteralProjectiveCotangent.ClosedSurface : TopCat)) := HasExt.standard _

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

theorem hyperplaneOne_edge (k : ℕ) (u v : Vertex) (W : Surface.Opens)
    (hu : W ≤ cover u) (hv : W ≤ cover v) :
    edgeValue differentialAddSheaf cover (hyperplaneOne k) u v W hu hv =
      sheafLogDifferential W
        ((CycleQ2SeedProjectiveImageCocycle.transitionUnit u.2 v.2 W
          (hu.trans (cover_le_patch u)) (hv.trans (cover_le_patch v)))⁻¹ ^ k) := by
  let s : Finset Vertex := {u,v}
  have hW : W ≤ closedOpen s := common_le_pair u v W hu hv
  let g := CycleQ2LiteralNativeTransitionUnits.coordinateRatio s u v (by simp [s]) (by simp [s])
  unfold edgeValue hyperplaneOne
  rw [res_comp, nativeFormToSheaf_logDifferential]
  change DifferentialSheaf.val.map (homOfLE hW).op (sheafLogDifferential _
    (sectionUnit s (by simp [s]) (CycleQ2LiteralNativeCartierTransitions.reduceUnit s (g ^ k)))) = _
  rw [sheafLogDifferential_restrict, map_pow]
  apply congrArg (sheafLogDifferential W)
  change Units.map _ (Units.map _ (_ ^ k)) = _
  rw [map_pow, map_pow]
  exact congrArg (fun x : Γ(Surface, W)ˣ => x ^ k)
    (restrict_coordinateRatio s (by simp [s]) u v (by simp [s]) (by simp [s]) W hW)

/-- The coordinate Chern class of the pivot frames is the derived class of
the lifted hyperplane cocycle on the original twelve-open cover. -/
theorem coordinateClass_eq_hyperplaneClass (k : ℕ) :
    coordinateClass k = hyperplaneClass k := by
  let h (a : VertexIndex) : pivotCover a ≤ cover a.1 := inf_le_left
  unfold coordinateClass hyperplaneClass
  rw [← cechOneClass_refinement cover pivotCover Prod.fst h cover_covers pivotCover_covers]
  congr 1
  funext a b
  exact (hyperplaneOne_edge k a.1 b.1 _ (inf_le_left.trans (h a))
    (inf_le_right.trans (h b))).symm

/-- The connecting morphism on the moving divisor sees exactly its orbit part. -/
theorem movingClass_connecting (t : Fin 3 → ℂ)
    (ht : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    (movingClass t ht).comp cotangentAdditiveShortExact.extClass rfl =
      orbitClass.comp cotangentAdditiveShortExact.extClass rfl := by
  rw [movingClass_eq, coordinateClass_eq_hyperplaneClass, Ext.add_comp,
    hyperplaneClass_connecting_zero, add_zero]

end CycleQ2LiteralMovingDivisorHyperplane

end

/-!
## Comparing the orbit cut out by the pivot equations with three Cartier translates

Intersect the pivot cover with the three translated native covers.  On each
intersection equality of generator ideals gives a unit connecting the product
of the three native equations to the pivot equation.  Its logarithmic
differential supplies the Čech coboundary on this common refinement.
-/

noncomputable section

namespace CycleQ2LiteralMovingDivisorRefinement

open CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech
  CycleQ2FiniteCechHOne CycleQ2FiniteCechRefinement
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeChernCocycle
  CycleQ2SeedSectionSheafGlobal CycleQ2SeedSectionDivisorTransitions
  CycleQ2LiteralMovingDivisorOrbitFrames CycleQ2LiteralMovingDivisorChern
  CycleQ2LiteralOrbitChern

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

abbrev CoverIndex := VertexIndex × Index

variable (f g k : Surface ⟶ Surface)

def comparisonCover (i : CoverIndex) : Surface.Opens :=
  pivotCover i.1 ⊓ commonCover f g k i.2

theorem comparisonCover_top : (⨆ i, comparisonCover f g k i) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ a, pivotCover a by rw [pivotCover_covers]; trivial)
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ b, commonCover f g k b by rw [commonCover_top]; trivial)
  exact Opens.mem_iSup.mpr ⟨(a,b), ha,hb⟩

private abbrev pivotFrame (i : CoverIndex) :=
  frameAt i.1 (comparisonCover f g k i) inf_le_left

private abbrev productEquation (i : CoverIndex) :=
  productGenerator f g k i.2 (comparisonCover f g k i) inf_le_right

private abbrev orbitRefined := restrictOne pivotCover (comparisonCover f g k)
  Prod.fst (fun _ => inf_le_left) (logOne orbitSystem)

private abbrev productRefined := restrictOne (commonCover f g k) (comparisonCover f g k)
  Prod.snd (fun _ => inf_le_right) (productOne f g k)

private def pivotUnits : CycleQ2LiteralChernGauge.EdgeUnits (comparisonCover f g k) :=
  fun i j => orbitSystem.value
    (frameAt i.1 _ (inf_le_left.trans inf_le_left))
    (frameAt j.1 _ (inf_le_right.trans inf_le_left))

private def productUnits : CycleQ2LiteralChernGauge.EdgeUnits (comparisonCover f g k) :=
  fun i j => productUnit f g k i.2 j.2 _
    (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

private theorem orbitRefined_eq :
    orbitRefined f g k = CycleQ2LiteralChernGauge.logOne _ (pivotUnits f g k) := by
  funext i j
  exact logOne_common orbitSystem i.1 j.1 _
    (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)

private theorem productRefined_eq :
    productRefined f g k = CycleQ2LiteralChernGauge.logOne _ (productUnits f g k) := by
  funext i j
  change DifferentialSheaf.val.map _ (sheafLogDifferential _ (productUnit _ _ _ _ _ _ _ _)) = _
  rw [sheafLogDifferential_restrict, productUnit_restrict]
  rfl

private theorem gauge_of_equations {R : Type*} [CommRing R] (u v p q : Rˣ) (a b : R)
    (ha : Function.Injective (fun r : R => r * a))
    (hab : b = (v : R) * a) (hu : (u : R) * ((q : R) * b) = (p : R) * a) :
    u * q = p * v⁻¹ := by
  apply mul_right_cancel (b := v)
  rw [mul_assoc p, inv_mul_cancel, mul_one]
  apply Units.ext
  apply ha
  change ((u : R) * ↑q * ↑v) * a = ↑p * a
  rw [hab, ← mul_assoc, ← mul_assoc] at hu
  exact hu

/-- Equality of the actual section ideals on the common cover suffices to identify
the pivot Chern class with the product of the three translated native classes. -/
theorem orbitClass_eq_productDerivedClass
    (hspan : ∀ i : CoverIndex,
      Ideal.span {productGenerator f g k i.2 (comparisonCover f g k i) inf_le_right} =
      Ideal.span {pivotEquation (frameAt i.1 (comparisonCover f g k i) inf_le_left)}) :
    orbitClass = productDerivedClass f g k := by
  let U := comparisonCover f g k
  let d (i : CoverIndex) := existsUnique_frameUnit (pivotFrame f g k i)
    (productEquation f g k i) (hspan i)
  let s (i : CoverIndex) : Γ(Surface,U i)ˣ := (d i).exists.choose
  have hs (i : CoverIndex) : productEquation f g k i =
      (s i : Γ(Surface,U i)) * pivotEquation (pivotFrame f g k i) := (d i).exists.choose_spec
  have hW (i : CoverIndex) (W : Surface.Opens) (h : W ≤ U i) :
      productGenerator f g k i.2 W (h.trans inf_le_right) =
        targetRes h (s i : Γ(Surface,U i)) *
          pivotEquation (frameAt i.1 W (h.trans inf_le_left)) := by
    have e := congrArg (targetRes h) (hs i)
    dsimp only [productEquation] at e
    rw [map_mul, pivotEquation_restrict] at e
    exact (productGenerator_restrict f g k i.2 h inf_le_right).symm.trans e
  have gauge (i j : CoverIndex) : productUnits f g k i j *
      restrictSectionUnit (inf_le_right : U i ⊓ U j ≤ U j) (s j) =
      restrictSectionUnit inf_le_left (s i) * pivotUnits f g k i j := by
    let W := U i ⊓ U j
    let a := frameAt i.1 W (inf_le_left.trans inf_le_left)
    let b := frameAt j.1 W (inf_le_right.trans inf_le_left)
    let u : Γ(Surface,W)ˣ := productUnits f g k i j
    let v := orbitTransition a b
    let p : Γ(Surface,W)ˣ := Units.map (targetRes (inf_le_left : W ≤ U i)).toMonoidHom (s i)
    let q : Γ(Surface,W)ˣ := Units.map (targetRes (inf_le_right : W ≤ U j)).toMonoidHom (s j)
    change u * q = p * v⁻¹
    apply gauge_of_equations u v p q (pivotEquation a) (pivotEquation b)
      (pivotEquation_regular a) (orbitTransition_generator a b)
    calc
      _ = ↑u * productGenerator f g k j.2 W (inf_le_right.trans inf_le_right) :=
        congrArg (fun x : Γ(Surface,W) => (u : Γ(Surface,W)) * x) (hW j W inf_le_right).symm
      _ = productGenerator f g k i.2 W (inf_le_left.trans inf_le_right) :=
        productUnit_mul_generator f g k i.2 j.2 W
          (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
      _ = _ := hW i W inf_le_left
  have ho := restrictOne_closed pivotCover U Prod.fst (fun _ => inf_le_left) _ (logOne_closed orbitSystem)
  have hp := restrictOne_closed (commonCover f g k) U Prod.snd (fun _ => inf_le_right) _ (productOne_closed f g k)
  change IsOneCocycle _ U (orbitRefined f g k) at ho
  change IsOneCocycle _ U (productRefined f g k) at hp
  have eo := cechOneClass_refinement pivotCover U Prod.fst (fun _ => inf_le_left)
    pivotCover_covers (comparisonCover_top f g k) _ (logOne_closed orbitSystem)
  have ep := cechOneClass_refinement (commonCover f g k) U Prod.snd (fun _ => inf_le_right)
    (commonCover_top f g k) (comparisonCover_top f g k) _ (productOne_closed f g k)
  refine eo.symm.trans (Eq.trans ?_ ep)
  change cechOneClass U _ (orbitRefined f g k) ho = cechOneClass U _ (productRefined f g k) hp
  simp only [orbitRefined_eq, productRefined_eq]
  exact (CycleQ2LiteralChernGauge.cechOneClass_eq_of_gauge U (comparisonCover_top f g k)
    (productUnits f g k) (pivotUnits f g k) _ _ s gauge).symm

end CycleQ2LiteralMovingDivisorRefinement

end

/-!
## The class of the moving curve on the original projective surface

The product of the three translated Cartier equations generates the pivot
ideal on the common refinement. This identifies the positive Chern class
of the actual moving divisor with the three translates of the seed curve
and the fourth hyperplane twist in degree-one sheaf cohomology.
-/

noncomputable section

namespace CycleQ2LiteralMovingDivisorOrbitComparison

open CategoryTheory AlgebraicGeometry TopologicalSpace CycleQ2LinkageComponentAlgebra CycleQ2LiteralOrbitAction
  CycleQ2LiteralOrbitChern CycleQ2LiteralHyperplaneCotangent CycleQ2LiteralMovingDivisorChern
  CycleQ2LiteralMovingDivisorRefinement CycleQ2LiteralMovingDivisorHyperplane
  CycleQ2SeedSectionAffineInjective CycleQ2LiteralSheafOneClasses

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

/-- The degree-ten pivot class is the native product class for the actual order-three action. -/
theorem orbitClass_eq_orbitDerivedClass : orbitClass = orbitDerivedClass complexRoot complexRoot_cube := by
  let a := (closedProjectiveAction complexRoot complexRoot_cube).hom
  apply orbitClass_eq_productDerivedClass (𝟙 _) a (a ≫ a)
  intro i
  exact CycleQ2LiteralMovingDivisorOrbitProduct.productGenerator_span
    (frameAt i.1 _ inf_le_left) i.2 inf_le_right

theorem movingClass_eq_orbit_add_hyperplane (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i) :
    movingClass t ht = orbitDerivedClass complexRoot complexRoot_cube + hyperplaneClass 4 := by
  rw [movingClass_eq, orbitClass_eq_orbitDerivedClass, coordinateClass_eq_hyperplaneClass]

/-- The original curve and its two genuine scheme pullbacks occur with multiplicity one. -/
theorem movingClass_eq_three_translates (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i) :
    let a := (closedProjectiveAction complexRoot complexRoot_cube).hom
    movingClass t ht = chernDerivedClass + translatedClass a +
      translatedClass (a ≫ a) + hyperplaneClass 4 := by
  dsimp only
  rw [movingClass_eq_orbit_add_hyperplane, orbitDerivedClass_eq_sum]

end CycleQ2LiteralMovingDivisorOrbitComparison

end

/-!
## The normalized residue of the actual moving divisor

All chart-regular choices of the moving curve have the same pairing.
The positive fourth hyperplane twist lifts to the ambient deformation.
The product of the three translated divisor classes contributes exactly
three times the original cubic pairing, with its original sign.
The same section vector can be required to give a proper flat deformation.
-/

noncomputable section
namespace CycleQ2LiteralMovingChernTrace

open CategoryTheory TopologicalSpace AlgebraicGeometry
  CycleQ2LiteralMovingDivisorChern CycleQ2LiteralMovingDivisorOrbitComparison
  CycleQ2LiteralMovingDivisorHyperplane CycleQ2LiteralOrbitChernResidue
  CycleQ2LiteralCotangentShortExact CycleQ2LinkageComponentAlgebra
  CycleQ2LiteralSheafOneClasses CycleQ2IncidenceFirstOrderCanonicalH2
  CycleQ2CanonicalCubicDiagram CycleQ2LiteralCotangentTrace
  CycleQ2SeedSectionAffineInjective CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber

local instance additiveHasExt : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0}
    (CycleQ2LiteralProjectiveCotangent.ClosedSurface : TopCat)) := HasExt.standard _

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)

theorem movingClass_cubic_product :
    cubicH2 firstOrderWeightedCubic
        ((movingClass t ht).comp cotangentAdditiveShortExact.extClass rfl) =
      (3 : ℕ) • cubicH2 firstOrderWeightedCubic
        (chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl) := by
  rw [movingClass_connecting, orbitClass_eq_orbitDerivedClass]
  exact orbitDerivedClass_cubicH2 complexRoot complexRoot_cube complexRoot_quadratic

theorem movingClass_cubic_trace_ne_zero :
    algebraicTrace (cubicH2 firstOrderWeightedCubic
      ((movingClass t ht).comp cotangentAdditiveShortExact.extClass rfl)) ≠ 0 := by
  rw [movingClass_connecting, orbitClass_eq_orbitDerivedClass]
  exact orbitDerivedClass_cubic_trace_ne_zero complexRoot complexRoot_cube complexRoot_quadratic

theorem exists_flat_moving_curve_with_nonzero_trace
    (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) :
    ∃ (s : Fin 3 → ℂ) (hs : ∀ i, ChartRegular s i),
      MvPolynomial.eval s P ≠ 0 ∧ s ≠ 0 ∧ Flat (firstOrderCurveToBase s) ∧
      IsProper (firstOrderCurveToBase s) ∧ Nonempty (FirstOrderCurveSeedFiber s) ∧
      algebraicTrace (cubicH2 firstOrderWeightedCubic
        ((movingClass s hs).comp cotangentAdditiveShortExact.extClass rfl)) ≠ 0 := by
  obtain ⟨s, hPs, hs, hf, hp, _, _, hseed, _, hreg, _⟩ :=
    CycleQ2SeedSectionInvertible.exists_flat_curve_and_invertible_ideal_in_principal_open P hP
  exact ⟨s, hreg, hPs, hs, hf, hp, hseed, movingClass_cubic_trace_ne_zero s hreg⟩

end CycleQ2LiteralMovingChernTrace
end
