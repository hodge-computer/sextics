import Proposal.GeometricLiteralNativeCotangent
import Proposal.GeometricLiteralNativeChernCocycle
import Proposal.GeometricLiteralCotangentEpsilon
import Proposal.GeometricLiteralSurface
import Proposal.GeometricLiteralNativeDifferentialSections
import Proposal.GeometricSheafKaehlerMap

/-!
# Lifts of the Chern cocycle to the restricted cotangent sheaf

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Alternating lifts of the actual native Chern edges

On every original finite intersection, choose the cotangent splitting of
the lower-ranked end of an edge and extend by the alternating sign. Its
reduction is the original Chern dlog for either orientation. Its boundary
is the epsilon inclusion of the ordered original cup, including repeated
vertices.
-/

noncomputable section

namespace CycleQ2LiteralCotangentOrderedLift

open scoped TensorProduct
open CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralNativeCartierTransitions
  CycleQ2LiteralNativeTransitionNaturality CycleQ2LiteralNativeCupFrameGauge
  CycleQ2LiteralNativeGaugeSections CycleQ2LiteralNativeCotangent
  CycleQ2GeometricSquareZeroSplittings CycleQ2GeometricSquareZeroReducedCotangent
  CycleQ2GeometricAffineOverlap

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

section Alternation

variable {I A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (ord : I → ℕ)

private def orderEdge (b : I → I → A) (u v : I) : A :=
  if ord u < ord v then b u v else if ord v < ord u then -b v u else 0

private def orderFace (c : I → I → I → B) (u v w : I) : B :=
  if ord u < ord v ∧ ord v < ord w then c u v w
  else if ord u < ord w ∧ ord w < ord v then -c u w v
  else if ord v < ord u ∧ ord u < ord w then -c v u w
  else if ord v < ord w ∧ ord w < ord u then c v w u
  else if ord w < ord u ∧ ord u < ord v then c w u v
  else if ord w < ord v ∧ ord v < ord u then -c w v u
  else 0

private theorem orderEdge_reverse (b : I → I → A) (u v : I) :
    orderEdge ord b v u = -orderEdge ord b u v := by
  unfold orderEdge
  split_ifs <;> first | omega | simp

private theorem orderedBoundary (hinj : Function.Injective ord) (b : I → I → A)
    (c : I → I → I → B) (i : B →+ A)
    (h : ∀ u v w, b v w - b u w + b u v = i (c u v w)) (u v w : I) :
    orderEdge ord b v w - orderEdge ord b u w + orderEdge ord b u v =
      i (orderFace ord c u v w) := by
  let d (x y z : I) := orderEdge ord b y z - orderEdge ord b x z + orderEdge ord b x y
  change d u v w = _
  have inc (x y z : I) (hxy : ord x < ord y) (hyz : ord y < ord z) :
      d x y z = i (c x y z) := by
    simpa only [d, orderEdge, if_pos hxy, if_pos hyz, if_pos (lt_trans hxy hyz)]
      using h x y z
  have swap₁ (x y z : I) : d x y z = -d y x z := by
    dsimp only [d]
    rw [orderEdge_reverse ord b x y]
    abel
  have swap₂ (x y z : I) : d x y z = -d x z y := by
    dsimp only [d]
    rw [orderEdge_reverse ord b y z]
    abel
  unfold orderFace
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · exact inc _ _ _ h₁.1 h₁.2
  · rw [swap₂, inc _ _ _ h₂.1 h₂.2, map_neg]
  · rw [swap₁, inc _ _ _ h₃.1 h₃.2, map_neg]
  · rw [swap₁ u v w, swap₂ v u w, inc _ _ _ h₄.1 h₄.2, neg_neg]
  · rw [swap₂ u v w, swap₁ u w v, inc _ _ _ h₅.1 h₅.2, neg_neg]
  · rw [swap₂ u v w, swap₁ u w v, swap₂ w u v, inc _ _ _ h₆.1 h₆.2, neg_neg, map_neg]
  · have eqs : ord u = ord v ∨ ord v = ord w ∨ ord u = ord w := by omega
    rcases eqs with huv | hvw | huw
    · obtain rfl := hinj huv
      simp [d, orderEdge]
    · obtain rfl := hinj hvw
      simp [d, orderEdge]
    · obtain rfl := hinj huw
      dsimp only [d]
      rw [orderEdge_reverse ord b u v]
      simp [orderEdge]

end Alternation

private abbrev vertexRank (s : Finset Vertex) (u : s) := rank u.val

def orderedLift (s : Finset Vertex) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) :
    NativeCotangent s :=
  orderEdge (vertexRank s)
    (fun x y => nativeCotangentTransitionLift s x.val y.val x.property y.property) ⟨u,hu⟩ ⟨v,hv⟩

def orderedCup (s : Finset Vertex) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : ClosedRing s :=
  orderFace (vertexRank s)
    (fun x y z => nativeCup s x.val y.val z.val x.property y.property z.property)
    ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩

theorem orderedLift_reverse (s : Finset Vertex) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) :
    orderedLift s v u hv hu = -orderedLift s u v hu hv := orderEdge_reverse _ _ _ _

theorem orderedLift_reduce (s : Finset Vertex) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) :
    nativeCotangentReduction s (orderedLift s u v hu hv) =
      logDifferential (K := ℂ) (transition s u v hu hv) := by
  have raw (x y : Vertex) (hx : x ∈ s) (hy : y ∈ s) :
      nativeCotangentReduction s (nativeCotangentTransitionLift s x y hx hy) =
        logDifferential (K := ℂ) (transition s x y hx hy) :=
    LinearMap.congr_fun (nativeCotangentReduction_splitting s x.1 ⟨x.2,hx⟩)
      (logDifferential (K := ℂ) (transition s x y hx hy))
  dsimp only [orderedLift, orderEdge, vertexRank]
  split_ifs with huv hvu
  · exact raw _ _ _ _
  · rw [map_neg, raw, transition_reverse s u v hu hv, logDifferential_inv, neg_neg]
  · have e : u = v := rank_injective (by omega)
    subst v
    rw [map_zero, transition_self, logDifferential_one]

theorem orderedLift_boundary (s : Finset Vertex) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    orderedLift s v w hv hw - orderedLift s u w hu hw + orderedLift s u v hu hv =
      nativeEpsilonInclusion s (orderedCup s u v w hu hv hw) := by
  unfold orderedLift orderedCup
  exact orderedBoundary (vertexRank s) (fun _ _ h => Subtype.ext (rank_injective h))
    (fun x y => nativeCotangentTransitionLift s x.val y.val x.property y.property)
    (fun x y z => nativeCup s x.val y.val z.val x.property y.property z.property)
    (nativeEpsilonInclusion s).toAddMonoidHom
    (fun x y z => nativeCotangentTransitionLift_boundary s x.val y.val z.val
      x.property y.property z.property) ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩

/-- Restriction of the reduced tensor along the two actual intersection ring maps. -/
def nativeTensorRestriction {s t : Finset Vertex} (hst : s ⊆ t) :
    NativeCotangent s →ₛₗ[thickRestriction hst] NativeCotangent t := by
  let f : ClosedRing s →ₛₗ[thickRestriction hst] ClosedRing t :=
    { toFun := closedRestriction hst
      map_add' := map_add _
      map_smul' := fun a x => by
        change closedRestriction hst (nativeReduction s a * x) =
          nativeReduction t (thickRestriction hst a) * closedRestriction hst x
        rw [map_mul, nativeReduction_restrict] }
  let g : KaehlerDifferential ℂ (ThickRing s) →ₛₗ[thickRestriction hst]
      KaehlerDifferential ℂ (ThickRing t) :=
    { toFun := differentialMap (thickRestrictionAlgHom hst)
      map_add' := map_add _
      map_smul' := differentialMap_smul (thickRestrictionAlgHom hst) }
  exact TensorProduct.map f g

theorem nativeTensorRestriction_tmul {s t : Finset Vertex} (hst : s ⊆ t)
    (a : ClosedRing s) (b : KaehlerDifferential ℂ (ThickRing s)) :
    nativeTensorRestriction hst (a ⊗ₜ[ThickRing s] b) =
      closedRestriction hst a ⊗ₜ[ThickRing t] differentialMap (thickRestrictionAlgHom hst) b := rfl

private theorem rawLift_tmul (s : Finset Vertex) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) :
    nativeCotangentTransitionLift s u v hu hv =
      (↑((transition s u v hu hv)⁻¹) : ClosedRing s) ⊗ₜ[ThickRing s]
        KaehlerDifferential.D ℂ (ThickRing s)
          (projectiveSplittingAlgHom s u.1 ⟨u.2,hu⟩ (transition s u v hu hv : ClosedRing s)) := by
  unfold nativeCotangentTransitionLift logDifferential
  rw [map_smul]
  unfold nativeCotangentSplitting
  rw [splittingLift_D]
  change _ • ((1 : ClosedRing s) ⊗ₜ[ThickRing s] _) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

private theorem rawLift_restrict {s t : Finset Vertex} (hst : s ⊆ t) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) :
    nativeTensorRestriction hst (nativeCotangentTransitionLift s u v hu hv) =
      nativeCotangentTransitionLift t u v (hst hu) (hst hv) := by
  rw [rawLift_tmul, rawLift_tmul, nativeTensorRestriction_tmul, differentialMap_D,
    projectiveSplittingAlgHom_restrict]
  have he := transition_restrict hst u v hu hv
  have hval := congrArg (fun x : (ClosedRing t)ˣ => (x : ClosedRing t)) he
  have hinv := congrArg (fun x : (ClosedRing t)ˣ => (↑(x⁻¹) : ClosedRing t)) he
  exact congrArg₂ (fun a b => a ⊗ₜ[ThickRing t]
    KaehlerDifferential.D ℂ (ThickRing t)
      (projectiveSplittingAlgHom t u.1 ⟨u.2,hst hu⟩ b)) hinv hval

theorem orderedLift_restrict {s t : Finset Vertex} (hst : s ⊆ t) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) :
    nativeTensorRestriction hst (orderedLift s u v hu hv) =
      orderedLift t u v (hst hu) (hst hv) := by
  dsimp only [orderedLift, orderEdge, vertexRank]
  split_ifs
  · exact rawLift_restrict hst u v hu hv
  · rw [map_neg, rawLift_restrict]
  · exact map_zero _

open TopologicalSpace CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso
  CycleQ2FiniteInjectiveCech CycleQ2LiteralNativeCupSectionValues
  CycleQ2LiteralNativeCupDerivedClass CycleQ2LiteralNativeDifferentialSections
  CycleQ2LiteralNativeGaugeNaturality

private theorem restrict_nativeCupValue (s : Finset Vertex) (hs : s.Nonempty)
    (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    {V W : Opens Surface} (hWV : W ≤ V) (hW : W ≤ closedOpen s)
    (hU : V ≤ cover u) (hV : V ≤ cover v) (hT : V ≤ cover w) :
    res coefficientSheaf hWV (nativeCupValue u v w V hU hV hT) =
      intersectionValue s hs W hW (nativeCup s u v w hu hv hw) := by
  have hst : ({u,v,w} : Finset Vertex) ⊆ s := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hu ⟨hv,hw⟩
  rw [← nativeCup_restrict hst u v w (by simp) (by simp) (by simp),
    intersectionValue_restrict]
  exact res_comp coefficientSheaf _ _ _

/-- The scalar in the ordered native boundary represents the previously
defined scalar cup on every common subopen of the original chart. -/
theorem faceValue_eq_orderedCup (s : Finset Vertex) (hs : s.Nonempty)
    (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    (W : Opens Surface) (hW : W ≤ closedOpen s)
    (hU : W ≤ cover u) (hV : W ≤ cover v) (hT : W ≤ cover w) :
    faceValue coefficientSheaf cover nativeCupCocycle u v w W hU hV hT =
      intersectionValue s hs W hW (orderedCup s u v w hu hv hw) := by
  dsimp only [faceValue, nativeCupCocycle, orderedCup, orderFace, vertexRank]
  split_ifs
  · exact restrict_nativeCupValue s hs u v w hu hv hw _ hW _ _ _
  · rw [map_neg, map_neg, restrict_nativeCupValue s hs u w v hu hw hv _ hW]
  · rw [map_neg, map_neg, restrict_nativeCupValue s hs v u w hv hu hw _ hW]
  · exact restrict_nativeCupValue s hs v w u hv hw hu _ hW _ _ _
  · exact restrict_nativeCupValue s hs w u v hw hu hv _ hW _ _ _
  · rw [map_neg, map_neg, restrict_nativeCupValue s hs w v u hw hv hu _ hW]
  · rw [map_zero, map_zero]

end CycleQ2LiteralCotangentOrderedLift

end

/-!
## Sections of the restricted cotangent sheaf from the native tensors

The pullback unit acts on the universal differential of a function on a
thick projective chart. Multiplication by a function of the closed chart
extends this operation to the reduced tensor product on that chart.
-/

noncomputable section

namespace CycleQ2LiteralCotangentRestriction

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionKernel
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralNativeCotangent CycleQ2LiteralNativeDifferentialSections
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveCotangent
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSheafKaehlerMap
  CycleQ2GeometricAffineOverlap

open scoped TensorProduct

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

section NativeSections

open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralAffineCotangent
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedReduction CycleQ2CartierSurfaceGrading
  CycleQ2LiteralProjectiveDeformation CycleQ2GradedAwaySpecialization
  CycleQ2GeometricLiteralSurface CycleQ2LiteralProjectiveCotangent
  CycleQ2GeometricDifferentialSheaf CycleQ2LiteralCotangentEpsilon
  CycleQ2LiteralProjectiveIntersectionKernel CycleQ2LiteralProjectiveDualFamily
  CycleQ2LiteralProjectiveComplexSplittings

open scoped DualNumber
attribute [local instance] CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra

private theorem chartReductionOfEq
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (𝒜 : ℕ → Submodule ℂ A) (ℬ : ℕ → Submodule ℂ B) [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (u : A) (v : B) (e : f u = v) {n : ℕ} (hu : u ∈ 𝒜 n) (hv : v ∈ ℬ n)
    (hn : 0 < n) (z : Away 𝒜 u)
    (le : Proj.basicOpen ℬ v ≤ (Proj.map f hf) ⁻¹ᵁ Proj.basicOpen 𝒜 u) :
    (Proj ℬ).presheaf.map (homOfLE le).op
      ((Proj.map f hf).app (Proj.basicOpen 𝒜 u) (projChartSectionsEquiv 𝒜 u hu hn z)) =
      projChartSectionsEquiv ℬ v hv hn (awayMapOfEq f u v e z) := by
  subst v
  change (Proj ℬ).presheaf.map (𝟙 _) _ = _
  rw [(Proj ℬ).presheaf.map_id]
  exact projMap_app_basicOpen 𝒜 ℬ f hf u hu hn z

theorem nativeReduction_section (s : Finset Vertex) (hs : s.Nonempty) (b : ThickRing s) :
    ClosedSurface.presheaf.map (homOfLE (closedFiber_preimage_thickOpen s).symm.le).op
      (closedFiber.app (thickOpen s) (thickSectionsEquiv s hs b)) =
      closedSectionsEquiv s hs (nativeReduction s b) :=
  chartReductionOfEq deformationGrade (CycleQ2CartierSurfaceGrading.surfaceGrade 57 1) reductionGraded reduction_irrelevant_le
    (thickProduct s) (closedProduct s) (reduction_thickProduct s)
    (thickProduct_homogeneous s) (closedProduct_homogeneous s) (productDegree_pos hs) b _

private theorem chartTopRestriction (X : Scheme.{0}) (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

private theorem chartCoefficientOfSquare {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜] (x : A) {n : ℕ} (hx : x ∈ 𝒜 n) (hn : 0 < n)
    (R : CommRingCat.{0}) (p : Proj 𝒜 ⟶ Spec R) (i : R ⟶ CommRingCat.of (Away 𝒜 x))
    (h : Proj.awayι 𝒜 x hx hn ≫ p = Spec.map i) (r : R) :
    projChartSectionsEquiv 𝒜 x hx hn (i r) =
      (Proj 𝒜).presheaf.map (homOfLE (show Proj.basicOpen 𝒜 x ≤ ⊤ from le_top)).op
        (p.appTop ((Scheme.ΓSpecIso R).inv r)) := by
  have hg := congrArg (fun k => (Proj.basicOpenIsoSpec 𝒜 x hx hn).hom ≫ k) h
  have hg' : (Proj.basicOpen 𝒜 x).ι ≫ p =
      (Proj.basicOpenIsoSpec 𝒜 x hx hn).hom ≫ Spec.map i := by
    simpa only [Proj.awayι, Category.assoc, Iso.hom_inv_id_assoc] using hg
  have hs := congrArg (fun k : (Proj.basicOpen 𝒜 x).toScheme ⟶ Spec R =>
    (Scheme.ΓSpecIso R).inv ≫ k.appTop ≫ (Proj.basicOpen 𝒜 x).topIso.hom) hg'
  simp only [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom,
    Proj.basicOpenToSpec_app_top, Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, chartTopRestriction] at hs
  exact (ConcreteCategory.congr_hom hs r).symm

theorem thickSectionsEquiv_complex (s : Finset Vertex) (hs : s.Nonempty) (c : ℂ) :
    thickSectionsEquiv s hs (algebraMap ℂ (ThickRing s) c) =
      coefficientOn projectiveDeformation.sheaf totalGlobalCoefficient (thickOpen s) c :=
  chartCoefficientOfSquare deformationGrade (thickProduct s) (thickProduct_homogeneous s)
    (productDegree_pos hs) (CommRingCat.of ℂ) deformationToComplex
    (CommRingCat.ofHom (thickCoefficient s)) (thickCoefficient_scheme s hs) c

theorem thickSectionsEquiv_epsilon (s : Finset Vertex) (hs : s.Nonempty) :
    thickSectionsEquiv s hs (nativeEpsilon s) =
      projectiveDeformation.presheaf.map (homOfLE (show thickOpen s ≤ ⊤ from le_top)).op totalEpsilon := by
  rw [← nativeDualCoefficient_epsilon]
  exact chartCoefficientOfSquare deformationGrade (thickProduct s) (thickProduct_homogeneous s)
    (productDegree_pos hs) (CommRingCat.of ℂ[ε]) firstOrderStructure
    (CommRingCat.ofHom (nativeDualCoefficient s)) (native_firstOrderStructure s hs) ε

end NativeSections

section BaseChange

variable {B C R M N : Type} [CommRing B] [CommRing C] [CommRing R] [Algebra B C]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module R N]
  (c : C →+* R) (d : M →+ N)
  (hd : ∀ b m, d (b • m) = c (algebraMap B C b) • d m)

private def baseChange : C ⊗[B] M →+ N := by
  letI : Module C N := Module.compHom N c
  letI : Module B N := Module.compHom N (algebraMap B C)
  letI : IsScalarTower B C N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l : M →ₗ[B] N := { d with map_smul' := hd }
  exact (l.liftBaseChange C).toAddMonoidHom

private theorem baseChange_tmul (a : C) (m : M) :
    baseChange c d hd (a ⊗ₜ[B] m) = c a • d m := by
  let : Module C N := Module.compHom N c
  let : Module B N := Module.compHom N (algebraMap B C)
  let : IsScalarTower B C N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l : M →ₗ[B] N := { d with map_smul' := hd }
  exact LinearMap.liftBaseChange_tmul C l a m

end BaseChange

/-- The additive group of the native tensor module is generated by the pure
tensors with a universal function differential in their second factor. -/
theorem nativeTensor_induction (s : Finset Vertex) {P : NativeCotangent s → Prop} (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (a : ClosedRing s) (b : ThickRing s),
      P (a ⊗ₜ[ThickRing s] KaehlerDifferential.D ℂ (ThickRing s) b)) (z : NativeCotangent s) : P z := by
  induction z using TensorProduct.induction_on with
  | zero => exact hzero
  | add x y hx hy => exact hadd _ _ hx hy
  | tmul a ω =>
    have hω : ω ∈ Submodule.span (ThickRing s) (Set.range (KaehlerDifferential.D ℂ (ThickRing s))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hω using Submodule.span_induction generalizing a with
    | mem _ h => obtain ⟨b,rfl⟩ := h; exact hgen a b
    | zero => simpa only [TensorProduct.tmul_zero] using hzero
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact hadd _ _ (hx _) (hy _)
    | smul b x _ hx =>
      rw [← TensorProduct.smul_tmul]
      exact hx _

private abbrev pullUnit := (Scheme.Modules.pullbackPushforwardAdjunction closedFiber).unit.app
  totalDifferentialSheaf

private def thickForm (s : Finset Vertex) (hs : s.Nonempty) :
    KaehlerDifferential ℂ (ThickRing s) →+
      ((Scheme.Modules.pushforward closedFiber).obj restrictedCotangentSheaf).val.obj (op (thickOpen s)) :=
  sectionLift projectiveDeformation.sheaf totalGlobalCoefficient
    ((Scheme.Modules.pushforward closedFiber).obj restrictedCotangentSheaf)
    ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).postcomp pullUnit.val)
    (thickOpen s) (thickSectionsEquiv s hs).toRingHom (thickSectionsEquiv_complex s hs)

private def reducedForm (s : Finset Vertex) (hs : s.Nonempty) :
    KaehlerDifferential ℂ (ThickRing s) →+ restrictedCotangentSheaf.val.obj (op (closedOpen s)) :=
  (restrictedCotangentSheaf.val.map (homOfLE (closedFiber_preimage_thickOpen s).symm.le).op).hom.toAddMonoidHom.comp
    (thickForm s hs)

private theorem reducedForm_smul (s : Finset Vertex) (hs : s.Nonempty)
    (b : ThickRing s) (ω : KaehlerDifferential ℂ (ThickRing s)) :
    reducedForm s hs (b • ω) = closedSectionsEquiv s hs (nativeReduction s b) • reducedForm s hs ω := by
  have h : thickForm s hs (b • ω) = thickSectionsEquiv s hs b • thickForm s hs ω :=
    sectionLift_smul projectiveDeformation.sheaf totalGlobalCoefficient _ _ _ _ _ b ω
  change restrictedCotangentSheaf.val.map _ (thickForm s hs (b • ω)) = _
  rw [h]
  change restrictedCotangentSheaf.val.map _ (closedFiber.app (thickOpen s) (thickSectionsEquiv s hs b) • _) = _
  rw [restrictedCotangentSheaf.val.map_smul]
  exact congrArg (fun a : Γ(ClosedSurface, closedOpen s) => a • reducedForm s hs ω)
    (nativeReduction_section s hs b)

def nativeTensorToSheaf (s : Finset Vertex) (hs : s.Nonempty) :
    NativeCotangent s →+ restrictedCotangentSheaf.val.obj (op (closedOpen s)) :=
  baseChange (closedSectionsEquiv s hs).toRingHom (reducedForm s hs) (reducedForm_smul s hs)

theorem nativeTensorToSheaf_tmul_D (s : Finset Vertex) (hs : s.Nonempty)
    (a : ClosedRing s) (b : ThickRing s) :
    nativeTensorToSheaf s hs (a ⊗ₜ[ThickRing s] KaehlerDifferential.D ℂ (ThickRing s) b) =
      closedSectionsEquiv s hs a • (show restrictedCotangentSheaf.val.obj (op (closedOpen s)) from
        restrictedCotangentSheaf.val.map (homOfLE (closedFiber_preimage_thickOpen s).symm.le).op
          (pullUnit.val.app (op (thickOpen s))
            ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d
              (thickSectionsEquiv s hs b)))) := by
  rw [nativeTensorToSheaf, baseChange_tmul]
  have h : thickForm s hs (KaehlerDifferential.D ℂ (ThickRing s) b) =
      pullUnit.val.app (op (thickOpen s)) ((universalDifferential projectiveDeformation.sheaf
        totalGlobalCoefficient).d (thickSectionsEquiv s hs b)) :=
    sectionLift_D projectiveDeformation.sheaf totalGlobalCoefficient _ _ _ _ _ b
  let scale (x : restrictedCotangentSheaf.val.obj (op (closedOpen s))) := closedSectionsEquiv s hs a • x
  exact congrArg (fun w => scale (restrictedCotangentSheaf.val.map
    (homOfLE (closedFiber_preimage_thickOpen s).symm.le).op w)) h

private theorem restrictPulledDifferential {U U' : projectiveDeformation.Opens}
    {V V' : ClosedSurface.Opens} (i : U' ≤ U) (j : V' ≤ V)
    (h : V ≤ closedFiber ⁻¹ᵁ U) (h' : V' ≤ closedFiber ⁻¹ᵁ U') (x : Γ(projectiveDeformation, U)) :
    restrictedCotangentSheaf.val.map (homOfLE j).op
      (restrictedCotangentSheaf.val.map (homOfLE h).op (pullUnit.val.app (op U)
        ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d x))) =
    restrictedCotangentSheaf.val.map (homOfLE h').op (pullUnit.val.app (op U')
      ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d
        (projectiveDeformation.presheaf.map (homOfLE i).op x))) := by
  let d := universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient
  have hd : d.d (projectiveDeformation.presheaf.map (homOfLE i).op x) =
      totalDifferentialSheaf.val.map (homOfLE i).op (d.d x) := d.d_map (homOfLE i).op x
  have hn : pullUnit.val.app (op U') (totalDifferentialSheaf.val.map (homOfLE i).op (d.d x)) =
      restrictedCotangentSheaf.val.map (homOfLE (closedFiber.preimage_mono i)).op
        (pullUnit.val.app (op U) (d.d x)) :=
    PresheafOfModules.naturality_apply pullUnit.val (homOfLE i).op (d.d x)
  change _ = restrictedCotangentSheaf.val.map (homOfLE h').op (pullUnit.val.app (op U')
    (d.d (X := op U') (projectiveDeformation.presheaf.map (homOfLE i).op x)))
  rw [hd, hn, ← restrictedCotangentSheaf.val.map_comp_apply, ← restrictedCotangentSheaf.val.map_comp_apply]
  congr 2

open CycleQ2LiteralCotangentOrderedLift CycleQ2LiteralCotangentEpsilon

theorem nativeTensorToSheaf_restrict {s t : Finset Vertex} (hst : s ⊆ t) (hs : s.Nonempty)
    (ht : t.Nonempty) (z : NativeCotangent s) :
    restrictedCotangentSheaf.val.map (homOfLE (closedOpen_mono hst)).op (nativeTensorToSheaf s hs z) =
      nativeTensorToSheaf t ht (nativeTensorRestriction hst z) := by
  induction z using nativeTensor_induction s with
  | hzero => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hgen a b =>
    rw [nativeTensorRestriction_tmul, differentialMap_D, nativeTensorToSheaf_tmul_D,
      nativeTensorToSheaf_tmul_D, restrictedCotangentSheaf.val.map_smul]
    let scale (r : Γ(ClosedSurface,closedOpen t)) (w : restrictedCotangentSheaf.val.obj (op (closedOpen t))) := r • w
    change scale (ClosedSurface.presheaf.map (homOfLE (closedOpen_mono hst)).op (closedSectionsEquiv s hs a)) _ = _
    rw [closedSectionsEquiv_restrict hs ht hst]
    apply congrArg (scale (closedSectionsEquiv t ht (closedRestriction hst a)))
    exact (restrictPulledDifferential (thickOpen_mono hst) (closedOpen_mono hst)
      (closedFiber_preimage_thickOpen s).symm.le (closedFiber_preimage_thickOpen t).symm.le
      (thickSectionsEquiv s hs b)).trans
      (congrArg (fun y : Γ(projectiveDeformation, thickOpen t) =>
        restrictedCotangentSheaf.val.map (homOfLE (closedFiber_preimage_thickOpen t).symm.le).op
          (pullUnit.val.app (op (thickOpen t))
            ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d y)))
        (thickSectionsEquiv_restrict hs ht hst b))

private theorem restrictedEpsilon_on_subopen (U : projectiveDeformation.Opens)
    (V : ClosedSurface.Opens) (h : V ≤ closedFiber ⁻¹ᵁ U) :
    restrictedCotangentSheaf.val.map (homOfLE h).op
        (((Scheme.Modules.pullbackPushforwardAdjunction closedFiber).unit.app
          totalDifferentialSheaf).val.app (op U)
            ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d
              (projectiveDeformation.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op totalEpsilon))) =
      restrictedCotangentSheaf.val.map (homOfLE (show V ≤ ⊤ from le_top)).op
        restrictedEpsilonDifferential := by
  let e := (Scheme.Modules.pullbackPushforwardAdjunction closedFiber).unit.app totalDifferentialSheaf
  let i := (homOfLE (show U ≤ ⊤ from le_top)).op
  let d := universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient
  have hd : d.d (projectiveDeformation.presheaf.map i totalEpsilon) =
      totalDifferentialSheaf.val.map i (d.d totalEpsilon) := d.d_map i totalEpsilon
  have hn : e.val.app (op U) (totalDifferentialSheaf.val.map i (d.d totalEpsilon)) =
      restrictedCotangentSheaf.val.map (homOfLE (show closedFiber ⁻¹ᵁ U ≤ ⊤ from le_top)).op
        restrictedEpsilonDifferential :=
    PresheafOfModules.naturality_apply e.val i (d.d totalEpsilon)
  change restrictedCotangentSheaf.val.map (homOfLE h).op (e.val.app (op U)
      (d.d (projectiveDeformation.presheaf.map i totalEpsilon))) = _
  rw [hd, hn]
  rw [← restrictedCotangentSheaf.val.map_comp_apply]
  congr 2

theorem nativeTensorToSheaf_epsilon (s : Finset Vertex) (hs : s.Nonempty) (a : ClosedRing s) :
    nativeTensorToSheaf s hs (nativeEpsilonInclusion s a) =
      epsilonInclusion.val.app (op (closedOpen s)) (closedSectionsEquiv s hs a) := by
  rw [nativeEpsilonInclusion_tmul, nativeTensorToSheaf_tmul_D, thickSectionsEquiv_epsilon,
    restrictedEpsilon_on_subopen, epsilonInclusion_apply]

private theorem reducedPullbackDifferential (U : projectiveDeformation.Opens)
    (b : Γ(projectiveDeformation,U)) (V : ClosedSurface.Opens) (h : V ≤ closedFiber ⁻¹ᵁ U) :
    cotangentReduction.val.app (op V)
      (restrictedCotangentSheaf.val.map (homOfLE h).op
        (((Scheme.Modules.pullbackPushforwardAdjunction closedFiber).unit.app
          totalDifferentialSheaf).val.app (op U)
            ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d b))) =
      (universalDifferential ClosedSurface.sheaf globalCoefficient).d
        (ClosedSurface.presheaf.map (homOfLE h).op (closedFiber.app U b)) := by
  have he := congrArg (fun f => f.val.app (op U)
    ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d b))
    cotangentReduction_adjunct
  have hd := he.trans (pushedCotangentReduction_D U b)
  rw [PresheafOfModules.naturality_apply]
  exact (congrArg (fun x => originalDifferentialSheaf.val.map (homOfLE h).op x) hd).trans
    ((universalDifferential ClosedSurface.sheaf globalCoefficient).d_map
      (homOfLE h).op (closedFiber.app U b)).symm

private theorem nativeCotangentReduction_tmul_D (s : Finset Vertex) (a : ClosedRing s) (b : ThickRing s) :
    nativeCotangentReduction s (a ⊗ₜ[ThickRing s] KaehlerDifferential.D ℂ (ThickRing s) b) =
      a • KaehlerDifferential.D ℂ (ClosedRing s) (nativeReduction s b) := by
  have he : a ⊗ₜ[ThickRing s] KaehlerDifferential.D ℂ (ThickRing s) b =
      a • ((1 : ClosedRing s) ⊗ₜ[ThickRing s] KaehlerDifferential.D ℂ (ThickRing s) b) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [he, map_smul, nativeCotangentReduction_D]

theorem nativeTensorToSheaf_reduce (s : Finset Vertex) (hs : s.Nonempty) (z : NativeCotangent s) :
    cotangentReduction.val.app (op (closedOpen s)) (nativeTensorToSheaf s hs z) =
      nativeFormToSheaf s hs (nativeCotangentReduction s z) := by
  refine nativeTensor_induction s (P := fun w =>
    cotangentReduction.val.app (op (closedOpen s)) (nativeTensorToSheaf s hs w) =
      nativeFormToSheaf s hs (nativeCotangentReduction s w)) ?_ ?_ ?_ z
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro a b
    rw [nativeTensorToSheaf_tmul_D, (cotangentReduction.val.app _).hom.map_smul,
      reducedPullbackDifferential, nativeReduction_section, nativeCotangentReduction_tmul_D,
      nativeFormToSheaf_smul, nativeFormToSheaf_D]
    rfl

end CycleQ2LiteralCotangentRestriction

end
