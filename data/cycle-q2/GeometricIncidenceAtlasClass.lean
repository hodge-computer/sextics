import Proposal.GeometricMarkedFundamentalClass
import Proposal.GeometricSurfaceAtlasClass

/-!
# The incidence class over the test open of the parameter curve

Over the open `D` of the parameter curve on which the original time family is defined, the
graph of the incidence correspondence is the smooth test surface. It is a closed subscheme
of the product of `D` with the generic threefold, so the shared atlas construction gives its
class in the de Rham cohomology of that product. The class restricts to zero over the
neighbourhood of the chart function point found for the full graph closure.

Prepared for fqlx with AI assistance (Claude). See solution.md.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2IncidenceAtlasClass

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceRelativeSpread CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2LiteralIncidenceRelativeCompletion CycleQ2LiteralIncidenceRelativeCorrespondence
open CycleQ2LiteralIncidenceGenericCorrespondence CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2ClosedGraphSupport (complement)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)

/-- The product over the test open maps to the product over the whole parameter curve. -/
def productInclusion : pullback (j ≫ c) ambientToField ⟶ pullback c ambientToField :=
  pullback.map (j ≫ c) ambientToField c ambientToField j (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])

@[reassoc]
theorem productInclusion_fst :
    productInclusion c j ≫ pullback.fst c ambientToField =
      pullback.fst (j ≫ c) ambientToField ≫ j :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem productInclusion_snd :
    productInclusion c j ≫ pullback.snd c ambientToField =
      pullback.snd (j ≫ c) ambientToField :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The product over the test open is the inverse image of the test open. -/
theorem productInclusion_isPullback :
    IsPullback (productInclusion c j) (pullback.fst (j ≫ c) ambientToField)
      (pullback.fst c ambientToField) j := by
  refine IsPullback.of_right ?_ (productInclusion_fst c j)
    (IsPullback.of_hasPullback c ambientToField).flip
  rw [productInclusion_snd]
  exact (IsPullback.of_hasPullback (j ≫ c) ambientToField).flip

/-- The test surface inside the product of the test open with the generic threefold. -/
def testEmbedding : TestSurface V t a ⟶ pullback (j ≫ c) ambientToField :=
  (productInclusion_isPullback c j).lift
    (fromTest V t r j a ha ≫ embeddingGeneric V t r c hc)
    (pullback.fst a (curveMap toRaw V t))
    (by
      rw [Category.assoc]
      exact (congrArg (fromTest V t r j a ha ≫ ·) (embeddingGeneric_toCurve V t r c hc)).trans
        (test_square V t r j a ha).w.symm)

@[reassoc]
theorem testEmbedding_inclusion :
    testEmbedding V t r c hc j a ha ≫ productInclusion c j =
      fromTest V t r j a ha ≫ embeddingGeneric V t r c hc :=
  (productInclusion_isPullback c j).lift_fst _ _ _

@[reassoc]
theorem testEmbedding_fst :
    testEmbedding V t r c hc j a ha ≫ pullback.fst (j ≫ c) ambientToField =
      pullback.fst a (curveMap toRaw V t) :=
  (productInclusion_isPullback c j).lift_snd _ _ _

/-- The test surface is the part of the graph over the test open, as subschemes of the two
products. -/
theorem testEmbedding_isPullback :
    IsPullback (fromTest V t r j a ha) (testEmbedding V t r c hc j a ha)
      (embeddingGeneric V t r c hc) (productInclusion c j) := by
  refine IsPullback.of_bot ?_ (testEmbedding_inclusion V t r c hc j a ha).symm
    (productInclusion_isPullback c j)
  rw [testEmbedding_fst, embeddingGeneric_toCurve]
  exact (test_square V t r j a ha).flip

instance testEmbedding_isClosedImmersion :
    IsClosedImmersion (testEmbedding V t r c hc j a ha) :=
  MorphismProperty.of_isPullback (testEmbedding_isPullback V t r c hc j a ha) inferInstance

section Class

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

/-- The structure morphism of the test surface over the coefficient field. -/
abbrev testStructure : TestSurface V t a ⟶ Spec (CommRingCat.of genericField) :=
  pullback.fst a (curveMap toRaw V t) ≫ (j ≫ c)

theorem testEmbedding_base :
    testEmbedding V t r c hc j a ha ≫ productBase (j ≫ c) ambientToField =
      testStructure V t c j a :=
  testEmbedding_fst_assoc V t r c hc j a ha (j ≫ c)

theorem testStructure_smooth [IsOpenImmersion j] [SmoothOfRelativeDimension 1 c]
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t)) :
    SmoothOfRelativeDimension 2 (testStructure V t c j a) := by
  have : SmoothOfRelativeDimension 1 (pullback.fst a (curveMap toRaw V t)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip hs
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  exact smoothOfRelativeDimension_comp 1 1 _ _

theorem productBase_smooth [IsOpenImmersion j] [SmoothOfRelativeDimension 1 c] :
    SmoothOfRelativeDimension 4 (productBase (j ≫ c) ambientToField) := by
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  have : SmoothOfRelativeDimension 3 ambientToField := CycleQ2NativeGenericSmooth.ambient_smooth
  exact CycleQ2ProductFramedOpen.smooth_product (j ≫ c) ambientToField 3

include c j in
/-- The test open of the parameter curve is separated. -/
theorem testOpen_isSeparated [IsOpenImmersion j] [IsProper c] : D.IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (j ≫ c)]
  infer_instance

theorem productInclusion_isOpenImmersion [IsOpenImmersion j] :
    IsOpenImmersion (productInclusion c j) :=
  MorphismProperty.of_isPullback (productInclusion_isPullback c j).flip inferInstance

/-- The product of the test open with the generic threefold is a Noetherian space. -/
theorem product_noetherianSpace [IsOpenImmersion j] [IsProper c] :
    NoetherianSpace ↥(pullback (j ≫ c) ambientToField : Scheme.{0}) := by
  have : IsProper ambientToField := CycleQ2NativeWeightedCover.ambient_proper
  have : NoetherianSpace ↥(pullback c ambientToField : Scheme.{0}) :=
    CycleQ2LiteralIncidenceGenericModel.noetherian_of_proper (productBase c ambientToField)
  have := productInclusion_isOpenImmersion c j
  exact (productInclusion c j).isOpenEmbedding.isInducing.noetherianSpace

include c j in
/-- The test open has a finite affine cover. -/
theorem testOpen_hasCover [IsOpenImmersion j] [IsProper c] : Nonempty (FinAffineCover D) := by
  have : NoetherianSpace C := CycleQ2LiteralIncidenceGenericModel.noetherian_of_proper c
  have : NoetherianSpace D := j.isOpenEmbedding.isInducing.noetherianSpace
  exact ⟨finiteAffineCoverOfCompact D⟩

end Class

section IncidenceClass

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
variable (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
variable (coverD : Nonempty (FinAffineCover D))
variable (coverT : Nonempty (FinAffineCover genericAmbient))

omit [SmoothOfRelativeDimension 1 c] [D.IsSeparated] in
/-- The complement of the test surface in the product has a finite affine cover. -/
theorem complement_hasCover :
    Nonempty (FinAffineCover (complement (testEmbedding V t r c hc j a ha)).toScheme) := by
  have := product_noetherianSpace c j
  have : CompactSpace ↥(complement (testEmbedding V t r c hc j a ha)).toScheme := by
    change CompactSpace ↥((complement (testEmbedding V t r c hc j a ha) :
      Set ↥(pullback (j ≫ c) ambientToField : Scheme.{0})))
    infer_instance
  exact ⟨finiteAffineCoverOfCompact _⟩

/-- The class of the incidence correspondence in the degree-four de Rham cohomology of the
product of the test open with the generic threefold. It is the image of the supported
fundamental class of the smooth test surface. -/
def incidenceClass :
    H_dR (productBase (j ≫ c) ambientToField)
      ⟨(KProdData.ofPullback (j ≫ c) ambientToField).cover (Classical.choice coverD)
        (Classical.choice coverT)⟩ 4 :=
  letI := testStructure_smooth V t c j a hs
  letI := productBase_smooth c j
  letI : CompactSpace ↥(pullback (j ≫ c) ambientToField : Scheme.{0}) :=
    letI := product_noetherianSpace c j
    inferInstance
  CycleQ2SurfaceAtlasClass.ordinaryClass (testStructure V t c j a)
    (productBase (j ≫ c) ambientToField) (testEmbedding V t r c hc j a ha)
    (testEmbedding_base V t r c hc j a ha) _ (complement_hasCover V t r c hc j a ha)

/-- The incidence class vanishes over every affine open of the generic threefold inside a
neighbourhood whose inverse image in the full product misses the graph closure. -/
theorem incidenceClass_restrict_eq_zero (A : genericAmbient.Opens)
    (hA : pullback.snd c ambientToField ⁻¹ᵁ A ≤
      complement ((fromTest V t r j a ha).imageι ≫ embeddingGeneric V t r c hc))
    (U : genericAmbient.Opens) (hU : IsAffineOpen U) (hUA : U ≤ A) :
    H_dR_pullback (KProdHom.ofRestrictRight (KProdData.ofPullback (j ≫ c) ambientToField) U).hP
      ⟨(KProdData.restrictRight (KProdData.ofPullback (j ≫ c) ambientToField) U).cover
        (Classical.choice coverD) (FinAffineCover.ofIsAffineOpen hU)⟩
      ⟨(KProdData.ofPullback (j ≫ c) ambientToField).cover (Classical.choice coverD)
        (Classical.choice coverT)⟩ 4
      (incidenceClass V t r c hc j a ha hs coverD coverT) = 0 := by
  have := testStructure_smooth V t c j a hs
  have := productBase_smooth c j
  have : CompactSpace ↥(pullback (j ≫ c) ambientToField : Scheme.{0}) := by
    have := product_noetherianSpace c j
    infer_instance
  refine CycleQ2SurfaceAtlasClass.pullback_ordinaryClass_eq_zero (testStructure V t c j a)
    (productBase (j ≫ c) ambientToField) (testEmbedding V t r c hc j a ha)
    (testEmbedding_base V t r c hc j a ha) _ (complement_hasCover V t r c hc j a ha)
    ((pullback.snd (j ≫ c) ambientToField ⁻¹ᵁ U).ι) rfl _ ?_
  rintro z ⟨s, hs'⟩
  have hzU : pullback.snd (j ≫ c) ambientToField
      ((pullback.snd (j ≫ c) ambientToField ⁻¹ᵁ U).ι z) ∈ U := z.property
  have h1 : productInclusion c j ((pullback.snd (j ≫ c) ambientToField ⁻¹ᵁ U).ι z) ∈
      pullback.snd c ambientToField ⁻¹ᵁ A := by
    change pullback.snd c ambientToField (productInclusion c j _) ∈ A
    rw [← Scheme.Hom.comp_apply, productInclusion_snd]
    exact hUA hzU
  apply hA h1
  refine ⟨(fromTest V t r j a ha).toImage s, ?_⟩
  rw [← hs', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, testEmbedding_inclusion,
    Scheme.Hom.toImage_imageι_assoc]

end IncidenceClass

end CycleQ2IncidenceAtlasClass

end

#print axioms CycleQ2IncidenceAtlasClass.testEmbedding_isClosedImmersion
#print axioms CycleQ2IncidenceAtlasClass.incidenceClass
#print axioms CycleQ2IncidenceAtlasClass.incidenceClass_restrict_eq_zero
