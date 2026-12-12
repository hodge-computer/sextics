import Proposal.IncidenceVerticalCover

/-!
# Generic points of the marked projection

A component missed by the unramified chart would be contained in an affine
open. Its proper reduced closure would be finite over the time field. This
contradicts smooth relative dimension one on a nonempty open of that component.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open CycleQ2BoundaryPointClosure (Model range_inclusion)

section Component
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
  [IsProper p] [SmoothOfRelativeDimension 1 p]

include p in
/-- A proper smooth curve has no component contained in an affine open.
The curve need not be geometrically connected. -/
theorem generic_of_affine_complement (U V : X.Opens) (hV : IsAffineOpen V)
    (hc : U ⊔ V = ⊤) (x : X) (hx : x ∈ genericPoints X) : x ∈ U := by
  by_contra hn
  let Z := Model X x
  let i : Z ⟶ X := CycleQ2BoundaryPointClosure.inclusion X x
  have he : i ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    intro z _
    have hm : i z ∈ closure ({x} : Set X) := (range_inclusion X x) ▸ Set.mem_range_self z
    have h : i z ∉ U := closure_minimal (Set.singleton_subset_iff.mpr hn)
      U.isOpen.isClosed_compl hm
    exact Or.resolve_left (show i z ∈ U ⊔ V by rw [hc]; trivial) h
  have ha := hV.preimage i
  rw [he] at ha
  let : IsAffine (⊤ : Z.Opens).toScheme := ha
  let : IsAffine Z := IsAffine.of_isIso Z.topIso.inv
  let : IsFinite (i ≫ p) := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance, isAffineHom_of_isAffine _⟩
  let : IsLocallyArtinian Z := IsLocallyArtinian.of_locallyQuasiFinite (i ≫ p)
  have hs (y : Z) : y = _root_.genericPoint Z :=
    ((genericPoint_spec Z).specializes (Set.mem_univ y)).eq.symm
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨W, ho, ⟨w, hw⟩, hW⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hx
  let O : X.Opens := ⟨W, ho⟩
  let : Nonempty O.toScheme := ⟨⟨w, hw⟩⟩
  have hval (z : O.toScheme) : z.val = i (_root_.genericPoint Z) := by
    have hr : z.val ∈ Set.range i := by rw [show Set.range i = _ from range_inclusion X x]; exact hW z.property
    obtain ⟨y, hy⟩ := hr
    exact hy.symm.trans (congrArg i (hs y))
  let : Subsingleton O.toScheme :=
    ⟨fun y z => Subtype.ext ((hval y).trans (hval z).symm)⟩
  let : SmoothOfRelativeDimension 1 (O.ι ≫ p) := smoothOfRelativeDimension_comp 0 1 O.ι p
  have hd : 1 ≤ topologicalKrullDim O.toScheme := by
    simpa only [Nat.cast_one] using CycleQ2SmoothDimensionLower.le_topologicalKrullDim 1 (O.ι ≫ p)
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0)
    (hd.trans (topologicalKrullDim_zero_of_discreteTopology O.toScheme))

end Component

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint)
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve TestSurface)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2MarkedParameterSpread (marked)
open CycleQ2IncidenceTimeTrace (generic_family_square spatial_affine rawMap pull_gradient
  marked_stalk_local projection)
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric)
open CycleQ2IncidenceBoundaryDimension (generic_smooth)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2IncidenceBoundaryProjection (spatialMap)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2WeightedChartTransition (gradientOpen)
open CycleQ2RelativeColumn (coefficients)
open CycleQ2HodgeTwistCoefficientChange (morphism_preimage_coordinate)
open CycleQ2MonicGenericAmbientChart (genericCoeff rawPoint)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  [IsIntegral C] [Nonempty D]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (ht : AlgebraicIndependent ℚ t)
  (hV : seedBasePoint ∈ V) (seed : SeedCompatible t V hV c r j a)
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)

local notation "M" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (M)) ≫ Scheme.Hom.imageι (M) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "g" => (x₁) ≫ (q)

omit [Nonempty D] in
include ht seed hv in
private theorem generic_cover_pair :
    (g) ⁻¹ᵁ gradientOpen coeff 0 3 ⊔ (g) ⁻¹ᵁ coordinateOpen coeff 3 = ⊤ := by
  obtain ⟨b, hb⟩ := CycleQ2IncidenceMarkedFraction.exists_dual V hV
  obtain ⟨_, φ, _, hφ⟩ := CycleQ2IncidenceMarkedFraction.exists_of_seed t V hV c r j a seed v hv
  let u := (Time toRaw V).fromSpecStalk (marked V hV)
  obtain ⟨f, _, he⟩ := generic_family_square V t r c hc j a ha u v hv φ hφ
  have h := congrArg (fun W => f ⁻¹ᵁ W)
    (@CycleQ2IncidenceVertical.local_cover t V hV ((Time toRaw V).presheaf.stalk (marked V hV))
      _ (marked_stalk_local V hV) u b hb ht)
  erw [← Scheme.Hom.comp_preimage, he, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_sup,
    Scheme.Hom.preimage_top] at h
  change (g) ⁻¹ᵁ (rawMap ⁻¹ᵁ gradientOpen rawPoint 0 3 ⊔ rawMap ⁻¹ᵁ coordinateOpen rawPoint 3) = ⊤ at h
  rw [rawMap, pull_gradient, morphism_preimage_coordinate, Scheme.Hom.preimage_sup] at h
  exact h

include hs ht seed hv in
/-- Every component of the actual generic curve meets the required
vertical-gradient open. -/
theorem genericVertical : GenericVertical V t r c hc j a ha := by
  let : IsProper (p) := inferInstance
  have : SmoothOfRelativeDimension 1 (x₂) := by
    have hp : (p) = (M).imageι ≫ toCurve V t r := Category.id_comp _
    rw [hp]
    exact generic_smooth V t r c j a ha hs
  let : IsAffineHom (g) := spatial_affine V t r c hc j a ha
  have h₃ : IsAffineOpen (coordinateOpen coeff 3) :=
    IsAffine.of_isIso (CycleQ2HodgeNormalFirstChart.affineChart coeff 3).hom
  exact generic_of_affine_complement (x₂) _ _ (h₃.preimage (g))
    (generic_cover_pair V t r c hc j a ha ht hV seed v hv)

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.genericVertical
