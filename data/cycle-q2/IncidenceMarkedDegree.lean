import Proposal.IncidenceMarkedBaseChange

/-!
# Evaluation of the marked degree test from the geometric fiber

Use the actual hyperplane, linear frames, time coordinate and incidence
class of the marked test. The coordinate cover of the monic model is
refined automatically. Descent computes the scalar on the original
product, where it can be used before quotienting by exact forms.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2IncidenceSupported.Hyperplane (coordinate_eq PrincipalFiber)
open CycleQ2GenericTraceCorner (genericCover genericCorner)
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric XL)
open CycleQ2IncidenceAtlasClass (testEmbedding)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2HodgeTwistCoefficientChange (morphism morphism_preimage_coordinate)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2WeightedChartTransition (gradientOpen)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2IncidenceSupported.TimeKernel (timeForm)
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve TestSurface)
open CycleQ2IncidenceBoundaryProjection (spatialMap)
open CycleQ2IncidenceCupFormula (theta)
open scoped KaehlerDifferential

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated
local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

/-- Expose the equality with abstract product data before specializing
the covers and the representative of the class. -/
private theorem degree_eq {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} (A : KProdData sX sY sP)
    (B : FinAffineCover X) (C : FinAffineCover Y) {R : FinAffineCover P}
    (μ : Refinement (A.cover B C) R)
    (ω : deRhamSec sX ⊤ 1) (w : cechObj sY C.open_ 3 3) (hw : cechDiff sY C.open_ 3 3 w = 0)
    (x : H_cech sP R 4 3) (m : ℕ) (h : ProductDegree A B C μ ω w hw x m) :
  (3 : ℕ) • (-x) = m • μ.mapH 4 3
    ((cechFormComplex sP (A.cover B C) 4).mkH 3 (timeWedge A B C ω w)
      (timeWedge_closed A B C ω w hw)) := h

section Comparison

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (U : FinAffineCover D) [IsIntegral C] [∀ i, Nonempty (U.open_ i)]
  (R : FinAffineCover (pullback (j ≫ c) ambientToField))
  (ν : Refinement ((KProdData.ofPullback (j ≫ c) ambientToField).cover U genericCover) R)
  (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
  (i : Fin U.m) (ω : deRhamSec (j ≫ c) ⊤ 1)

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "G" => incidenceAtlas V t r c hc j a ha hs
local notation "L" => GenericField c
local notation "q₀" => spatial (j ≫ c)
local notation "u" => deRhamMap (toTargetField c j (U.open_ i)) 1
  (deRhamSecRes (j ≫ c) le_top 1 ω)

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

variable (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (E : Type) [Field E] [CharZero E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E] [Algebra.IsSeparable (GenericField c) E]

local notation "φ" => extendedCoeff E
local notation "s" => toBase (φ)
local notation "sX" => (s) ≫ specBase genericField E
local notation "P" => monicProduct E
local notation "fₑ" => fromSplit c j v hv E (P)
local notation "hf" => fromSplit_base c j v hv E (P)
local notation "π" => morphism coeff (algebraMap genericField E)
local notation "T" => CycleQ2SharedNativeTraceLinear.V (φ) (extended_monic E)

local instance : SmoothOfRelativeDimension 3 (toBase (extendedCoeff E)) := extended_smooth E
local instance : IsLocallyNoetherian (threefold (extendedCoeff E)) := by
  let : Smooth (s) := SmoothOfRelativeDimension.smooth 3 (s)
  exact LocallyOfFiniteType.isLocallyNoetherian (s)

section Fiber

local notation "idx₀" => fun n : Fin R.m ↦
  KProdData.coverSnd (mU := U.m) (mV := 4) (ν.index n)
local notation "frame₀" => fun n : Fin R.m ↦ (Pi.single ((idx₀) n) 1 : Fin 4 → genericField)

/-- The integer multiplying the time form is the number of factors of
the algebra of the actual marked cut. -/
theorem marked_fiber_value {Y Z : Scheme.{0}} (g : Y ⟶ threefold (φ)) (l : Z ⟶ Y)
    [IsClosedImmersion g] [IsClosedImmersion l] (b : Fin 4 → genericField)
    (F : Atlas (sX)) (B : FinAffineCover (threefold (φ))) (μ : Refinement F.V B)
    (d : Fin B.m → Fin R.m) (hd : Subordinate (fₑ) B R d)
    (e : Module.Basis (Fin 1) L Ω[L⁄genericField]) (τ : L)
    (he : e 0 = KaehlerDifferential.D genericField L τ)
    (hu : (u) = ⟨ExteriorAlgebra.ι L (e 0), by simp⟩)
    (hg : g.ker = F.I)
    (hl : ∀ (A' : Fin B.m → Fin 4 → genericField)
      (hA : ∀ n, B.open_ n ≤ (π) ⁻¹ᵁ linearOpen coeff (A' n)),
      PrincipalFiber (sX) (π) A' hA b g l)
    (ho : ∀ z, ((l ≫ g) ≫ (π)) z ∈ gradientOpen coeff 0 3)
    {ι : Type} [Fintype ι] [Nonempty ι] (hι : Sec ((l ≫ g) ≫ (s)) ⊤ ≃ₐ[E] (ι → E))
    (hrow : ∃ y, pullRow (hf) B R d hd 2 2 ((G).refinedTwo ρ) - F.refinedTwo μ =
      cechDiff (sX) B.open_ 2 1 y) :
    hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b =
      ((Finset.univ : Finset ι).card : genericField) • (u) := by
  have hq := fromSplit_spatial c j v hv E
  have hA : ∀ n, R.open_ n ≤ (q₀) ⁻¹ᵁ linearOpen coeff ((frame₀) n) := by
    intro n
    rw [coordinate_eq]
    exact coordinate_frames c j U R ν n
  have hB : ∀ n, B.open_ n ≤ (π) ⁻¹ᵁ linearOpen coeff ((frame₀) (d n)) := by
    intro n
    rw [← hq, Scheme.Hom.comp_preimage]
    exact (hd n).trans ((fₑ).preimage_mono (hA _))
  let α : Refinement (T) B := ⟨(idx₀) ∘ d, fun n ↦ by
    have hn := hB n
    rw [coordinate_eq, morphism_preimage_coordinate] at hn
    exact hn⟩
  let t' := algebraMap L E (-τ)
  let η := -extendForm genericField L E (u)
  have hη : deRhamMap (secPullback (P).h₁ (le_preimage_top (P).π₁ ⊤)) 1 η =
      timeForm genericField (s) t' ⊤ :=
    negative_time_coordinate (s) τ (u) (by rw [hu, he])
  have hw := (fromSplit_time c j v hv E (P) (U.open_ i) ω).trans hη
  obtain ⟨w, hw', ht, hz, htr⟩ := monic_generator E
  refine hyperplaneValue_of_split V t r c hc j a ha hs U R ν ρ i ω b v hv E (P)
    (α.comp (coordinateRefinement E)) d hd w hw' ht (Finset.univ : Finset ι).card ?_
  refine degree_eq (P) (FinAffineCover.ofAffine _) genericCover
    (α.comp (coordinateRefinement E)) η w hw'
    (pullThree (hf) R B d hd 4 (hyperplaneCup V t r c hc j a ha hs U R ν ρ ω b)
      (hyperplaneCup_closed V t r c hc j a ha hs U R ν ρ ω b)) (Finset.univ : Finset ι).card ?_
  exact pulled_fiber_degree (φ) (extended_monic E) (extended_gradient E) (hf)
    d hd (q₀) (π) (-deRhamMap (secPullback (A).h₁ (le_preimage_top (A).π₁ ⊤)) 1 ω)
    t' (frame₀) hA hB F μ b g l (P) genericCover hq hw (negative_time_spans e τ he)
    hg (hl _ hB) ((goodFiber_iff coeff _ (l ≫ g)).mpr ho) hι (coordinateRefinement E) α
    ((G).refinedTwo ρ) ((G).refinedTwo_closed ρ) hrow η w hw' (monicRow E w) hz htr
    (monic_time_wedge E w η t' hη)

end Fiber

section Test

open CycleQ2IncidenceCupRegular (genericChart)
open CycleQ2IncidenceBoundaryTrace (componentValues)
open CycleQ2IncidenceBoundaryProjection (spatialMap_over)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)

local notation "M" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (M)) ≫ Scheme.Hom.imageι (M) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "hq" => spatialMap_over V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "J" => testEmbedding V t r c hc j a ha
local notation "Y" => XL c (p)
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "sL" => fromGeneric c ≫ c
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField

/-- Every component of the marked projection meets the part of chart
zero where the cubic is unramified. -/
def GenericVertical : Prop :=
  ∀ x ∈ genericPoints (Y), ((x₁) ≫ (q)) x ∈ gradientOpen coeff 0 3

/-- Pullback of the incidence two-form class along the marked product.
It suffices to compare the coherent rows on a single common refinement. -/
def AtlasPullback : Prop :=
  ∀ {Y' : Scheme.{0}} (g : Y' ⟶ threefold (φ)) [IsClosedImmersion g]
    (w : Y' ⟶ TestSurface V t a), IsPullback w g (J) (fₑ) →
    ∀ (R' : FinAffineCover (pullback (j ≫ c) ambientToField))
      (ρ' : Refinement (G).V R'),
    ∃ (F : Atlas (sX)) (B : FinAffineCover (threefold (φ))) (μ : Refinement F.V B)
      (d : Fin B.m → Fin R'.m) (hd : Subordinate (fₑ) B R' d),
      g.ker = F.I ∧ ∃ y, pullRow (hf) B R' d hd 2 2 ((G).refinedTwo ρ') - F.refinedTwo μ =
        cechDiff (sX) B.open_ 2 1 y

variable [Nonempty (TestSurface V t a)] [IsAlgClosed E]
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))

local notation "θ" => theta V t r c hc j a ha hs hD hT

attribute [local irreducible] H_dR H_dR_equiv theta

/-- The comparison holds in the quotient by exact forms on every chart.
The scalar belongs to the constant field, so the projection calculation
at the omitted points applies to this same differential. -/
theorem marked_cup_of_pullback
    (test : DegreeTest V t r c hc j a ha hs U hD hT i)
    (ho : GenericVertical V t r c hc j a ha)
    (hp : AtlasPullback V t r c hc j a ha hs v hv E) :
    (θ) ≠ 0 ∧
    letI : IsProper (p) := inferInstance
    ∃ (F : (Y) ⟶ pullback (sL) (line)) (_ : IsFinite F)
      (hF : F ≫ pullback.fst _ _ = (x₂)),
      ∃ ξ ∈ componentValues c (p) (q) (hq) gradientCover column F hF,
        ∃ z : genericField, z ≠ 0 ∧ (exactForms genericField L 1).mkQ ξ ≠ 0 ∧
          ∀ n, genericChart c j U hD n (θ) = z • (exactForms genericField L 1).mkQ ξ := by
  classical
  let : IsProper (p) := inferInstance
  obtain ⟨F, hfin, hF, R', ν', ρ', ω', ⟨a₀, a₁, h, he⟩, ⟨e, τ, he', hu⟩,
    _, _, _, _, finish⟩ := test
  obtain ⟨g, hg, w, hw, _, _, z, Z, l, hl, hz, hcut, ι, hι, hn, ⟨split⟩⟩ :=
    marked_closed_fiber V t r c hc j a ha v hv E hs F hF a₀ a₁ h he (gradientOpen coeff 0 3) ho
  obtain ⟨G', B, μ, d, hd, hker, hrow⟩ := hp g w hw R' ρ'
  let := Fintype.ofFinite ι
  have hvalue := marked_fiber_value V t r c hc j a ha hs U R' ν' ρ' i ω' v hv E
    g l (a₁ - (z : genericField) • a₀) G' B μ d hd e τ he' hu hker (hcut B) hz split hrow
  have hpos : (Finset.univ : Finset ι).card ≠ 0 :=
    Finset.card_ne_zero.mpr Finset.univ_nonempty
  obtain ⟨hθ, hξ⟩ := finish ⟨_, _, Nat.cast_ne_zero.mpr hpos, hvalue⟩
  exact ⟨hθ, F, hfin, hF, hξ⟩

end Test
end Comparison

section Marked

open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2IncidenceBoundaryDimension (generic_lift)

/-- Specialize the comparison to the chosen marked data. Both remaining
geometric conditions refer to this particular family, and the comparison
of rows is needed only over the algebraic closure of its time field. -/
theorem exists_marked_cup_test :
    ∃ (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (C D : Scheme.{0})
      (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
      (hc : r ≫ structureMap V = c ≫ genericPoint)
      (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
      (_ : IsOpenImmersion j) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : D.IsSeparated) (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
      (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))
      (_ : IsIntegral C) (_ : Nonempty D) (_ : Nonempty (TestSurface V t a))
      (hV : seedBasePoint ∈ V) (_ : AlgebraicIndependent ℚ t)
      (_ : ∀ n, ChartRegular t n) (_ : SeedCompatible t V hV c r j a)
      (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c),
      GenericVertical V t r c hc j a ha →
      AtlasPullback V t r c hc j a ha hs v hv (AlgebraicClosure (GenericField c)) →
      theta V t r c hc j a ha hs hD hT ≠ 0 := by
  obtain ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, U, hI, hU, hnD,
    hnT, hsepC, hV, ht, reg, seed, hstalk, hdim, hC, hD, hT, ⟨i⟩⟩ := exists_marked_context
  obtain ⟨v, hv⟩ := generic_lift c j
  have test := exists_degree_test V t r c hc j a ha hs U hV ht reg seed hstalk hdim hC hD hT i
  refine ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, hD, hT, hI, hnD, hnT,
    hV, ht, reg, seed, v, hv, ?_⟩
  intro ho hrow
  exact (marked_cup_of_pullback V t r c hc j a ha hs U i v hv (AlgebraicClosure (GenericField c))
    hD hT test ho hrow).1

end Marked

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.marked_fiber_value
#print axioms CycleQ2IncidenceCupGlobal.marked_cup_of_pullback
#print axioms CycleQ2IncidenceCupGlobal.exists_marked_cup_test
