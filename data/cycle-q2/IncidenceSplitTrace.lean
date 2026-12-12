import Proposal.IncidenceCupDegree
import Proposal.IncidenceTimeExtension

/-!
# The marked degree test on the extended threefold

Pull the actual coherent hyperplane cup back to the splitting field.
There the time form in the chosen hyperplane edge has the opposite sign
to the basis of the time differentials. A degree calculation for this
four-form gives a ground-field scalar for the original pairing.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2GenericTraceCorner (genericCover genericCorner)
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2IncidenceAtlasClass (testEmbedding_base)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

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
  (i : Fin U.m) (ω : deRhamSec (j ≫ c) ⊤ 1) (b : Fin 4 → genericField)

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "G" => incidenceAtlas V t r c hc j a ha hs
local notation "H" => testHyperplane c j U R ν ω b
local notation "L" => GenericField c
local notation "k" => genericField

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

/-- The ambient four-form used in the marked comparison. -/
def hyperplaneCup : cechObj (Q) R.open_ 4 3 :=
  rowProduct ((G).refinedTwo ρ) 1 (H).z

local notation "Z" => hyperplaneCup V t r c hc j a ha hs U R ν ρ ω b

omit [IsIntegral C] [∀ i, Nonempty (U.open_ i)] in
theorem hyperplaneCup_closed : cechDiff (Q) R.open_ 4 3 (Z) = 0 :=
  rowProduct_closed ((G).refinedTwo ρ) ((G).refinedTwo_closed ρ) (H).z (H).hz

local notation "hz" => hyperplaneCup_closed V t r c hc j a ha hs U R ν ρ ω b

/-- Evaluate the explicit cup rather than a choice of lift from the
restriction image. -/
theorem hyperplaneValue_eq :
    hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b =
      deRhamMap (toTargetField c j (U.open_ i)) 1
        (refinedTraceAt (A) U genericCover i genericCorner ν
          ((cechFormComplex (Q) R 4).mkH 3 (Z) (hz))) := by
  let := testSurface_separated V t r c hc j a ha
  unfold hyperplaneValue
  dsimp only
  rw [Atlas.functionalAt, LinearMap.comp_apply, Atlas.restrictedCup_apply]
  rfl

variable (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E] [Algebra.IsSeparable (GenericField c) E]
  {P : Scheme.{0}} [P.IsSeparated] {sP : P ⟶ Spec (CommRingCat.of genericField)}
  (A' : KProdData (specBase genericField E) ambientToField sP)

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (GenericField c) E))
local notation "Ue" => FinAffineCover.ofAffine (Spec (CommRingCat.of E))
local notation "We" => KProdData.cover A' (Ue) genericCover

/-- The unique map from the extended product to the original product
with the prescribed time and spatial projections. -/
def fromSplit : P ⟶ pullback (j ≫ c) ambientToField :=
  pullback.lift (A'.π₁ ≫ (g) ≫ v) A'.π₂ (by
    rw [Category.assoc, extended_over_base c j v hv E, A'.h₁, A'.h₂])

local notation "p" => fromSplit c j v hv E A'

omit [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  [Algebra.IsSeparable (GenericField c) E] [P.IsSeparated] in
theorem fromSplit_base : (p) ≫ productBase (j ≫ c) ambientToField = sP := by
  change (p) ≫ pullback.fst _ _ ≫ j ≫ c = sP
  rw [fromSplit, pullback.lift_fst_assoc, Category.assoc, extended_over_base c j v hv E, A'.h₁]

variable {R' : FinAffineCover P}
  (ν' : Refinement (A'.cover (FinAffineCover.ofAffine _) genericCover) R')
  (σ : Fin R'.m → Fin R.m) (hσ : ∀ l, R'.open_ l ≤ fromSplit c j v hv E A' ⁻¹ᵁ R.open_ (σ l))

local notation "x" => pullThree (fromSplit_base c j v hv E A') R R' σ hσ 4 (Z) (hz)
local notation "u" => deRhamMap (toTargetField c j (FinAffineCover.open_ U i)) 1
  (deRhamSecRes (j ≫ c) le_top 1 ω)

/-- A degree calculation in coherent cohomology after splitting
evaluates the very same hyperplane functional used in the pencil test. -/
theorem hyperplaneValue_of_split (w : cechObj ambientToField genericCover.open_ 3 3)
    (hw : cechDiff ambientToField genericCover.open_ 3 3 w = 0)
    (ht : genericCorner.toLinearMap (w genericCorner.index) = 3) (m : ℕ)
    (he : (3 : ℕ) • (-(x)) = m • ν'.mapH (sX := sP) 4 3
      ((cechFormComplex sP (We) 4).mkH 3 (timeWedge A' (Ue) genericCover
        (-extendForm k L E (u)) w)
        (timeWedge_closed A' (Ue) genericCover (-extendForm k L E (u)) w hw))) :
    hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b = (m : k) • (u) := by
  rw [hyperplaneValue_eq]
  exact generic_trace_degree c j v hv E (A) A' (fromSplit_base c j v hv E A')
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) U genericCover i genericCorner
    ν ν' σ hσ (Z) (hz) (u) w hw ht m he

end Comparison

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.hyperplaneValue_eq
#print axioms CycleQ2IncidenceCupGlobal.hyperplaneValue_of_split
