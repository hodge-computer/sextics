import Proposal.CurveCupRow
import Proposal.IncidenceTraceRow
import Proposal.GeometricIncidenceAtlasClass

/-!
# The affine one-form of the incidence correspondence

Here the input is the atlas class of the test surface and the actual first upper
column. The affine open can be made as small as necessary for a computation.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceCupFormula

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover originalTrace originalTrace_eq)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2IncidenceTraceRow
open CycleQ2CurveCupRow
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceAtlasClass (incidenceClass)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of K))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))

local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "P" => pullback.fst (j ≫ c) ambientToField ≫ (j ≫ c)
local notation "hP" => Nonempty.intro (KProdData.cover (A) (Classical.choice hD) (Classical.choice hT))

/-- The class occurring in the entry point before testing it for nonvanishing. -/
def theta : H_dR (j ≫ c) hD 1 :=
  kunnethPushforward (A) hD hT hP 1 6 (originalTrace hT)
    (H_dR_cup (P) hP 4 3 (incidenceClass V t r c hc j a ha hs hD hT)
      (H_dR_pullback (A).h₂ hP hT 3 (upperClass 0)))

variable {X : Scheme.{0}} [IsAffine X] [X.IsSeparated] (f : X ⟶ D)
local notation "s" => (f ≫ j) ≫ c
local notation "M" => KProdData.ofPullback (s) (toBase coeff)
local notation "W" => KProdData.cover (M) (FinAffineCover.ofAffine X) coordinates
local notation "hW" => Nonempty.intro (W)
local notation "Q" => pullback.fst (s) (toBase coeff) ≫ (s)
local notation "B" => cechDeRhamBicomplex (Q) (W)
local notation "T" => cechDeRhamComplex (Q) (W)
local notation "F" => KProdHom.ofPullbacks (Eq.symm (Category.assoc f j c)) genericHodgeIso_over

/-- On the monic model the first upper column comes from the double-pole cocycle.
The ordinary cup trace on the parameter open is the affine class of the ordered
coefficient of the cup of the indicated representatives. -/
theorem exists_incidence_form :
    ∃ (v : (B).totObj 4) (u : (B).totObj 3) (hv : (B).totD 4 v = 0) (hu : (B).totD 3 u = 0),
      H_dR_equiv (Q) hW (W) 4 ((T).mkH 4 v hv) = H_dR_pullback (F).hP hW hP 4
        (incidenceClass V t r c hc j a ha hs hD hT) ∧
      H_dR_equiv (Q) hW (W) 3 ((T).mkH 3 u hu) =
        H_dR_pullback (M).h₂ hW hasCoordinateCover 3 (column.cohomologyClass hasCoordinateCover) ∧
      onAffine (s) ⟨FinAffineCover.ofAffine X⟩ (H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c))
        ⟨FinAffineCover.ofAffine X⟩ hD 1 (theta V t r c hc j a ha hs hD hT)) =
        (exactForms K (Sec (s) ⊤) 1).mkQ
          (timeForm (M) coordinates coefficientTrace (cechCup (Q) (W) 4 3 v u)) :=
  exists_pullback_cup_form (F) ⟨FinAffineCover.ofAffine X⟩ hasCoordinateCover hW
    hD hT hP coordinates coefficientTrace (originalTrace hT)
    (by rw [originalTrace_eq, modelTrace_eq]; rfl)
    (incidenceClass V t r c hc j a ha hs hD hT) (upperClass 0)
    (column.cohomologyClass hasCoordinateCover) (upperClass_model hT)

end CycleQ2IncidenceCupFormula
