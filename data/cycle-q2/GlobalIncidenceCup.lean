import Proposal.AffineCupRow
import Proposal.GlobalCupRow
import Proposal.MonicTopTrace
import Proposal.MonicTraceSection

/-!
# Extending the incidence cup from its generic trace

Use the actual incidence class and column zero. The trace on the threefold
is an isomorphism, so matching the generic differential modulo an exact
form already determines the degree-seven class on the affine product.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2GlobalIncidenceCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2CurveCechPrimitiveGluing (atGeneric)
open CycleQ2IncidenceTraceExtension (RegularAt genericClass exists_regular_row_mod_exact)
open CycleQ2GlobalCupRow (exists_global_row)
open CycleQ2AffineCupRow (exists_incidence_row)
open CycleQ2MonicTopTrace (modelTrace_injective)
open CycleQ2MonicTraceSection (exists_generator)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover modelTrace)
open CycleQ2IncidenceTraceRow
open CycleQ2CurveCupRow
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceAtlasClass (incidenceClass)

section Comparison

open CycleQ2MonicTraceSection (HasGenerator)

variable {k : Type} [Field k] [CharZero k] {C X Y P S : Scheme.{0}}
  [IsIntegral C] [C.IsSeparated] [X.IsSeparated] [Nonempty X] [IsAffine X]
  [Y.IsSeparated] [P.IsSeparated] [S.IsSeparated]
  (c : C ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ O : C.affineOpens, Ring.KrullDimLE 1 Γ(C, O.1))
  (U : FinAffineCover C) [∀ i, Nonempty (U.open_ i)] (i : Fin U.m)
  (hi : ⊤ ≤ j ⁻¹ᵁ U.open_ i)
  {sY : Y ⟶ Spec (CommRingCat.of k)} {sP : P ⟶ Spec (CommRingCat.of k)}
  {sS : S ⟶ Spec (CommRingCat.of k)}
  (D : KProdData c sY sP) (E : KProdData (j ≫ c) sY sS)
  (G : KProdHom E D) (hX : G.fX = j) (hY : G.fY = 𝟙 Y)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)
  [SmoothOfRelativeDimension 3 sY] [SmoothOfRelativeDimension 4 sP]

local notation "A" => D.cover U V
local notation "B" => cechDeRhamBicomplex sP (A)
local notation "T" => cechDeRhamComplex sP (A)
local notation "W" => E.cover (FinAffineCover.ofAffine X) V
local notation "J" => cechDeRhamBicomplex sS (W)
local notation "H" => cechDeRhamComplex sS (W)
local notation "covX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "covS" => Nonempty.intro (W)

include hstalk hdim hX hY hi in
/-- Pass from an affine row and an identification of its coefficient in the
function field to a representative of the same class on the complete product. -/
private theorem lift_affine (hV : V.m ≤ 4) (tr : H_dR sY ⟨V⟩ 6 →ₗ[k] k)
    (he : tr = τ.onH_dR ⟨V⟩ 5 rfl) (hinj : Function.Injective tr) (hgen : HasGenerator τ)
    (z : H_dR sS covS 7) (α : FormsModExact k (Sec (j ≫ c) ⊤) 1)
    (ha : ∃ (w : cechObj sS (W).open_ 4 3) (_ : cechDiff sS (W).open_ 4 3 w = 0)
        (ht : (J).totD 7 ((J).totSingle (rfl : 4 + 3 = 7) w) = 0),
        H_dR_equiv sS covS (W) 7 ((H).mkH 7 ((J).totSingle (rfl : 4 + 3 = 7) w) ht) = z ∧
        α = (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ
          (E.traceRow (FinAffineCover.ofAffine X) V (0 : Fin 1) τ 1 w))
    (ξ : deRhamModule k (GenericField c) 1) (hreg : ∀ x, RegularAt c x ξ)
    (hz : genericClass c j α = (exactForms k (GenericField c) 1).mkQ ξ) :
    ∃ (w : cechObj sP (A).open_ 4 3) (_ : cechDiff sP (A).open_ 4 3 w = 0)
      (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      (∀ β, atGeneric c U 1 0 (D.traceFamily V τ 1 U w) β = ξ) ∧
      z = H_dR_pullback G.hP covS ⟨A⟩ 7 (H_dR_equiv sP ⟨A⟩ (A) 7
        ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht)) := by
  subst tr
  obtain ⟨w, _, ht, rfl, rfl⟩ := ha
  apply exists_global_row c j hstalk hdim U i hi D E G hX hY V τ hV hinj hgen _ ξ hreg
  rw [onAffine_pushforward covX E ⟨V⟩ covS V τ _ ht]
  exact hz

end Comparison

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
local notation "hP" => Nonempty.intro (KProdData.cover (A) (Classical.choice hD) (Classical.choice hT))
variable {X : Scheme.{0}} [IsAffine X] [X.IsSeparated] (f : X ⟶ D)
local notation "s" => (f ≫ j) ≫ c
local notation "M" => KProdData.ofPullback (s) (toBase coeff)
local notation "W" => KProdData.cover (M) (FinAffineCover.ofAffine X) coordinates
local notation "hW" => Nonempty.intro (W)
local notation "Q" => pullback.fst (s) (toBase coeff) ≫ (s)
local notation "F" => KProdHom.ofPullbacks (Eq.symm (Category.assoc f j c)) genericHodgeIso_over

variable [IsIntegral C] [C.IsSeparated] [Nonempty X] [IsOpenImmersion f]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ O : C.affineOpens, Ring.KrullDimLE 1 Γ(C, O.1))
  (U : FinAffineCover C) [∀ i, Nonempty (U.open_ i)] (i : Fin U.m)
  (hi : ⊤ ≤ (f ≫ j) ⁻¹ᵁ U.open_ i)

local notation "N" => KProdData.ofPullback c (toBase coeff)
local notation "L" => KProdData.cover (N) U coordinates
local notation "R" => pullback.fst c (toBase coeff) ≫ c
local notation "B" => cechDeRhamBicomplex (R) (L)
local notation "T" => cechDeRhamComplex (R) (L)
local notation "G" => KProdHom.ofPullbacks (f := f ≫ j) (sY := toBase coeff) (sX := c)
  rfl (Category.id_comp (toBase coeff))
local notation "covX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "θ" => theta V t r c hc j a ha hs hD hT
local notation "res" => H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c)) covX hD 1

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback

/-- The pulled-back incidence cup with the first double-pole column. -/
def modelCup : H_dR (Q) hW 7 :=
  H_dR_cup (Q) hW 4 3
    (H_dR_pullback (F).hP hW hP 4 (incidenceClass V t r c hc j a ha hs hD hT))
    (H_dR_pullback (M).h₂ hW hasCoordinateCover 3 (column.cohomologyClass hasCoordinateCover))

local notation "z" => modelCup V t r c hc j a ha hs hD hT f

include hstalk hdim hi in
/-- Given a regular representative of the generic differential, construct
the coherent row on the complete product and identify its restriction in
degree seven. Nonvanishing of the differential detects the original trace. -/
theorem exists_incidence_global_row (ξ : deRhamModule K (GenericField c) 1)
    (hreg : ∀ x, RegularAt c x ξ)
    (hξ : genericClass c (f ≫ j) (onAffine (s) covX ((res) θ)) =
      (exactForms K (GenericField c) 1).mkQ ξ) :
    (ξ ≠ 0 → θ ≠ 0) ∧
    ∃ (w : cechObj (R) (L).open_ 4 3) (_ : cechDiff (R) (L).open_ 4 3 w = 0)
      (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      (∀ α, atGeneric c U 1 0 ((N).traceFamily coordinates coefficientTrace 1 U w) α = ξ) ∧
      z = H_dR_pullback (G).hP hW ⟨L⟩ 7 (H_dR_equiv (R) ⟨L⟩ (L) 7
        ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht)) := by
  constructor
  · intro hne hzero
    have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    obtain ⟨ω, hδ, hω, he⟩ := exists_regular_row_mod_exact c (f ≫ j) U i hi hstalk hdim
      _ ξ hne hreg hξ
    apply readForm_not_exact c (f ≫ j) U i hi hstalk hdim ω hδ hω
    rw [← he, hzero, map_zero, map_zero]
  have : SmoothOfRelativeDimension 3 (toBase coeff) :=
    CycleQ2MonicGenericSmooth.explicit_projective_smooth
  have : SmoothOfRelativeDimension 4 (R) := CycleQ2ProductFramedOpen.smooth_product c (toBase coeff) 3
  exact lift_affine c (f ≫ j) hstalk hdim U i hi (N) (M) (G) rfl rfl coordinates
    coefficientTrace le_rfl modelTrace modelTrace_eq modelTrace_injective exists_generator
    z (onAffine (s) covX ((res) θ)) (exists_incidence_row V t r c hc j a ha hs hD hT f)
    ξ hreg hξ

end CycleQ2GlobalIncidenceCup

#print axioms CycleQ2GlobalIncidenceCup.exists_incidence_global_row
