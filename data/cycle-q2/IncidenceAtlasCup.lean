import Proposal.IncidenceAtlasCocycle
import Proposal.GeometricIncidenceAtlasClass
import HodgeComputer.Constructions.CechDeRham.CechRefinement
import Proposal.IncidenceTraceRow
import Proposal.GeometricMarkedFilteredPullback
import Proposal.GlobalIncidenceCup

/-!
# The filtered representative on the chosen incidence atlas

Use the finite atlas selected by the surface class itself. The chart
equations, complement, and restriction system all agree with the
construction of the class appearing in the certificate.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2SurfaceAtlasClass (atlas atlas_chart mem_complement_iff ordinaryClass supportedClass)
open CycleQ2FilteredCup (FiltrationTwo)

attribute [local irreducible] H_dR H_dR_equiv H_dR_support H_dR_support_to_H_dR

section Surface

variable {k : Type} [Field k] [CharZero k] {X Y : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
  (i : X ⟶ Y) [IsClosedImmersion i] (hi : i ≫ q = p)
  [SmoothOfRelativeDimension 2 p] [SmoothOfRelativeDimension 4 q]
  [Y.IsSeparated] [CompactSpace Y]
  (hY : Nonempty (FinAffineCover Y))
  (hW : Nonempty (FinAffineCover (complement i).toScheme))

/-- The actual equations of the chosen finite surface atlas. -/
def surfaceAtlas : Atlas q where
  I := i.ker
  W := complement i
  V := atlas p q i hi hW
  chart := atlas_chart p q i hi hW
  complement := mem_complement_iff i

local notation "A" => surfaceAtlas p q i hi hW
variable [IsLocallyNoetherian Y]

/-- Identify the two supported classes on the chosen atlas. -/
theorem supportedClass_eq :
    supportedClass p q i hi hY hW = (A).globalClass hY hW :=
  ((A).globalClass_eq (Classical.choice hW) hY hW
    ((A).chart_restriction (Classical.choice hW) hY hW)).symm

/-- The ordinary surface class is represented by the two ambient rows. -/
theorem ordinaryClass_eq :
    ordinaryClass p q i hi hY hW =
      H_dR_equiv q hY (A).V 4 ((cechDeRhamComplex q (A).V).mkH 4 (A).total (A).total_closed) :=
  (A).forget_atlasFundamentalClass (Classical.choice hW) hY hW
    ((A).chart_restriction (Classical.choice hW) hY hW)

end Surface

section Incidence

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2IncidenceAtlasClass (testStructure testEmbedding testEmbedding_base
  testStructure_smooth productBase_smooth product_noetherianSpace complement_hasCover incidenceClass)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "E" => testEmbedding V t r c hc j a ha
local notation "hP" => Nonempty.intro (KProdData.cover (KProdData.ofPullback (j ≫ c) ambientToField)
  (Classical.choice hD) (Classical.choice hT))

local instance : SmoothOfRelativeDimension 4 (Q) := productBase_smooth c j

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

local instance : CompactSpace ↥(pullback (j ≫ c) ambientToField : Scheme.{0}) := by
  let := product_noetherianSpace c j
  infer_instance

/-- The atlas used in the definition of the incidence correspondence. -/
def incidenceAtlas : Atlas (Q) :=
  letI := testStructure_smooth V t c j a hs
  surfaceAtlas (testStructure V t c j a) (Q) (E) (testEmbedding_base V t r c hc j a ha)
    (complement_hasCover V t r c hc j a ha)

local notation "F" => incidenceAtlas V t r c hc j a ha hs

/-- Identify the class used by the incidence cup with the explicit cocycle. -/
theorem incidenceClass_eq :
    incidenceClass V t r c hc j a ha hs hD hT =
      H_dR_equiv (Q) hP (F).V 4
        ((cechDeRhamComplex (Q) (F).V).mkH 4 (F).total (F).total_closed) := by
  let := testStructure_smooth V t c j a hs
  exact ordinaryClass_eq (testStructure V t c j a) (Q) (E)
    (testEmbedding_base V t r c hc j a ha) hP (complement_hasCover V t r c hc j a ha)

/-- The incidence class has a filtration-two representative on its defining atlas. -/
theorem incidenceClass_filtered :
    ∃ (z : (cechDeRhamBicomplex (Q) (F).V).totObj 4)
      (hz : (cechDeRhamBicomplex (Q) (F).V).totD 4 z = 0),
      FiltrationTwo (Q) (F).V z ∧
      H_dR_equiv (Q) hP (F).V 4 ((cechDeRhamComplex (Q) (F).V).mkH 4 z hz) =
        incidenceClass V t r c hc j a ha hs hD hT :=
  ⟨(F).total, (F).total_closed, (F).total_filtered,
    (incidenceClass_eq V t r c hc j a ha hs hD hT).symm⟩

end Incidence

end CycleQ2IncidenceSupported
end

/-!
## The incidence cup on a common refinement

The closed representative on the incidence atlas pulls back to a filtered
cochain. In its cup with the first upper column on the monic model, only
the two-form rows of the two cochains contribute on a smooth fourfold.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup (FiltrationTwo)
open CycleQ2MarkedFilteredPullback (pullRow cup_class)
open CycleQ2DoublePoleCech (ResidueSections)

/-- Refine the given coordinate cover to admit the two required pullbacks. -/
theorem common_cover {X Y Z : Scheme.{0}} [Z.IsSeparated] (f : Z ⟶ X) (g : Z ⟶ Y)
    (V : FinAffineCover X) (G : FinAffineCover Y) (A : FinAffineCover Z) :
    ∃ (U : FinAffineCover Z) (_ : Refinement A U) (ρ : Fin U.m → Fin V.m)
      (σ : Fin U.m → Fin G.m), (∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) ∧
        (∀ i, U.open_ i ≤ g ⁻¹ᵁ G.open_ (σ i)) := by
  obtain ⟨P, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage ⟨A⟩ f V
  obtain ⟨Q, σ, hσ⟩ := FinAffineCover.exists_refining_preimage ⟨A⟩ g G
  let W := P.interCover Q
  refine ⟨A.interCover W, ⟨A.interCoverLeft W, A.interCoverLeft_le W⟩,
    ρ ∘ P.interCoverLeft Q ∘ A.interCoverRight W, σ ∘ P.interCoverRight Q ∘ A.interCoverRight W,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (A.interCoverRight_le W i).trans ((P.interCoverLeft_le Q _).trans (hρ _))
  · exact (A.interCoverRight_le W i).trans ((P.interCoverRight_le Q _).trans (hσ _))

section General

variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
  [X.IsSeparated] [IsLocallyNoetherian X]
  {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sZ : Z ⟶ Spec (CommRingCat.of k)}
  (F : Atlas sX) {f : Z ⟶ X} (hf : f ≫ sX = sZ) {g : Z ⟶ Y} (hg : g ≫ sY = sZ)
  (U : FinAffineCover Z) {G : FinAffineCover Y} (R : ResidueSections sY G)
  (ρ : Fin U.m → Fin F.V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ F.V.open_ (ρ i))
  (σ : Fin U.m → Fin G.m) (hσ : ∀ i, U.open_ i ≤ g ⁻¹ᵁ G.open_ (σ i))

/-- On a quadruple intersection, take the two-form of the incidence atlas
on the first three indices and the spatial edge on the last two. -/
def Atlas.cupRow : cechObj sZ U.open_ 4 3 :=
  cechCupTerm sZ U 2 2 2 1 (pullRow hf U F.V ρ hρ 2 2 F.twoForms)
    (pullRow hg U G σ hσ 2 1 R.edges)

variable [Y.IsSeparated] [Z.IsSeparated] [SmoothOfRelativeDimension 4 sZ]
  (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
  (hZ : Nonempty (FinAffineCover Z))

local notation "B" => cechDeRhamBicomplex sZ U
local notation "T" => cechDeRhamComplex sZ U
local notation "w" => KBicomplex.totSingle (B) (rfl : 4 + 3 = 7) (F.cupRow hf hg U R ρ hρ σ hσ)
local notation "z" => H_dR_equiv sX hX F.V 4 (KComplex.mkH (cechDeRhamComplex sX F.V) 4
  F.total F.total_closed)

/-- The product of the two pullbacks is represented by a single row. -/
theorem Atlas.cup_pullback :
    ∃ hw : (B).totD 7 (w) = 0,
      H_dR_cup sZ hZ 4 3 (H_dR_pullback hf hZ hX 4 (z))
          (H_dR_pullback hg hZ hY 3 (R.cohomologyClass hY)) =
        H_dR_equiv sZ hZ U 7 ((T).mkH 7 (w) hw) := by
  let m := pullbackChainMap hf U F.V ρ hρ
  let v : (B).totObj 4 := m.f 4 F.total
  have hv : (B).totD 4 v = 0 :=
    (m.comm_apply 4 F.total).trans
      ((congrArg (m.f (4 + 1)) F.total_closed).trans (map_zero _))
  have fil : FiltrationTwo sZ U v := by
    intro p q h hp
    change CycleQ2RelativeHodgePullback.pull hf U.open_ F.V.open_ ρ hρ p q (F.total p q h) = 0
    rw [F.total_filtered p q h hp]
    exact map_zero _
  have ev : H_dR_pullback hf hZ hX 4 (z) =
      H_dR_equiv sZ hZ U 4 ((T).mkH 4 v hv) := by
    rw [H_dR_pullback_eq_pullbackChainMap hf hZ hX U F.V ρ hρ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  rw [ev]
  exact cup_class hg U G σ hσ hZ hY R v hv fil

/-- The single row is a coherent Čech cocycle in degree three. -/
theorem Atlas.cupRow_closed :
    cechDiff sZ U.open_ 4 3 (F.cupRow hf hg U R ρ hρ σ hσ) = 0 := by
  obtain ⟨hw, _⟩ := F.cup_pullback hf hg U R ρ hρ σ hσ ⟨F.V⟩ ⟨G⟩ ⟨U⟩
  have ht := (B).totD_totSingle_self (rfl : 4 + 3 = 7) (F.cupRow hf hg U R ρ hρ σ hσ)
  rw [hw, show (-1 : ℤ) ^ 4 = 1 by decide, one_zsmul] at ht
  exact ht.symm

/-- Descent to any coarser finite affine cover uses just a Čech boundary
of four-forms. -/
theorem Atlas.cupRow_descent {A : FinAffineCover Z} (τ : Refinement A U) :
    ∃ y : cechObj sZ A.open_ 4 3, cechDiff sZ A.open_ 4 3 y = 0 ∧
      ∃ b : cechObj sZ U.open_ 4 2,
        τ.cochainMap 4 3 y - F.cupRow hf hg U R ρ hρ σ hσ = cechDiff sZ U.open_ 4 2 b :=
  τ.exists_descent sZ 4 2 _ (F.cupRow_closed hf hg U R ρ hρ σ hσ)

variable {S : Scheme.{0}} [S.IsSeparated] {sS : S ⟶ Spec (CommRingCat.of k)}
  {π : X ⟶ S} (hπ : π ≫ sS = sX) {m : Y ⟶ S} (hm : m ≫ sS = sY)
  (e : f ≫ π = g ≫ m) (hS : Nonempty (FinAffineCover S))
  (x : H_dR sX hX 4) (y : H_dR sS hS 3)

include e in
/-- A factorization of the spatial map allows the column to be computed on
a second spatial model. -/
theorem Atlas.cup_eq_of_factor
    (hx : x = (z)) (hy : H_dR_pullback hm hY hS 3 y = R.cohomologyClass hY) :
    ∃ hw : (B).totD 7 (w) = 0,
      H_dR_pullback hf hZ hX 7 (H_dR_cup sX hX 4 3 x (H_dR_pullback hπ hX hS 3 y)) =
        H_dR_equiv sZ hZ U 7 ((T).mkH 7 (w) hw) := by
  have he : (H_dR_pullback hf hZ hX 3).comp (H_dR_pullback hπ hX hS 3) =
      (H_dR_pullback hg hZ hY 3).comp (H_dR_pullback hm hY hS 3) := by
    rw [← H_dR_pullback_comp, ← H_dR_pullback_comp]
    have same {a b : Z ⟶ S} (hab : a = b) (ha : a ≫ sS = sZ) (hb : b ≫ sS = sZ) :
        H_dR_pullback ha hZ hS 3 = H_dR_pullback hb hZ hS 3 := by
      subst b
      rfl
    exact same e _ _
  obtain ⟨hw, hw'⟩ := F.cup_pullback hf hg U R ρ hρ σ hσ hX hY hZ
  refine ⟨hw, ?_⟩
  have e' : H_dR_pullback hf hZ hX 3 (H_dR_pullback hπ hX hS 3 y) =
      H_dR_pullback hg hZ hY 3 (R.cohomologyClass hY) := by
    rw [← LinearMap.comp_apply, he, LinearMap.comp_apply, hy]
  refine (H_dR_pullback_cup sZ hf hZ hX 4 3 x _).trans ?_
  change H_dR_cup sZ hZ 4 3 (H_dR_pullback hf hZ hX 4 x)
    (H_dR_pullback hf hZ hX 3 (H_dR_pullback hπ hX hS 3 y)) = _
  rw [hx, e']
  exact hw'

end General

section Incidence

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback

open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2IncidenceTraceRow (column upperClass_model)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2IncidenceAtlasClass (incidenceClass)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "hP" => Nonempty.intro (KProdData.cover (KProdData.ofPullback (j ≫ c) ambientToField)
  (Classical.choice hD) (Classical.choice hT))

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

local notation "F" => incidenceAtlas V t r c hc j a ha hs

variable {Z : Scheme.{0}} [Z.IsSeparated] {sZ : Z ⟶ Spec (CommRingCat.of genericField)}
  [SmoothOfRelativeDimension 4 sZ] {f : Z ⟶ pullback (j ≫ c) ambientToField}
  (hf : f ≫ productBase (j ≫ c) ambientToField = sZ)
  {g : Z ⟶ threefold coeff} (hg : g ≫ toBase coeff = sZ)
  (e : f ≫ pullback.snd (j ≫ c) ambientToField = g ≫ genericHodgeIso.hom)
  (hZ : Nonempty (FinAffineCover Z)) (U : FinAffineCover Z)

local notation "B" => cechDeRhamBicomplex sZ U

include e in
/-- An explicit single-row representative of the actual incidence cup on
any common refinement of the atlas and the gradient cover. -/
theorem incidence_cup
    (ρ : Fin U.m → Fin (F).V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ (F).V.open_ (ρ i))
    (σ : Fin U.m → Fin gradientCover.m)
    (hσ : ∀ i, U.open_ i ≤ g ⁻¹ᵁ gradientCover.open_ (σ i)) :
    let w := (B).totSingle (rfl : 4 + 3 = 7) ((F).cupRow hf hg U column ρ hρ σ hσ)
    ∃ hw : (B).totD 7 w = 0,
      H_dR_pullback hf hZ hP 7
          (H_dR_cup (Q) hP 4 3 (incidenceClass V t r c hc j a ha hs hD hT)
            (H_dR_pullback (A).h₂ hP hT 3 (upperClass 0))) =
        H_dR_equiv sZ hZ U 7 ((cechDeRhamComplex sZ U).mkH 7 w hw) :=
  (F).cup_eq_of_factor hf hg U column ρ hρ σ hσ hP hasCoordinateCover hZ
    (A).h₂ genericHodgeIso_over e hT (incidenceClass V t r c hc j a ha hs hD hT) (upperClass 0)
    (incidenceClass_eq V t r c hc j a ha hs hD hT) (upperClass_model hT)

end Incidence

end CycleQ2IncidenceSupported
end

/-!
## Computing the marked differential from the atlas and the gradient edges

Descend the cup of the two explicit rows by a coherent Čech boundary.
Every such descent represents the model cup and computes the restriction
of the original trace modulo exact differentials.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCupTrace (closed_top top_class)
open CycleQ2CurveCupRow (onAffine onAffine_pushforward)

section General

variable {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)}
    [IsAffine X] [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)

local notation "W" => D.cover (FinAffineCover.ofAffine X) V
local notation "B" => cechDeRhamBicomplex sP W
local notation "T" => cechDeRhamComplex sP W

include hY in
/-- Any top row representing the same class computes the same differential
modulo exact forms. This permits a choice of row adapted to the support. -/
private theorem transfer_row
    (u : FormsModExact k (Sec sX ⊤) 1) (z : H_dR sP hP 7)
    (w : cechObj sP (W).open_ 4 3)
    (hw : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0)
    (he : H_dR_equiv sP hP (W) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) hw) = z)
    (hr : ∃ (v : cechObj sP (W).open_ 4 3) (_ : cechDiff sP (W).open_ 4 3 v = 0)
      (hv : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) v) = 0),
      H_dR_equiv sP hP (W) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) v) hv) = z ∧
      u = (exactForms k (Sec sX ⊤) 1).mkQ
        (D.traceRow (FinAffineCover.ofAffine X) V (0 : Fin 1) τ 1 v)) :
    u = (exactForms k (Sec sX ⊤) 1).mkQ
        (D.traceRow (FinAffineCover.ofAffine X) V (0 : Fin 1) τ 1 w) := by
  obtain ⟨v, _, hv, he', hu⟩ := hr
  have a := onAffine_pushforward ⟨FinAffineCover.ofAffine X⟩ D hY hP V τ _ hw
  have b := onAffine_pushforward ⟨FinAffineCover.ofAffine X⟩ D hY hP V τ _ hv
  rw [he] at a
  rw [he'] at b
  exact hu.trans (b.symm.trans a)

end General

section Incidence

open CycleQ2GlobalIncidenceCup (modelCup)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover)
open CycleQ2IncidenceTraceRow
open CycleQ2CurveCupRow
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2IncidenceEtaleParameter (parameterScheme)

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
local notation "B" => cechDeRhamBicomplex (Q) (W)
local notation "T" => cechDeRhamComplex (Q) (W)
local notation "F" => KProdHom.ofPullbacks (Eq.symm (Category.assoc f j c)) genericHodgeIso_over

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback

local notation "oldBase" => CycleQ2ProductCoefficients.productBase (j ≫ c) ambientToField

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (oldBase) := SmoothOfRelativeDimension.smooth 4 (oldBase)
  exact LocallyOfFiniteType.isLocallyNoetherian (oldBase)

local notation "L" => incidenceAtlas V t r c hc j a ha hs

variable (U : FinAffineCover (pullback ((f ≫ j) ≫ c) (toBase coeff)))

/-- The cochain on a common refinement is the ordered product of two
pullbacks of two-forms. -/
def modelRow (ρ : Fin U.m → Fin (L).V.m)
    (hρ : ∀ i, U.open_ i ≤ (F).fP ⁻¹ᵁ (L).V.open_ (ρ i))
    (σ : Fin U.m → Fin gradientCover.m)
    (hσ : ∀ i, U.open_ i ≤ (M).π₂ ⁻¹ᵁ gradientCover.open_ (σ i)) :
    cechObj (Q) U.open_ 4 3 :=
  (L).cupRow (F).hP (M).h₂ U column ρ hρ σ hσ

variable [IsOpenImmersion f]

local instance : SmoothOfRelativeDimension 4 (Q) := by
  have : SmoothOfRelativeDimension 1 (s) := smoothOfRelativeDimension_comp 0 1 (f ≫ j) c
  have : SmoothOfRelativeDimension 3 (toBase coeff) :=
    CycleQ2MonicGenericSmooth.explicit_projective_smooth
  exact CycleQ2ProductFramedOpen.smooth_product (s) (toBase coeff) 3

omit [IsAffine X] in
/-- The row is a coherent Čech cocycle, before any descent. -/
theorem modelRow_closed (ρ : Fin U.m → Fin (L).V.m)
    (hρ : ∀ i, U.open_ i ≤ (F).fP ⁻¹ᵁ (L).V.open_ (ρ i))
    (σ : Fin U.m → Fin gradientCover.m)
    (hσ : ∀ i, U.open_ i ≤ (M).π₂ ⁻¹ᵁ gradientCover.open_ (σ i)) :
    cechDiff (Q) U.open_ 4 3 (modelRow V t r c hc j a ha hs f U ρ hρ σ hσ) = 0 :=
  (L).cupRow_closed (F).hP (M).h₂ U column ρ hρ σ hσ

/-- Any refinement of the coordinate cover admitting these two pullbacks
gives a cocycle on the original four charts, up to a concrete boundary. -/
theorem modelRow_descent (ν : Refinement (W) U)
    (ρ : Fin U.m → Fin (L).V.m)
    (hρ : ∀ i, U.open_ i ≤ (F).fP ⁻¹ᵁ (L).V.open_ (ρ i))
    (σ : Fin U.m → Fin gradientCover.m)
    (hσ : ∀ i, U.open_ i ≤ (M).π₂ ⁻¹ᵁ gradientCover.open_ (σ i)) :
    ∃ w : cechObj (Q) (W).open_ 4 3, cechDiff (Q) (W).open_ 4 3 w = 0 ∧
      ∃ b : cechObj (Q) U.open_ 4 2,
        ν.cochainMap 4 3 w - modelRow V t r c hc j a ha hs f U ρ hρ σ hσ =
          cechDiff (Q) U.open_ 4 2 b :=
  ν.exists_descent (Q) 4 2 _ (modelRow_closed V t r c hc j a ha hs f U ρ hρ σ hσ)

/-- Every such descent computes the actual model cup and the restriction
of the marked differential on the affine time curve. -/
theorem modelCup_on_descent (ν : Refinement (W) U)
    (ρ : Fin U.m → Fin (L).V.m)
    (hρ : ∀ i, U.open_ i ≤ (F).fP ⁻¹ᵁ (L).V.open_ (ρ i))
    (σ : Fin U.m → Fin gradientCover.m)
    (hσ : ∀ i, U.open_ i ≤ (M).π₂ ⁻¹ᵁ gradientCover.open_ (σ i))
    (w : cechObj (Q) (W).open_ 4 3) (hw : cechDiff (Q) (W).open_ 4 3 w = 0)
    (b : cechObj (Q) U.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - modelRow V t r c hc j a ha hs f U ρ hρ σ hσ =
      cechDiff (Q) U.open_ 4 2 b) :
    H_dR_equiv (Q) hW (W) 7
        ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) (closed_top (W) w hw)) =
      modelCup V t r c hc j a ha hs hD hT f ∧
    onAffine (s) ⟨FinAffineCover.ofAffine X⟩ (H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c))
        ⟨FinAffineCover.ofAffine X⟩ hD 1 (theta V t r c hc j a ha hs hD hT)) =
      (exactForms K (Sec (s) ⊤) 1).mkQ
        ((M).traceRow (FinAffineCover.ofAffine X) coordinates (0 : Fin 1) coefficientTrace 1 w) := by
  unfold modelRow at hb
  obtain ⟨ht, he⟩ := (L).cup_pullback (F).hP (M).h₂ U column ρ hρ σ hσ hP hasCoordinateCover hW
  have heq := (top_class ν hW w _ (closed_top (W) w hw) ht b hb).trans he.symm
  have hz : H_dR_equiv (Q) hW (W) 7
      ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) (closed_top (W) w hw)) =
      modelCup V t r c hc j a ha hs hD hT f := by
    unfold modelCup
    rw [incidenceClass_eq]
    exact heq
  refine ⟨hz, ?_⟩
  exact transfer_row (M) hasCoordinateCover hW coordinates coefficientTrace _ _ w _ hz
    (CycleQ2AffineCupRow.exists_incidence_row V t r c hc j a ha hs hD hT f)

end Incidence

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.modelCup_on_descent
