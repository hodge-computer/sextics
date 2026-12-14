import Proposal.IncidenceCupGenericEdge
import Proposal.IncidenceCupFunctionalPencil
import Proposal.IncidenceGenericTest
import Proposal.IncidenceMarkedPencil
import Proposal.IncidencePencilLine

section

/-!
# The hyperplane evaluation of the actual incidence cup

A regular one-form on the test open supplies a basis over the time
function field. Evaluate the ambient functional on this form multiplied
by the hyperplane class. A nonzero constant degree gives the comparison
with the pencil on all charts, modulo exact forms.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2GenericTraceCorner (genericCover genericCorner)
open CycleQ2IncidenceCupRegular (genericVertex)
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2GenericSmoothCurveGraph (TestSurface)
open CycleQ2IncidenceAtlasClass (testEmbedding testEmbedding_base)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

section Scalar

variable {k F : Type} [Field k] [Field F] [CharZero F] [Algebra k F]

/-- Cancelling the scalar used to compare the two coherent classes is
done on differentials, before passing to the quotient by exact forms. -/
private theorem ratio (e : Module.Basis (Fin 1) F Ω[F⁄k]) (ξ η u : deRhamModule k F 1)
    (hu : u = (⟨ExteriorAlgebra.ι F (e 0), by simp⟩ : deRhamModule k F 1))
    (n : ℕ) (d : F) (hn : n ≠ 0) (hd : d ≠ 0) (hx : d • ξ = (n : k) • u) :
    ∃ a : F, d • η = a • u ∧ η = (a / (n : F)) • ξ := by
  let E := (exteriorPower.oneEquiv F Ω[F⁄k]).symm
  have hu' : u = E (e 0) := by
    rw [hu]
    apply Subtype.ext
    change ExteriorAlgebra.ι F (e 0) = ExteriorAlgebra.ιMulti F 1 (fun _ => e 0)
    simp [ExteriorAlgebra.ιMulti_apply]
  let a := e.repr (E.symm (d • η)) 0
  have ha : d • η = a • u := by
    have h := e.sum_repr (E.symm (d • η))
    rw [Fin.sum_univ_one] at h
    rw [hu', ← map_smul, show a • e 0 = E.symm (d • η) from h, LinearEquiv.apply_symm_apply]
  refine ⟨a, ha, ?_⟩
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul F] at hx
  have h : d • η = d • ((a / (n : F)) • ξ) := by
    rw [ha, smul_comm d (a / (n : F)), hx, div_eq_mul_inv, mul_smul,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]
  exact (inv_smul_smul₀ hd η).symm.trans
    ((congrArg (fun z => d⁻¹ • z) h).trans (inv_smul_smul₀ hd _))

end Scalar

section Family

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

local notation "F" => incidenceAtlas V t r c hc j a ha hs

local notation "hE" => testEmbedding_base V t r c hc j a ha

open TopologicalSpace
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2MonicGenericSmooth (coeff)

variable (U : FinAffineCover D)
local notation "W" => KProdData.cover (A) U genericCover

open CycleQ2RelativeHodgePencil (lineMap)
open scoped KaehlerDifferential

variable [IsIntegral C] [∀ i, Nonempty (U.open_ i)]

open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric fromGeneric_base genericSeparated)
open CycleQ2IncidenceBoundaryTrace (componentValues generic_over log_in_basis compare_multiples)
open CycleQ2IncidenceBoundaryProjection (spatialMap spatialMap_over)
open CycleQ2IncidenceBoundaryRegular (marked_span marked_pencil)
open CycleQ2IncidenceTimeTrace (exists_generic_test)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve)
open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2IncidenceCupRegular (genericChart genericChart_eq of_component)
open CycleQ2IncidenceCupFormula (theta)

local notation "L" => GenericField c

/-- The spatial trace after cupping the normalized two-form row with the
hyperplane edge times a time differential. -/
def hyperplaneValue
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (i : Fin U.m) (ω : deRhamSec (j ≫ c) ⊤ 1) (b' : Fin 4 → genericField) :
    deRhamModule genericField L 1 :=
  letI := testSurface_separated V t r c hc j a ha
  let H := testHyperplane c j U R ν ω b'
  deRhamMap (toTargetField c j (U.open_ i)) 1
    ((F).functionalAt (A) U genericCover i genericCorner ν ρ (hE)
      (testEmbedding_ker V t r c hc j a ha hs) (restrictedEdge (hE) R H.z H.hz))

variable [Nonempty D] [Nonempty (TestSurface V t a)] [C.IsSeparated]
  (hV : seedBasePoint ∈ V) (ht : AlgebraicIndependent ℚ t)
  (reg : ∀ i, ChartRegular t i) (seed : SeedCompatible t V hV c r j a)
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ O : C.affineOpens, Ring.KrullDimLE 1 Γ(C, O.1))
  (hC : Nonempty (FinAffineCover C)) (hD : Nonempty (FinAffineCover D))
  (hT : Nonempty (FinAffineCover genericAmbient))

local notation "M" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (M)) ≫ Scheme.Hom.imageι (M) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "hq" => spatialMap_over V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "sZ" => (x₂) ≫ fromGeneric c ≫ c
local notation "sL" => fromGeneric c ≫ c
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField
local notation "θ" => theta V t r c hc j a ha hs hD hT

attribute [local irreducible] H_dR H_dR_equiv theta

/-- The geometric and cohomological data for the hyperplane computation.
A value in the ground field suffices, independently of the field degree
or the sign convention on the ordered hyperplane symbol. Retain the
pencil and a primitive of the time basis so they can be pulled to the
same splitting field. -/
def DegreeTest (i : Fin U.m) : Prop :=
    letI : IsProper (p) := inferInstance
    ∃ (π : XL c (p) ⟶ pullback (sL) (line)) (_ : IsFinite π)
      (hπ : π ≫ pullback.fst _ _ = (x₂))
      (R : FinAffineCover (pullback (j ≫ c) ambientToField))
      (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
      (ω : deRhamSec (j ≫ c) ⊤ 1),
      let u := deRhamMap (toTargetField c j (U.open_ i)) 1 (deRhamSecRes (j ≫ c) le_top 1 ω)
      let S := componentValues c (p) (q) (hq) gradientCover column π hπ
      (∃ a₀ a₁ : Fin 4 → genericField, ∃ h,
        π ≫ pullback.snd _ _ = lineMap coeff ((x₁) ≫ (q)) a₀ a₁ h) ∧
      (∃ (e : Module.Basis (Fin 1) L Ω[L⁄genericField]) (s : L),
        e 0 = KaehlerDifferential.D genericField L s ∧
        u = ⟨ExteriorAlgebra.ι L (e 0), by simp⟩) ∧
      u ≠ 0 ∧ S.Nonempty ∧ (∀ ξ ∈ S, ξ ≠ 0) ∧
      (∃ ξ ∈ S, ∃ (n : ℕ) (a' : L), n ≠ 0 ∧
        (∀ b', hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b' = a' • u) ∧
        ∀ l, genericChart c j U hD l (θ) =
          (exactForms genericField L 1).mkQ ((a' / (n : L)) • ξ)) ∧
      ((∃ (b' : Fin 4 → genericField) (b : genericField), b ≠ 0 ∧
        hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b' = b • u) →
      (θ) ≠ 0 ∧ ∃ ξ ∈ S, ∃ b : genericField, b ≠ 0 ∧ (exactForms genericField L 1).mkQ ξ ≠ 0 ∧
        ∀ l, genericChart c j U hD l (θ) = b • (exactForms genericField L 1).mkQ ξ)

include ht reg seed hstalk hdim hC in
/-- The only input after choosing all the data is the degree of a
hyperplane section. The same value works modulo exact forms on every
chart of the test curve. -/
theorem exists_degree_test (i : Fin U.m) :
    DegreeTest V t r c hc j a ha hs U hD hT i := by
  unfold DegreeTest
  let : IsProper (p) := inferInstance
  obtain ⟨π, hfin, hπ, ⟨a₀, a₁, h, hline⟩, hS, hne, hreg⟩ :=
    marked_pencil V t r c hc j a ha hs ht reg hV seed hstalk hdim
  let : (XL c (p)).IsSeparated := genericSeparated c (p)
  obtain ⟨G, τ, hτ, hgen⟩ := marked_span V t r c hc j a ha hs ht reg hV seed π hπ
  obtain ⟨v, hv⟩ := CycleQ2IncidenceBoundaryDimension.generic_lift c j
  obtain ⟨B, _, _, _, m, _, _, _, _, _, hmv, hscalar⟩ :=
    CycleQ2IncidenceTestAffine.exists_model t V hV c r j a seed v hv
  obtain ⟨f, cart, hsp, hes, htime⟩ := exists_generic_test V t r c hc j a ha v hv m hmv π hπ
  have hv' : v ≫ j ≫ c = (sL) := by rw [← Category.assoc, hv]
  obtain ⟨ω, e, ⟨s, hs'⟩, hω, he⟩ :=
    CycleQ2IncidenceTestDifferential.exists_time_coordinate c j m v hmv hscalar
      (sL) (fromGeneric_base c) hv'
  obtain ⟨R, ν, ρ, σ, hσ, w, b, hw, hb, hδ, hθ⟩ :=
    exists_row V t r c hc j a ha hs hD hT U
  let u := deRhamMap (toTargetField c j (U.open_ i)) 1 (deRhamSecRes (j ≫ c) le_top 1 ω)
  let rowω := (A).traceFamily genericCover genericCorner 1 U w
  let η := genericVertex c j U rowω i
  obtain ⟨ξ, hξ, n, d, hn, hd, hg, hx⟩ :=
    log_in_basis c (p) (q) (hq) gradientCover column π hπ G τ hτ hgen hS e
  have htrace (b' : Fin 4 → genericField) :
      d • η = hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b' :=
    genericVertex_hyperplane V t r c hc j a ha hs U R ν ρ σ hσ w hw b hb i m f (sL)
      (fromGeneric_base c) π cart (hscalar (U.open_ i)) v hv' htime ω e hω (sZ) ((x₁) ≫ (q))
      hsp hes (CycleQ2IncidenceBoundaryTrace.spatial_over c (p) (q) (hq) (fromGeneric c))
      (generic_over c (p) π hπ) a₀ a₁ h hline G τ hτ d hg b'
  have hx' : d • ξ = (n : genericField) • u :=
    hx.trans (congrArg (fun y => (n : genericField) • y) (he (U.open_ i)).symm)
  have hu : u ≠ 0 :=
    ne_of_eq_of_ne (he (U.open_ i)) (CycleQ2IncidenceBoundaryTrace.basis_one_ne_zero c e)
  obtain ⟨a', hη, hratio⟩ := ratio e ξ η u (he (U.open_ i)) n d hn hd hx'
  refine ⟨π, hfin, hπ, R, ν, ρ, ω, ⟨a₀, a₁, h, hline⟩, ⟨e, s, hs', he (U.open_ i)⟩,
    hu, hS, hne, ⟨ξ, hξ, n, a', hn,
    fun b' => (htrace b').symm.trans hη, ?_⟩, ?_⟩
  · intro l
    exact (genericChart_eq c j U hD (θ) rowω hδ hθ i l).trans
      (congrArg (exactForms genericField L 1).mkQ hratio)
  rintro ⟨b', z, hz, hb'⟩
  have hη' : d • η = z • u := (htrace b').trans hb'
  exact of_component c j U hD (θ) rowω hδ hθ hstalk hdim hC i _ hne hreg
    ⟨ξ, hξ, compare_multiples (Z := deRhamModule genericField L 1) (x := ξ) (y := η)
      hd (Nat.cast_ne_zero.mpr hn) hz hx' hη'⟩

end Family

/-- All the data for the degree test are supplied by the actual marked
geometry of the normalized incidence family. -/
theorem exists_marked_degree_test :
    ∃ (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (C D : Scheme.{0})
      (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
      (hc : r ≫ structureMap V = c ≫ genericPoint)
      (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
      (_ : IsOpenImmersion j) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : D.IsSeparated) (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
      (U : FinAffineCover D) (_ : IsIntegral C) (_ : ∀ i, Nonempty (U.open_ i))
      (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))
      (_ : Nonempty (TestSurface V t a)) (i : Fin U.m), DegreeTest V t r c hc j a ha hs U hD hT i := by
  obtain ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, U, hI, hU, hnD,
    hnT, hsepC, hV, ht, reg, seed, hstalk, hdim, hC, hD, hT, ⟨i⟩⟩ := exists_marked_context
  exact ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, hsepD, hs, U, hI, hU, hD, hT, hnT, i,
    exists_degree_test V t r c hc j a ha hs U hV ht reg seed hstalk hdim hC hD hT i⟩

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.exists_degree_test
#print axioms CycleQ2IncidenceCupGlobal.exists_marked_degree_test

end
