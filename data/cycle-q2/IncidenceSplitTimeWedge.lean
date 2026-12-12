import Proposal.IncidenceTimePoint

/-!
# Absolute comparison using one logarithmic generator over both fields

On the spatial threefold over an extension of the time function field,
a supported cocycle with the indicated simple local residues computes
the time wedge of the pullback of a cocycle over the ground field. The
coefficient is determined by the degree of the cut. The factor three
occurs on both sides, from the monic projection.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow)
open CycleQ2HodgeTwistCoefficientChange (morphism_preimage_coordinate)
open CycleQ2GenericHodgeModel (morphism_overBase)
open CycleQ2RelativeHodgePullback (pull)
open CycleQ2IncidencePointSupport
open scoped KaehlerDifferential

open CycleQ2RelativeRowSpecialization (onRow onRow_differential)

private theorem change_pull {k E : Type} [Field k] [Field E] [Algebra k E]
    {X Y : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of E))
    (t : Y ⟶ Spec (CommRingCat.of k)) {f : X ⟶ Y}
    (hf : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)))
    {m n : ℕ} (U : Fin m → X.Opens) (V : Fin n → Y.Opens)
    (ρ : Fin m → Fin n) (hρ : ∀ i, U i ≤ f ⁻¹ᵁ V (ρ i))
    (w : cechObj t V 3 3) (hw : cechDiff t V 3 3 w = 0) :
    changeRow k s U 3 3 (pull hf U V ρ hρ 3 3 w) = onRow (algebraMap k E) s t hf U V ρ hρ 3 3 w ∧
      cechDiff s U 3 3 (changeRow k s U 3 3 (pull hf U V ρ hρ 3 3 w)) = 0 := by
  refine ⟨rfl, ?_⟩
  have h := onRow_differential (algebraMap k E) s t hf U V ρ hρ 3 3 w
  rw [hw, map_zero] at h
  exact h

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

section Generator

variable {k E : Type} [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E]
  (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  (hmE : ((algebraMap k E).comp φ) vertexCoefficient = 1)
  (hgE : ∀ i : Fin 4,
    Ideal.span (Set.range (gradientEntry (polynomial ((algebraMap k E).comp φ) i))) = ⊤)
  [smE : SmoothOfRelativeDimension 3 (toBase ((algebraMap k E).comp φ))]

local notation "ψ" => RingHom.comp (algebraMap k E) φ
local notation "s" => toBase (ψ)
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "T" => V φ hm
local notation "TE" => @V E _ _ (ψ) smE hmE
local notation "liftRow" => pull (morphism_overBase (S := E) φ)
  (FinAffineCover.open_ (TE)) (FinAffineCover.open_ (T)) id
  (fun i => Eq.ge (morphism_preimage_coordinate φ (algebraMap k E) i))
local notation "C" => changeRow k (s)

/-- One spatial cocycle gives trace three over both fields. -/
theorem generator_pair :
    ∃ w : cechObj (toBase φ) (T).open_ 3 3,
      cechDiff (toBase φ) (T).open_ 3 3 w = 0 ∧
      orderedSectionTrace φ hg hm (w (I φ hm)) = 3 ∧
      cechDiff (s) (TE).open_ 3 3 ((C) (TE).open_ 3 3 ((liftRow) 3 3 w)) = 0 ∧
      @orderedSectionTrace E _ _ (ψ) hgE smE hmE
        ((C) (TE).open_ 3 3 ((liftRow) 3 3 w) (@I E _ _ (ψ) smE hmE)) = 3 := by
  obtain ⟨u, hu, w, hw, hval, ht⟩ := exists_log_generator φ hm hg
  obtain ⟨he, hd⟩ := change_pull (s) (toBase φ) (morphism_overBase (S := E) φ)
    (TE).open_ (T).open_ id (fun i => Eq.ge (morphism_preimage_coordinate φ (algebraMap k E) i)) w hw
  refine ⟨w, hw, ht, hd, ?_⟩
  rw [he]
  exact log_generator_onRow φ hm hmE hgE u hu w hval

end Generator

section Selection

open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm_differential)

variable {k E : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
  (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  (v : Hyp (polynomial φ 0) →ₐ[E] E)

local notation "s" => toBase φ
local notation "T" => V φ hm
local notation "A" => translatedCover φ hm (v ∘ horizontal φ)
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))

/-- The translated cover together with its three noncentral opens. -/
abbrev pointCharts : Charts (threefold φ) :=
  coordinateCharts (A).open_ (A).isAffine (A).covers

/-- The point class, including a primitive off the translated fiber. -/
def pointCocycle : Cocycle (s) (pointCharts φ hm v) 3 :=
  coordinateClass (s) (A).open_ (A).isAffine (A).covers
    (selectedLocal φ hm v) (selectedLocal_closed φ hm v)

variable (τ : E) (hτ : ∀ ω : Ω[E⁄k], ∃ z : E, z • KaehlerDifferential.D k E τ = ω)

local notation "dτ" => timeForm k (s) τ ⊤
local notation "O" => FinAffineCover.open_ (A) (0 : Fin 4)
local notation "chart" => sectionMapSec φ (O) (Eq.le (translatedCover_zero φ hm (v ∘ horizontal φ)))

omit [SmoothOfRelativeDimension 3 (toBase φ)] in
include hτ in
/-- The absolute residue is the negative of the weighted triple
prefixed by the time differential on the central affine chart. -/
theorem point_time_residue :
    let y := (pointCocycle φ hm v).timeLift (s) τ hτ
    (pointCharts φ hm v).residue y.w y.v (0 : Fin 4) =
      -prefixForm (timeForm k (s) τ (O)) (selected_le φ hm v)
        ((overGround (s) (selectedOpens φ hm v) (selectedLabels φ hm v) k).symbol
          ((chart) (weight φ hm v))) := by
  refine (time_coordinate_residue (s) τ hτ (A).open_ (A).isAffine (A).covers
    (selectedLocal φ hm v) (selectedLocal_closed φ hm v)).trans ?_
  exact congrArg Neg.neg (timeRow_symbol (s) τ hτ _ (selectedLabels φ hm v) _)

/-- The spatial evaluation on the actual supported point class. -/
theorem pointCocycle_trace (U : FinAffineCover (threefold φ))
    (ρ : Refinement (T) U) (σ : Refinement (pointCharts φ hm v).U U)
    (hr : derivativeAt φ hm v ≠ 0) :
    spatialTrace φ hm hg U ρ (σ.mapH (sX := (s)) 3 3 (pointCocycle φ hm v).ambientClass) = 1 :=
  spatialTrace_point φ hm hg U ρ v σ hr

variable {ι : Type} (J : Finset ι) (points : ι → Hyp (polynomial φ 0) →ₐ[E] E)
  (B : Charts (threefold φ)) (σ : ∀ i, PairRefinement (pointCharts φ hm (points i)) B)

local notation "Y" => fun i => Cocycle.timeLift (s) τ (pointCocycle φ hm (points i)) hτ

include hτ in
/-- The comparison on the punctured charts, with an independent
translated cover and choice of labels for each point. -/
def PointResidues (z : Cocycle (r) B 4) : Prop :=
  ∀ j, -B.residueMap (r) 4 j z.supported =
    ∑ i ∈ J, (B.localComplex (r) 4 j).mkH 2
      ((σ i).localize ((Y) i) j) ((σ i).localize_closed ((Y) i) j)

include hτ in
/-- The absolute four-form class of a cut is determined by the number
of simple points. The comparison holds on a common refinement. -/
theorem split_time_wedge (hs : B.Separating)
    (hr : ∀ i ∈ J, derivativeAt φ hm (points i) ≠ 0)
    (z : Cocycle (r) B 4) (h : PointResidues φ hm τ hτ J points B σ z)
    (ρ : Refinement (T) B.U) (w : cechObj (r) (T).open_ 3 3)
    (hw : cechDiff (s) (T).open_ 3 3 (changeRow k (s) (T).open_ 3 3 w) = 0)
    (ht : orderedSectionTrace φ hg hm (changeRow k (s) (T).open_ 3 3 w (I φ hm)) = 3)
    (hw' : cechDiff (r) (T).open_ 4 3 (prefixForm (dτ) (fun _ => le_top) w) = 0) :
    (3 : ℕ) • (-z.ambientClass) = J.card • ρ.mapH (sX := (r)) 4 3
      ((cechFormComplex (r) (T) 4).mkH 3 (prefixForm (dτ) (fun _ => le_top) w) hw') :=
  degree_of_time_residues (s) τ hτ (T) J hs σ (fun i => pointCocycle φ hm (points i))
    z h _ (spatialTrace_injective φ hm hg B.U ρ)
    (fun i hi => pointCocycle_trace φ hm hg (points i) B.U ρ (σ i).ambient (hr i hi))
    ρ w hw ((spatialTrace_apply φ hm hg B.U ρ _ hw).trans ht) hw'

end Selection

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.generator_pair
#print axioms CycleQ2IncidencePointTrace.point_time_residue
#print axioms CycleQ2IncidencePointTrace.pointCocycle_trace
#print axioms CycleQ2IncidencePointTrace.split_time_wedge
