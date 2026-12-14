import Proposal.IncidenceCupHyperplanePoint
import Proposal.IncidenceCupHyperplaneComparison
import Proposal.IncidencePointTrace
import Proposal.IncidencePointTraceNormalized

section

/-!
# The selected point class on the translated coordinate cover

The three shifted affine coordinates and the polynomial selecting a
sheet define a class on the complement of the fiber in chart zero.
Its connecting cocycle has the specified weighted logarithmic form on
the ordered intersection of the four translated opens.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Triple.Labels

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {m : ℕ} {O : X.Opens} {W : Fin m → X.Opens} {hW : ∀ i, W i ≤ O}
    {t : Fin 3 → Sec sX O} (ρ : Labels hW t) (w : Sec sX O)

theorem symbol_res {P : X.Opens} (α : Fin 3 → Fin m) (h : P ≤ opensInter W α)
    (hP : P ≤ O) (x : Fin 3 → (Sec sX P)ˣ)
    (hx : ∀ j, (x j : Sec sX P) = secRes sX hP (t (ρ.index (α j)))) :
    deRhamSecRes sX h 3 (ρ.symbol w α) =
      secRes sX hP w • regularImmersionTheta (K := K) x := by
  have he : (fun j ↦ Units.map (secRes sX h).toMonoidHom (ρ.units α j)) = x := by
    funext j
    apply Units.ext
    change secRes sX h (ρ.units α j : Sec sX _) = _
    rw [units_val, hx]
    exact AlgHom.congr_fun (secRes_comp sX _ _) _
  unfold symbol deRhamSecRes
  rw [deRhamMap_smul, regularImmersionTheta_map, he]
  exact congrArg (fun a : Sec sX P ↦ a • regularImmersionTheta (K := K) x)
    (AlgHom.congr_fun (secRes_comp sX _ _) _)

theorem symbol_closed : cechDiff sX W 3 2 (ρ.symbol w) = 0 := by
  funext α
  let h := inter_le hW α
  let a := secRes sX h ∘ t
  let x (j : Fin 4) := row (ρ.index (α j)) (ρ.units α j)
  have hx (j : Fin 4) : splits a (x j) := row_splits (ρ.units_val α j)
  let v := numerator K a
  have face (i : Fin 4) :
      deRhamSecRes sX (opensInter_le_face W α i) 3 (ρ.symbol w (α ∘ i.succAbove)) =
        secRes sX h w • (vol (x (i.succAbove 0)) (x (i.succAbove 1)) (x (i.succAbove 2)) • v) := by
    refine (ρ.symbol_res w (α ∘ i.succAbove) (opensInter_le_face W α i) h
      (ρ.units α ∘ i.succAbove) (fun j ↦ ρ.units_val α _)).trans ?_
    refine congrArg (secRes sX h w • ·) ?_
    have hm : ![x (i.succAbove 0), x (i.succAbove 1), x (i.succAbove 2)] =
        x ∘ i.succAbove := by funext j; fin_cases j <;> rfl
    rw [vol, hm]
    exact (principal_log K a ((ρ.index ∘ α) ∘ i.succAbove) (ρ.units α ∘ i.succAbove)
      (fun j ↦ ρ.units_val α _)).symm
  change (∑ i : Fin 4, (-1 : ℤ)^i.val • deRhamSecRes sX (opensInter_le_face W α i) 3
    (ρ.symbol w (α ∘ i.succAbove))) = 0
  rw [Fin.sum_univ_four, face 0, face 1, face 2, face 3]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = 0
  rw [one_zsmul, neg_one_zsmul, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, ← sub_eq_add_neg]
  erw [← smul_sub, ← smul_add, ← smul_sub, ← sub_smul, ← add_smul, ← sub_smul]
  exact (congrArg (fun d : Sec sX (opensInter W α) ↦ secRes sX h w • (d • v)) (sub_eq_zero.mpr
    (vol_closed (hx 0) (hx 1) (hx 2) (hx 3)))).trans (by rw [zero_smul, smul_zero])

end CycleQ2IncidenceSupported.Triple.Labels

namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerChartDerivations (Hyp mk)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2IncidencePointSupport
open CycleQ2IncidenceSupported.Triple (Labels)

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
    (v : Hyp (polynomial φ 0) →ₐ[k] k)

local notation "a" => v ∘ horizontal φ
local notation "U" => translatedCover φ hm (a)
local notation "T" => translatedIntersection φ hm (a)
local notation "s" => toBase φ
local notation "g" => sectionMapSec φ (T) (translated_le_zero φ hm (a))
local notation "u" => translatedUnits φ hm (a)
local notation "β" => (id : Fin 4 → Fin 4)

abbrev selectedOpens := coordinatePieces (FinAffineCover.open_ (U))

local notation "W" => selectedOpens φ hm v
local notation "O" => FinAffineCover.open_ (U) (0 : Fin 4)
local notation "h₀" => Eq.le (translatedCover_zero φ hm (a))
local notation "chart" => sectionMapSec φ (O) (h₀)

theorem selected_le (i : Fin 3) : (W) i ≤ O := inf_le_left

private theorem shifted_restriction {Y : (CycleQ2GeometricHodgeThreefold.threefold φ).Opens}
    (h : Y ≤ O) (j : Fin 3) :
    secRes (s) h ((chart) (shifted φ v j)) =
      sectionMapSec φ Y (h.trans (h₀)) (horizontal φ j) - algebraMap k (Sec (s) Y) ((a) j) := by
  refine (sectionMapSec_restrict φ (h₀) h (shifted φ v j)).trans ?_
  unfold shifted
  rw [map_sub, AlgHom.commutes]
  rfl

def selectedLabels : Labels (selected_le φ hm v) ((chart) ∘ shifted φ v) where
  index := id
  unit j := translated_unit φ (a) j ((selected_le φ hm v j).trans (h₀)) inf_le_right
  eq j := (translated_unit_val φ (a) j ((selected_le φ hm v j).trans (h₀))
      (show (W) j ≤ _ from inf_le_right)).trans
    (shifted_restriction φ hm v (selected_le φ hm v j) j).symm

/-- The complementary weighted symbol of the selected sheet. -/
def selectedLocal : cechObj (s) (W) 3 2 :=
  (selectedLabels φ hm v).symbol ((chart) (weight φ hm v))

theorem selectedLocal_closed : cechDiff (s) (W) 3 2 (selectedLocal φ hm v) = 0 :=
  (selectedLabels φ hm v).symbol_closed _

/-- A closed four-chart representative with the prescribed ordered value. -/
def selectedAmbient : cechObj (s) (U).open_ 3 3 := Coordinate.ambient (selectedLocal φ hm v)

theorem selectedAmbient_closed :
    cechDiff (s) (U).open_ 3 3 (selectedAmbient φ hm v) = 0 :=
  Coordinate.ambient_closed _ (selectedLocal_closed φ hm v)

theorem selectedAmbient_ordered :
    selectedAmbient φ hm v (β) = (g) (weight φ hm v) • regularImmersionTheta (K := k) (u) := by
  have he := Coordinate.ordered _ (selectedLocal_closed φ hm v)
  let h := opensInter_le (U).open_ (β) 0
  have hx (j : Fin 3) : ((u) j : Sec (s) (T)) =
      secRes (s) h (((chart) ∘ shifted φ v) ((selectedLabels φ hm v).index (id j))) := by
    exact (translated_units_val φ hm (a) j).trans (shifted_restriction φ hm v h j).symm
  refine he.trans ?_
  refine ((selectedLabels φ hm v).symbol_res ((chart) (weight φ hm v)) id
    (Coordinate.ordered_le (U).open_) h (u) hx).trans ?_
  exact congrArg (fun w : Sec (s) (T) ↦ w • regularImmersionTheta (K := k) (u))
    (sectionMapSec_restrict φ (h₀) h (weight φ hm v))

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.selectedAmbient_closed
#print axioms CycleQ2IncidencePointTrace.selectedAmbient_ordered

end

section

/-!
## Trace of a finite sum of simple point classes

The translated covers may be different at every point. Evaluate the
actual coherent class on one common refinement. Transport back to the
original coordinates gives the number of points, with one contribution
from each selected sheet.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace orderedSectionTrace_face)

variable {k : Type} [Field k]

section Trace

variable {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k))
  (U : FinAffineCover X) (β : Fin 4 → Fin U.m)
  (τ : deRhamSec s (U.inter β) 3 →ₗ[k] k)
  (ht : ∀ (i : Fin 4) (a : deRhamSec s (U.inter (β ∘ i.succAbove)) 3),
    τ (deRhamSecRes s (opensInter_le_face U.open_ β i) 3 a) = 0)

local notation "C" => cechFormComplex s U 3

include ht in
private def topTrace : H_cech s U 3 3 →ₗ[k] k :=
  let ev : cechObj s U.open_ 3 3 →ₗ[k] k := τ.comp (LinearMap.proj β)
  ((C).boundariesInCycles 3).liftQ (ev.comp ((C).cycles 3).subtype) (by
    intro w hw
    obtain ⟨b, hb⟩ := ((C).mem_boundaries_succ_iff 2 w.val).mp hw
    change ev w.val = 0
    rw [← hb]
    change τ (∑ i : Fin 4, (-1 : ℤ) ^ i.val • deRhamSecRes s
      (opensInter_le_face U.open_ β i) 3 (b (β ∘ i.succAbove))) = 0
    rw [map_sum]
    simp only [map_zsmul, ht, smul_zero, Finset.sum_const_zero])

end Trace

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

variable [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  (U : FinAffineCover (threefold φ)) (ρ : Refinement (V φ hm) U)

local notation "s" => toBase φ
local notation "T" => V φ hm

/-- Coherent trace computed on a refinement of the original coordinates. -/
def spatialTrace : H_cech (s) U 3 3 →ₗ[k] k :=
  (topTrace (s) (T) (I φ hm) (orderedSectionTrace φ hg hm)
    (orderedSectionTrace_face φ hg hm)).comp (ρ.formEquiv (s) 3 3).symm.toLinearMap

theorem spatialTrace_apply (z : cechObj (s) (T).open_ 3 3)
    (hz : cechDiff (s) (T).open_ 3 3 z = 0) :
    spatialTrace φ hm hg U ρ (ρ.mapH (sX := (s)) 3 3 (rowH (s) (T) z hz)) =
      orderedSectionTrace φ hg hm (z (I φ hm)) := by
  unfold spatialTrace
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change topTrace _ _ _ _ _ ((ρ.formEquiv (s) 3 3).symm ((ρ.formEquiv (s) 3 3) _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable (v : Hyp (polynomial φ 0) →ₐ[k] k)
local notation "A" => translatedCover φ hm (v ∘ horizontal φ)

/-- One sheet at a simple point contributes exactly one. -/
theorem spatialTrace_point (σ : Refinement (A) U) (hr : derivativeAt φ hm v ≠ 0) :
    spatialTrace φ hm hg U ρ (σ.mapH (sX := (s)) 3 3
      (rowH (s) (A) (selectedAmbient φ hm v) (selectedAmbient_closed φ hm v))) = 1 := by
  obtain ⟨z, hz, he, hc⟩ := selected_normalized φ hm hg v hr
    (selectedAmbient φ hm v) (selectedAmbient_closed φ hm v) (selectedAmbient_ordered φ hm v)
  rw [hc σ ρ, spatialTrace_apply, he]

/-- The ordered trace of a sum of point classes on a common refinement
is the cardinality of the indexing set, counted with multiplicity. -/
theorem spatialTrace_sum {ι : Type} (J : Finset ι) (points : ι → Hyp (polynomial φ 0) →ₐ[k] k)
    (σ : ∀ i, Refinement (translatedCover φ hm (points i ∘ horizontal φ)) U)
    (hr : ∀ i ∈ J, derivativeAt φ hm (points i) ≠ 0)
    (z : H_cech (s) U 3 3)
    (he : z = ∑ i ∈ J, (σ i).mapH (sX := (s)) 3 3
      (rowH (s) (translatedCover φ hm (points i ∘ horizontal φ))
        (selectedAmbient φ hm (points i)) (selectedAmbient_closed φ hm (points i)))) :
    spatialTrace φ hm hg U ρ z = (J.card : k) := by
  rw [he, map_sum]
  exact (Finset.sum_congr rfl (fun i hi => spatialTrace_point φ hm hg U ρ
    (points i) (σ i) (hr i hi))).trans (by simp)

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.spatialTrace_sum

end
