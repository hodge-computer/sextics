import Proposal.IncidencePointDegree
import Proposal.IncidenceCupTimeWedgeKernel

/-!
# Comparing the absolute time wedges over a splitting field

Compare the spatial rows over the extension, where the cut can be
tested point by point. Clear the degree three of the coordinate
projection. Wedging with the time form kills the ambiguity in lifting
a relative primitive back to an absolute one.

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
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow prefix_boundary)
open CycleQ2RelativeRowSpecialization (changeForms_res)
open scoped KaehlerDifferential

variable (K : Type) [Field K] {E : Type} [Field E] [Algebra K E]

section General

variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of E)) (τ : E)
  (hτ : ∀ ω : Ω[E⁄K], ∃ z : E, z • KaehlerDifferential.D K E τ = ω)
  (V U : FinAffineCover X) (ρ : Refinement V U)

local notation "r" => p ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))
local notation "dτ" => timeForm K p τ ⊤
local notation "C" => changeRow K p

private theorem change_refine (w : cechObj (r) V.open_ 3 3) :
    (C) U.open_ 3 3 (ρ.cochainMap 3 3 w) =
      ρ.cochainMap 3 3 ((C) V.open_ 3 3 w) :=
  funext fun α => changeForms_res (algebraMap K E) p (ρ.inter_le α) 3 _

include hτ in
theorem time_wedge_comparison (z : cechObj (r) U.open_ 3 3)
    (w : cechObj (r) V.open_ 3 3) (m : ℕ) (b : cechObj p U.open_ 3 2)
    (hb : cechDiff p U.open_ 3 2 b =
      (3 : ℕ) • (C) U.open_ 3 3 z - m • ρ.cochainMap 3 3 ((C) V.open_ 3 3 w)) :
    ∃ c : cechObj (r) U.open_ 4 2, cechDiff (r) U.open_ 4 2 c =
      (3 : ℕ) • prefixForm (dτ) (fun _ => le_top) z -
        m • prefixForm (dτ) (fun _ => le_top) (ρ.cochainMap 3 3 w) := by
  obtain ⟨c, hc⟩ := prefix_boundary K p τ hτ U.open_
    ((3 : ℕ) • z - m • ρ.cochainMap 3 3 w) b (by
      rw [map_sub, map_nsmul, map_nsmul, change_refine, hb])
  refine ⟨c, hc.trans ?_⟩
  funext α
  let a := deRhamSecRes (r) (le_top : opensInter U.open_ α ≤ ⊤) 1 (dτ)
  let g := deRhamWedge K (Sec (r) (opensInter U.open_ α)) 1 3 a
  change g ((3 : ℕ) • z α - m • ρ.cochainMap 3 3 w α) =
    (3 : ℕ) • g (z α) - m • g (ρ.cochainMap 3 3 w α)
  rw [map_sub, map_nsmul, map_nsmul]

end General

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

variable [CharZero E] (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  (U : FinAffineCover (threefold φ)) (ρ : Refinement (V φ hm) U) (τ : E)
  (hτ : ∀ ω : Ω[E⁄K], ∃ z : E, z • KaehlerDifferential.D K E τ = ω)

local notation "s" => toBase φ
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))
local notation "T" => V φ hm
local notation "C" => changeRow K (s)
local notation "dτ" => timeForm K (s) τ ⊤

include hτ in
/-- A spatial evaluation over the extension determines the coherent
four-form up to an explicit Čech boundary over the original base. -/
theorem time_wedge_degree (z : cechObj (r) U.open_ 3 3)
    (hz : cechDiff (s) U.open_ 3 3 ((C) U.open_ 3 3 z) = 0)
    (w : cechObj (r) (T).open_ 3 3)
    (hw : cechDiff (s) (T).open_ 3 3 ((C) (T).open_ 3 3 w) = 0)
    (ht : orderedSectionTrace φ hg hm ((C) (T).open_ 3 3 w (I φ hm)) = 3)
    (m : ℕ) (he : spatialTrace φ hm hg U ρ (rowH (s) U _ hz) = (m : E)) :
    ∃ c : cechObj (r) U.open_ 4 2, cechDiff (r) U.open_ 4 2 c =
      (3 : ℕ) • prefixForm (dτ) (fun _ => le_top) z -
        m • prefixForm (dτ) (fun _ => le_top) (ρ.cochainMap 3 3 w) := by
  obtain ⟨b, hb⟩ := spatial_degree_boundary φ hm hg U ρ _ hz _ hw ht m he
  exact time_wedge_comparison K (s) τ hτ (T) U ρ z w m b hb

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.time_wedge_degree
