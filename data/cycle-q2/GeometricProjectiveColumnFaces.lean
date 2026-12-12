import Proposal.GeometricProjectiveCartierTransitions
import Proposal.GeometricIncidenceSexticModel
import Proposal.GeometricLiteralIncidenceCylinderMap
import Proposal.GeometricRelativeGradientRow
import Proposal.GeometricCartierCechCup

/-! The first native column cupped with the actual Cartier units on the
intersection of the projective gradient and divisor atlases.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2ProjectiveColumnFaces
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2GeometricHodgeThreefoldIncidence CycleQ2IncidenceFamilyContainment
  CycleQ2IncidenceTimeCurve CycleQ2LiteralIncidenceCylinderMap CycleQ2RelativeConstantCurve
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2RelativeColumn (patch row)
open CycleQ2SegreCech (Chart unitDlog unitDlog_mul)
open CycleQ2ColumnCartierFaces (embedOne)
open CycleQ2ProjectiveCartierTransitions (incidence_minors)

abbrev φ := sexticEval universalPoint
abbrev T := surface incidencePoint

def ambient : T ⟶ threefold φ :=
  surfaceToThreefold incidencePoint ≫
    CycleQ2ThreefoldCoefficientMap.morphism sexticToParameter universalPoint incidencePoint
      universal_to_incidence ≫ (nativeIso universalPoint).inv

def base := ambient ≫ toBase φ

abbrev N := Fintype.card (Fin 16 × Chart)
def index : Fin N ≃ Fin 16 × Chart := (Fintype.equivFin _).symm
abbrev grad (i : Fin N) := (index i).1
abbrev pivot (i : Fin N) := (index i).2
def atlas (i : Fin N) : T.Opens := (ambient ⁻¹ᵁ patch φ (grad i)) ⊓ relativePivotOpen incidencePoint (pivot i)

private theorem union_refinement {X : Scheme} {ι κ ν : Type} (e : ν ≃ ι × κ)
    (U : ι → X.Opens) (V : κ → X.Opens) (hV : iSup V = ⊤) :
    (⨆ i, U (e i).1 ⊓ V (e i).2) = iSup U := by
  apply le_antisymm
  · exact iSup_le fun i => inf_le_left.trans (le_iSup U (e i).1)
  · refine iSup_le fun j => ?_
    conv_lhs => rw [← inf_top_eq (U j), ← hV, inf_iSup_eq]
    apply iSup_le
    intro p
    have h := le_iSup (fun i : ν => U (e i).1 ⊓ V (e i).2) (e.symm (j,p))
    simpa only [Equiv.apply_symm_apply] using h

theorem atlas_union : (⨆ i, atlas i) = ⨆ j, ambient ⁻¹ᵁ patch φ j :=
  union_refinement index (fun j => ambient ⁻¹ᵁ patch φ j) (relativePivotOpen incidencePoint)
    CycleQ2ProjectiveCartierTransitions.cover

private theorem atlas_le (i : Fin N) : atlas i ≤ ambient ⁻¹ᵁ patch φ (grad i) := inf_le_left

/-- Each projective Cartier chart lies in the gradient chart used by its column. -/
theorem atlas_le_gradient (i : Fin N) : atlas i ≤ ambient ⁻¹ᵁ patch φ (grad i) := atlas_le i

def column : cechObj base atlas 2 1 :=
  CycleQ2RelativeHodgePullback.pull (f := ambient) rfl atlas (patch φ) grad
    atlas_le 2 1 (row φ 0)

theorem column_closed : cechDiff base atlas 2 1 column = 0 := by
  exact (CycleQ2RelativeHodgePullback.differential (f := ambient) (s := base) rfl atlas
    (patch φ) grad atlas_le 2 1 (row φ 0)).trans (by rw [CycleQ2RelativeColumn.closed, map_zero])

def u (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) : (Sec base W)ˣ :=
  CycleQ2ProjectiveCartierTransitions.unit incidencePoint incidence_minors (pivot i) (pivot j)
    (hi.trans inf_le_right) (hj.trans inf_le_right)

private theorem u_comp (i j k : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (hk : W ≤ atlas k) : u i j hi hj * u j k hj hk = u i k hi hk :=
  CycleQ2ProjectiveCartierTransitions.unit_comp _ _ _ _ _ _ _ _

private theorem u_restrict (i j : Fin N) {W V : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j)
    (h : V ≤ W) : Units.map (secRes base h).toMonoidHom (u i j hi hj) = u i j (h.trans hi) (h.trans hj) :=
  CycleQ2ProjectiveCartierTransitions.unit_restrict _ _ _ _ _ _ _

def faces : cechObj base atlas 3 2 := CycleQ2CartierCechCup.faces base atlas column u

theorem closed : cechDiff base atlas 3 2 faces = 0 :=
  CycleQ2CartierCechCup.closed base atlas column column_closed u u_comp u_restrict

def cartierClass := (cechCohomComplex base atlas 3).mkH 2 faces closed

def equationOn (t : Fin 3 → ℂ) (i : Fin N) {W : T.Opens} (hi : W ≤ atlas i) : Sec base W :=
  CycleQ2ProjectiveCartierTransitions.equationOn incidencePoint t (pivot i) (hi.trans inf_le_right)

theorem equationOn_change (t : Fin 3 → ℂ) (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) :
    equationOn t i hi = (u i j hi hj : Sec base W) * equationOn t j hj :=
  CycleQ2ProjectiveCartierTransitions.equation_change incidencePoint incidence_minors t (pivot i) (pivot j)
    (hi.trans inf_le_right) (hj.trans inf_le_right)

def pole (t : Fin 3 → ℂ) (i j : Fin N) {W : T.Opens} (hi : W ≤ atlas i) (hj : W ≤ atlas j) :
    deRhamSec base W 3 :=
  deRhamWedge CycleQ2IncidenceTimeCurve.SexticRing (Sec base W) 1 2
    (embedOne (KaehlerDifferential.D _ _ (equationOn t j hj))) (CycleQ2CartierCechCup.edge base atlas column i j hi hj)

/-- The numerator identity on every common projective open, in the frame of its final vertex. -/
theorem pole_boundary (t : Fin 3 → ℂ) (i j k : Fin N) {W : T.Opens}
    (hi : W ≤ atlas i) (hj : W ≤ atlas j) (hk : W ≤ atlas k) :
    pole t j k hj hk - pole t i k hi hk + (↑(u j k hj hk)⁻¹ : Sec base W) • pole t i j hi hj =
      equationOn t k hk • CycleQ2CartierCechCup.face base atlas column u i j k hi hj hk :=
  CycleQ2CartierCechCup.pole_boundary base atlas column column_closed u i j k hi hj hk _ _
    (CycleQ2ProjectiveCartierTransitions.equation_change incidencePoint incidence_minors t _ _ _ _)

end CycleQ2ProjectiveColumnFaces
end

#print axioms CycleQ2ProjectiveColumnFaces.closed
#print axioms CycleQ2ProjectiveColumnFaces.cartierClass
