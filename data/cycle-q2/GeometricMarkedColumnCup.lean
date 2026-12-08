import Proposal.GeometricMarkedGermClass
import Proposal.GeometricMarkedProjectiveCharts
import Proposal.GeometricGraphCupEdge

/-! The graph cup with all native upper residue columns on a smooth fourfold.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedColumnSpread
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_inv_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2MarkedFilteredPullback
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] nativeSeparated
variable {X : Scheme} [X.IsSeparated] {s : X ⟶ Spec (CommRingCat.of K)} [SmoothOfRelativeDimension 4 s]
  (f : X ⟶ genericAmbient) (hf : f ≫ ambientToField = s)

omit [X.IsSeparated] [SmoothOfRelativeDimension 4 s] in
include hf in
private theorem model_over : (f ≫ genericHodgeIso.inv) ≫ CycleQ2GenericDoublePoleResidue.structureMap = s := by
  rw [Category.assoc,genericHodgeIso_inv_over,hf]

theorem graph_cup_on_cover (cov : Nonempty (FinAffineCover X)) (U : FinAffineCover X)
    (ρ : Fin U.m → Fin gradientCover.m)
    (hρ : ∀ i, U.open_ i ≤ (f ≫ genericHodgeIso.inv) ⁻¹ᵁ gradientCover.open_ (ρ i))
    (z : (cechDeRhamBicomplex s U).totObj 4) (hz : (cechDeRhamBicomplex s U).totD 4 z = 0)
    (hfil : CycleQ2FilteredCup.FiltrationTwo s U z) (n : Fin 33 := 0) :
    ∃ h : (cechDeRhamBicomplex s U).totD 7 (topRow (model_over f hf) U gradientCover ρ hρ (sections n) z) = 0,
      H_dR_cup s cov 4 3 (H_dR_equiv s cov U 4 ((cechDeRhamComplex s U).mkH 4 z hz))
          (H_dR_pullback hf cov hasCover 3 (upperClass n)) =
        H_dR_equiv s cov U 7 ((cechDeRhamComplex s U).mkH 7
          (topRow (model_over f hf) U gradientCover ρ hρ (sections n) z) h) := by
  have hm := H_dR_pullback_comp hf genericHodgeIso_inv_over cov hasCover ⟨gradientCover⟩ 3
  have e := LinearMap.congr_fun hm ((sections n).cohomologyClass ⟨gradientCover⟩)
  rw [LinearMap.comp_apply,generic_class] at e
  rw [←e]
  exact cup_class (model_over f hf) U gradientCover ρ hρ cov ⟨gradientCover⟩ (sections n) z hz hfil

/-- A common cover computes the graph cup with every native upper column using
the coefficient-relative edge on the generic threefold. -/
theorem relative_cup_cover (cov : Nonempty (FinAffineCover X)) (ξ : H_dR s cov 4) :
    ∃ (U : FinAffineCover X) (ρ : Fin U.m → Fin gradientCover.m)
      (hρ : ∀ i, U.open_ i ≤ (f ≫ genericHodgeIso.inv) ⁻¹ᵁ gradientCover.open_ (ρ i)),
      ∀ (n : Fin 33) (z : (cechDeRhamBicomplex s U).totObj 4)
        (hz : (cechDeRhamBicomplex s U).totD 4 z = 0),
        CycleQ2FilteredCup.FiltrationTwo s U z →
        H_dR_equiv s cov U 4 ((cechDeRhamComplex s U).mkH 4 z hz) = ξ →
        let edge := pullRow (model_over f hf) U gradientCover ρ hρ 2 1
          (CycleQ2RelativeColumn.row CycleQ2MonicGenericSmooth.coeff n)
        let term := (cechDeRhamBicomplex s U).totSingle (rfl : 4+3=7)
          (cechCupTerm s U 2 2 2 1 (z 2 2 ⟨rfl⟩) edge)
        ∃ h : (cechDeRhamBicomplex s U).totD 7 term = 0,
          H_dR_cup s cov 4 3 ξ (H_dR_pullback hf cov hasCover 3 (upperClass n)) =
            H_dR_equiv s cov U 7 ((cechDeRhamComplex s U).mkH 7 term h) := by
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage cov (f ≫ genericHodgeIso.inv) gradientCover
  refine ⟨U, ρ, hρ, ?_⟩
  intro n z hz hfil he
  rw [← he, CycleQ2RelativeColumn.generic_row]
  exact graph_cup_on_cover f hf cov U ρ hρ z hz hfil n

/-- Compute every native graph cup using any cocycle representing the normalized
coherent graph edge on the common cover. The representative can be chosen after the column. -/
theorem relative_cup_from_coherent_edge (cov : Nonempty (FinAffineCover X)) (ξ : H_dR s cov 4) :
    ∃ (U : FinAffineCover X) (ρ : Fin U.m → Fin gradientCover.m)
      (hρ : ∀ i, U.open_ i ≤ (f ≫ genericHodgeIso.inv) ⁻¹ᵁ gradientCover.open_ (ρ i)),
      ∀ (n : Fin 33) (z : (cechDeRhamBicomplex s U).totObj 4)
        (hz : (cechDeRhamBicomplex s U).totD 4 z = 0) (fz : CycleQ2FilteredCup.FiltrationTwo s U z),
        H_dR_equiv s cov U 4 ((cechDeRhamComplex s U).mkH 4 z hz) = ξ →
        ∀ (a : cechObj s U.open_ 2 2) (ha : cechDiff s U.open_ 2 2 a = 0),
          (cechCohomComplex s U.open_ 2).mkH 2 (z 2 2 ⟨rfl⟩)
            (CycleQ2GraphCupEdge.edge_closed s U 2 z hz fz) =
          (cechCohomComplex s U.open_ 2).mkH 2 a ha →
        let edge := pullRow (model_over f hf) U gradientCover ρ hρ 2 1
          (CycleQ2RelativeColumn.row CycleQ2MonicGenericSmooth.coeff n)
        let term := (cechDeRhamBicomplex s U).totSingle (rfl : 4+3=7)
          (cechCupTerm s U 2 2 2 1 a edge)
        ∃ h : (cechDeRhamBicomplex s U).totD 7 term = 0,
          H_dR_cup s cov 4 3 ξ (H_dR_pullback hf cov hasCover 3 (upperClass n)) =
            H_dR_equiv s cov U 7 ((cechDeRhamComplex s U).mkH 7 term h) := by
  obtain ⟨U, ρ, hρ, compute⟩ := relative_cup_cover f hf cov ξ
  refine ⟨U, ρ, hρ, ?_⟩
  intro n z hz fz hx a ha ea
  obtain ⟨v, hv, ev, fv, av⟩ := CycleQ2GraphCupEdge.lift_edge s U 1 z hz fz a ha ea
  have eqClass := (congrArg (H_dR_equiv s cov U 4) ev).trans hx
  have result := compute n v hv fv eqClass
  dsimp only at result ⊢
  rw [av] at result
  exact result

/-- A cover adapted to the native test works for every filtered representative of the given class. -/
theorem exists_cup_cover (cov : Nonempty (FinAffineCover X)) (ξ : H_dR s cov 4) :
    ∃ (U : FinAffineCover X) (ρ : Fin U.m → Fin gradientCover.m)
      (hρ : ∀ i, U.open_ i ≤ (f ≫ genericHodgeIso.inv) ⁻¹ᵁ gradientCover.open_ (ρ i)),
      ∀ (z : (cechDeRhamBicomplex s U).totObj 4) (hz : (cechDeRhamBicomplex s U).totD 4 z = 0),
        CycleQ2FilteredCup.FiltrationTwo s U z →
        H_dR_equiv s cov U 4 ((cechDeRhamComplex s U).mkH 4 z hz) = ξ →
        ∃ h : (cechDeRhamBicomplex s U).totD 7 (topRow (model_over f hf) U gradientCover ρ hρ (sections 0) z) = 0,
          H_dR_cup s cov 4 3 ξ (H_dR_pullback hf cov hasCover 3 (upperClass 0)) =
            H_dR_equiv s cov U 7 ((cechDeRhamComplex s U).mkH 7
              (topRow (model_over f hf) U gradientCover ρ hρ (sections 0) z) h) := by
  obtain ⟨U, ρ, hρ, hall⟩ := relative_cup_cover f hf cov ξ
  refine ⟨U, ρ, hρ, ?_⟩
  intro z hz hfil he
  simpa only [CycleQ2RelativeColumn.generic_row, topRow] using hall 0 z hz hfil he

end CycleQ2MarkedColumnSpread
#print axioms CycleQ2MarkedColumnSpread.exists_cup_cover
#print axioms CycleQ2MarkedColumnSpread.graph_cup_on_cover
#print axioms CycleQ2MarkedColumnSpread.relative_cup_cover

#print axioms CycleQ2MarkedColumnSpread.relative_cup_from_coherent_edge
