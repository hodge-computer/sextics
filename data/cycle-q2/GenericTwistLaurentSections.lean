import Proposal.GeometricHodgeTwistAnchor
import Proposal.GenericTwistLaurentCoordinates
import Proposal.GeometricHodgeTwistGlobal

/-!
# A common Laurent chart for the actual twist on the weighted threefold

Frame evaluation on the open where all four weight-one coordinates are
units compares the Laurent expansions from different anchors. Each
standard intersection embeds into the common expansion with exactly the
exponents allowed on that intersection.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2HodgeTwistTorusChart

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist chartFrame chartFrame_transition)
open CycleQ2HodgeTwistMonomials (evaluate evaluate_change)
open CycleQ2HodgeTwistRatios (transition)
open CycleQ2HodgeTwistCubicFaces (twistCoordinates)
open CycleQ2HodgeTwistCoordinates (Chart read HasLaurentSections)
open CycleQ2HodgeTwistCech (Vertex NormalForm sections restrict)
open CycleQ2GeometricSheafLocalIso (res res_self)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2HodgeTwistAnchor (torus torus_le torus_le_face commonCoefficient face_frame_evaluation)


variable {R : Type} [CommRing R] [Nontrivial R] (φ : CoeffRing →+* R)
  (h : IsUnit (φ vertexCoefficient)) (k : ℤ)

abbrev F := addSheaf (twist φ k)

private abbrev full := twistCoordinates φ 0 h Finset.univ (Finset.mem_univ 0) k

/-- Global choice of Laurent coordinates using the zeroth weight-one frame on the common torus. -/
def chart : Chart (F φ k) (coordinateOpen φ) R where
  common := torus φ
  le := torus_le φ
  coordinates := (sections R k Finset.univ).subtype.comp (full φ h k).toAddMonoidHom

/-- The Laurent expansion read through the zeroth frame is the native expansion in
any chosen anchor of the original face. -/
theorem read_face (i : Vertex) (S : Finset Vertex) (hi : i ∈ S)
    (s : Γ(twist φ k, S.inf (coordinateOpen φ))) :
    read (chart φ h k) (torus_le_face φ S) s = (twistCoordinates φ i h S hi k s).val := by
  let W := torus φ
  let u := res (F φ k) (torus_le_face φ S) s
  let p := twistCoordinates φ i h S hi k s
  let extP := restrict (Finset.subset_univ S) p
  let v := (full φ h k).symm extP
  have hv : chartFrame φ k 0 W (torus_le φ 0) v =
      evaluate φ W (torus_le φ) (commonCoefficient φ) 0 p.val := by
    have e := face_frame_evaluation φ 0 h Finset.univ (Finset.mem_univ _) k v
    change chartFrame φ k 0 W (torus_le φ 0) (res (F φ k) (show W ≤ W from le_rfl) v) =
      evaluate φ W (torus_le φ) (commonCoefficient φ) 0 (((full φ h k) v).val) at e
    have er : res (F φ k) (show W ≤ W from le_rfl) v = v := res_self (F φ k) W v
    have ev : (chartFrame φ k 0 W (torus_le φ 0)) v =
        evaluate φ W (torus_le φ) (commonCoefficient φ) 0 (((full φ h k) v).val) :=
      (congrArg (chartFrame φ k 0 W (torus_le φ 0)) er).symm.trans e
    exact ev.trans (congrArg (evaluate φ W (torus_le φ) (commonCoefficient φ) 0)
      (congrArg Subtype.val ((full φ h k).apply_symm_apply extP)))
  have hu : u = v := by
    apply (chartFrame φ k 0 W (torus_le φ 0)).injective
    calc
      chartFrame φ k 0 W _ u =
          (transition φ 0 i W _ _ ^ k : Γ(threefold φ,W)ˣ).val * chartFrame φ k i W _ u :=
        chartFrame_transition φ k 0 i W _ _ u
      _ = (transition φ 0 i W _ _ ^ k : Γ(threefold φ,W)ˣ).val *
            evaluate φ W (torus_le φ) (commonCoefficient φ) i p.val :=
        congrArg _ (face_frame_evaluation φ i h S hi k s)
      _ = evaluate φ W (torus_le φ) (commonCoefficient φ) 0 p.val :=
        (evaluate_change φ W (torus_le φ) (commonCoefficient φ) 0 i p).symm
      _ = _ := hv.symm
  change ((full φ h k) u).val = p.val
  rw [hu]
  exact congrArg Subtype.val ((full φ h k).apply_symm_apply extP)

/-- All integral twists of the actual monic weighted sextic have these common
coordinates simultaneously on all fifteen nonempty standard intersections. -/
theorem nativeLaurentSections : HasLaurentSections (chart φ h k) k where
  injective S hS := by
    obtain ⟨i,hi⟩ := hS
    intro x y e
    change read (chart φ h k) (torus_le_face φ S) x =
      read (chart φ h k) (torus_le_face φ S) y at e
    exact (twistCoordinates φ i h S hi k).injective (Subtype.ext
      ((read_face φ h k i S hi x).symm.trans (e.trans (read_face φ h k i S hi y))))
  range_eq S hS := by
    obtain ⟨i,hi⟩ := hS
    ext p
    constructor
    · rintro ⟨s,rfl⟩
      exact (read_face φ h k i S hi s).symm ▸
        (twistCoordinates φ i h S hi k s).property
    · intro hp
      let v : sections R k S := ⟨p,hp⟩
      refine ⟨(twistCoordinates φ i h S hi k).symm v, ?_⟩
      exact (read_face φ h k i S hi ((twistCoordinates φ i h S hi k).symm v)).trans
        (congrArg Subtype.val ((twistCoordinates φ i h S hi k).apply_symm_apply v))

/-- Global sections are the homogeneous Laurent normal forms with no poles. -/
def globalSections :
    CycleQ2InjectiveCech.Sections (F φ k) ⊤ ≃+ sections R k ∅ :=
  CycleQ2HodgeTwistGlobal.globalCoordinates (nativeLaurentSections φ h k) (by
    exact CycleQ2GeometricHodgeThreefold.coordinateOpens_cover φ h)


end CycleQ2HodgeTwistTorusChart

#print axioms CycleQ2HodgeTwistTorusChart.nativeLaurentSections
#print axioms CycleQ2HodgeTwistTorusChart.globalSections
