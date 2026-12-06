import Proposal.PencilMarkedOrbitOverlap
import Proposal.GeometricAffineCohomology
import Proposal.GeometricThreeOpenH2

/-! The actual degree-five hyperplane twist on the original orbit curve has
vanishing first sheaf cohomology. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitLine
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  TopologicalSpace Opposite HomogeneousLocalization CycleQ2GeometricProjectiveCurve
  CycleQ2GeometricSheafLocalIso CycleQ2GeometricProjectiveHOne
  CycleQ2ThreeOpenCechH2 CycleQ2GeometricConeCech.HZero CycleQ2PencilMarkedOrbitOverlap

local instance : HasExt.{1} (AddSheaf C₀) := HasExt.standard _
abbrev firstIso := Proj.basicOpenIsoAway G x hx (by decide)
abbrev secondIso := Proj.basicOpenIsoAway G y hy (by decide)
abbrev overlapIso := Proj.basicOpenIsoAway G z hz (by decide)
abbrev ell : both ≤ lo := both_eq.le.trans inf_le_left
abbrev rr : both ≤ hi := both_eq.le.trans inf_le_right
def unit (d : ℕ) : Γ(C₀,both)ˣ := Units.map overlapIso.hom.hom.toMonoidHom (transition ^ d)
def F (d : ℕ) : AddSheaf C₀ := Twisted.sheaf C₀.sheaf lo hi both both_eq (unit d)

def first (d : ℕ) : PatchIso (F d) (structureAdditiveSheaf C₀) lo where
  app := Twisted.firstLocalSectionsEquiv C₀.sheaf lo hi both both_eq (unit d)
  naturality h hO s := (Twisted.firstLocalSectionsEquiv_naturality C₀.sheaf lo hi both both_eq (unit d) h hO s).symm

def second (d : ℕ) : PatchIso (F d) (structureAdditiveSheaf C₀) hi where
  app := Twisted.secondLocalSectionsEquiv C₀.sheaf lo hi both both_eq (unit d)
  naturality h hO s := (Twisted.secondLocalSectionsEquiv_naturality C₀.sheaf lo hi both both_eq (unit d) h hO s).symm

private theorem left_section (a : Away G x) :
    C₀.presheaf.map (homOfLE ell).op (firstIso.hom a) = overlapIso.hom (r₁ a) :=
  congrArg (fun k => k a) (Proj.awayMap_awayToSection G hy (show z=x*y from rfl)).symm

private theorem right_section (a : Away G y) :
    C₀.presheaf.map (homOfLE rr).op (secondIso.hom a) = overlapIso.hom (r₃ a) :=
  congrArg (fun k => k a) (Proj.awayMap_awayToSection G hx (mul_comm x y)).symm

private theorem right_frame (d : ℕ) (v : (F d).obj.obj (op hi)) :
    (first d).app both ell (res (F d) rr v) =
      (unit d : Γ(C₀,both)) * C₀.presheaf.map (homOfLE rr).op ((second d).app hi le_rfl v) := by
  have z := Twisted.localSections_transition C₀.sheaf lo hi both both_eq (unit d)
    both le_rfl (res (F d) rr v)
  exact z.trans (congrArg₂ (· * ·) (Twisted.res_self C₀.sheaf both _) ((second d).naturality rr le_rfl v).symm)

private theorem primitives (d : ℕ) (hd : 2 ≤ d) (s : (F d).obj.obj (op both)) :
    ∃ (u : (F d).obj.obj (op lo)) (v : (F d).obj.obj (op hi)),
      res (F d) rr v - res (F d) ell u = s := by
  let p := overlapIso.inv ((first d).app both ell s)
  obtain ⟨a,b,e⟩ := CycleQ2PencilMarkedOrbitOverlap.primitives d hd p
  let u := ((first d).app lo le_rfl).symm (firstIso.hom a)
  let v := ((second d).app hi le_rfl).symm (secondIso.hom b)
  refine ⟨u,v,?_⟩
  apply ((first d).app both ell).injective
  rw [map_sub,right_frame,← (first d).naturality ell le_rfl u]
  have hu : (first d).app lo le_rfl u = firstIso.hom a := AddEquiv.apply_symm_apply _ _
  have hv : (second d).app hi le_rfl v = secondIso.hom b := AddEquiv.apply_symm_apply _ _
  rw [hu,hv,right_section]
  rw [show res (structureAdditiveSheaf C₀) ell (firstIso.hom a) = overlapIso.hom (r₁ a) from left_section a]
  have ep := congrArg overlapIso.hom e
  change overlapIso.hom (overlapIso.inv _) = _ at ep
  rw [Iso.inv_hom_id_apply] at ep
  have hu : (unit d : Γ(C₀,both)) = overlapIso.hom ((transition : Away G z)^d) := rfl
  rw [hu]
  rw [map_sub,map_mul] at ep
  exact ep.symm

private def square : (Opens.grothendieckTopology C₀).MayerVietorisSquare :=
  Opens.mayerVietorisSquare'
    { X₁ := both, X₂ := hi, X₃ := lo, X₄ := ⊤, f₁₂ := homOfLE rr, f₁₃ := homOfLE ell,
      f₂₄ := homOfLE le_top, f₃₄ := homOfLE le_top, fac := Subsingleton.elim _ _ }
    (cover.symm.trans (sup_comm lo hi)) (both_eq.trans (inf_comm lo hi))

/-- In particular H¹(E,O_E(5)) vanishes for the original orbit component. -/
theorem hOne (d : ℕ) (hd : 2 ≤ d) : Subsingleton ((F d).H' 1 ⊤) := by
  let M := F d
  let S := square
  let : Subsingleton ((M.cohomologyPresheaf 1).obj (op S.X₂)) :=
    affineFrameHOne_subsingleton (Proj.basicOpenIsoSpec G y hy (by decide)) M (overIsoOfPatchIso (second d))
  let : Subsingleton ((M.cohomologyPresheaf 1).obj (op S.X₃)) :=
    affineFrameHOne_subsingleton (Proj.basicOpenIsoSpec G x hx (by decide)) M (overIsoOfPatchIso (first d))
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨p,eq⟩ := delta_surjective M S y
  rw [← eq, delta_eq_zero_iff]
  obtain ⟨u,v,e⟩ := primitives d hd (sectionsEquiv M S.X₁ p)
  refine ⟨(sectionsEquiv M S.X₂).symm v,(sectionsEquiv M S.X₃).symm u,?_⟩
  apply (sectionsEquiv M S.X₁).injective
  simp only [map_sub,sectionsEquiv_naturality,AddEquiv.apply_symm_apply]
  exact e

end CycleQ2PencilMarkedOrbitLine
#print axioms CycleQ2PencilMarkedOrbitLine.hOne
